import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlan
import MoulinHelped.Proof.KemSeedTool
/-! # The randomness source as a box, and the steps from the seeded safe to the unseeded one

The safe runs over a small box that answers G at the label of the source, starts a stream, reads its next bytes and shows the 64 bytes of a call. The
box has three forms: as in the protocol, with private streams, and with bytes that are drawn as they are read. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.KemSeed
open Classical Function Shared.Games Common Common.Hop
open Common (Layer Game Nothing Gains Sends onBelow)
variable {G : Setup} {β : Type}

inductive Src | ask (y : Bytes) | start (rest : Bytes) | read (n : ℕ) | tell (i : ℕ)
abbrev Src.Reply : Src → Type | ask _ => Stream | start _ => Unit | read _ | tell _ => Bytes
def Src.isAsk : Src → Bool | ask _ => true | _ => false
def Src.isStart : Src → Bool | start _ => true | _ => false
/-- G at the label of the source, and a table for each call. -/
abbrev SrcCell := Bytes ⊕ ℕ × Bytes
abbrev Sc := Prog SrcCell fun _ => Stream
/-- The stream in use, the place of its next byte, and whether it may be read. -/
structure Tape where (u : Stream := 0) (pos : ℕ := 0) (live : Bool := false)
def Tape.read (t : Tape) (n : ℕ) : Bytes × Tape := if t.live ∧ t.pos + n ≤ 2 ^ 25 then (t.u.read t.pos n, { t with pos := t.pos + n }) else ([], t)

/-- As in the protocol. The state lists the 64 bytes of each call. -/
def earlyHost : (x : Src) → List Bytes × Tape → Sc (x.Reply × List Bytes × Tape)
  | .ask y, s => .ask (.inl y) fun u => .ret (u, s)
  | .start t, s => fresh 64 >>= fun c => .ask (.inl (encode [c] ++ t)) fun u => .ret ((), s.1 ++ [c], ⟨u, 0, true⟩)
  | .read n, s => .ret ((s.2.read n).1, s.1, (s.2.read n).2)
  | .tell i, s => .ret (s.1.getD i [], s.1, { s.2 with live := false })
def early : Game Unit Src.Reply Bool := box (fun _ : SrcCell => unif Stream) ([], {}) earlyHost fun _ => True

/-- The point that a call of G reads, where l lists the calls whose bytes are shown. -/
def pointOf (l : List (Bytes × ℕ)) (y : Bytes) : SrcCell :=
  (l.find? fun x => encode [x.1] <+: y).elim (.inl y) fun x => .inr (x.2, y.drop (encode [x.1]).length)
/-- Each call has a private table, and its 64 bytes are drawn when they are shown. -/
structure Mid where (calls : List (Option Bytes) := []) (opened : List (Bytes × ℕ) := []) (tape : Tape := {})
def midHost : (x : Src) → Mid → Sc (x.Reply × Mid)
  | .ask y, s => .ask (pointOf s.opened y) fun u => .ret (u, s)
  | .start t, s => .ask (.inr (s.calls.length, t)) fun u => .ret ((), { s with calls := s.calls ++ [none], tape := ⟨u, 0, true⟩ })
  | .read n, s => .ret ((s.tape.read n).1, { s with tape := (s.tape.read n).2 })
  | .tell i, s => let s := { s with tape := { s.tape with live := false } }
    match s.calls[i]? with
    | none => .ret ([], s) | some (some c) => .ret (c, s)
    | some none => (fun c => (c, { s with calls := s.calls.set i (some c), opened := s.opened ++ [(c, i)] })) <$> fresh 64
def mid : Game Unit Src.Reply Bool := box (fun _ : SrcCell => unif Stream) {} midHost fun _ => True

/-- Bytes are drawn as they are read. A call holds its rest, its 64 bytes once they are shown, and what was read. -/
structure Late where
  (calls : List (Bytes × Option Bytes × Bytes) := []) (opened : List (Bytes × ℕ × Bytes × Bytes) := []) (pos : ℕ := 0) (live : Bool := false)
def lateHost : (x : Src) → Late → Sc (x.Reply × Late)
  | .ask y, s => match s.opened.find? fun x => encode [x.1] <+: y with
    | some x => let t := y.drop (encode [x.1]).length
      .ask (.inr (x.2.1, t)) fun u => .ret (if t = x.2.2.1 then headed u x.2.2.2 else u, s)
    | none => .ask (.inl y) fun u => .ret (u, s)
  | .start t, s => .ret ((), { s with calls := s.calls ++ [(t, none, [])], pos := 0, live := true })
  | .read n, s => if s.live ∧ s.pos + n ≤ 2 ^ 25 then (fun x => (x, { s with
        pos := s.pos + n, calls := s.calls.modify (s.calls.length - 1) fun y => (y.1, y.2.1, y.2.2 ++ x) })) <$> fresh n
    else .ret ([], s)
  | .tell i, s => let s := { s with live := false }
    match s.calls[i]? with
    | none => .ret ([], s) | some (_, some c, _) => .ret (c, s)
    | some (t, none, b) => (fun c => (c, { s with calls := s.calls.set i (t, some c, b), opened := s.opened ++ [(c, i, t, b)] })) <$> fresh 64
def late : Game Unit Src.Reply Bool := box (fun _ : SrcCell => unif Stream) {} lateHost fun _ => True

/-! ## The box over hidden names -/
abbrev may (b : ℕ) : Fin b → Bytes → Prop := fun _ _ => True
abbrev KCall (b : ℕ) := Keyed.Call Dig (may b)
abbrev KReply (b : ℕ) : KCall b → Type := Keyed.Call.Reply (N := Dig) (fun _ : Bytes => Stream) (may b)
def Named (y : Bytes) : Prop := ∃ n : Dig, ∃ t : Bytes, y = encode [List.ofFn n] ++ t
/-- Call number w of the source is the handle w. The state counts the calls. -/
def toKeys (b : ℕ) : Layer Unit Src.Reply Bool Unit (KReply b) Bool where
  σ := ℕ × Tape
  Z := SrcCell
  V _ := Stream
  ν _ := unif _
  first _ := pure ((), 0, {})
  host
    | .ask y, s => if h : Named y then .ask (.inl (.ask h.choose h.choose_spec.choose)) fun u => .ret (u, s) else .ask (.inr (.inl y)) fun u => .ret (u, s)
    | .start t, s => if h : s.1 < b then .ask (.inl (.eval ⟨s.1, h⟩ t trivial)) fun u => .ret ((), s.1 + 1, ⟨u, 0, true⟩) else .ret ((), s)
    | .read n, s => .ret ((s.2.read n).1, s.1, (s.2.read n).2)
    | .tell i, s => let s := (s.1, { s.2 with live := false })
      if h : i < s.1 ∧ i < b then .ask (.inl (.show ⟨i, h.2⟩)) fun n => .ret (List.ofFn n, s) else .ret ([], s)
  last a _ := pure a

/-! ## The safe over the box -/
abbrev Sq (G : Setup) := Prog ((RingCall G ⊕ Fun) ⊕ Src) (Two (Two RingCall.Reply Fun.Ans) Src.Reply)
/-- Code of the safe that does not touch the source. -/
def lift (p : Sf G β) : Sq G β := p.via fun
  | .inl y => .ask (.inl (.inl y)) .ret | .inr (.inl f) => .ask (.inl (.inr f)) .ret | .inr (.inr _) => .ret (0 : Stream)
namespace SafeS
variable (k : Kit G) (s : Safe G)
def source : Sq G (Safe G) := let x : Source G := ⟨s.owner, s.hedge, none, []⟩
  .ask (.inr (.start (encode x.rest))) fun _ => .ret { s with hedge := (s.hedge.1, s.hedge.2 + 1), pos := 0, sources := s.sources ++ [x] }
def next (n : ℕ) : Sq G (Bytes × Safe G) := (if 2 ^ 25 < s.pos + n then source s else pure s) >>= fun s =>
  .ask (.inr (.read n)) fun x => .ret (x, { s with pos := s.pos + n })
def reveal (s : Safe G) (n : ℕ) : Sq G (Safe G) := s.sources[n]?.elim (pure s) fun x =>
  .ask (.inr (.tell n)) fun c => .ret { s with sources := s.sources.set n { x with coin := some c } }
def answer : (x : SecretCall G) → Sq G (x.Reply × Safe G)
  | .ask (.g w y) => if w = label "source" then .ask (.inr (.ask y)) fun u => .ret (u, s) else .ask (.inl (.inr (.g w y))) fun u => .ret (u, s)
  | .source h => ((), ·) <$> source { s with owner := some h }
  | .nonce => next s 64
  | .seed => (fun (x, s) => (s.names.length, { s with names := s.names ++ [x], namesOf := s.namesOf ++ [s.owner] })) <$> next s 64
  | .enc (.inr key) => (fun (c, s) => let y := k.K.enc key (c.getD · 0)
      (some (y.1, s.kems.length), { s with kems := s.kems ++ [.inr (List.ofFn y.2)] })) <$> next s 32
  | .enc (.inl h) => s.owner.elim (pure (none, s)) fun g => next s 32 >>= fun (c, s) =>
      .ask (.inl (.inl (.enc g h (some (c.getD · 0))))) fun r =>
        .ret (r.elim (none, s) fun x => (some (x.1, s.kems.length), { s with kems := s.kems ++ [.inl x.2] }))
  | .fall h .. => .ask (.inl (.inl (.fall h))) fun r =>
      (fun s => (⟨r.1, coinsOf s.sources h, ownedBy s.pairs s.pairsOf h, ownedBy s.names s.namesOf h⟩, { s with pos := 2 ^ 25 })) <$>
        ((List.range s.sources.length).filter fun n => ∃ x ∈ s.sources[n]?, x.owner = some h).foldlM reveal s
  | x => lift (s.answer k true x)
end SafeS
variable (k : Kit G)
abbrev Below := Prog (Src ⊕ Fun ⊕ PairPoint) (Two Src.Reply (Two Fun.Ans fun _ => Stream))
def inner : (z : (RingCall G ⊕ Fun) ⊕ Src) → Ring G → Below (Two (Two RingCall.Reply Fun.Ans) Src.Reply z × Ring G)
  | .inl (.inl y), r => (Ring.answer k false y r).via fun z => .ask (.inr (.inr z)) .ret
  | .inl (.inr f), r => .ask (.inr (.inl f)) fun v => .ret (v, r)
  | .inr y, r => .ask (.inl y) fun v => .ret (v, r)
/-- The safe and the real ring over the box. -/
def upper : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool Unit Src.Reply Bool where
  σ := Safe G × Ring G
  Z := Fun ⊕ PairPoint
  V := Two Fun.Ans fun _ => Stream
  ν := laws Fun.law fun _ => unif _
  first _ := (fun y => (y.1, {}, y.2)) <$> Ring.first k
  host x s := (fun p => (p.1.1, p.1.2, p.2)) <$> (SafeS.answer k s.1 x).serve (inner k) s.2
  last a _ := pure a

/-! ## The steps -/
def RealEarly : Prop := ∀ (G : Setup) (k : Kit G) (C : Linking.Caller G),
  Game.chance ((safe k true).comp (ring k false)) C ≤ early.chance ((upper k).run C)
def EarlyKeys : Prop := ∀ (b : ℕ) (B : Caller Src.Reply), Law.Calls Src.isStart (B ()) b →
  early.chance B ≤ (Keyed.early (may b) fun _ : Bytes => unif Stream).chance ((toKeys b).run B)
def KeysMid : Prop := ∀ (b : ℕ) (B : Caller Src.Reply), Law.Calls Src.isStart (B ()) b →
  (Keyed.late (may b) fun _ : Bytes => unif Stream).chance ((toKeys b).run B) ≤ mid.chance B
def MidLate : Prop := ∀ B : Caller Src.Reply, mid.chance B ≤ late.chance B
def LateFresh : Prop := ∀ (G : Setup) (k : Kit G) (C : Linking.Caller G),
  late.chance ((upper k).run C) ≤ Game.chance ((safe k false).comp (ring k false)) C
end MoulinHelped.Adaptive.OnBytes.KemSeed

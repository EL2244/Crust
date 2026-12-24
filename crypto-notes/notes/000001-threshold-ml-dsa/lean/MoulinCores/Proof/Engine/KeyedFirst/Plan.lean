import MoulinCores.Statement.Engine.KeyedFirst
import MoulinCores.Proof.Engine.Specified.First
import MoulinCores.Proof.Engine.Keyed.Plan
import MoulinCores.Proof.Engine.Keyed.Memory

/-! # First kind on keys: the games between the two ends, and the steps -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire.First (Label Lot Twin Tag Named Table With look tagOf tagKey testing)
open Frame.Supply (Port Post moves quiet)
open First.Swap (hosting barePorts)
open First.Stack (move)
open Run.Keyed (Below passed starPr)
open Run.Stack (keysOf)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  (L : Later K) {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts)

/-- On each path of code above the functionality the result and the last state meet `Φ`. -/
def Walk {β : Type} (Φ : β → Below X → Prop) : First.Code F (F.setting C C').Both (Both.Ans _) β → Below X → Prop
  | .ret a, u => Φ a u
  | .draw l k, u => ∀ b ∈ l.support, Walk Φ (k b) u
  | .ask (.inl (.inl c)) k, u => ∀ r ∈ (passed X c u).support, Walk Φ (k r.1) r.2
  | .ask (.inl (.inr _)) k, u | .ask (.inr _) k, u => ∀ r, Walk Φ (k r) u

/-! ## The host of `through` -/
variable (K RB) in
abbrev Reply : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party → Type :=
  Two (fun _ => Out) (Two (Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB) fun _ => Prop)
abbrev Side := K.Memory Z × Notes F C C'
def down {β : Type} (x : Prog (K.Port B) (Port.Ans RB) β) (s : Side Z) : RunPlayer F C C' (β × Side Z) :=
  (fun r => (r.1.1, r.1.2, { s.2 with toTrack := r.2 })) <$> (x.serve (K.stack X opens Z w) s.1).serve (fun c t => (fun a => (a, t.see c a)) <$>
    moves (fun j => move (.inr (.draw j))) (fun j x => move (.inr (.start j x))) (fun c => move (.inr (.engine c))) c) s.2.toTrack
/-- The values under the layer key of a pair with a corrupt end. -/
def keyAt (s : K.Memory Z) (j i : p.Party) : (z : Pad p F.Dg) → z.Val F.rings := L.pad (L.cut (K.known Z w s (.inr (.inl s(j, i))) L.label))
/-- What known pads add to a message. An answer is read on the view that was noted at Open. -/
def extra (u : Side Z) (j : p.Party) : (l : Label F.rings) → l.Msg
  | .answer a _ e => u.2.added panel L (keyAt L Z w u.1 j) j (.answer a (u.2.opened a j) e)
  | l => u.2.added panel L (keyAt L Z w u.1 j) j l
/-- What known hand pads add to a deposit. -/
def gift (u : Side Z) (j : p.Party) (y : Lot) : y.Msg F.rings :=
  let pad (c : p.Crew) (l : p.Party) : y.Msg F.rings := handFor (m := Id) (keyAt L Z w u.1 j l) j l c (u.2.digest j) (lot (desk u.2.toFront u.2.more) y).2.1 y
  u.2.desk.book.requests[y.batch]?.elim 0 fun r => ∑ l ∈ p.signers r.crew ∩ C, pad r.crew l
/-- What is added to the reply of Check. -/
def shift (t : Notes F C C') : MoulinCores.Call p → Tag F.rings | .act n (.tell i j ..) => t.kept (n, i) j | _ => 0
/-- The notes after a party has taken a pass. -/
def collected (t : Notes F C C') (j : p.Party) (m : ℕ) : Notes F C C' := match t.more.helping t.toFront j m with
  | some n => { t with toTrack := t.take j m n, more := { t.more with taken := insert (j, n) t.more.taken } }
  | none => { t with toTrack := t.pass j m }
def relay : (c : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party) → Side Z → RunPlayer F C C' (Reply K RB c × Side Z)
  | .inl z, s => (·, s) <$> move (.inl z)
  | .inr (.inl (.hash z)), s => (·, s) <$> move (.inr (.hash z))
  | .inr (.inl (.key d)), s => (·, s) <$> move (.inr (.key d))
  | .inr (.inl (.fail j n)), s => (·, s) <$> move (.inr (.fail j n))
  | .inr (.inl (.draw j)), s => down X opens Z w (call (R := Port.Ans RB) (.draw j)) s
  | .inr (.inl (.start j x)), s => (fun r => (r.1, r.2.1, if Option.isSome r.1 then { r.2.2 with more := s.2.more.start s.2.toFront j x } else r.2.2)) <$>
      down X opens Z w (K.run (.start j x 0)) s
  | .inr (.inl (.engine z)), s => down X opens Z w ((K.barring B RB {L.label}).pass z) s
  | .inr (.inr j), s => (fun r => (r.1 ≠ none, r.2.1, if r.1 = none then r.2.2 else { r.2.2 with keyed := insert j r.2.2.keyed })) <$>
      down X opens Z w (L.derive j) s
  | .inr (.inl (.collect j m _)), s => (fun ok : Prop => (ok, s.1, if ok then collected s.2 j m else s.2)) <$>
      move (.inr (.collect j m (s.2.points X ((s.2.runs j m).getD 0))))
  | .inr (.inl (.deposit j y _)), s => if j ∈ s.2.keyed then
      (fun d : Option (y.Msg F.rings) => (d.map (· + gift L Z w s j y), s)) <$> move (.inr (.deposit j y (s.2.points X y.batch)))
    else pure (none, s)
  | .inr (.inl (.answer a j e)), s => (fun m : Option (Label.answer a (s.2.opened a j) e).Msg =>
      (m.map (· + extra panel L Z w s j (.answer a (s.2.opened a j) e)), s)) <$> move (.inr (.answer a j e))
  | .inr (.inl (.late x reply)), s => if ∀ j, sender x = some j → j ∈ s.2.keyed then do
      let r : x.Reply × Option ((l : Label F.rings) × l.Msg) × Prop ← move (.inr (.late x (reply + shift s.2 x)))
      match sender x, r.2.1 with
      | some j, some ⟨l, m⟩ => let y := s.2.added panel L (keyAt L Z w s.1 j) j l; pure ((r.1, some ⟨l, m + l.shown j y⟩, r.2.2), s.1, s.2.sent j l y)
      | _, m => pure ((r.1, m, r.2.2), s)
    else pure ((MoulinCores.Wire.Call.refuse x, none, False), s)
theorem through_eq (P : Caller K B RB α) :
    through panel X L opens Z P = sample (K.lots Z) >>= fun w => Prod.fst <$> P.serve (relay panel X L opens Z w) (K.first Z w, {}) := by
  refine congrArg (sample (K.lots Z) >>= ·) (funext fun w => ?_)
  show Prod.fst <$> P.serve _ _ = _
  congr; funext c s
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl

/-! ## The game and this host together, for each way to form a message -/
/-- The memory of the honest parties, and that of the adversary of the functionality. -/
abbrev St := First.Home F C C' × Side Z
/-- Beside it: the pieces that a party has read at its pass, and the titles. -/
abbrev Full := St Z × (p.Party → ℕ → Sets p.Party p.f → Option F.Pool) × List (Title F.rings F.Dg)
variable (key : Key)
/-- A move, through `relay` and the game on the functionality. -/
def common (c : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party) (u : St Z) : First.Code F (F.setting C C').Both (Both.Ans _) (Reply K RB c × St Z) :=
  (fun r => (r.1.1, r.2, r.1.2)) <$> (relay panel X L opens Z w c u.2).serve (hosting panel N ν (barePorts F C C') key) u.1
/-- The last digests that `j` got at its passes as a signer, and as a helper. -/
def digests (s : First.Home F C C') (j : p.Party) (n : ℕ) : Option F.Dg := (s.base.results j n).map (·.digest)
@[inherit_doc digests] def helps (s : First.Home F C C') (j : p.Party) (n : ℕ) : Option F.Dg := (s.helped j n).map (·.digest)
/-- The batch of a run. -/
def batchOf (s : First.Home F C C') (j : p.Party) (m : ℕ) : Option ℕ := (s.more.helping s.base.toFront j m).or (s.base.runs j m)
/-- The memory after a step of the book, and the message that is due. -/
def booked (x : MoulinCores.Call p) (s : First.Home F C C') (r : x.Reply × Book p) :
    First.Home F C C' × Option ((p.Party × Label F.rings) × MoulinCores.Request p) :=
  let o := (desk s.base.toFront s.more).note (fun _ => {}) 0 r.2 x r.1
  ({ s with base := { s.base with desk := { s.base.desk with book := r.2, tested := o.1.tested } } },
    o.2.bind fun m => (r.2.requests[m.2.attempt.1]?).map (m, ·))
/-- The memory with the entry that a signer keeps. -/
def keep (s : First.Home F C C') (j : p.Party) : (l : Label F.rings) → l.Msg → First.Home F C C'
  | .stage a .., m => { s with kept := update s.kept a (update (s.kept a) j (m.2.2 j)) }
  | _, _ => s
/-- The memory after a deposit. -/
def gave (u : St Z) (j : p.Party) (y : Lot) : St Z :=
  ({ u.1 with more := { u.1.more.name y.batch (u.2.2.points X y.batch) with deposited := insert (j, y) u.1.more.deposited } }, u.2)
/-- How the code reaches the functionality, what a party reads at its pass, and how it forms a message and a deposit, less their known parts. -/
structure Way (Q : Type) (A : Q → Type) where
  emb : (c : (F.setting C C').Both) → Prog Q A (Both.Ans _ c)
  peek : p.Party → ℕ → Prog Q A (Option (Sets p.Party p.f → Option F.Pool))
  send : Key → Full Z → MoulinCores.Request p → p.Party → (l : Label F.rings) → First.Code F Q A l.Msg
  give : Key → Full Z → p.Crew → p.Party → (y : Lot) → First.Code F Q A (y.Msg F.rings)
section By
variable {Q : Type} {A : Q → Type} (W : Way Z Q A)
/-- Code above the functionality, above another family of calls. -/
def lifted {β : Type} (emb : (c : (F.setting C C').Both) → Prog Q A (Both.Ans _ c)) (x : First.Code F (F.setting C C').Both (Both.Ans _) β) :
    First.Code F Q A β := x.via fun | .inl (.inl c) => port (emb c) | .inl (.inr z) => outer (.inr z) | .inr z => look z
/-- A step after the message. -/
def lateBy (x : MoulinCores.Call p) (reply : Tag F.rings) (u : Full Z) :
    First.Code F Q A ((x.Reply × Option ((l : Label F.rings) × l.Msg) × Prop) × Full Z) :=
  let s := u.1.1; let t := u.1.2
  if Frame.Late x ∧ (desk s.base.toFront s.more).Admits N x ∧ ∀ j, sender x = some j → j ∈ t.2.keyed then do
    let r ← (Book.step C N x s.base.desk.book).via fun | .inl z => outer (.inr z) | .inr z => pure z.refuse
    let b := booked x s r
    match b.2, testing r.2 x r.1 with
    | some ((j, l), req), _ => do
      let m ← W.send key ((b.1, t), u.2) req j l
      let y := extra panel L Z w t j l
      pure ((r.1, some ⟨l, l.shown j m + l.shown j y⟩, False), (keep b.1 j l m, t.1, t.2.sent j l y), u.2.1, title (digests b.1 j) l :: u.2.2)
    | none, some (a, j, v) => do
      let T := tagKey C'.1 s.more.key.tagKey (← look .tagKeys) j; let e := s.shown j a.1
      let ok := reply + shift t.2 x + s.kept a j + replies e a.2 j = tagOf T (fun y => F.rings.upTop (F.rings.digitsOf (s.base.lead j a) v.top y))
        fun i => F.embQ (v.low i - moved e a.2 i)
      pure ((r.1, none, ok), ({ b.1 with more := { s.more with checked := if ok then insert (a, j) s.more.checked else s.more.checked } }, t), u.2)
    | none, none => pure ((r.1, none, False), (b.1, t), u.2)
  else pure ((MoulinCores.Wire.Call.refuse x, none, False), u)
/-- An answer. -/
def answerBy (a : Name) (j : p.Party) (e : Twin F.rings) (u : Full Z) :
    First.Code F Q A (Option ((p.Party → F.rings.Λ .mask) × (p.Party → F.rings.Λ .pass) × Vec 5 Fq) × Full Z) :=
  let s := u.1.1
  match s.base.desk.book.releases a j, s.base.desk.book.requests[a.1]? with
  | some v, some r => if (a, j) ∈ s.more.answered then pure (none, u) else
    (fun m : (Label.answer a v e).Msg => (some (m + extra panel L Z w u.1.2 j (.answer a v e)),
      ({ s with more := { s.more with answered := insert (a, j) s.more.answered } }, u.1.2), u.2.1, title (digests s j) (.answer a v e) :: u.2.2)) <$>
      W.send key u r j (.answer a v e)
  | _, _ => pure (none, u)
/-- A deposit. -/
def depositBy (j : p.Party) (y : Lot) (u : Full Z) : First.Code F Q A (Option (y.Msg F.rings) × Full Z) :=
  if h : j ∈ u.1.2.2.keyed ∧ ∃ c, Deposits panel C u.1.1.base.toFront u.1.1.more j y c then
    (fun d => (some (d + gift L Z w u.1.2 j y), gave X Z u.1 j y, u.2)) <$> W.give key (gave X Z u.1 j y, u.2) h.2.choose j y
  else pure (none, u)
/-- A party takes a pass, and reads its pieces. -/
def collectBy (j : p.Party) (m : ℕ) (u : Full Z) : First.Code F Q A (Prop × Full Z) := do
  let r : Prop × St Z ← lifted W.emb (common (RB := RB) panel X L opens Z w ν N key (.inr (.inl (.collect j m fun _ => {}))) u.1)
  if r.1 then
    let x ← port (W.peek j m)
    pure (r.1, r.2, update u.2.1 j (update (u.2.1 j) ((batchOf u.1.1 j m).getD 0) (x.getD fun _ => none)), u.2.2)
  else pure (r.1, r.2, u.2)
def hostBy : (c : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party) → Full Z → First.Code F Q A (Reply K RB c × Full Z)
  | .inr (.inl (.late x reply)), u => lateBy panel L Z w N key W x reply u
  | .inr (.inl (.answer a j e)), u => answerBy panel L Z w key W a j e u
  | .inr (.inl (.deposit j y _)), u => depositBy panel X L Z w key W j y u
  | .inr (.inl (.collect j m _)), u => collectBy (RB := RB) panel X L opens Z w ν N key W j m u
  | c, u => (fun r => (r.1, r.2, u.2)) <$> lifted W.emb (common panel X L opens Z w ν N key c u.1)
variable {Y : Type} (show' : Vec 5 ℤ → PMF Y)
/-- The run inside its tables. -/
def inner (P : Y → Caller K B RB (Bytes × Sig)) : First.Code F Q A (Prop × List (Title F.rings F.Dg)) := do
  let key ← sample (ideal Stock.key); let o ← sample (show' key.2.1)
  let r ← (P o).serve (hostBy panel X L opens Z w ν N key W) (({}, K.first Z w, {}), fun _ _ _ => none, [])
  pure ((← accepts (fun z => outer (.inr z)) 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.1.1.base.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.1.1.base.desk.book.signed, r.2.2.2)
/-- The whole run, with the titles of all messages. -/
def playBy (P : Y → Caller K B RB (Bytes × Sig)) : Prog Q A (Prop × List (Title F.rings F.Dg)) :=
  aside (fun _ => unif Out) <| aside Table.law (inner panel X L opens Z w ν N W show' P)
end By

/-! ## Three ways -/
/-- The game on ideal values. -/
def right : Way Z (F.setting C C').Both (Both.Ans _) where
  emb := call
  peek _ _ := pure none
  send key u r j l := u.1.1.send panel key r j l
  give key u c j y := let s := u.1.1; let x := lot (desk s.base.toFront s.more) y
    after (ownGive panel C C'.1 c (s.named ⟨.kits, c, 0, 0, fun _ _ => none⟩ 0 x.1 x.2) (Frame.Home.points { s.base with results := s.helped } key j 0 x.1 x.2) x.2 j y)
section OnKeys
variable {Q : Type} {A : Q → Type} (pad : (z : Pad p F.Dg) → Prog Q A (z.Val F.rings)) (points : Full Z → p.Party → Name → First.Code F Q A (Held F.rings))
/-- A value under the layer key of `j` and `i`. It is a call if the key is hidden. -/
def asked (s : K.Memory Z) (j i : p.Party) (z : Pad p F.Dg) : First.Code F Q A (z.Val F.rings) :=
  if z.key ∈ hidden C then port (pad z) else pure (L.pad (keysOf Z w L.toLayer s j i) z)
/-- The message on keys, less its known part. Only Open and Answer read points of blinds, screens and factors. -/
def sendOn (key : Key) (u : Full Z) (r : MoulinCores.Request p) (j : p.Party) (l : Label F.rings) : First.Code F Q A l.Msg := do
  let s := u.1.1; let a := l.attempt; let n := r.nonce a.2; let κ := l.kit; let c := (desk s.base.toFront s.more).crew r l
  let d := L.digest (title (digests s j) l)
  let T := tagKey C'.1 s.more.key.tagKey (← look .tagKeys)
  let σ (O : Finset p.Party) (i : p.Party) (k : Fin 256) := let h := s.more.key.sigma i k
    F.F.pts.weight (F.F.slot h.1) O j * F.rings.pointOf C'.1 j .low h (-16 * (tagOf (T i) 0 (scale (n := 6) (Pi.single k 1) fun x => F.embQ (key.2.2 x))).1)
  let b ← if l matches .top .. | .stage .. then pure ⟨0, 0, 0⟩ else points u j κ
  (· - extra panel L Z w u.1.2 j l) <$> Keyed.send panel c
    (fun ξ => term panel c (s.base.slots r a κ) b σ (s.base.points key j a n κ) (s.masks j a) (s.base.noise a j) ξ j) n j l
    (fun i => padFor (m := First.Code F Q A) (asked L Z w pad u.1.2.1 j i) s(j, i) c d l)
    (fun i => handFor (m := First.Code F Q A) (asked L Z w pad u.1.2.1 j i) i j c (digests s j) κ.1) (port (pad (.own j d)))
/-- The deposit on keys, less its known part. -/
def giveOn (key : Key) (u : Full Z) (c : p.Crew) (j : p.Party) (y : Lot) : First.Code F Q A (y.Msg F.rings) := do
  let s := u.1.1; let x := lot (desk s.base.toFront s.more) y
  let b ← points u j x.2
  let pads ← each p.N fun l => if l ∈ p.signers c then handFor (m := First.Code F Q A) (asked L Z w pad u.1.2.1 j l) j l c (helps s j) x.2.1 y else pure 0
  pure ((products (panel c) (s.base.slots ⟨.kits, c, 0, 0, fun _ _ => none⟩ 0 x.2) b (Frame.Home.points { s.base with results := s.helped } key j 0 x.1 x.2) j).part y +
    ∑ l, pads l - gift L Z w u.1.2 j y)
end OnKeys
variable (F C C') in
/-- The answers to calls of the functionality and of values under hidden keys. -/
abbrev Low : (F.setting C C').Both ⊕ Pad p F.Dg → Type := Two (Both.Ans _) (Pad.Val F.rings)
/-- Values under hidden keys are calls, and a party reads its pieces at its pass. -/
def peeking : Way Z _ (Low F C C') :=
  let pad (z : Pad p F.Dg) : Prog _ (Low F C C') _ := call (R := Low F C C') (.inr z)
  let points (u : Full Z) (j : p.Party) (κ : Name) : First.Code F _ (Low F C C') (Held F.rings) :=
    pure (held (fun U => (u.2.1 j κ.1 U).elim 0 (ofKit · κ.2)) j)
  { emb c := call (R := Low F C C') (.inl c), peek j m := call (R := Low F C C') (.inl (.inl (.peek j m true)))
    send := sendOn panel L Z w pad points, give := giveOn panel L Z w pad points }
variable (F C C') in
/-- The same, with the hidden piece of a pool under a name. -/
abbrev Mid : ((F.setting C C').Both ⊕ Pad p F.Dg) ⊕ F.Dg → Type := Two (Low F C C') fun _ => F.Pool
/-- The known pieces under the name of batch `n`. -/
def knownPool (t : Notes F C C') (n : ℕ) (U : Sets p.Party p.f) : F.Pool := match t.orders[n]?, t.name n, t.known with
  | some o, some rid, some k => if U = C' then 0 else (k (o.program' (X.layout o)) rid U).1.pool
  | _, _, _ => 0
/-- The pieces that `j` reads, with `v` under the hidden seed. -/
def piecesOf (t : Notes F C C') (j : p.Party) (κ : Name) (v : F.Pool) (U : Sets p.Party p.f) : Twin F.rings × Twin F.rings × (p.Party → Twin F.rings) :=
  if j ∈ U.1 then 0 else ofKit (if U = C' then v else knownPool X t κ.1 U) κ.2
/-- Values under hidden keys and hidden pieces are calls. -/
def middle : Way Z _ (Mid F C C') :=
  let pad (z : Pad p F.Dg) : Prog _ (Mid F C C') _ := call (R := Mid F C C') (.inl (.inr z))
  let points (u : Full Z) (j : p.Party) (κ : Name) : First.Code F _ (Mid F C C') (Held F.rings) :=
    (fun v : F.Pool => held (piecesOf X u.1.2.2 j κ v) j) <$> port (call (R := Mid F C C') (.inr ((u.1.2.2.name κ.1).getD (Classical.arbitrary _))))
  { emb c := call (R := Mid F C C') (.inl (.inl c)), peek _ _ := pure none
    send := sendOn panel L Z w pad points, give := giveOn panel L Z w pad points }
/-- A forgery, with no two titles under one digest. -/
def Clean (o : Prop × List (Title F.rings F.Dg)) : Prop := o.1 ∧ ¬ ∃ t ∈ o.2, ∃ t' ∈ o.2, t ≠ t' ∧ L.digest t = L.digest t'
variable {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → Caller K B RB (Bytes × Sig))
/-- The first middle game, with uniform values under hidden keys. -/
def closedLow : Prog (F.setting C C').Both (Both.Ans _) Prop :=
  aside (fun z : Pad p F.Dg => unif (z.Val F.rings)) (Clean L <$> playBy panel X L opens Z w ν N (peeking panel L Z w) show' P)
/-- The second middle game, with uniform hidden pieces too. -/
def closedMid : Prog (F.setting C C').Both (Both.Ans _) Prop := aside (fun z : Pad p F.Dg => unif (z.Val F.rings))
  (aside (fun _ : F.Dg => unif F.Pool) (Clean L <$> playBy panel X L opens Z w ν N (middle panel X L Z w) show' P))

/-! ## What holds of the memories and the functionality -/
/-- The result that `j` got at its pass of batch `n`, as a signer or as a helper. -/
def got (s : First.Home F C C') (j : p.Party) (n : ℕ) : Option (F.setting C C').Result := (s.base.results j n).or (s.helped j n)
/-- Some party has passed batch `n` with the last digest `g`. -/
def Passed (s : First.Home F C C') (n : ℕ) (g : F.Dg) : Prop := ∃ j o, got s j n = some o ∧ o.digest = g
/-- The title `t` is that of the label `l` at some signer that holds the digests which it reads. -/
def Titled (s : First.Home F C C') (l : Label F.rings) (t : Title F.rings F.Dg) : Prop := ∃ j, t = title (digests s j) l ∧ digests s j l.attempt.1 ≠ none ∧
  match l with
  | .top .. => True | .stage _ n v => if n = p.last then digests s j v.kit.1 ≠ none else v.kit.1 = 0
  | .open _ v | .answer _ v _ => digests s j v.kit.1 ≠ none
/-- The request, the name and the known streams of batch `n` are noted. -/
def Known (t : Notes F C C') (n : ℕ) : Prop := t.orders[n]? ≠ none ∧ t.name n ≠ none ∧ t.known ≠ none
/-- The pool that batch `n` names. -/
def pooled (s : First.Home F C C') (n : ℕ) : Option ℕ := s.base.orders[n]?.bind (poolOf s.base.toFront)
/-- What stays from one state to a later one. -/
structure Stays (u u' : St Z) : Prop where
  results : ∀ j n o, u.1.base.results j n = some o → u'.1.base.results j n = some o
  helped : ∀ j n o, u.1.helped j n = some o → u'.1.helped j n = some o
  keyed : u.2.2.keyed ⊆ u'.2.2.keyed
  named : u.2.2.keyed.Nonempty → u'.2.1.1.2.2 = u.2.1.1.2.2
  orders : ∀ (n : ℕ) o, u.2.2.orders[n]? = some o → u'.2.2.orders[n]? = some o
  name : ∀ n rid, u.2.2.name n = some rid → u'.2.2.name n = some rid
  known : u.2.2.known ≠ none → u'.2.2.known = u.2.2.known
  pooled : ∀ n k, pooled u.1 n = some k → pooled u'.1 n = some k
  marked : ∀ n x, u.1.more.named n = some x → u'.1.more.named n = some x
  requests : ∀ (n : ℕ) r, u.1.base.desk.book.requests[n]? = some r → u'.1.base.desk.book.requests[n]? = some r
/-- What a message that is due finds. -/
structure Due (u : St Z) (req : MoulinCores.Request p) (j : p.Party) (l : Label F.rings) : Prop where
  honest : j ∉ C
  keyed : j ∈ u.2.2.keyed
  signer : j ∈ p.signers ((desk u.1.base.toFront u.1.more).crew req l)
  request : u.2.2.desk.book.requests[l.attempt.1]? = some req
  crew : (desk u.2.2.toFront u.2.2.more).crew req l = (desk u.1.base.toFront u.1.more).crew req l
  digest : ∀ n, digests u.1 j n ≠ none → u.2.2.digest j n = digests u.1 j n
  titled : Titled u.1 l (title (digests u.1 j) l)
  kit : ¬ (l matches .top .. | .stage ..) → l.kit.2 < F.most ∧ digests u.1 j l.kit.1 ≠ none ∧ digests u.1 j (req.nonce l.attempt.2).1 ≠ none ∧
    pooled u.1 (req.nonce l.attempt.2).1 = some l.kit.1 ∧ u.1.more.named l.kit.1 ≠ none
  opened : ∀ a v e, l = .answer a v e → u.2.2.opened a j = v
  listed : u.1.base.desk.book.requests[l.attempt.1]? = some req
  pool : ¬ (l matches .top .. | .stage ..) → u.1.base.desk.book.requests[l.kit.1]? ≠ none
/-- What a deposit finds, for the crew `c`. -/
structure Gives (u : St Z) (c : p.Crew) (j : p.Party) (y : Lot) : Prop where
  request : ∃ r, u.2.2.desk.book.requests[y.batch]? = some r ∧ r.crew = c
  lot : lot (desk u.2.2.toFront u.2.2.more) y = lot (desk u.1.base.toFront u.1.more) y
  digest : ∀ n, helps u.1 j n ≠ none → u.2.2.digest j n = helps u.1 j n
  batch : helps u.1 j y.batch ≠ none
  pool : helps u.1 j (First.lot (desk u.1.base.toFront u.1.more) y).2.1 ≠ none
  small : ∀ κ, y = .kit κ → κ.2 < F.most
  pooled : ∀ n, y = .nonce n → pooled u.1 n.1 = some (First.lot (desk u.1.base.toFront u.1.more) y).2.1
  crew : ∃ r, u.1.base.desk.book.requests[(First.lot (desk u.1.base.toFront u.1.more) y).2.1]? = some r ∧ r.crew = c
  marked : (gave X Z u j y).1.more.named (First.lot (desk u.1.base.toFront u.1.more) y).2.1 ≠ none
/-- What `j` reads after the pass of its run `m` on batch `n`. -/
def Peeks (t : Notes F C C') (f : Below X) (j : p.Party) (m n : ℕ) : Prop := ∃ o rid k b, t.orders[n]? = some o ∧ t.name n = some rid ∧ t.known = some k ∧
  f.1.known = some k ∧ f.1.went j m = some (o.program' (X.layout o), rid) ∧ f.1.records rid = some b ∧ b.first.isSome
/-- The moves that `hostBy` hands to `common` alone. -/
def Plain : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party → Prop
  | .inr (.inl (.late ..)) | .inr (.inl (.answer ..)) | .inr (.inl (.deposit ..)) | .inr (.inl (.collect ..)) => False | _ => True
/-- An invariant with all that the steps read. -/
structure Kept (Inv : St Z → Below X → Prop) : Prop where
  first : ∀ f ∈ (func X.profile X.matching).start.support, Inv ({}, K.first Z w, {}) f
  plain : ∀ c u f, Plain c → Inv u f → Walk X (fun r f' => Inv r.2 f' ∧ Stays Z u r.2 ∧ got r.2.1 = got u.1 ∧ r.2.1.kept = u.1.kept ∧ r.2.2.2.kept = u.2.2.kept)
    (common (RB := RB) panel X L opens Z w ν N key c u) f
  collect : ∀ j m u f, Inv u f → Walk X (fun (r : Prop × St Z) f' => f' = f ∧ Inv r.2 f ∧ Stays Z u r.2 ∧ (¬ r.1 → r.2 = u) ∧
      (r.1 → ∃ n out, batchOf u.1 j m = some n ∧ got r.2.1 = update (got u.1) j (update (got u.1 j) n (some out)) ∧ Peeks X r.2.2.2 f j m n))
    (common (RB := RB) panel X L opens Z w ν N key (.inr (.inl (.collect j m fun _ => {}))) u) f
  late : ∀ x u f, Frame.Late x → (desk u.1.base.toFront u.1.more).Admits N x → (∀ j, sender x = some j → j ∈ u.2.2.keyed) → Inv u f →
    Leaves (fun r => let b := booked x u.1 r
      Stays Z u (b.1, u.2) ∧ (∀ j l req, b.2 = some ((j, l), req) → Due Z (b.1, u.2) req j l ∧ ∀ m y, Inv (keep b.1 j l m, u.2.1, u.2.2.sent j l y) f) ∧
        (b.2 = none → ∀ ch, Inv ({ b.1 with more := { u.1.more with checked := ch } }, u.2) f))
      ((Book.step C N x u.1.base.desk.book).via (R' := fun _ : Bytes => Out) fun | .inl z => call z | .inr z => pure z.refuse)
  answer : ∀ a j e v r u f, Inv u f → u.1.base.desk.book.releases a j = some v → u.1.base.desk.book.requests[a.1]? = some r →
    Due Z u r j (.answer a v e) ∧ ∀ an, Inv ({ u.1 with more := { u.1.more with answered := an } }, u.2) f
  deposit : ∀ j y c u f, Inv u f → j ∈ u.2.2.keyed → Deposits panel C u.1.base.toFront u.1.more j y c →
    Gives X Z u c j y ∧ Inv (gave X Z u j y) f ∧ Stays Z u (gave X Z u j y)
  alone : ∀ u f j n, Inv u f → u.1.helped j n ≠ none → u.1.base.results j n = none
  agree : ∀ u f n g g', Inv u f → Passed u.1 n g → Passed u.1 n g' → g = g'
  apart : ∀ u f n n' g, Inv u f → Passed u.1 n g → Passed u.1 n' g → n = n'
  names : ∀ u f n n' rid, Inv u f → u.2.2.name n = some rid → u.2.2.name n' = some rid → n = n'
  marked : ∀ u f n x, Inv u f → u.1.more.named n = some x → x = u.2.2.points X n ∧ Known u.2.2 n
  known : ∀ u f j n, Inv u f → got u.1 j n ≠ none → Known u.2.2 n

/-! ## The steps -/
/-- There is such an invariant. -/
def StepKept : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C')
  (X : F.Rules C C') (L : Later K) (N : Counts) (ν : Vec 5 Short → PMF Pair) (B : Type) (RB : B → Type) opens (Z : K.setup.Simulator B RB) (w : K.Lots Z)
  (key : Key), ∃ Inv, Kept panel X L opens Z w ν N key Inv
/-- Keys give way to uniform values. -/
def StepKeys : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C')
  (X : F.Rules C C') (L : Later K) (N : Counts) (ν : Vec 5 Short → PMF Pair) (Y : Type) (show' : Vec 5 ℤ → PMF Y) (B : Type) (RB : B → Type) opens
  (Z : K.setup.Simulator B RB) (P : Y → Caller K B RB (Bytes × Sig)), (unif _).map L.cut = unif L.Key →
  Specified.goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (game panel L ν N show' P)) ≤
    starPr X (sample (K.lots Z) >>= fun w => closedLow panel X L opens Z w ν N show' P) + error panel X L ν N show' opens Z P
/-- The hidden pieces of pools are a uniform table by name. -/
def StepPool : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C')
  (X : F.Rules C C') (L : Later K) (N : Counts) (ν : Vec 5 Short → PMF Pair) (Y : Type) (show' : Vec 5 ℤ → PMF Y) (B : Type) (RB : B → Type) opens
  (Z : K.setup.Simulator B RB) (w : K.Lots Z) (P : Y → Caller K B RB (Bytes × Sig)),
  starPr X (closedLow panel X L opens Z w ν N show' P) ≤ starPr X (closedMid panel X L opens Z w ν N show' P)
/-- Tables by digest and name give way to tables by label and batch. -/
def StepTables : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C')
  (X : F.Rules C C') (L : Later K) (N : Counts) (ν : Vec 5 Short → PMF Pair) (Y : Type) (show' : Vec 5 ℤ → PMF Y) (B : Type) (RB : B → Type) opens
  (Z : K.setup.Simulator B RB) (w : K.Lots Z) (P : Y → Caller K B RB (Bytes × Sig)) (ε : ℝ), C ⊆ C'.1 → MoulinCores.Wire.First.Ok F.rings panel ε →
  starPr X (closedMid panel X L opens Z w ν N show' P) ≤ starPr X (Prod.fst <$> playBy panel X L opens Z w ν N (right panel Z) show' P)
/-- The last game is the game on the functionality at `through`. -/
def StepRight : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C')
  (X : F.Rules C C') (L : Later K) (N : Counts) (ν : Vec 5 Short → PMF Pair) (Y : Type) (show' : Vec 5 ℤ → PMF Y) (B : Type) (RB : B → Type) opens
  (Z : K.setup.Simulator B RB) (P : Y → Caller K B RB (Bytes × Sig)),
  starPr X (sample (K.lots Z) >>= fun w => Prod.fst <$> playBy panel X L opens Z w ν N (right panel Z) show' P) =
    onRuns panel N ν X show' fun w => through panel X L opens Z (P w)

end MoulinCores.Run.First.Keyed

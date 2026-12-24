import Rime.Model.FewerAttempts
import Rime.Proof.Bound.Statement.Terms
import Common.OracleGames.Statement.Hide
import Common.Hops.Proof.On
import Rime.Turns.Statement.Reductions
/-! # Rime in turns: the plan of the proof

wholeGame is Rime's game after key generation with a third win: a forgery on a message on which no session was bound by all
its honest signers, or an opening of a commitment that its signer has not yet revealed. Whole says that the bound of the weak
win holds for it. -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common Rime.Bound Rime.Keygen
open Rime.Masked (setting Wraps Session)
variable {ρ : Row} {W : World ρ.n}
/-- All honest signers of one session bound it on the message. -/
def Complete (l : List (Fin ρ.n × Note (setting ρ W))) (msg : Bytes) : Prop :=
  ∃ (S : SignerSet (setting ρ W)) (ct : Dig), ∀ j ∈ S.1, j ∉ W.C → (j, .bind S ct msg) ∈ l
/-- The link and the opening that a string names. -/
def earlyRead (b : Bytes) : Option (Place ρ × Seed) := if h : ∃ p, earlyCode p = b then some h.choose else none
/-- The state under the link has committed and not revealed, and the seed opens its digest. -/
def opens (g : Group (setting ρ W)) (s : Dealt.State (Masked.signer ρ W)) (p : Place ρ × Seed) :
    Prog (Dealt.Ora (Masked.signer ρ W)) Dealt.Ora.Ans Bool :=
  match s.shares p.1.1, (s.links p.1).other with
  | some (E, k), some ((u, salt), none) => do
    let v ← (Masked.values g ⟨p.1.1, s.ks p.1.1, E⟩ u salt).via (Dealt.serves (T := Masked.signer ρ W) p.1.1 k)
    let y : Dig × Wraps ρ ← call (Dealt.Ora.s (T := Masked.signer ρ W) (.commit g.gid p.1.1 p.2))
    pure (decide (y.1 = v.commit))
  | _, _ => pure false
def wholeLast (o : Dealt.Output) (s : Dealt.State (Masked.signer ρ W)) : Prog (Dealt.Ora (Masked.signer ρ W)) Dealt.Ora.Ans Bool :=
  if s.lost then pure false else s.group.elim (pure false) fun g => (earlyRead o.2.2.2).elim
    ((fun a => decide (o.1.length < 256 ∧ a.isSome ∧ ¬ Complete s.log (format o.1 o.2.1))) <$>
      pointOf (fun y => call (Dealt.Ora.f y)) g.pk (format o.1 o.2.1) o.2.2.1) (opens g s)
def wholeGame (C' : PieceSet (setting ρ W)) : Share.Play ρ W :=
  { dealtGame (Masked.signer ρ W) .weak C' with last := fun o s => lower (wholeLast o s) }
/-- The bound of the weak win holds for the third win. -/
def Whole : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld (x : Choice), Bound.Fit C' ld → x.Ok →
  ∀ (B : Share.Player ρ W) (v : Gains) N, Pos v → v.Bounds Dealt.Call.isOra B → Sends Dealt.Call.isOra B N →
    (wholeGame C').chance B ≤ masked C' x true B v N

/-! ## The box of keys and gates -/
variable {T : ℕ}
namespace Gates
/-- Points of the box's oracle: a label, a gate, and a test of the honest keys in a gate's input. -/
inductive Pt (ρ : Row) (W : World ρ.n) (T : ℕ) | ap (gid : Dig) (mu : Bytes) | gate (x : Gate ρ W T) | test (x : Gate ρ W T)
abbrev Pt.Ans : Pt ρ W T → Type | ap .. => Dig | gate _ => Seed | test _ => Bool
/-- Messages of honest code: a label, the key of p for i, which is then sent, and the gate on the true keys. -/
inductive Msg (ρ : Row) (W : World ρ.n) (T : ℕ) | ap (gid : Dig) (mu : Bytes) | give (p i : Fin ρ.n) (ap : Dig) | shut (x : Gate ρ W T)
abbrev Msg.Reply : Msg ρ W T → Type | ap .. => Dig | give .. => Key | shut _ => Seed
abbrev Call (ρ : Row) (W : World ρ.n) (T : ℕ) := Hide.Call (Msg ρ W T) (Pt ρ W T)
abbrev Reply : Call ρ W T → Type := Hide.Call.Reply Msg.Reply Pt.Ans
abbrev Code (ρ : Row) (W : World ρ.n) (T : ℕ) := Prog (Side ρ W T) Side.Ans
abbrev Sent (ρ : Row) := Fin ρ.n × Fin ρ.n × Dig → Option Key
def Right (s : Sent ρ) (x : Gate ρ W T) (ap : Dig) : Prop :=
  ∀ p : ↥(x.S.1 \ x.Wk.1), p.1 ∈ x.needs → s (p.1, x.i, ap) = some (x.keys p)
/-- The input with the true keys of the honest approvers. -/
def true_ (x : Gate ρ W T) : Code ρ W T (Gate ρ W T) := do
  let ap ← call (Side.ap x.gid x.mu)
  x.fill <$> each ρ.n fun p => if p ∈ x.needs then call (Side.key p x.i ap) else pure 0
def realAt : (y : Pt ρ W T) → Code ρ W T y.Ans
  | .ap gid mu => call (Side.ap gid mu) | .gate x => call (Side.gate x) | .test x => (fun x' => decide (x' = x)) <$> true_ x
def realHost : (c : Call ρ W T) → Unit → Code ρ W T (Reply c × Unit)
  | .ask y, s | .look y, s => (·, s) <$> realAt y
  | .send (.ap gid mu), s => (·, s) <$> call (Side.ap gid mu)
  | .send (.give p i ap), s => (·, s) <$> call (Side.key p i ap)
  | .send (.shut x), s => (·, s) <$> (true_ x >>= fun x => call (Side.gate x))
def idealAt (s : Sent ρ) : (y : Pt ρ W T) → Code ρ W T y.Ans
  | .ap gid mu => call (Side.ap gid mu)
  | .gate x => do
    let ap ← call (Side.ap x.gid x.mu); if x.needs ≠ ∅ ∧ Right s x ap then call (Side.shade (x.fill 0)) else call (Side.gate x)
  | .test x => (fun ap => decide (Right s x ap)) <$> call (Side.ap x.gid x.mu)
def idealHost : (c : Call ρ W T) → Sent ρ → Code ρ W T (Reply c × Sent ρ)
  | .ask y, s | .look y, s => (·, s) <$> idealAt s y
  | .send (.ap gid mu), s => (·, s) <$> call (Side.ap gid mu)
  | .send (.give p i ap), s => (fun k => (k, update s (p, i, ap) (some k))) <$> call (Side.key p i ap)
  | .send (.shut x), s => (·, s) <$> if x.needs = ∅ then call (Side.gate x) else call (Side.shade (x.fill 0))
def real : Game Unit (Reply (ρ := ρ) (W := W) (T := T)) Bool := box Side.law () realHost fun _ => True
def ideal : Game Unit (Reply (ρ := ρ) (W := W) (T := T)) Bool := box Side.law (fun _ => none) idealHost fun _ => True
/-- Keys that were not sent hide the gates. -/
def Hides : Prop := ∀ (ρ : Row) (W : World ρ.n) (T : ℕ) (B : Caller (Reply (ρ := ρ) (W := W) (T := T))) (v : Gains) n,
  v.Bounds (· matches .ask _) B → Law.Calls (· matches .look _) (B ()) n →
  Near (real.chance B) (ideal.chance B) (v.hideX 1 n (1 / 2 ^ 256)) (v.hideE 1 n (1 / 2 ^ 256))
end Gates

/-! ## The game of turns over the box -/
abbrev Tq (ρ : Row) (W : World ρ.n) (T : ℕ) (form : Form) (quorum : Bool) := signer ρ W T form quorum
abbrev Player (ρ : Row) (W : World ρ.n) (T : ℕ) (form : Form) (quorum : Bool) :=
  Dealt.Input (setting ρ W) → Prog (Dealt.Call (Tq ρ W T form quorum)) Dealt.Call.Reply Dealt.Output
abbrev Low (ρ : Row) (W : World ρ.n) := Dealt.Ora (Masked.signer ρ W)
/-- The oracles of the joined game: Rime's, and the box's. -/
abbrev Both (ρ : Row) (W : World ρ.n) (T : ℕ) := Low ρ W ⊕ Side ρ W T
abbrev M (ρ : Row) (W : World ρ.n) (T : ℕ) := Prog (Gates.Call ρ W T ⊕ Low ρ W) (Two Gates.Reply Dealt.Ora.Ans)
def toGates (c : Gates.Call ρ W T) : M ρ W T (Gates.Reply c) := call (Sum.inl c)
def low (z : Low ρ W) : M ρ W T z.Ans := call (Sum.inr z)
def lowF (y : Bytes) : M ρ W T Out := low (.f y)
section
variable (form : Form) (g : Group (setting ρ W)) (a : Share (setting ρ W)) (k : Fin ρ.n → Key) (room : Room)
def midRime (x : Masked.Req ρ W) (s : Link ρ W T) : M ρ W T (Option x.Rep × Link ρ W T × List (Note (setting ρ W))) :=
  (fun r => (r.1, { s with base := r.2.1 }, r.2.2)) <$>
    ((Masked.step g a room x s.base).via (Dealt.serves (T := Masked.signer ρ W) a.i k)).via low
/-- The gate's input with zeros for honest keys. -/
def blank (S : Signers ρ T) (c : Session ρ W) (ap : Dig) : Gate ρ W T :=
  ⟨g.gid, c.mu, c.ssid, a.i, S, c.S, fun p => if p.1 ∈ W.C then known W k p p ap else 0⟩
/-- The points at which the digests μ and ap of a message were read. -/
def digests (tr msg mu : Bytes) : List (Both ρ W T) := [.inl (.f (tr ++ msg)), .inr (.ap g.gid mu)]
/-- The step of turns over the box, with the points whose values must not collide. -/
def midStep : (x : Req ρ W T) → Link ρ W T → M ρ W T ((Option x.Rep × Link ρ W T × List (Note (setting ρ W))) × List (Both ρ W T))
  | .offer, s => (·, []) <$> midRime g a k room .offer s
  | .commit u salt, s => if s.used then pure ((none, s, []), []) else
      (fun r => ((r.1, { r.2.1 with used := !r.2.2.isEmpty }, r.2.2), [])) <$> midRime g a k room (.commit u salt) s
  | .approve Wk ctx M, s => if a.i ∉ Wk.1 ∧ ctx.length < 256 then do
      let tr ← take 64 <$> lowF g.pk.encode; let mu ← digest lowF g.pk (format ctx M); let ap ← toGates (.send (.ap g.gid mu))
      let ak ← each ρ.n fun j => if j ∈ Wk.1 then (if j ∈ W.C then pure (known W k j a.i ap) else toGates (.send (.give a.i j ap))) else pure 0
      pure ((some ak, s, [approved (format ctx M)]), digests g tr (format ctx M) mu)
    else pure ((none, s, []), [])
  | .reveal u S Wk cms sum ctx M, s => if Wk.1 ⊆ S.1 then do
      let r ← midRime g a k room (.reveal u Wk cms sum ctx M) s
      match r.1, r.2.1.base.other with
      | some sd, some (_, some c) => do
        let tr ← take 64 <$> lowF g.pk.encode; let ap ← toGates (.send (.ap g.gid c.mu))
        let gate ← if form = .gates then toGates (.send (.shut (blank g a k S c ap))) else pure 0
        pure ((some (xor sd gate), { r.2.1 with S := some S }, r.2.2), .inl (.s (.commit g.gid a.i sd)) ::
          .inl (.s (.session g.gid c.mu c.S (c.commits ·) c.sum)) :: digests g tr (format ctx M) c.mu)
      | _, _ => pure (r, [])
    else pure ((none, s, []), [])
  | .sign u sd ak, s => (·, []) <$> match form, s.base.other, s.S with
    | .tags, some (h, some c), some S => if h.1 = u then do
        let ap ← toGates (.send (.ap g.gid c.mu)); let x := blank g a k S c ap; let y : Gate ρ W T := { x with keys := (ak ·) }
        let ok : Bool ← toGates (.look (.test y))
        if y.fill 0 = x ∧ ok then midRime g a k room (.sign u sd) s
        else pure (none, { s with base := { s.base with other := none } }, [])
      else pure (none, s, [])
    | _, _, _ => midRime g a k room (.sign u sd) s
end
variable (form : Form) (C' : PieceSet (setting ρ W))
abbrev Mid (ρ : Row) (W : World ρ.n) (T : ℕ) (form : Form) := Dealt.State (Tq ρ W T form true) × List (Both ρ W T)
def midHost : (x : Dealt.Call (Tq ρ W T form true)) → Mid ρ W T form → M ρ W T (x.Reply × Mid ρ W T form)
  | .s (.base x), s => (·, s) <$> low (.s x)
  | .s (.approval gid mu), s => (·, s) <$> toGates (.ask (.ap gid mu))
  | .s (.gate x), s => (·, s) <$> toGates (.ask (.gate x))
  | .f y, s => (·, s) <$> lowF y
  | .request i l free x, (s, pts) => match s.group, s.shares i with
    | some g, some (E, k) =>
      let r := room (s.log.map (g.gid, ·)) g.gid
      (fun r => ((r.1.1, r.1.2.2), { s with links := update s.links (i, l) r.1.2.1, log := r.1.2.2.map (i, ·) ++ s.log }, r.2 ++ pts)) <$>
        midStep form g ⟨i, s.ks i, E⟩ k { r with offer := free && r.offer } x (s.links (i, l))
    | _, _ => pure ((none, []), s, pts)
  | x, (s, pts) => (fun r => (r.1, r.2, pts)) <$> (Dealt.answer C' x s).via fun z => sample z.law
def midFirst {Q : Type} {R : Q → Type} : Prog Q R (Dealt.Input (setting ρ W) × Mid ρ W T form) := do
  let rho ← sample (unif Key); let A ← sample (unif Mat); let ks ← sample (unif (Fin ρ.n → Key))
  pure ((rho, A, fun i => (W.identity.gen (ks i)).1),
    ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => ⟨⟨none, none⟩, false, none⟩, []⟩, [])
def midLast {Q : Type} {R : Q → Type} (f : Bytes → Prog Q R Out) (o : Dealt.Output) (s : Mid ρ W T form) : Prog Q R Bool :=
  if s.1.lost then pure false else s.1.group.elim (pure false) fun g =>
    verdict (Tq ρ W T form true) .released f g.pk s.1.log o.1 o.2.1 o.2.2.1 o.2.2.2
def toBox : Layer (Dealt.Input (setting ρ W)) (Dealt.Call.Reply (T := Tq ρ W T form true)) Dealt.Output Unit
    (Gates.Reply (ρ := ρ) (W := W) (T := T)) Bool :=
  ⟨Mid ρ W T form, Low ρ W, Dealt.Ora.Ans, Dealt.Ora.law, fun _ => midFirst form, midHost form C', midLast form lowF⟩
abbrev Both.Ans : Both ρ W T → Type := Two Dealt.Ora.Ans Side.Ans
/-- The 64 bytes that must not collide. -/
def mark : (z : Both ρ W T) → z.Ans → Dig
  | .inl (.s x), v => Share.mark x v | .inl (.f _), v => Share.head v | .inr (.ap ..), v => v | _, _ => 0
def watch : Both ρ W T → Bool | .inl (.s _) | .inl (.f _) | .inr (.ap ..) => true | _ => false
/-- The game over the ideal box as one game. If sharp holds, a win also asks that the kept points have distinct marks. -/
def joined (sharp : Bool) : Game (Dealt.Input (setting ρ W)) (Dealt.Call.Reply (T := Tq ρ W T form true)) Dealt.Output :=
  .on (V := Both.Ans) (laws Dealt.Ora.law Side.law) ((fun r => (r.1, r.2, (fun _ => none : Gates.Sent ρ))) <$> midFirst form)
    (Law.nest (midHost form C') (Hop.under Dealt.Ora.Ans Gates.idealHost)) fun o s => do
      let b ← midLast form (fun y => call (Sum.inl (Dealt.Ora.f y))) o s.1
      if sharp then (fun l => b && decide (Apart mark l)) <$> reads (s.1.2.filter watch) else pure b

/-! ## The steps -/
def Each (P : ∀ (ρ : Row) (W : World ρ.n) (_ : ℕ) (_ : Form) (_ : PieceSet (setting ρ W)), Prop) : Prop :=
  ∀ (ρ : Row) (W : World ρ.n) T form C', 0 < ρ.t → #W.C < ρ.t → P ρ W T form C'
abbrev isOra {quorum : Bool} : Dealt.Call (Tq ρ W T form quorum) → Bool := Dealt.Call.isOra
def Boxed : Prop := Each fun ρ W T form C' => ∀ B : Player ρ W T form true,
  (dealtGame (Tq ρ W T form true) .released C').chance B ≤ Gates.real.chance ((toBox form C').run B)
def Passed : Prop := Each fun ρ W T form C' => ∀ (B : Player ρ W T form true) (v : Gains) N, v.Bounds (isOra form) B → Sends (isOra form) B N →
  (v.under (max · 1) 0).Bounds (· matches .ask _) ((toBox form C').run B) ∧
    Law.Calls (· matches .look _) ((toBox form C').run B ()) (N + 2)
/-- The honest calls at watched points, for at most N messages. -/
def watched (ρ : Row) (N : ℕ) : ℕ := (Share.work ρ + 9) * (N + 2)
def Parted : Prop := Each fun ρ W T form C' => ∀ (B : Player ρ W T form true) (v : Gains) N, v.Bounds (isOra form) B → Sends (isOra form) B N →
  Gates.ideal.chance ((toBox form C').run B) ≤ (joined form C' true).chance B + v.collide 2 (watched ρ N) (1 / 2 ^ 512)
def Delayed : Prop := Each fun ρ W T form C' => ∀ B : Player ρ W T form true, (joined form C' true).chance B ≤
  (if form = .gates then wholeGame C' else dealtGame (Masked.signer ρ W) .released C').chance ((late form C').run B)
def Direct : Prop := Each fun ρ W T form C' => ∀ (weak : Bool) (B : Player ρ W T form false),
  (dealtGame (Tq ρ W T form false) (if weak then .weak else .released) C').chance B ≤
    (dealtGame (Masked.signer ρ W) (if weak then .weak else .released) C').chance ((plain form C').run B)
/-- A layer answers a call of a hash by one call below or at most two calls of its own tables, makes at most three calls
of the hashes below for a message, and sends no more messages than it gets. -/
def Light {quorum : Bool} (L : Down (ρ := ρ) (W := W) (T := T) form quorum) : Prop :=
  L.Profile Dealt.Call.isOra Dealt.Call.isOra (max · 2) ∧ ∀ B N, Sends Dealt.Call.isOra B N →
    L.Own Dealt.Call.isOra (onBelow Dealt.Call.isOra) B (3 * (N + 2)) ∧ Sends Dealt.Call.isOra (L.run B) N
def Lights : Prop := ∀ (ρ : Row) (W : World ρ.n) (T : ℕ) form C',
  Light form (late (ρ := ρ) (W := W) (T := T) form C') ∧ Light form (plain (ρ := ρ) (W := W) (T := T) form C')
end Rime.Turns

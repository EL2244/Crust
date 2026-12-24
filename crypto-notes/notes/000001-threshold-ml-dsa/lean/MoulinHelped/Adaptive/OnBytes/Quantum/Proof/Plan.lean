import MoulinHelped.Adaptive.OnBytes.Quantum.Statement
import MoulinHelped.Adaptive.OnBytes.Proof.SharpPlan
/-! # The steps of the quantum form -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open Classical Common Finset Function Shared.Games Moulin.Proof
open _root_.Adaptive.Tables (Box)
open _root_.Adaptive.Tables.Box (pickOne)
open MoulinHelped.Adaptive.OnBytes.Linking (RingCaller RingFair)
open Common (Layer Game Nothing Gains Sends)
open Quantum.Textbook (pr)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β S Z : Type} {RS : S → Type} (k : Kit G)

/-- A game on calls of ML-KEM, which passes all other calls on. -/
def plus (Γ : Layer (Party G → Bytes) (RingCall.Reply (G := G)) α Unit Nothing β) (RS : S → Type) :
    Layer (Party G → Bytes) (Two (RingCall.Reply (G := G)) RS) α Unit RS β where
  σ := Γ.σ
  Z := Γ.Z
  V := Γ.V
  ν := Γ.ν
  first _ := (Hop.raise (Γ.first ())).via fun z => .ask (.inr z) .ret
  host | .inl x, s => (Hop.raise (Γ.host x s)).via fun z => .ask (.inr z) .ret | .inr y, s => .ask (.inl y) fun r => .ret (r, s)
  last a s := (Hop.raise (Γ.last a s)).via fun z => .ask (.inr z) .ret
/-- The calls that may be made in superposition. -/
def queried {U : Upper G α} : RingCall G ⊕ Side U → Bool | .inl (.ask ..) | .inr (.inr _) => true | _ => false

/-- The state of the games with all places drawn at the start. -/
abbrev Eager := Book k × (box k).State
variable {k}
/-- The answers of the box under toBox, where pt gives the point of a query, and Decaps knows the places that meet ok. -/
def direct (pt : Eager k → (box k).Place × (box k).X → Z) (ok : Book k → Spot k → Prop) :
    (x : RingCall G) → Eager k → Prog Z (fun _ => Stream) (x.Reply × Eager k) :=
  let read (s : Eager k) (x : (box k).Place × (box k).X) : Prog Z (fun _ => Stream) Stream :=
    if s.2.Allows (fun _ => x.1) x.2 then call (pt s x) else pure 0
  fun
  | .ask key y, s => (·, s) <$> read s (inOpen key y)
  | .enc g h _, s => pure ((s.1.next g h).elim (none, s) fun e => (some (s.1.pub.2 e, s.1.made.length), { s.1 with made := s.1.made ++ [e] }, s.2))
  | .mine n y, s => (·, s) <$> read s (s.1.under n y)
  | .theirs h ct y, s => (·, s) <$> read s ((pickOne fun e : Spot k => ok s.1 e ∧ e.1.1.2 = h ∧ s.2.pub.2 e = ct).elim
      (.str (Box.decaps h ct s.2)) (Box.Place.got (M := box k)), y, none)
  | .fall h, s => pure ((s.2.coins.1 h, ((s.1.made.map fun e => if e.1.1.1 = h then List.ofFn (s.2.coins.2 e) else []).getD · [])),
      { s.1 with down := s.1.down ++ [h] }, { s.2 with seen := s.2.seen ∪ {e | e.1.1.2 = h} ∪ {e | e ∈ s.1.made ∧ e.1.1.1 = h} })
/-- Draws all keys and places. -/
def deal (k : Kit G) : Prog Z (fun _ => Stream) ((Party G → Bytes) × Eager k) := .draw (unif (box k).Coins) fun z =>
  let s := (box k).deal (fun b => (k.K.gen (z.1 b)).1) z; .ret (s.pub.1, { pub := s.pub }, s)
/-- The game on these answers. -/
def eager (pt : Eager k → (box k).Place × (box k).X → Z) (ok : Book k → Spot k → Prop) : Game (Party G → Bytes) (RingCall.Reply (G := G)) Bool :=
  .on (V := fun _ : Z => Stream) (fun _ => unif _) (deal k) (direct pt ok) fun b _ => pure b
/-- The real game of the box. -/
def realBox (k : Kit G) := eager (k := k) (fun s x => s.2.point (fun _ => x.1) x.2) fun _ _ => True
/-- The point of the table, where a string counts as the secret of a place in an exposed cell that meets ok. -/
def tablePoint (ok : Book k → Spot k → Prop) (s : Eager k) (x : (box k).Place × (box k).X) :=
  ({ s.2 with seen := {e | e ∈ ((pairCells k).whole s.2).seen ∧ ok s.1 e} } : (box k).State).entry (fun _ => x.1) x.2
/-- The table game on whole cells, and the one that knows the places in use alone. -/
def tableBox (k : Kit G) (only : Bool) := let ok (b : Book k) (e : Spot k) := only → e ∈ b.made; eager (tablePoint ok) ok
/-- The call names the ciphertext of a place that is not in use. -/
def NamesUnused (s : Eager k) : RingCall G → Prop
  | .ask _ y | .mine _ y => ∃ e ∉ s.1.made, s.2.pub.2 e ∈ tails y
  | .theirs _ ct y => ∃ e ∉ s.1.made, s.2.pub.2 e ∈ ct :: tails y
  | _ => False
/-- The ideal ring with no test in its verdict. -/
def loose (k : Kit G) : Game (Party G → Bytes) (RingCall.Reply (G := G)) Bool :=
  .on (V := fun _ : PairPoint => Stream) (fun _ => unif _) (Ring.first k) (Ring.answer k true) fun b _ => pure b

/-- The code above ML-KEM answers an oracle call from at most two values of its own oracles, or by one call of the PRF at the label of pair keys, and
reads at most calls M times at messages. -/
def UpperShape : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → X Bool), k.Ok → let U := upper k last
  (∀ key y s, U.host (.fn (.prf key (label "pair") y)) s = .ask (.inl (.ask key y)) fun u => .ret (u, s)) ∧
  (∀ x s, x.isOra → (∀ key y, x ≠ .fn (.prf key (label "pair") y)) → ∃ f, Law.Plain Sum.isRight f 2 ∧ U.host x s = (·, s) <$> f) ∧
  ∀ A M, Sends ByteMove.isOra A M → U.Own ByteMove.isOra (onBelow Linking.Rg.reads) A (calls M)
/-- The adversary under this code keeps its counts, and has the law of the run on its shadow beside any game. -/
def Lifted : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → X Bool) A q d h M, k.Ok → Caps A q d h M →
  let U := upper k last; let A₁ := ringed U A (h + calls M)
  A₁.Meets counted (Law.Plain queried · 1) q d (h + calls M) ∧ Quantum.Tabled (side U) Sum.isRight ∧
  (∀ pk, Law.Calls (· matches .theirs ..) (U.run A.shadow pk) (calls M)) ∧ ∀ Γ : Game (Party G → Bytes) (RingCall.Reply (G := G)) Bool,
    pr ((side U).law ((plus Γ _).run A₁.shadow ())) (· = true) = Γ.chance (U.run A.shadow)
/-- The player keeps the counts, and the two games of the box are the eager games. -/
def Boxed : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (U : Upper G α) (A₁ : Quantum.Attacker (Party G → Bytes) (RingCall G ⊕ Side U) (Two RingCall.Reply (Side.Reply U)) Bool)
  (E : Env (Side U) (Side.Reply U)) q d n, A₁.Meets counted (Law.Plain queried · 1) q d n → let P : (box k).Player (Side.Reply U) Bool := A₁.inside (toBox k _)
  P.Meets Box.strings (Law.Plain (Box.queried Sum.isRight) · 1) q d n ∧
  Box.chance Box.State.point E P (· = true) = pr (E.law ((plus (realBox k) _).run A₁.shadow ())) (· = true) ∧
  Box.chance (fun s => ((pairCells k).whole s).entry) E P (· = true) = pr (E.law ((plus (tableBox k false) _).run A₁.shadow ())) (· = true)
/-- The real ring is the real game of the box. -/
def RealBox : Prop := ∀ (G : Setup) (k : Kit G) (B : RingCaller G), (∀ y m, (k.K.enc y m).1.length = 1568) → (∀ pk, RingFair [] (B pk)) →
  (ring k false).chance B ≤ (realBox k).chance B
/-- No classical program names the ciphertext of an unused place, beside any environment. -/
def NamesRare : Prop := ∀ (G : Setup) (k : Kit G) (c s : ℝ) (S : Type) (RS : S → Type) (E : Env S RS)
  (p : (Party G → Bytes) → Prog (RingCall G ⊕ S) (Two RingCall.Reply RS) (Option (RingCall G ⊕ S))), Spread k.K c s → let L := plus (tableBox k true) RS
  pr (E.law (aside L.ν (L.first () >>= fun y => (p y.1).serve L.host y.2))) (fun r => ∃ x ∈ r.1, ∃ y, x = .inl y ∧ NamesUnused r.2 y) ≤ 3 * places k * c
/-- The two table games are near. -/
def Unused : Prop := ∀ (G : Setup) (k : Kit G) (c s : ℝ) (α : Type) (U : Upper G α)
  (A₁ : Quantum.Attacker (Party G → Bytes) (RingCall G ⊕ Side U) (Two RingCall.Reply (Side.Reply U)) Bool) (E : Env (Side U) (Side.Reply U)) q d n,
  Spread k.K c s → A₁.Meets counted (Law.Plain queried · 1) q d n → Quantum.Tabled E Sum.isRight →
  Near (pr (E.law ((plus (tableBox k false) _).run A₁.shadow ())) (· = true)) (pr (E.law ((plus (tableBox k true) _).run A₁.shadow ())) (· = true))
    (2 * √(d * unused k c q n)) (unused k c q n)
/-- Equal ciphertexts and equal secrets among all places are rare, and so are failures. -/
def Tangles : Prop := ∀ (G : Setup) (k : Kit G) (c s : ℝ), Spread k.K c s →
  (box k).twins ≤ places k ^ 2 * c ∧ (box k).clashes ≤ places k ^ 2 * s ∧ (box k).fails = k.K.fail ∧ (box k).Few 2
/-- The table game on places in use is the ideal ring, but for equal ciphertexts or secrets. -/
def LooseRing : Prop := ∀ (G : Setup) (k : Kit G) (B : RingCaller G), (∀ y m, (k.K.enc y m).1.length = 1568) → (∀ pk, RingFair [] (B pk)) →
  (tableBox k true).chance B ≤ (loose k).chance B + (box k).twins + (box k).clashes
/-- The tests in the verdict of the ideal ring fail rarely. -/
def Early : Prop := ∀ (G : Setup) (k : Kit G) (c s : ℝ) (B : RingCaller G) (n : ℕ), Spread k.K c s → (∀ pk, RingFair [] (B pk)) →
  (∀ y m, (k.K.enc y m).1.length = 1568) → (∀ pk, Law.Calls (· matches .theirs ..) (B pk) n) →
  (loose k).chance B ≤ (ring k true).chance B + places k * (places k + n) * c
/-- The step for ML-KEM. -/
def RingedQ : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → X Bool) A w c s q d h M, Met w k last A c s q d h M →
  let B := (upper k last).run A.shadow; let n := h + calls M
  Near ((ring k false).chance B) ((ring k true).chance B) (w.root k c q d n) (w.rest k c s q d n)
end MoulinHelped.Adaptive.OnBytes.Superposed

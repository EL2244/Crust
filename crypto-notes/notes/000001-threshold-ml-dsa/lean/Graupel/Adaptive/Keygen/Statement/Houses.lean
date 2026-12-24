import Graupel.Adaptive.Keygen.Statement.Committees
import Graupel.Adaptive.Keygen.Statement.Whole
/-! # Many committees on real messages with keys from a KEM, under adaptive corruption

Each committee plays the game of Whole, with a threshold and a size of its own. All committees call the same oracles of signing and
the same public streams, and they read one common string, as in Committees. Falls have no cap. The adversary wins by a forgery under
the key of a session whose committee has had fewer than T falls. A named layer for each committee plays all others itself, so the
bound is a sum over the committees of the bound of Whole.

This is a coarser form of part (a) of Theorem B in proofs/adaptive-graupel.md, with the factor T Q on the key-only term in each committee.

*Differences.* G, the oracle on keys, the oracle that makes keys and the tosses go by committee, where the specification has one
function for each, on inputs that name the session. No term pays for this split or for a collision of the hash across committees.
Each place has KEM keys, capsules and keys of coins of its own, and no key stands in two committees. Places fall, and no machine is
modelled. One pair of caps n and Q serves all committees. All terms of Whole are paid for each committee, at the counts of all
committees. With 2 ^ 10 committees, n = 2 ^ 20 and 2 ^ 128 calls the search for keys costs 2 ^ (-97), where Theorem B has 2 ^ (-126),
and it passes 1 from 2 ^ 225 calls on (computed). On the specified digest two calls put the term for collisions at 1. The remarks of Committees on
committees fixed ahead and on falls elsewhere hold here too, and so do the limits of Whole but for the one committee. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Houses
open Classical Finset Function Common Common.Threshold Common.Channels
open Moulin.Engine (Crs)
open Net (Seat Base)
open Rounds (Nonces)
open RoundsKeyed (Book under)
open Made (Slot Label drawn)
set_option exponentiation.threshold 512

/-! ## One committee with no cap on falls -/
section
variable (T : ℕ) {N : ℕ} (J : Rounds.Joint N) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (n Q : ℕ)
  {K₀ : Type} [Fintype K₀] [Inhabited K₀] (κ : Capsule K₀)
/-- The moves of SessionsKeyed, but for the cap. -/
def loose (s : Crs (Base N)) : (x : ManyRounds.Move T (RoundsKeyed.joint J (2 * n)) F) → SessionsKeyed.Stage T J (2 * n) F →
    Prog (RoundsKeyed.Inner J (2 * n)) (RoundsKeyed.Inner.Ans J _) (x.Ans × SessionsKeyed.Stage T J (2 * n) F)
  | .fall i, ((d, a, L, l), z) => pure (if i.val < N ∧ i ∉ L then (some (l.map fun y => ManyRounds.shown i y.2),
      ({ d with fallen := insert i d.fallen }, a, i :: L, l.map fun y => (y.1, ManyRounds.fell i y.2)), z) else (none, (d, a, L, l), z))
  | x, u => SessionsKeyed.inner T J _ loads F n Q s x u
/-- The KEM keys and capsules, and the keys of coins. -/
abbrev Drawn (N : ℕ) := Made.Drawn n κ N × RoundsKeyed.Keys (2 * n)
def Drawn.law (N : ℕ) : PMF (Drawn n κ N) := do pure (← drawn n κ, ← unif _)
abbrev Cells (N : ℕ) := Prog (RoundsKeyed.Cell N ⊕ K₀ × Label κ N) (Two RoundsKeyed.Cell.Ans fun _ => Key)
abbrev Inside := (Book (N := N) (2 * n) × Made.Holding n N) × SessionsKeyed.Stage T J (2 * n) F
def raised {α : Type} (d : Drawn n κ N) (p : Prog (RoundsKeyed.Inner J (2 * n)) (RoundsKeyed.Inner.Ans J _) α) : Cells κ N α :=
  p.via fun z => (under J _ d.2 (.inl z)).via fun y => call (Sum.inl y)
def step (d : Drawn n κ N) (s : Crs (Base N)) (x : Entire.Call T J F n κ) (u : Inside T J F n) : Cells κ N (x.Ans × Inside T J F n) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Entire.answer T J F n κ d.1 d.2.2 x u.1).serve (fun
    | .inl y, v => raised J n κ d (loose T J loads F n Q s y v)
    | .inr (.inl z), v => (·, v) <$> call (Sum.inl (Sum.inr (Sum.inr z))) | .inr (.inr z), v => (·, v) <$> call (Sum.inr z)) u.2
/-- The tables of the oracles that go by committee. -/
abbrev Kept (N : ℕ) := Tab (fun _ : K₀ × Label κ N => Key) × Tab (Two (fun _ : Wire.Spot => Keygen.Links.Vow) (RoundsKeyed.Spot.Ans (N := N)))
def kept {α : Type} (p : Cells κ N α) (t : Kept κ N) : Keygen.Code (α × Kept κ N) := (fun r => (r.1.1, r.1.2, r.2)) <$>
  (p.serve (keeps fun _ => unif Key) t.1).serve (keeps fun z => RoundsKeyed.Cell.law (.inr z)) t.2
abbrev Hall := Inside T J F n × Kept κ N
def Hall.start : Hall T J F n κ := (((.start _, fun _ _ => none), .start T J _ F), fun _ => none, fun _ => none)
/-- A call of a shared oracle in the game of Whole. -/
def asking : (z : Ask) → Prog (Entire.Call T J F n κ) (Entire.Call.Ans T J F n κ) z.Ans
  | .inl z => (fun y : Option _ => y.getD (refusal T N F (.oracle z))) <$> call (Entire.Call.move (.within default (.move (.oracle z))))
  | .inr z => (fun y : Option _ => y.getD (Rounds.unread T (RoundsKeyed.joint J (2 * n)) F (.stream z))) <$>
      call (Entire.Call.move (.within default (.stream z)))
end

/-! ## The game -/
variable {K : ℕ} (T N : Fin K → ℕ) (J : (k : Fin K) → Rounds.Joint (N k)) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
  (c : Count) (n Q : ℕ) {K₀ : Type} [Fintype K₀] [Inhabited K₀] (κ : Capsule K₀)
/-- Independent draws, one for each committee. -/
def apiece : {K : ℕ} → {α : Fin K → Type} → ((k : Fin K) → PMF (α k)) → PMF ((k : Fin K) → α k)
  | 0, _, _ => pure finZeroElim | _ + 1, _, p => do pure (Fin.cons (← p 0) (← apiece fun k => p k.succ))
abbrev Move := (k : Fin K) × Entire.Call (T k) (J k) F n κ
abbrev Move.Ans (x : Move T N J F n κ) : Type := x.2.Ans
abbrev Halls := (k : Fin K) → Hall (T k) (J k) F n κ
abbrev Shown := (k : Fin K) → (Seat (N k) → κ.EK) × (Slot (N k) n → κ.CT)
def shown (d : (k : Fin K) → Drawn n κ (N k)) : Shown N n κ := fun k => (fun j => ((d k).1.1 j).1, fun x => ((d k).1.2 x).1)
def answer (d : (k : Fin K) → Drawn n κ (N k)) (z : Crs (Base 128)) (x : Move T N J F n κ) (u : Halls T N J F n κ) :
    Keygen.Code (x.Ans × Halls T N J F n κ) := (fun r => (r.1.1, update u x.1 (r.1.2, r.2))) <$>
  kept κ (step (T x.1) (J x.1) loads F n Q κ (d x.1) (Committees.reading _ z) x.2 (u x.1).1) (u x.1).2
/-- The adversary names a committee, a session and a forgery. -/
abbrev Adversary := Crs (Base 128) × Shown N n κ → Prog (Move T N J F n κ) (Move.Ans T N J F n κ) ((k : Fin K) × Nonces (N k) × Forgery types)
def forge (A : Adversary T N J F n κ) : ℝ := (Env.random (laws Query.law Keygen.Whole.Stream.dist)).Pr do
  let d ← sample (apiece fun k => Drawn.law n κ (N k)); let z ← Moulin.Engine.draws Moulin.Engine.crs
  let r ← (A (z, shown N n κ d)).serve (answer T N J loads F n Q κ d z) fun _ => .start ..
  let k := r.1.1; let v := (r.2 k).1.2.1.2
  (v.2.1.length < T k ∧ ·.1) <$> kept κ (raised (J k) n κ (d k) ((ManyRounds.won (T k) _ F c r.1.2 v).via fun y => call (Sum.inl y))) (r.2 k).2

/-! ## The layer for committee k -/
variable (k : Fin K)
/-- Moves in committee k pass on. The layer answers all others, and passes their calls of the shared oracles on. -/
def serving (d : (k : Fin K) → Drawn n κ (N k)) (z : Crs (Base 128)) (x : Move T N J F n κ) (u : Halls T N J F n κ) :
    Prog (Entire.Call (T k) (J k) F n κ) (Entire.Call.Ans (T k) (J k) F n κ) (x.Ans × Halls T N J F n κ) :=
  if e : x.1 = k then match x, e with | ⟨_, y⟩, rfl => (·, u) <$> call y
  else (answer T N J loads F n Q κ d z x u).via (asking (T k) (J k) F n κ)
def layer (A : Adversary T N J F n κ) : Entire.Adversary (T k) (J k) F n κ := fun y => do
  let d ← sample (apiece fun k => Drawn.law n κ (N k)); let z := Committees.filled y.1 (← Moulin.Engine.draws Moulin.Engine.crs)
  let r ← (A (z, update (shown N n κ d) k y.2)).serve (serving T N J loads F n Q κ k d z) fun _ => .start ..
  pure (if e : r.1.1 = k then e ▸ r.1.2.1 else default, r.1.2.2)

/-! ## The claims -/
/-- The counts of Whole, over all committees. -/
structure Counted (A : Adversary T N J F n κ) (qH q qF qK M m' : ℕ) : Prop where
  moves : ∀ i s, Law.Calls (fun x => match x.2 with | .move x => SessionsKeyed.marks x i | .fall _ => i = 2 | _ => false) (A s) (![qH, q, M, m'] i)
  keyed : ∀ s, Law.Calls (fun x => match x.2 with | .pair .. | .own .. | .tag .. => true | _ => false) (A s) qF
  halves : ∀ s, Law.Calls (fun x => match x.2 with | .half .. => true | _ => false) (A s) qK
def Always (p : ∀ K (T N : Fin K → ℕ) (J : (k : Fin K) → Rounds.Joint (N k)) (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (_ : Count)
    n (_ : ℕ) (K₀ : Type) [Fintype K₀] [Inhabited K₀] (κ : Capsule K₀), Adversary T N J F n κ → Prop) : Prop :=
  ∀ K T N J loads E F c n Q K₀ [Fintype K₀] [Inhabited K₀] κ A, (∀ k, 2 ≤ T k ∧ T k ≤ N k ∧ N k ≤ 128) → p K T N J loads E F c n Q K₀ κ A
/-- **The split by committees.** -/
def Splits : Prop := Always fun _ T N J loads _ F c n Q _ _ _ κ A =>
  forge T N J loads F c n Q κ A ≤ ∑ k, Entire.forge (T k) (J k) loads F c n Q κ (layer T N J loads F n Q κ k A)
/-- A later move in another committee costs 2 ^ 14 calls at most. -/
def Costs : Prop := Always fun _ T N J loads _ F _ n Q _ _ _ κ A => ∀ qH q qF qK M m' k, Counted T N J F n κ A qH q qF qK M m' →
  Entire.Counted (T k) (J k) F n κ (layer T N J loads F n Q κ k A) (qH + 16384 * M) q qF qK M m'
/-- **Many committees on real messages**, for a bound b after the ideal key generation. -/
def Holds (b : Net.Bound) : Prop := Always fun _ T N J loads E F c n Q K₀ _ _ κ A => ∀ ε qH q qF qK M m', 0 ≤ ε → IdealKeygen.Blind E →
  IdealKeygen.Correct E ε → qK < Fintype.card K₀ → Counted T N J F n κ A qH q qF qK M m' → forge T N J loads F c n Q κ A ≤ ∑ k,
    let B := layer T N J loads F n Q κ k A; let X := Entire.unmade (T k) (J k) F n κ B
    Entire.kemTerms (T k) (J k) loads F n Q κ B qK + SessionsKeyed.keyTerms (T k) (J k) (2 * n) loads F c n Q X qF +
      SessionsKeyed.total (T k) (RoundsKeyed.joint (J k) (2 * n)) loads F c n Q b ε (SessionsKeyed.unkeyed (T k) (J k) _ F X) (qH + 16384 * M) q M m'
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ Graupel.keyTerms, Holds (Net.replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → Holds (Net.replaced x (advStock passes pre S))
end Graupel.Adaptive.Keygen.Houses

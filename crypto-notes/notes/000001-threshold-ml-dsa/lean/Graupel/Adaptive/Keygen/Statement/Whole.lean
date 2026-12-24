import Graupel.Adaptive.Keygen.Statement.Made
import Graupel.Adaptive.Keygen.Statement.SessionsKeyed
/-! # Graupel with no dealer under adaptive corruption: many key generations on real messages with keys from a KEM

This joins the steps on real messages for one committee. The namespace is Entire, and the theorems are in Joined. The parties run the
lattice engine and rounds 23 to 32 on real messages, in up to n runs each, and up to Q sessions go on to a key and to signing. The
keys of pairs come from capsules as in Made, all tags and streams are values of a random oracle on keys, and fewer than T parties
fall at any time. The bound is that of ManyRounds with the terms of SessionsKeyed and of the KEM, which have no factor T or Q. This
is a coarser form of part (a) of Theorem B in proofs/adaptive-graupel.md. The reductions set G and both oracles on keys. The premises on the evaluator
are those of Claim, and FromStandard leaves the terms for the KEM, the hash, the table and the lock as they are.

*The digest.* The term for collisions has content only on a one-to-one encoding of all fields of each reply. The specified digest
skips some, and two calls then put the term at 1.
*The cap Q* is a refusal that no party runs. Uncapped removes it at a small term. The refusal never fires at Q = N n,
where the sizes for each run are 2 ^ (-127.1), 2 ^ (-121.1), 2 ^ (-117.2) and 2 ^ (-115.3) at T = N = 2, 17, 67 and 128 for 2 ^ 84
calls, and 2 ^ (-122.7), 2 ^ (-116.7), 2 ^ (-112.7) and 2 ^ (-110.8) for 2 ^ 128 (computed). Theorem B has T n terms.
*Differences from the specification.* Nonces are numbers of runs, and the common string is uniform. All coins, the pieces of tosses,
the capsules and the four keys of coins are fresh and do not come from hk. All N KEM keys are drawn honestly, the KEM calls no oracle,
and a fall shows the secret of a capsule and not its seed. A call of the oracle on keys names its history before the hash. Openings of
the engine have no pads. A party may store a share in each session, and the caps of signing count for each key.
*Differences from Theorem B.* There is one committee, with no resharing. The trapdoors and the guesses in tosses are paid T
times, and the other guesses, a collision in signing and a search for a stored key T Q times. A call may hit each of the 2 n + 1 keys
of a pair. The N ^ 2 n terms for the KEM cost 2 to 14 bits at n = 1 and 34 at N = 128 and n = 2 ^ 20. At 2 ^ (-128) each they pass the
figures below at 2 ^ 84 calls. With all advantages at 0 the size passes 1 from 2 ^ 251.8 calls (T = 2, n = 1) down to 2 ^ 226.1
(T = 128, n = Q = 2 ^ 20), all computed.
*Lifted here* are these lines of other headers: public tags and no keys (Rounds, ManyRounds), one session after round 22 (Rounds,
Made) and no KEM (RoundsKeyed). Their other limits hold. Looks and work are not counted. A solver against the KEM draws all capsules
and keys and scans them, so the terms have content only for solvers that index their tables and draw streams and tosses lazily. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Entire
open Classical Finset Function Common Common.Threshold Common.Channels
open Moulin.Engine (Crs)
open Net (Seat Base)
open Rounds (Joint Nonces)
open ManyRounds (Move)
open RoundsKeyed (joint Naming Book)
open Made (Slot Label Drawn family capsules drawn spread Side repeats)
variable (T : ℕ) {N : ℕ} (J : Joint N) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (n Q : ℕ)
  {K₀ : Type} [Fintype K₀] [Inhabited K₀] (κ : Capsule K₀)

/-! ## The game -/
/-- A call of SessionsKeyed, where a reply names no keys, the capsules for a run, and a call of the oracle that makes keys. -/
inductive Call
  | move (x : Move T (joint J (2 * n)) F) | fall (j : Seat N) | pair (k : Key) (x : Keygen.Links.Input J.late.Name J.late.Hist)
  | own (k : Digest) (d : (joint J (2 * n)).late.Drawn J.late.Hist) | tag (k : Key) (y : RoundsKeyed.Echoing N (Net.Digest N))
  | hand (j : Seat N) (i : Fin n) (y : Seat N → κ.CT) | half (k : K₀) (l : Label κ N)
abbrev Call.Ans : Call T J F n κ → Type
  | move x => x.Ans | fall _ => Option (SessionsKeyed.Shown J (2 * n) (E := E) × (Fin 4 → Digest) × κ.DK × (Fin n → Seat N → K₀))
  | pair .. => Keygen.Links.Lines | own .. => Keygen.Links.Coins | tag .. | half .. => Key | hand .. => Unit
abbrev Adversary := Crs (Base N) × (Seat N → κ.EK) × (Slot N n → κ.CT) → Prog (Call T J F n κ) (Call.Ans T J F n κ) (Nonces N × Forgery types)
variable {T J F n} in
/-- A move, where a reply takes the names that the run holds. It is refused if the run holds none. -/
def named {X : Type} {R : X → Type} {σ : Type} (go : (x : Move T (joint J (2 * n)) F) → Prog X R (x.Ans × σ)) (stay : σ)
    (w : Made.Holding n N) : (x : Move T (joint J (2 * n)) F) → Prog X R (x.Ans × σ)
  | .early (.reply j i r x t _) => (w j i).elim (pure (none, stay)) fun y => go (.early (.reply j i r x t y))
  | x => go x
def answer (d : Drawn n κ N) (own : Party → Fin 4 → Digest) : (x : Call T J F n κ) → Book (N := N) (2 * n) × Made.Holding n N →
    Prog (Move T (joint J (2 * n)) F ⊕ Side κ N) (Two (Move.Ans T _ F) (Side.Ans κ)) (x.Ans × Book (N := N) (2 * n) × Made.Holding n N)
  | .move x, (b, w) => named (fun x => (fun r => (r.1, r.2, w)) <$> SessionsKeyed.moving (fun x => call (Sum.inl x)) (fun _ => id) x b) (b, w) w x
  | .fall j, (b, w) => (·.elim (none, b, w) fun y => (some (y, own j.party, (d.1 j).2, fun i p => (d.2 (j, i, p)).2),
      { b with fallen := insert j.party b.fallen }, w)) <$> call (Sum.inl (Move.fall (J := joint J (2 * n)) j.party))
  | .pair k x, u => (·, u) <$> if x.1 = x.2.1 then pure 0 else call (Sum.inr (Sum.inl (Sum.inl (Sum.inl (k, J.late.hashed x)))))
  | .own k x, u => (·, u) <$> call (Sum.inr (Sum.inl (Sum.inl (Sum.inr (k, (RoundsKeyed.label J _ x).2)))))
  | .tag k y, u => (·, u) <$> if y.2.1 = y.2.2.1 then pure 0 else call (Sum.inr (Sum.inl (Sum.inr (k, RoundsKeyed.hashed J y))))
  | .half k l, u => (·, u) <$> call (Sum.inr (Sum.inr (k, l)))
  | .hand j i y, (b, w) => if j.party ∈ b.fallen ∨ (w j i).isSome then pure ((), b, w) else do
      let k ← each N fun p : Seat N => if p = j then pure (default : Naming (2 * n)) else do
        let x := d.2 (j, i, p)
        let a : Key ← call (R := Two (Move.Ans T _ F) (Side.Ans κ)) (.inr (.inr (κ.decaps (d.1 j).2 (y p), p, j, y p, x.1)))
        let a' : Key ← call (R := Two (Move.Ans T _ F) (Side.Ans κ)) (.inr (.inr (x.2, j, p, x.1, y p)))
        pure (.inr (a + a'))
      pure ((), b, update w j (update (w j) i (some (spread k))))
/-- **The chance that A forges under keys from the KEM.** The keys of pairs in K play no part. -/
def forge (A : Adversary T J F n κ) : ℝ := (Env.random (laws RoundsKeyed.Cell.law fun _ : K₀ × Label κ N => unif Key)).Pr do
  let d ← sample (drawn n κ); let K ← sample (unif (RoundsKeyed.Keys (2 * n)))
  (SessionsKeyed.played T J (2 * n) loads F c n Q fun s => Prod.fst <$>
    (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)).serve (answer T J F n κ d K.2) (.start _, fun _ _ => none)).via fun
      | .inl z => (RoundsKeyed.under J _ K (.inl z)).via fun y => call (Sum.inl y)
      | .inr (.inl z) => call (Sum.inl (Sum.inr (Sum.inr z))) | .inr (.inr z) => call (Sum.inr z)

/-! ## The layer and the solver, as in Made -/
variable {n κ} in
/-- The answers of the layer, for the capsules cap, the decapsulation dec and the keys dk that falls show. -/
def serving {Z : Type} {V : Z → Type} (cap : Slot N n → κ.CT × K₀) (dk : Seat N → κ.DK)
    (dec : Seat N → κ.CT → Prog (SessionsKeyed.Call T J (2 * n) F ⊕ Z) (Two (SessionsKeyed.Call.Ans T J _ F) V) K₀) :
    (x : Call T J F n κ) → Made.Desk n κ N → Prog (SessionsKeyed.Call T J (2 * n) F ⊕ Z) (Two (SessionsKeyed.Call.Ans T J _ F) V) (x.Ans × Made.Desk n κ N)
  | .move x, k => named (fun x => (·, k) <$> call (Sum.inl (SessionsKeyed.Call.move x))) k k.holds x
  | .fall j, k => (·.elim (none, k) fun y => (some (y.1, y.2.2, dk j, fun i p => (cap (j, i, p)).2), k.fall j y.2.1)) <$>
      call (Sum.inl (SessionsKeyed.Call.fall j.party))
  | .pair a x, k => (·, k) <$> call (Sum.inl (SessionsKeyed.Call.pair a x)) | .own a x, k => (·, k) <$> call (Sum.inl (SessionsKeyed.Call.own a x))
  | .tag a x, k => (·, k) <$> call (Sum.inl (SessionsKeyed.Call.tag a x))
  | .half a l, k => k.read (a, l)
  | .hand j i y, k => if j.party ∈ k.fallen ∨ (k.holds j i).isSome then pure ((), k) else
      (fun r => ((), { r.2 with holds := update k.holds j (update (k.holds j) i (some (spread r.1))) })) <$> (List.finRange N).foldlM
        (fun u p => if p = j then pure u else (fun r => (update u.1 p r.1, r.2)) <$> Made.Desk.name cap dec j i p (y p) u.2) (default, k)
/-- The adversary of SessionsKeyed. -/
def unmade (A : Adversary T J F n κ) : SessionsKeyed.Adversary T J (2 * n) F := fun s => do
  let d ← sample (drawn n κ)
  (Prod.fst <$> (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)).serve (serving (Z := Empty) (V := Nothing) T J F d.2 (fun j => (d.1 j).2)
    fun j y => pure (κ.decaps (d.1 j).2 y)) (.start n κ)).via fun | .inl x => call x | .inr z => z.elim

/-- One call in the game of SessionsKeyed, on the keys K and the string s. -/
def step (K : RoundsKeyed.Keys (2 * n)) (s : Crs (Base N)) (x : SessionsKeyed.Call T J (2 * n) F)
    (u : Book (N := N) (2 * n) × SessionsKeyed.Stage T J (2 * n) F) :
    Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans (x.Ans × Book (N := N) (2 * n) × SessionsKeyed.Stage T J (2 * n) F) :=
  let p : Prog (Move T (joint J (2 * n)) F ⊕ RoundsKeyed.Spot N) (Two (Move.Ans T _ F) RoundsKeyed.Spot.Ans) _ :=
    SessionsKeyed.passing K (fun x => call (Sum.inl x)) (fun _ k x => call (Sum.inr (Sum.inl (Sum.inl (k, J.late.hashed x)))))
      (fun _ k d => call (Sum.inr (Sum.inl (Sum.inr (k, (RoundsKeyed.label J _ d).2)))))
      (fun _ k y => call (Sum.inr (Sum.inr (k, RoundsKeyed.hashed J y)))) x u.1
  (fun r => (r.1.1, r.1.2, r.2)) <$> p.serve (fun
    | .inl x, v => (SessionsKeyed.inner T J _ loads F n Q s x v).via fun z => RoundsKeyed.under J _ K (.inl z)
    | .inr z, v => (·, v) <$> RoundsKeyed.under J _ K (.inr z)) u.2
/-- The run of X in this game, with all its oracles drawn here. -/
def running {Z α : Type} {V : Z → Type} (X : Crs (Base N) → Prog (SessionsKeyed.Call T J (2 * n) F ⊕ Z) (Two (SessionsKeyed.Call.Ans T J _ F) V) α) :
    Prog Z V α := aside RoundsKeyed.Cell.law do
  let K ← sample (unif (RoundsKeyed.Keys (2 * n))); let s ← Moulin.Engine.draws Moulin.Engine.crs
  Prod.fst <$> (X s).serve (fun
    | .inl x, u => (step T J loads F n Q K s x u).via fun y => call (R := Two V RoundsKeyed.Cell.Ans) (.inr y)
    | .inr z, u => (·, u) <$> call (Sum.inl z)) (Book.start (N := N) (2 * n), SessionsKeyed.Stage.start T J _ F)
variable {T J F n κ} in
/-- Counts the calls of the oracle that name the capsule s and no other while both its parties are honest, and marks one that holds its
secret. -/
def mark (cap : Slot N n → κ.CT × K₀) (C : Finset Party) (s : Slot N n) (u : ℕ × Prop) : Call T J F n κ → ℕ × Prop
  | .half a l => if (∀ y : Slot N n, y.2.2 = l.2.1 ∧ (cap y).1 = l.2.2.1 ↔ y = s) ∧ s.1.party ∉ C ∧ s.2.2.party ∉ C then
      (u.1 + 1, u.2 ∨ a = (cap s).2) else u
  | _ => u
/-- The solver for the capsule s. It accepts if a call is marked, and else with chance (q less the count) over the number of secrets. After a fall of one of
the two parties its answers do not matter. -/
def toKem (q : ℕ) (s : Slot N n) (A : Adversary T J F n κ) (w : κ.EK × κ.CT × K₀) :
    Prog (Empty ⊕ κ.CT) (Two Nothing fun _ => Option K₀) Prop := do
  let k ← sample (family fun _ : Seat N => κ.keygen); let ek := update (fun j => (k j).1) s.2.2 w.1
  let cap := update (← sample (capsules n κ ek)) s w.2
  let r ← running T J loads F n Q fun x => (A (x, ek, fun y => (cap y).1)).serve (fun x (u : Made.Desk n κ N × ℕ × Prop) =>
    (fun y => (y.1, y.2, mark cap u.1.fallen s u.2 x)) <$> serving T J F cap (fun j => (k j).2) (fun j y =>
      if j = s.2.2 then (·.getD default) <$> call (Sum.inr (Sum.inr y)) else pure (κ.decaps (k j).2 y)) x u.1) (.start n κ, 0, False)
  let u ← sample (unif K₀)
  pure (r.2.2.2 ∨ (Fintype.equivFin K₀ u).val < q - r.2.2.1)

/-! ## The claims -/
/-- Failed decapsulations and equal capsules, and the advantages of the solvers for q calls of the oracle that makes keys. -/
def kemTerms (A : Adversary T J F n κ) (q : ℕ) : ℝ := let S : ℝ := N ^ 2 * n; let η : ℝ := q / Fintype.card K₀
  S * κ.failure + S ^ 2 * repeats κ +
    (∑ s : Slot N n, κ.kem.cca (Env.random fun e : Empty => e.elim) (toKem T J loads F n Q κ q s A) + η) / (1 - η)
/-- The counts of SessionsKeyed, and qK calls of the oracle that makes keys. To hand over capsules is free. -/
structure Counted (A : Adversary T J F n κ) (qH q qF qK M m' : ℕ) : Prop where
  moves : ∀ k s, Law.Calls (fun | .move x => SessionsKeyed.marks x k | .fall _ => k = 2 | _ => false) (A s) (![qH, q, M, m'] k)
  keyed : ∀ s, Law.Calls (fun | .pair .. | .own .. | .tag .. => true | _ => false) (A s) qF
  halves : ∀ s, Law.Calls (fun | .half .. => true | _ => false) (A s) qK
def Always (p : ∀ T N (J : Joint N) (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (_ : Count) n (_ : ℕ) (K₀ : Type) [Fintype K₀]
    [Inhabited K₀] (κ : Capsule K₀), Adversary T J F n κ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ T N J loads E F c n Q K₀ [Fintype K₀] [Inhabited K₀] κ A qH q qF qK M m', N ≤ 128 → qK < Fintype.card K₀ →
    Counted T J F n κ A qH q qF qK M m' → p T N J loads E F c n Q K₀ κ A qH q qF qK M m'
/-- **Keys from the KEM.** -/
def Makes : Prop := Always fun T _ J loads _ F c n Q _ _ _ κ A _ _ _ qK _ _ =>
  forge T J loads F c n Q κ A ≤ SessionsKeyed.forge T J (2 * n) loads F c n Q (unmade T J F n κ A) + kemTerms T J loads F n Q κ A qK
/-- The adversary of SessionsKeyed keeps the counts. -/
def Costs : Prop := Always fun T _ J _ _ F _ n _ _ _ _ κ A qH q qF _ M m' => SessionsKeyed.Counted T J (2 * n) F (unmade T J F n κ A) qH q qF M m'
/-- **The joined bound**, for a bound b after the ideal key generation. -/
def Holds (b : Net.Bound) : Prop := Always fun T N J loads E F c n Q _ _ _ κ A qH q qF qK M m' => ∀ ε, 2 ≤ T → T ≤ N → 0 ≤ ε →
  IdealKeygen.Blind E → IdealKeygen.Correct E ε → let X := unmade T J F n κ A
  forge T J loads F c n Q κ A ≤ kemTerms T J loads F n Q κ A qK + SessionsKeyed.keyTerms T J (2 * n) loads F c n Q X qF +
    SessionsKeyed.total T (joint J (2 * n)) loads F c n Q b ε (SessionsKeyed.unkeyed T J _ F X) qH q M m'
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ Graupel.keyTerms, Holds (Net.replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → Holds (Net.replaced x (advStock passes pre S))
/-- All terms that are no advantages, for secrets of 32 bytes, k calls of each oracle on keys, a rate φ of failures and a rate ψ of
equal capsules. -/
def size (T N n Q qH q k M m : ℕ) (ε φ ψ : ℝ) : ℝ := let S : ℝ := N ^ 2 * n; let η : ℝ := k / 2 ^ 256
  S * φ + S ^ 2 * ψ + (η / (1 - η) + RoundsKeyed.searches (2 * n) k + ManyRounds.size T N n Q qH q M m ε)
/-- The chance to forge is at most this size plus the advantages x against the KEM, if the other terms keep these bounds.
ManyRounds.Reads gives the last premise. -/
def Reads : Prop := Always fun T N J loads E F c n Q K₀ _ _ κ A qH q qF qK M m' => ∀ ε φ ψ x, 2 ≤ T → T ≤ N → 0 ≤ ε →
  IdealKeygen.Blind E → IdealKeygen.Correct E ε → let X := unmade T J F n κ A
  Fintype.card K₀ = 2 ^ 256 → qK = qF → κ.failure ≤ φ → repeats κ ≤ ψ →
  ∑ s, κ.kem.cca (Env.random fun e : Empty => e.elim) (toKem T J loads F n Q κ qK s A) ≤ x →
  SessionsKeyed.keyTerms T J (2 * n) loads F c n Q X qF ≤ RoundsKeyed.searches (2 * n) qF →
  SessionsKeyed.total T (joint J (2 * n)) loads F c n Q Net.plain ε (SessionsKeyed.unkeyed T J _ F X) qH q M m' ≤
    ManyRounds.size T N n Q qH q M m' ε → forge T J loads F c n Q κ A ≤ size T N n Q qH q qF M m' ε φ ψ + x / (1 - qF / 2 ^ 256)
/-- The size at T = N, n = Q up to 2 ^ 20, 2 ^ 64 messages and orders, up to 2 ^ 180 calls of G, φ = 2 ^ (-174.8) and ψ = 2 ^ (-173.8)
is at most Q times these figures, where all other oracles take 2 ^ 84 or 2 ^ 128 calls. The rate φ is that of ML-KEM-1024, and
ψ = 2 φ is taken by hand and is no figure of FIPS 203. -/
def Figures : Prop := ∀ x ∈ [(2, -127.7, -123.3), (17, -124.6, -120.5), (67, -122.6, -118.5), ((128 : ℕ), (-121.7 : ℝ), (-117.6 : ℝ))],
  ∀ Q : ℕ, 1 ≤ Q → Q ≤ 2 ^ 20 → ∀ q ≤ 2 ^ 180,
  let s (k : ℕ) := size x.1 x.1 Q Q k q k (2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) (2 ^ (-174.8 : ℝ)) (2 ^ (-173.8 : ℝ))
  s (2 ^ 84) ≤ Q * 2 ^ x.2.1 ∧ s (2 ^ 128) ≤ Q * 2 ^ x.2.2
end Graupel.Adaptive.Keygen.Entire

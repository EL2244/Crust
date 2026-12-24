import Graupel.Adaptive.Keygen.Statement.RoundsKeyed
import Common.Channels.Statement.Keys
/-! # All rounds on real messages under adaptive corruption: the keys of pairs come from a KEM

The game of RoundsKeyed, where round 1 makes the keys. Each run of a party has a capsule for each peer, under the KEM key of this peer.
The coordinator hands the run one capsule from each peer, which it may hand on, change, forge or cross. The key for a peer is the sum
of two values of a random oracle: at the secret of the own capsule, and at the secret that the party decapsulates, each on the two
parties and both capsules as the party saw them. A fall shows the decapsulation key, the secrets of all capsules of the party and its
keys of coins. A named layer gives an adversary of RoundsKeyed. It sets the oracle at a fall, so the oracle must be a random oracle.

This is part (a) of Theorem B in proofs/adaptive-graupel.md, with the factor T on the key-only term. A party goes on to round 23 once, as in Rounds, and
Whole has many sessions. The term for collisions has no content on the specified digest, as RoundsKeyed says.

*More than the protocol gives.* All KEM keys and capsules show at the start, and the coordinator hands capsules to a run at any time
before its first reply. *Differences.* All N KEM keys are drawn honestly, also those of parties that fall at once, where that file lets
the adversary list keys that no honest party drew. Capsules take fresh coins, where the specification derives their seeds from hk, and
a fall shows the secret of a capsule in place of its seed. The KEM calls no oracle and has no input checks. The input leaves out the
hash of the committee. The sum is taken in each byte modulo 256, where the specification has exclusive or. The differences of
RoundsKeyed and its limit on the term for collisions hold here too, with 2 n + 1 keys for a pair.
*Terms.* There is one term for each of the N ^ 2 n capsules that are laid out, used or not, the capsules of a party for itself among
them. This costs 2, 8.2, 12.1 and 14 bits at N = 2, 17, 67 and 128, and 20 more at n = 2 ^ 20. At an advantage of 2 ^ (-128) each it is
the largest term from N = 17 on. This value is the price of a search for coins with 2 ^ 128 tries, and the estimates for lattice attacks on ML-KEM-1024 lie 3.4 to 14.2 bits higher. At n = 2 ^ 20 and 2 ^ 128 calls the search for keys costs 2 ^ (-107), where Theorem B has 2 ^ (-126).
FIPS 203 gives no figure for two equal capsules. The rate of failures alone gives 2 ^ (-145.8) for this term at N = 128 and n = 1,
and 2 ^ (-105.8) at n = 2 ^ 20 (all computed).
*Work* is not counted. A solver runs the whole game, asks for (N - 1) n decapsulations and makes (N - 1) ^ 2 n itself at most (by hand). As written, it scans all
capsules at each call of the oracle and at each name, so the terms have content only for a solver with an index on capsules. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made
open Classical Finset Function Common Common.Threshold Common.Channels
open Moulin.Engine (Crs)
open Net (Seat Base)
open Rounds (Joint Move)
open RoundsKeyed (joint Naming Book)
variable (T : ℕ) {N : ℕ} (J : Joint N) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ)
  {K₀ : Type} [Fintype K₀] [Inhabited K₀] (κ : Capsule K₀)

/-! ## Capsules -/
/-- The capsule of a run of a party for a peer. -/
abbrev Slot (N n : ℕ) := Seat N × Fin n × Seat N
/-- The input of the oracle beside the secret: the sender, the receiver, the capsule for the receiver and the capsule for the sender. -/
abbrev Label (N : ℕ) := Seat N × Seat N × κ.CT × κ.CT
abbrev Drawn (N : ℕ) := (Seat N → κ.EK × κ.DK) × (Slot N n → κ.CT × K₀)
def family {ι α : Type} [Fintype ι] (p : ι → PMF α) : PMF (ι → α) :=
  (· ∘ Fintype.equivFin ι) <$> each _ fun i => p ((Fintype.equivFin ι).symm i)
def capsules (ek : Seat N → κ.EK) : PMF (Slot N n → κ.CT × K₀) := family fun s => κ.encaps (ek s.2.2)
def drawn : PMF (Drawn n κ N) := do let k ← family fun _ => κ.keygen; pure (k, ← capsules n κ fun j => (k j).1)
/-- A value for each party of the committee, from a value for each place. -/
def spread {α : Type} [Inhabited α] (f : Seat N → α) (p : Party) : α := if l : p.val < N then f ⟨p, l⟩ else default

/-! ## The game -/
/-- A call of RoundsKeyed, where a reply names no keys, the capsules for a run, and a call of the oracle that makes keys. -/
inductive Call
  | move (x : Move T (joint J (2 * n)) F) | fall (j : Seat N) | pair (k : Key) (x : Keygen.Links.Input J.late.Name J.late.Hist)
  | own (k : Digest) (d : (joint J (2 * n)).late.Drawn J.late.Hist) | tag (k : Key) (y : RoundsKeyed.Echoing N (Net.Digest N))
  | hand (j : Seat N) (i : Fin n) (y : Seat N → κ.CT) | half (k : K₀) (l : Label κ N)
abbrev Call.Ans : Call T J F n κ → Type
  | move x => x.Ans T _ F | fall _ => Option (RoundsKeyed.Shown J (2 * n) (E := E) × (Fin 4 → Digest) × κ.DK × (Fin n → Seat N → K₀))
  | pair .. => Keygen.Links.Lines | own .. => Keygen.Links.Coins | tag .. | half .. => Key | hand .. => Unit
abbrev Adversary := Crs (Base N) × (Seat N → κ.EK) × (Slot N n → κ.CT) → Prog (Call T J F n κ) (Call.Ans T J F n κ) (Forgery types)
/-- The names of keys that each run holds. -/
abbrev Holding (N : ℕ) := Seat N → ℕ → Option (Party → Naming (2 * n))
variable {T J F n} in
/-- A move, where a reply takes the names that the run holds. It is refused if the run holds none. -/
def named {Q : Type} {R : Q → Type} {σ : Type} (go : (x : Move T (joint J (2 * n)) F) → Prog Q R (x.Ans T _ F × σ)) (stay : σ)
    (w : Holding n N) : (x : Move T (joint J (2 * n)) F) → Prog Q R (x.Ans T _ F × σ)
  | .reply j i r x t _ => (w j i).elim (pure (none, stay)) fun y => go (.reply j i r x t y)
  | x => go x
abbrev Side (N : ℕ) := RoundsKeyed.Spot N ⊕ K₀ × Label κ N
abbrev Side.Ans : Side κ N → Type := Two RoundsKeyed.Spot.Ans fun _ => Key
def answer (d : Drawn n κ N) (own : Party → Fin 4 → Digest) : (x : Call T J F n κ) → Book (N := N) (2 * n) × Holding n N →
    Prog (Move T (joint J (2 * n)) F ⊕ Side κ N) (Two (Move.Ans T _ F) (Side.Ans κ)) (x.Ans × Book (N := N) (2 * n) × Holding n N)
  | .move x, (b, w) => named (fun x => (fun r => (r.1, r.2, w)) <$> RoundsKeyed.moving (fun x => call (Sum.inl x)) (fun _ => id) x b) (b, w) w x
  | .fall j, (b, w) => (·.elim (none, b, w) fun y => (some (y, own j.party, (d.1 j).2, fun i p => (d.2 (j, i, p)).2),
      { b with fallen := insert j.party b.fallen }, w)) <$> call (Sum.inl (Move.late (J := joint J (2 * n)) (.fall j.party)))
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
  (RoundsKeyed.played T J (2 * n) loads F c n fun s => Prod.fst <$>
    (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)).serve (answer T J F n κ d K.2) (.start _, fun _ _ => none)).via fun
      | .inl z => (RoundsKeyed.under J _ K (.inl z)).via fun y => call (Sum.inl y)
      | .inr (.inl z) => call (Sum.inl (Sum.inr (Sum.inr z))) | .inr (.inr z) => call (Sum.inr z)

/-! ## The layer -/
/-- The fallen parties, the names that runs hold, the table of the oracle, the number of the key for each pair with both capsules, and
the cells that are set at a fall, each with the number of its key and the other half. -/
structure Desk (N : ℕ) where
  (fallen : Finset Party) (holds : Holding n N) (table : K₀ × Label κ N → Option Key) (numbers : Label κ N → Option (Fin (2 * n + 1)))
  (owed : List ((K₀ × Label κ N) × Fin (2 * n + 1) × Key))
def Desk.start : Desk n κ N := ⟨∅, fun _ _ => none, fun _ => none, fun _ => none, []⟩
section
variable {n κ} {Q : Type} {R : Q → Type} (cap : Slot N n → κ.CT × K₀)
/-- The capsule for party p with this ciphertext, if one was laid out. -/
def slotOf (p : Seat N) (y : κ.CT) : Option (Slot N n) := if e : ∃ s : Slot N n, s.2.2 = p ∧ (cap s).1 = y then some e.choose else none
def Desk.read (k : Desk n κ N) (z : K₀ × Label κ N) : Prog Q R (Key × Desk n κ N) :=
  (fun r => (r.1, { k with table := r.2 })) <$> Suite.lookup k.table z
/-- The name for peer p in run i of party j, which gets y from p. A capsule that was laid out is never decapsulated. -/
def Desk.name (dec : Seat N → κ.CT → Prog Q R K₀) (j : Seat N) (i : Fin n) (p : Seat N) (y : κ.CT) (k : Desk n κ N) :
    Prog Q R (Naming (2 * n) × Desk n κ N) := do
  let x := cap (j, i, p); let l : Label κ N := (j, p, x.1, y); let l' : Label κ N := (p, j, y, x.1); let both := if j < p then l else l'
  let other (k : Desk n κ N) := do k.read (← (slotOf cap j y).elim (dec j y) fun s => pure (cap s).2, l')
  if p.party ∈ k.fallen then do let a ← other k; let a' ← a.2.read (x.2, l); pure (.inr (a.1 + a'.1), a'.2) else
  (k.numbers both).elim (do
    let a ← other k; let b : Fin (2 * n + 1) := ⟨2 * i + if j < p then 1 else 2, by split_ifs <;> omega⟩
    pure (.inl b, { a.2 with numbers := update k.numbers both b, owed := ((x.2, l), b, a.1) :: k.owed })) fun b => pure (.inl b, k)
/-- At the fall of j, with the keys K of its pairs, the cells of these pairs are set. -/
def Desk.fall (k : Desk n κ N) (j : Seat N) (K : Party → Fin (2 * n + 1) → Key) : Desk n κ N :=
  let mine (y : (K₀ × Label κ N) × Fin (2 * n + 1) × Key) : Bool := y.1.2.1 = j ∨ y.1.2.2.1 = j
  { k with fallen := insert j.party k.fallen, owed := k.owed.filter (!mine ·), table := (k.owed.filter mine).foldl (fun t y =>
      update t y.1 (some (K (if y.1.2.1 = j then y.1.2.2.1 else y.1.2.1).party y.2.1 - y.2.2))) k.table }
end
variable {n κ} in
/-- The answers of the layer, for the capsules cap, the decapsulation dec and the keys dk that falls show. -/
def serving {Z : Type} {V : Z → Type} (cap : Slot N n → κ.CT × K₀) (dk : Seat N → κ.DK)
    (dec : Seat N → κ.CT → Prog (RoundsKeyed.Call T J (2 * n) F ⊕ Z) (Two (RoundsKeyed.Call.Ans T J _ F) V) K₀) :
    (x : Call T J F n κ) → Desk n κ N → Prog (RoundsKeyed.Call T J (2 * n) F ⊕ Z) (Two (RoundsKeyed.Call.Ans T J _ F) V) (x.Ans × Desk n κ N)
  | .move x, k => named (fun x => (·, k) <$> call (Sum.inl (RoundsKeyed.Call.move x))) k k.holds x
  | .fall j, k => (·.elim (none, k) fun y => (some (y.1, y.2.2, dk j, fun i p => (cap (j, i, p)).2), k.fall j y.2.1)) <$>
      call (Sum.inl (RoundsKeyed.Call.fall j.party))
  | .pair a x, k => (·, k) <$> call (Sum.inl (RoundsKeyed.Call.pair a x)) | .own a x, k => (·, k) <$> call (Sum.inl (RoundsKeyed.Call.own a x))
  | .tag a x, k => (·, k) <$> call (Sum.inl (RoundsKeyed.Call.tag a x))
  | .half a l, k => k.read (a, l)
  | .hand j i y, k => if j.party ∈ k.fallen ∨ (k.holds j i).isSome then pure ((), k) else
      (fun r => ((), { r.2 with holds := update k.holds j (update (k.holds j) i (some (spread r.1))) })) <$> (List.finRange N).foldlM
        (fun u p => if p = j then pure u else (fun r => (update u.1 p r.1, r.2)) <$> Desk.name cap dec j i p (y p) u.2) (default, k)
/-- The adversary of RoundsKeyed. -/
def unmade (A : Adversary T J F n κ) : RoundsKeyed.Adversary T J (2 * n) F := fun s => do
  let d ← sample (drawn n κ)
  (Prod.fst <$> (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)).serve (serving (Z := Empty) (V := Nothing) T J F d.2 (fun j => (d.1 j).2)
    fun j y => pure (κ.decaps (d.1 j).2 y)) (.start n κ)).via fun | .inl x => call x | .inr z => z.elim

/-! ## The solver -/
/-- One call in the game of RoundsKeyed, on the keys K and the string s. -/
def step (K : RoundsKeyed.Keys (2 * n)) (s : Crs (Base N)) (x : RoundsKeyed.Call T J (2 * n) F)
    (u : Book (N := N) (2 * n) × RoundsKeyed.Stage T J (2 * n) F) :
    Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans (x.Ans × Book (N := N) (2 * n) × RoundsKeyed.Stage T J (2 * n) F) :=
  let p : Prog (Move T (joint J (2 * n)) F ⊕ RoundsKeyed.Spot N) (Two (Move.Ans T _ F) RoundsKeyed.Spot.Ans) _ :=
    RoundsKeyed.passing K (fun x => call (Sum.inl x)) (fun _ k x => call (Sum.inr (Sum.inl (Sum.inl (k, J.late.hashed x)))))
      (fun _ k d => call (Sum.inr (Sum.inl (Sum.inr (k, (RoundsKeyed.label J _ d).2)))))
      (fun _ k y => call (Sum.inr (Sum.inr (k, RoundsKeyed.hashed J y)))) x u.1
  (fun r => (r.1.1, r.1.2, r.2)) <$> p.serve (fun
    | .inl x, v => (RoundsKeyed.inner T J _ loads F n s x v).via fun z => RoundsKeyed.under J _ K (.inl z)
    | .inr z, v => (·, v) <$> RoundsKeyed.under J _ K (.inr z)) u.2
/-- The run of X in this game, with all its oracles drawn here. -/
def running {Z α : Type} {V : Z → Type} (X : Crs (Base N) → Prog (RoundsKeyed.Call T J (2 * n) F ⊕ Z) (Two (RoundsKeyed.Call.Ans T J _ F) V) α) :
    Prog Z V α := aside RoundsKeyed.Cell.law do
  let K ← sample (unif (RoundsKeyed.Keys (2 * n))); let s ← Moulin.Engine.draws Moulin.Engine.crs
  Prod.fst <$> (X s).serve (fun
    | .inl x, u => (step T J loads F n K s x u).via fun y => call (R := Two V RoundsKeyed.Cell.Ans) (.inr y)
    | .inr z, u => (·, u) <$> call (Sum.inl z)) (Book.start (N := N) (2 * n), RoundsKeyed.Stage.start T J _ F)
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
  let r ← running T J loads F n fun x => (A (x, ek, fun y => (cap y).1)).serve (fun x (u : Desk n κ N × ℕ × Prop) =>
    (fun y => (y.1, y.2, mark cap u.1.fallen s u.2 x)) <$> serving T J F cap (fun j => (k j).2) (fun j y =>
      if j = s.2.2 then (·.getD default) <$> call (Sum.inr (Sum.inr y)) else pure (κ.decaps (k j).2 y)) x u.1) (.start n κ, 0, False)
  let u ← sample (unif K₀)
  pure (r.2.2.2 ∨ (Fintype.equivFin K₀ u).val < q - r.2.2.1)

/-! ## The claims -/
/-- The chance that two capsules under one key are equal. -/
def repeats : ℝ := (do let k ← κ.keygen; let a ← κ.encaps k.1; let b ← κ.encaps k.1; pure (a.1 = b.1) : PMF Prop) True |>.toReal
/-- Failed decapsulations and equal capsules, and the advantages of the solvers for q calls of the oracle that makes keys. -/
def kemTerms (A : Adversary T J F n κ) (q : ℕ) : ℝ := let Q : ℝ := N ^ 2 * n; let η : ℝ := q / Fintype.card K₀
  Q * κ.failure + Q ^ 2 * repeats κ +
    (∑ s : Slot N n, κ.kem.cca (Env.random fun e : Empty => e.elim) (toKem T J loads F n κ q s A) + η) / (1 - η)
/-- The counts of RoundsKeyed, and qK calls of the oracle that makes keys. To hand over capsules is free. -/
structure Counted (A : Adversary T J F n κ) (qH q qF qK M m' : ℕ) : Prop where
  oracles : ∀ s, Law.Calls (fun | .move (.late x) => Wire.isOracle _ T N F (.inl x) | _ => false) (A s) qH
  hashes : ∀ s, Law.Calls (fun | .move (.late (.hash _)) | .move (.hash _) => true | _ => false) (A s) q
  keyed : ∀ s, Law.Calls (fun | .pair .. | .own .. | .tag .. => true | _ => false) (A s) qF
  halves : ∀ s, Law.Calls (fun | .half .. => true | _ => false) (A s) qK
  later : ∀ s, Law.Calls (fun | .move (.late x) => Wire.isMessage _ T N F (.inl x) | .move (.pass ..) | .fall _ => true | _ => false) (A s) M
  early : ∀ s, Law.Calls (fun | .move (.begin ..) | .move (.reply ..) | .move (.opening ..) => true | _ => false) (A s) m'
def Always (p : ∀ T N (J : Joint N) (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (_ : Count) n (K₀ : Type) [Fintype K₀] [Inhabited K₀]
    (κ : Capsule K₀), Adversary T J F n κ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ T N J loads E F c n K₀ [Fintype K₀] [Inhabited K₀] κ A qH q qF qK M m', N ≤ 128 → qK < Fintype.card K₀ → Counted T J F n κ A qH q qF qK M m' →
    p T N J loads E F c n K₀ κ A qH q qF qK M m'
/-- **Keys from the KEM**, with no factor for the number of parties but in the count of capsules. -/
def Makes : Prop := Always fun T _ J loads _ F c n _ _ _ κ A _ _ _ qK _ _ =>
  forge T J loads F c n κ A ≤ RoundsKeyed.forge T J (2 * n) loads F c n (unmade T J F n κ A) + kemTerms T J loads F n κ A qK
/-- The adversary of RoundsKeyed keeps the counts. -/
def Costs : Prop := Always fun T _ J _ _ F _ n _ _ _ κ A qH q qF _ M m' => RoundsKeyed.Counted T J (2 * n) F (unmade T J F n κ A) qH q qF M m'
/-- **All rounds with keys from the KEM**, for a bound b after the ideal key generation. -/
def Holds (b : Net.Bound) : Prop := Always fun T N J loads E F c n _ _ _ κ A qH q qF qK M m' => ∀ ε, 2 ≤ T → T ≤ N → 0 ≤ ε →
  IdealKeygen.Blind E → IdealKeygen.Correct E ε → let X := unmade T J F n κ A
  forge T J loads F c n κ A ≤ kemTerms T J loads F n κ A qK + RoundsKeyed.keyTerms T J (2 * n) loads F c n X qF +
    RoundsKeyed.total T (joint J (2 * n)) loads F c n b ε (RoundsKeyed.unkeyed T J _ F X) qH q M m'
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ Graupel.keyTerms, Holds (Net.replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → Holds (Net.replaced x (advStock passes pre S))
/-- For secrets of 32 bytes and 2 ^ 128 calls, the last part of kemTerms is at most 2 ^ (-127.9) with all advantages at 0, and each
advantage loses the factor 1 + 2 ^ (-127) at most. -/
def Figures : Prop := ∀ (q : ℕ) (x : ℝ), q ≤ 2 ^ 128 → 0 ≤ x → let η : ℝ := q / 2 ^ 256
  (x + η) / (1 - η) ≤ (1 + 2 ^ (-127 : ℝ)) * x + 2 ^ (-127.9 : ℝ)
/-- The terms for the KEM and for the search of keys, for secrets of 32 bytes, q calls of each oracle, failures at the rate f, equal
capsules at the rate r and advantages of a at most. -/
def size (N n q : ℕ) (f r a : ℝ) : ℝ := let Q : ℝ := N ^ 2 * n; let η : ℝ := q / 2 ^ 256
  Q * f + Q ^ 2 * r + (Q * a + η) / (1 - η) + RoundsKeyed.searches (2 * n) q
def Sized : Prop := Always fun T N J loads _ F _ n K₀ _ _ κ A _ _ _ q _ _ => ∀ f r a, Fintype.card K₀ = 2 ^ 256 → κ.failure ≤ f → repeats κ ≤ r →
  (∀ s, κ.kem.cca (Env.random fun e : Empty => e.elim) (toKem T J loads F n κ q s A) ≤ a) →
  kemTerms T J loads F n κ A q + RoundsKeyed.searches (2 * n) q ≤ size N n q f r a
/-- At N = 128, 2 ^ 128 calls, f = 2 ^ (-174.8) and r = 2 ^ (-256): for one run and 2 ^ 20 runs, with advantages 0 and 2 ^ (-128). -/
def Sizes : Prop := let s (n : ℕ) := size 128 n (2 ^ 128) (2 ^ (-174.8 : ℝ)) (2 ^ (-256 : ℝ))
  s 1 0 ≤ 2 ^ (-125.9 : ℝ) ∧ s 1 (2 ^ (-128 : ℝ)) ≤ 2 ^ (-113.9 : ℝ) ∧ s (2 ^ 20) 0 ≤ 2 ^ (-106.9 : ℝ) ∧ s (2 ^ 20) (2 ^ (-128 : ℝ)) ≤ 2 ^ (-93.9 : ℝ)
end Graupel.Adaptive.Keygen.Made

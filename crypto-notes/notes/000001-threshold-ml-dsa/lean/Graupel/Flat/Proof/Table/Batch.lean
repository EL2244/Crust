import Graupel.Flat.Proof.Table.Via
import Graupel.Proof.SignLabelTie
import Common.Tools.OracleTable
/-! # Flat Graupel: one batch reads fresh points, unless a drawn point was read before -/
noncomputable section
namespace Graupel.Flat.Signer.Routes
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps)
open Graupel.Lock (told told_map told_bind told_sample told_each told_pure)
open scoped ENNReal
variable {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} (C : Caps)

abbrev spot (x : Batch) (u : Digest) : Label := .coin x.tid x.commitments (x.pre ++ u :: x.post)
def number (x : Batch) (b : Fin (x.extra + 1)) : Fin 8 := b.castLE x.extra.2
/-- The table with an identifier and streams written for each block. -/
def painted (coin : Digest) {n : ℕ} (no : Fin n → Fin 8) (d : Fin n → Seed × Streams) (T : Marks) : Marks :=
  (List.finRange n).foldl (fun T b =>
    update (update T (.blockId coin (no b)) (some (d b).1)) (.streams (d b).1) (some (d b).2)) T
theorem painted_cons (coin : Digest) {n : ℕ} (no : Fin (n + 1) → Fin 8) (a) (d : Fin n → Seed × Streams) (T : Marks) :
    painted coin no (Fin.cons a d) T = painted coin (fun b => no b.succ) d
      (update (update T (.blockId coin (no 0)) (some a.1)) (.streams a.1) (some a.2)) := by
  simp only [painted, List.finRange_succ, List.foldl_cons, List.foldl_map, Fin.cons_zero, Fin.cons_succ]
  rfl
def rewritten (μ : PMF (Streams × β)) (ids : Fin 8 → Seed) (x : Batch) (T : Marks) : PMF (Digest × List (Seed × β) × Marks) :=
  (unif (Digest × Digest)).bind fun d => (each (x.extra + 1) fun _ => μ).map fun r =>
    (d.1, List.ofFn fun b => (ids (number x b), (r b).2), painted d.2 (number x) (fun b => (ids (number x b), (r b).1))
      (update T (spot x d.1) (some d.2)))
theorem told_rewrite (a : (x : Q) → PMF (R x)) (make : Prog Q R (Streams × β)) (ids x T) :
    told a (rewrite make ids x T) = rewritten (told a make) ids x T := by
  simp only [rewrite, told_bind, told_sample, told_each, told_pure]; rfl
theorem via_rewrite (r : (x : Q) → Prog Q' R' (R x)) (make : Prog Q R (Streams × β)) (ids x T) :
    (rewrite make ids x T).via r = rewrite (make.via r) ids x T := by
  simp only [rewrite, Hop.via_bind, Hop.via_pure, via_sample, via_each]
/-- Streams with the block of the seed, or with a fresh block. -/
def making (real : Bool) (K : GeneratorSeed) : PMF (Streams × Clear) :=
  (unif Streams).bind fun α => (if real then pure (generate K α) else freshClear).map (α, ·)

/-! ## Written values over a table -/
def merge (M U : Marks) : Marks := fun z => (M z).or (U z)
theorem merge_update (M U : Marks) (z : Label) (v) : merge (update M z (some v)) U = update (merge M U) z (some v) := by
  funext y
  by_cases e : y = z
  · subst e; simp [merge]
  · simp [merge, update_of_ne e]
theorem update_merge {M : Marks} (U : Marks) {z : Label} (h : M z = none) (v) :
    merge M (update U z (some v)) = update (merge M U) z (some v) := by
  funext y
  by_cases e : y = z
  · subst e; simp [merge, h]
  · simp [merge, update_of_ne e]
theorem merge_painted (coin : Digest) {n : ℕ} (no : Fin n → Fin 8) (d) (M U : Marks) :
    merge (painted coin no d M) U = painted coin no d (merge M U) := by
  unfold painted
  induction List.finRange n generalizing M with
  | nil => rfl
  | cons b l ih => rw [List.foldl_cons, List.foldl_cons, ih, merge_update, merge_update]
theorem size_twice (T : Marks) (z z' : Label) (v v') : Tab.size (update (update T z (some v)) z' (some v')) ≤ Tab.size T + 2 :=
  (Tab.size_update_le ..).trans ((add_le_add_left (Tab.size_update_le ..) _).trans (by rw [add_assoc]; rfl))
theorem size_painted (coin : Digest) {n : ℕ} (no : Fin n → Fin 8) (d) (T : Marks) :
    Tab.size (painted coin no d T) ≤ Tab.size T + (2 * n : ℕ) := by
  induction n generalizing T with
  | zero => exact le_self_add
  | succ n ih =>
    rw [← Fin.cons_self_tail d, painted_cons]
    refine (ih ..).trans ((add_le_add_left (size_twice ..) _).trans (le_of_eq ?_))
    push_cast; ring

/-! ## Fresh points -/
theorem seldom {A : Type} [Fintype A] [Nonempty A] {U : Marks} {S : ℕ} (size : Tab.size U ≤ S) (E : A → Prop) (f : Label → A)
    (h : ∀ a, E a → ∃ z, U z ≠ none ∧ f z = a) : mean (unif A) (fun a => ind (E a)) ≤ S / Fintype.card A :=
  mean_unif_set {a | E a} S ((Set.encard_le_encard fun a e => h a e).trans ((Set.encard_image_le f (Tab.dom U)).trans size))
def pairs : PMF (Seed × Streams) := (unif Seed).bind fun id => (unif Streams).map (id, ·)
theorem blocks_near (coin : Digest) (g : Seed → Streams → β) (S : ℕ) {n : ℕ} (no : Fin n → Fin 8) (inj : Injective no) (U : Marks)
    (new : ∀ b, U (.blockId coin (no b)) = none) (size : Tab.size U + (2 * n : ℕ) ≤ S) (F : (Fin n → β) × Marks → ℝ≥0∞)
    (one : ∀ r, F r ≤ 1) : mean (lazyT Label.dist (each n fun b => call (Label.blockId coin (no b)) >>= fun id =>
      g id <$> call (Label.streams id)) U) F ≤
      mean (each n fun _ => pairs) (fun d => F (fun b => g (d b).1 (d b).2, painted coin no d U)) + n * (S / 2 ^ 384) := by
  induction n generalizing U with
  | zero =>
    refine le_trans (le_of_eq ?_) le_self_add
    refine (mean_pure ..).trans (Eq.trans ?_ (mean_pure ..).symm)
    exact congrArg (fun v => F (v, U)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, LawfulMonad.bind_assoc, Lock.each_cons, mean_bind, pairs, mean_bind]
    refine (congrArg (mean · F) (lazyT_ask_none _ (new 0))).trans_le ?_
    rw [mean_bind, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← mean_add_const]
    refine (mean_le_add_bad (B := fun id => U (.streams id) ≠ none) _ (fun _ => mean_le_one _ one) fun id _ h => ?_).trans
      (add_le_add_right ((seldom (le_self_add.trans size) _ (fun | .streams id => id | _ => 0) fun id h =>
        ⟨_, h, rfl⟩).trans (by rw [card_Seed])) _)
    refine (congrArg (mean · F) (lazyT_ask_none (z := Label.streams id) _
      ((update_of_ne (show Label.streams id ≠ .blockId coin (no 0) from nofun) ..).trans (not_not.1 h)))).trans_le ?_
    rw [mean_bind, mean_map, ← mean_add_const]
    refine mean_mono _ fun α _ => ?_
    refine (congrArg (mean · F) (lazyT_map (Fin.cons (α := fun _ => β) (g id α)) ..)).trans_le ?_
    rw [mean_map, mean_map]
    refine (ih (fun b => no b.succ) (inj.comp (Fin.succ_injective n)) _ (fun b => ?_) ?_ _ fun _ => one _).trans
      (add_le_add_left (le_of_eq (congrArg _ (funext fun d => ?_))) _)
    · exact (update_of_ne (show Label.blockId coin (no b.succ) ≠ .streams id from nofun) ..).trans
        ((update_of_ne (fun e => Fin.succ_ne_zero b (inj (Label.blockId.inj e).2)) ..).trans (new _))
    · refine (add_le_add_left (size_twice ..) _).trans (le_trans (le_of_eq ?_) size)
      push_cast; ring
    · rw [painted_cons]
      exact congrArg (fun v => F (v, _)) (funext (Fin.cases rfl fun _ => rfl))
theorem restrict {n : ℕ} {no : Fin n → Fin 8} (inj : Injective no) :
    (unif (Fin 8 → Seed)).map (· ∘ no) = each n fun _ => unif Seed :=
  (map_unif_onto (A := Fin 8 → Seed) (B := Fin n → Seed) (AddMonoidHom.mk' (· ∘ no) fun _ _ => rfl)
    inj.surjective_comp_right).trans (Lock.unif_each ..)
theorem rewritten_real (K : GeneratorSeed) (x : Batch) (U : Marks) (F : Digest × List Named × Marks → ℝ≥0∞) :
    mean ((unif (Fin 8 → Seed)).bind fun ids => rewritten (making true K) ids x U) F =
      mean (unif Digest) fun u => mean (unif Digest) fun coin => mean (each (x.extra + 1) fun _ => pairs) fun d =>
        F (u, List.ofFn fun b => ((d b).1, generate K (d b).2), painted coin (number x) d (update U (spot x u) (some coin))) := by
  have e : making true K = (unif Streams).map fun α => (α, generate K α) :=
    congrArg (unif Streams).bind (funext fun α => PMF.pure_map (α, ·) (generate K α))
  simp only [rewritten, pairs, e, mean_bind, mean_map, mean_unif_prod (α := Digest), Lock.each_bind, Lock.each_pmf_map,
    mean_comm (unif (Fin 8 → Seed))]
  rw [← restrict (no := number x) (Fin.castLE_injective x.extra.2)]
  simp only [mean_map, mean_comm (unif (Fin 8 → Seed)), comp_def]
theorem half : (2 ^ 512 : ℝ≥0∞)⁻¹ + (2 ^ 512)⁻¹ ≤ (2 ^ 384)⁻¹ := by
  rw [← two_mul, pow_succ' (2 : ℝ≥0∞) 511, ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by omega))
theorem batch_near (K : GeneratorSeed) (x : Batch) {n : ℕ} (room : n + x.extra < C.blocks) (S : ℕ) (U : Marks)
    (size : Tab.size U + (3 * (x.extra + 1) : ℕ) ≤ S) (F : Option (Digest × List Named × Unit) × Marks → ℝ≥0∞)
    (one : ∀ r, F r ≤ 1) : mean (lazyT Label.dist (batch C call K x n ()) U) F ≤
      mean ((unif (Fin 8 → Seed)).bind fun ids => rewritten (making true K) ids x U)
        (fun r => F (some (r.1, r.2.1, ()), r.2.2)) + (x.extra + 1 : ℕ) * (2 * (S / 2 ^ 384)) := by
  have inj : Injective (spot x) := fun _ _ e => (List.cons.inj (List.append_cancel_left (Label.coin.inj e).2.2)).1
  have small : Tab.size U ≤ S := le_self_add.trans size
  have sum : ((x.extra + 1 : ℕ) : ℝ≥0∞) * (S / 2 ^ 384) + S / 2 ^ 512 + S / 2 ^ 512 ≤ (x.extra + 1 : ℕ) * (2 * (S / 2 ^ 384)) := by
    rw [add_assoc, two_mul, mul_add]
    refine add_le_add_right (le_trans ?_ (le_mul_of_one_le_left' (by exact_mod_cast Nat.le_add_left ..))) _
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add]
    exact mul_le_mul_right half _
  refine le_trans ?_ (add_le_add_right sum _)
  rw [rewritten_real, batch, if_pos room, ← add_assoc, ← add_assoc, add_right_comm, ← mean_add_const, ← mean_add_const]
  refine (mean_bind ..).trans_le ((mean_le_add_bad (B := fun u => U (spot x u) ≠ none) _ (fun _ => mean_le_one _ one)
    fun u _ h => ?_).trans (add_le_add_right ((seldom small _ (invFun (spot x)) fun u h =>
      ⟨_, h, leftInverse_invFun inj u⟩).trans (by rw [card_Dig])) _))
  refine (congrArg (mean · F) (lazyT_ask_none (z := spot x u) _ (not_not.1 h))).trans_le ?_
  rw [mean_bind, ← mean_add_const]
  refine (mean_le_add_bad (B := fun coin => ∃ b, U (.blockId coin b) ≠ none) _ (fun _ => mean_le_one _ one)
    fun coin _ h => ?_).trans (add_le_add_right ((seldom small _ (fun | .blockId coin _ => coin | _ => 0) fun coin ⟨_, h⟩ =>
      ⟨_, h, rfl⟩).trans (by rw [card_Dig])) _)
  refine (congrArg (mean · F) (lazyT_map (fun b => some (u, List.ofFn b, ())) ..)).trans_le ?_
  rw [mean_map]
  refine blocks_near coin (fun id α => (id, generate K α)) S (number x) (Fin.castLE_injective x.extra.2) _
    (fun b => (update_of_ne (show Label.blockId coin (number x b) ≠ .coin .. from nofun) ..).trans (not_not.1 fun e => h ⟨_, e⟩)) ?_ _ fun _ => one _
  refine (add_le_add_left (Tab.size_update_le ..) _).trans (le_trans ?_ size)
  rw [add_assoc, ← Nat.cast_one (R := ℕ∞), ← Nat.cast_add]
  exact add_le_add_right (Nat.cast_le.2 (by omega)) _
end Graupel.Flat.Signer.Routes

import FoldTower.LocatorDegreeRows
/-! The correlated-agreement counts (for 3e < d, and up to the unique-decoding radius), the fold step, and the erasure decoder. -/
open Finset Polynomial
set_option linter.unusedSectionVars false
namespace FoldDecoding
variable {F D V : Type*} [Field F] [Fintype D] [DecidableEq D] [AddCommGroup V] [Module F V] (C : Submodule F (D → V)) (d e : ℕ)
/-- distance d, columns in V = F^m -/
def Dist : Prop := ∀ c ∈ C, ∀ T : Finset D, #T < d → (∀ x ∉ T, c x = 0) → c = 0
def fold (α : F) (f0 f1 : D → V) : D → V := (1 - α) • f0 + α • f1
def Bad (f0 f1 : D → V) (α : F) : Prop := ∃ S : Finset D, #Sᶜ ≤ e ∧ (∃ c ∈ C, ∀ x ∈ S, fold α f0 f1 x = c x) ∧
  ¬ ∃ c0 ∈ C, ∃ c1 ∈ C, ∀ x ∈ S, f0 x = c0 x ∧ f1 x = c1 x
theorem fold_mem (α : F) {c0 c1} (h0 : c0 ∈ C) (h1 : c1 ∈ C) : fold α c0 c1 ∈ C := C.add_mem (C.smul_mem _ h0) (C.smul_mem _ h1)
/-- A column where the pairs differ makes the folds agree for at most one challenge. -/
theorem one_each (f0 f1 c0 c1 : D → V) (T : Finset D) (B : Finset F)
    (k : ∀ α : B, ∃ x ∈ T, ¬ (f0 x = c0 x ∧ f1 x = c1 x) ∧ fold α.1 f0 f1 x = fold α.1 c0 c1 x) : #B ≤ #T := by
  choose g g1 g2 g3 using k
  rw [← Fintype.card_coe, ← card_univ]
  refine card_le_card_of_injOn g (fun α _ => g1 α) fun α _ β _ h => Subtype.ext (by_contra fun ne => g2 α ?_)
  have a := g3 α; have b := g3 β
  rw [← h] at b
  simp only [fold, Pi.add_apply, Pi.smul_apply] at a b
  have u : (α.1 - β.1) • ((f1 (g α) - c1 (g α)) - (f0 (g α) - c0 (g α))) = 0 := by linear_combination (norm := module) a - b
  have u := (smul_eq_zero.1 u).resolve_left (sub_ne_zero.2 ne)
  have v : f0 (g α) = c0 (g α) := by linear_combination (norm := module) a - α.1 • u
  exact ⟨v, by linear_combination (norm := module) u + v⟩
theorem count (hd : Dist C d) (f0 f1 c0 c1) (h0 : c0 ∈ C) (h1 : c1 ∈ C) (T : Finset D) (hT : ∀ x ∉ T, f0 x = c0 x ∧ f1 x = c1 x)
    (lt : #T + e < d) (B : Finset F) (hB : ∀ α ∈ B, Bad C e f0 f1 α) : #B ≤ #T := by
  refine one_each f0 f1 c0 c1 T B fun α => ?_
  obtain ⟨S, s, ⟨c, hc, a⟩, n⟩ := hB _ α.2
  have z := hd _ (C.sub_mem hc (fold_mem C α.1 h0 h1)) (T ∪ Sᶜ) ((card_union_le _ _).trans_lt (by omega)) fun x hx => by
    simp only [mem_union, mem_compl, not_or, not_not] at hx
    rw [Pi.sub_apply, ← a x hx.2]; simp [fold, hT x hx.1]
  by_contra m
  refine n ⟨c0, h0, c1, h1, fun x hx => ?_⟩
  by_contra u
  exact m ⟨x, by_contra fun t => u (hT x t), u, by rw [a x hx, sub_eq_zero.1 z]⟩
theorem bad_folds_le (hd : Dist C d) (h3 : 3 * e < d) (f0 f1) (B : Finset F) (hB : ∀ α ∈ B, Bad C e f0 f1 α) : #B ≤ max 1 (2 * e) := by
  by_cases h : #B ≤ 1
  · exact h.trans (le_max_left _ _)
  obtain ⟨α, ha, β, hb, ne⟩ := one_lt_card.1 (not_le.1 h)
  obtain ⟨S, s, ⟨c, hc, a⟩, -⟩ := hB _ ha
  obtain ⟨S', s', ⟨c', hc', a'⟩, -⟩ := hB _ hb
  have t : #(Sᶜ ∪ S'ᶜ) ≤ 2 * e := (card_union_le _ _).trans (by omega)
  have m : (α - β)⁻¹ • (c - c') ∈ C := C.smul_mem _ (C.sub_mem hc hc')
  refine (count C d e hd f0 f1 _ _ (C.sub_mem hc (C.smul_mem α m)) (C.add_mem hc (C.smul_mem (1 - α) m)) (Sᶜ ∪ S'ᶜ) (fun x hx => ?_)
    (by omega) B hB).trans (t.trans (le_max_right _ _))
  simp only [mem_union, mem_compl, not_or, not_not] at hx
  have u : (α - β)⁻¹ • (c x - c' x) = f1 x - f0 x := by
    rw [inv_smul_eq_iff₀ (sub_ne_zero.2 ne), ← a x hx.1, ← a' x hx.2]; simp only [fold, Pi.add_apply, Pi.smul_apply]; module
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, u]
  rw [← a x hx.1]; simp only [fold, Pi.add_apply, Pi.smul_apply]
  constructor <;> module
/-- Fold round: off Bad, a close word of the fold unfolds, with the SAME agreement set among present columns. -/
theorem unfold (hd : Dist C d) (he : e < d) (f0 f1) (α : F) (nb : ¬ Bad C e f0 f1 α) (pres : D → Prop) (c) (hc : c ∈ C) (S : Finset D)
    (hS : ∀ x, x ∈ S ↔ pres x ∧ fold α f0 f1 x = c x) (s : #Sᶜ ≤ e) :
    ∃ c0 ∈ C, ∃ c1 ∈ C, fold α c0 c1 = c ∧ ∀ x, x ∈ S ↔ pres x ∧ f0 x = c0 x ∧ f1 x = c1 x := by
  obtain ⟨c0, h0, c1, h1, a⟩ : ∃ c0 ∈ C, ∃ c1 ∈ C, ∀ x ∈ S, f0 x = c0 x ∧ f1 x = c1 x :=
    by_contra fun n => nb ⟨S, s, ⟨c, hc, fun x hx => ((hS x).1 hx).2⟩, n⟩
  have z := sub_eq_zero.1 (hd _ (C.sub_mem (fold_mem C α h0 h1) hc) Sᶜ (s.trans_lt he) fun x hx => by
    rw [mem_compl, not_not] at hx
    rw [Pi.sub_apply, ← ((hS x).1 hx).2]; simp [fold, a x hx])
  exact ⟨c0, h0, c1, h1, z, fun x => ⟨fun hx => ⟨((hS x).1 hx).1, a x hx⟩, fun h => (hS x).2 ⟨h.1, by rw [← z]; simp [fold, h.2]⟩⟩⟩
/-- Erasure decoder, one row: with Z the vanishing polynomial of L \ S, interpolating f·Z on L and dividing by Z gives c. -/
theorem erase [DecidableEq F] (L S : Finset F) (hS : S ⊆ L) (c : F[X]) (hc : c.degree < #S) (f : F → F) (h : ∀ x ∈ S, f x = c.eval x) :
    Lagrange.interpolate L id (fun x => f x * (∏ y ∈ L \ S, (X - Polynomial.C y)).eval x) / ∏ y ∈ L \ S, (X - Polynomial.C y) = c := by
  have mo : (∏ y ∈ L \ S, (X - Polynomial.C y)).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  rw [← Lagrange.eq_interpolate_of_eval_eq (f := c * ∏ y ∈ L \ S, (X - Polynomial.C y)) _ (Set.injOn_id _) ?_ ?_,
    mul_div_cancel_right₀ _ mo.ne_zero]
  · rw [mo.degree_mul, degree_prod, sum_congr rfl fun y _ => degree_X_sub_C y, sum_const, nsmul_one, ← card_sdiff_add_card_eq_card hS,
      Nat.cast_add, add_comm (#(L \ S) : WithBot ℕ)]
    exact WithBot.add_lt_add_right (WithBot.natCast_ne_bot _) hc
  · intro x hx
    rw [eval_mul, id]
    by_cases s : x ∈ S
    · rw [h x s]
    · rw [eval_prod, prod_eq_zero (mem_sdiff.2 ⟨hx, s⟩) (by simp), mul_zero, mul_zero]
/-- The Reed–Solomon code of dimension k on the points x, with m rows. -/
def rs (x : D → F) (k m : ℕ) : Submodule F (D → Fin m → F) where
  carrier := {c | ∀ j, ∃ p ∈ degreeLT F k, ∀ i, c i j = p.eval (x i)}
  zero_mem' _ := ⟨0, zero_mem _, fun _ => by simp⟩
  add_mem' a b j := by
    obtain ⟨p, hp, e⟩ := a j; obtain ⟨q, hq, f⟩ := b j
    exact ⟨p + q, add_mem hp hq, fun i => by simp [e, f]⟩
  smul_mem' r _ a j := by
    obtain ⟨p, hp, e⟩ := a j
    exact ⟨r • p, Submodule.smul_mem _ _ hp, fun i => by simp [e]⟩
/-- Its distance is n − k + 1. -/
theorem rs_dist {x : D → F} (hx : Function.Injective x) {k : ℕ} (hk : k ≤ Fintype.card D) (m : ℕ) :
    Dist (rs x k m) (Fintype.card D - k + 1) := fun c hc T hT z => by
  funext i j
  obtain ⟨p, hp, e⟩ := hc j
  have n : k ≤ #Tᶜ := by rw [card_compl]; omega
  rw [e, eq_zero_of_degree_lt_of_eval_index_eq_zero Tᶜ hx.injOn ((mem_degreeLT.1 hp).trans_le (by exact_mod_cast n))
    fun y hy => by rw [← e, z y (mem_compl.1 hy)]; rfl]
  simp
/-- Up to the unique-decoding radius, at most 3n challenges are bad. -/
theorem bad_folds_unique {F : Type} [Field F] [Fintype F] {n k m e : ℕ} {x : Fin n → F} (hx : Function.Injective x) (k2 : 2 ≤ k) (kn : k < n)
    (h2 : 2 * e + k ≤ n) (f0 f1) (B : Finset F) (hB : ∀ α ∈ B, Bad (rs x k m) e f0 f1 α) : #B ≤ 3 * n := by
  classical
  by_contra lt
  obtain ⟨e', t, θ, s, o⟩ := UniqueDecodeCount.udOK_closed (a := n - e) k2 kn (by omega) (by omega)
  have hb : ∀ α ∈ B, ∃ (S : Finset (Fin n)) (c : Fin n → Fin m → F), #Sᶜ ≤ e ∧ c ∈ rs x k m ∧ (∀ i ∈ S, fold α f0 f1 i = c i) ∧
      ¬ ∃ c0 ∈ rs x k m, ∃ c1 ∈ rs x k m, ∀ i ∈ S, f0 i = c0 i ∧ f1 i = c1 i := fun α h =>
    let ⟨S, a, ⟨c, b, g⟩, z⟩ := hB α h; ⟨S, c, a, b, g, z⟩
  choose! S c hS hc ag nb using hb
  have hp : ∀ α ∈ B, ∀ j, ∃ p ∈ degreeLT F k, ∀ i, c α i j = p.eval (x i) := hc
  choose! p pd pe using hp
  have row : ∀ α ∈ B, ∀ j, UniqueDecodeCount.Deg (k - 1) (fun y => (p α j).eval y) ∧
      n - e ≤ #{i | (p α j).eval (x i) = f0 i j + α * (f1 i j - f0 i j)} := fun α h j => by
    refine ⟨⟨_, ?_, fun _ => rfl⟩, le_trans ?_ (card_le_card (s := S α) fun i hi => ?_)⟩
    · have := mem_degreeLT.1 (pd α h j)
      rcases eq_or_ne (p α j) 0 with z | z
      · simp [z]
      · have := (natDegree_lt_iff_degree_lt z).2 this; omega
    · have := hS α h; rw [card_compl, Fintype.card_fin] at this; omega
    · rw [mem_filter, ← pe α h j i, ← ag α h i hi]
      exact ⟨mem_univ _, by simp only [fold, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  choose Q R hQ using fun j => UniqueDecodeCount.ud_row o hx B ((Nat.div_le_self _ _).trans_lt (not_le.1 lt))
    (fun α y => (p α j).eval y) fun α h => by convert row α h j
  have ln : ∀ α ∈ B, c α = (fun i j => Q j (x i)) + α • fun i j => R j (x i) := fun α h => by
    funext i j
    rw [pe α h j i]
    exact hQ j α _ (row α h j).1 (by convert (row α h j).2) (x i)
  generalize (fun i j => Q j (x i)) = q, (fun i j => R j (x i)) = r at ln
  obtain ⟨α, ha, β, hb, ne⟩ := one_lt_card.1 (show 1 < #B by omega)
  have hr : r ∈ rs x k m := by
    have := (rs x k m).smul_mem (α - β)⁻¹ ((rs x k m).sub_mem (hc α ha) (hc β hb))
    rwa [ln α ha, ln β hb, add_sub_add_left_eq_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 ne)] at this
  have hq : q ∈ rs x k m := by
    simpa [ln α ha] using (rs x k m).sub_mem (hc α ha) ((rs x k m).smul_mem α hr)
  have := one_each f0 f1 q (q + r) univ B fun γ => by
    by_contra z
    refine nb γ.1 γ.2 ⟨q, hq, q + r, add_mem hq hr, fun i hi => by_contra fun u => z ⟨i, mem_univ _, u, ?_⟩⟩
    rw [ag γ.1 γ.2 i hi, ln γ.1 γ.2]; simp only [fold, Pi.add_apply, Pi.smul_apply]; module
  rw [card_univ, Fintype.card_fin] at this; omega
/-- The seal's levels have rate 1/4 and radius 3/8. They lie outside the case 3e < d and inside the case above. -/
theorem seal_folds {F : Type} [Field F] [Fintype F] {j m : ℕ} (hj : 1 ≤ j) {x : Fin (8 * j) → F} (hx : Function.Injective x) :
    ¬ 3 * (3 * j) < 8 * j - 2 * j + 1 ∧
      ∀ f0 f1 (B : Finset F), (∀ α ∈ B, Bad (rs x (2 * j) m) (3 * j) f0 f1 α) → #B ≤ 3 * (8 * j) :=
  ⟨by omega, fun f0 f1 => bad_folds_unique hx (by omega) (by omega) (by omega) f0 f1⟩
theorem bad_exists {x : D → F} (hx : Function.Injective x) {k : ℕ} (hk : k < Fintype.card D) (e) :
    ∃ f0 f1 α, Bad (rs x k 1) e f0 f1 α := by
  obtain ⟨o⟩ := Fintype.card_pos_iff.1 (Nat.zero_lt_of_lt hk)
  refine ⟨Pi.single o 1, 0, 1, univ, by simp, ⟨0, zero_mem _, fun _ _ => by simp [fold]⟩, fun ⟨c, hc, _, _, a⟩ => ?_⟩
  have z := rs_dist hx hk.le 1 c hc {o} (by rw [card_singleton]; omega) fun i hi => by
    rw [← (a i (mem_univ _)).1, Pi.single_eq_of_ne (by simpa using hi)]
  have := congrFun (a o (mem_univ _)).1 0
  simp [z] at this
/-- The first level of the seal, 2^18 points in the field of 2^192 elements, with a bad challenge. -/
theorem seal_witness : ∃ x : Fin (8 * 2 ^ 15) → GaloisField 2 192, Function.Injective x ∧
    ∃ f0 f1 α, Bad (rs x (2 * 2 ^ 15) 1) (3 * 2 ^ 15) f0 f1 α := by
  have := Fintype.ofFinite (GaloisField 2 192)
  obtain ⟨x⟩ : Nonempty (Fin (8 * 2 ^ 15) ↪ GaloisField 2 192) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, GaloisField.card 2 192 (by norm_num)]; norm_num)
  exact ⟨x, x.2, bad_exists x.2 (by rw [Fintype.card_fin]; omega) _⟩
end FoldDecoding
#print axioms FoldDecoding.count
#print axioms FoldDecoding.bad_folds_le
#print axioms FoldDecoding.bad_folds_unique
#print axioms FoldDecoding.seal_folds
#print axioms FoldDecoding.seal_witness
#print axioms FoldDecoding.unfold
#print axioms FoldDecoding.erase
#print axioms FoldDecoding.rs_dist

import Aggregate.Decoder.Proof.RootsPoly
import Aggregate.Outer.Proof.Decoder.Search

/-! # The search for roots as a routine: the roots of one polynomial -/

open Polynomial

namespace Aggregate.Roots

open Aggregate.Counted Aggregate.Iop Aggregate.Iop.RootSearch

variable {K : Type} [Field K]

theorem monic_linear (S : Finset K) : (linear S).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _

theorem natDegree_linear (S : Finset K) : (linear S).natDegree = S.card := by
  rw [linear, natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]; simp

/-- A monic polynomial with the divisors of a gcd is the monic form of that gcd. -/
theorem eq_linear [DecidableEq K] {h a b : K[X]} {T : Finset K} (hm : h.Monic)
    (hd : ∀ c, c ∣ h ↔ c ∣ a ∧ c ∣ b) {i : DecidableEq K[X]}
    (ha : Associated (@EuclideanDomain.gcd _ _ i a b) (linear T)) : h = linear T := by
  refine eq_of_monic_of_associated hm (monic_linear T) (Associated.trans ?_ ha)
  exact associated_of_dvd_dvd (EuclideanDomain.dvd_gcd ((hd h).1 dvd_rfl).1 ((hd h).1 dvd_rfl).2)
    ((hd _).2 ⟨EuclideanDomain.gcd_dvd_left _ _, EuclideanDomain.gcd_dvd_right _ _⟩)

theorem dvd_congr {m a b c : K[X]} (h : m ∣ a - b) (hc : c ∣ m) : c ∣ b ↔ c ∣ a :=
  (dvd_iff_dvd_of_dvd_sub (hc.trans h)).symm

variable [DecidableEq K] [CharP K 2]

omit [DecidableEq K] in
theorem mon_quot {g h : List K} {T : Finset K} (hg : mon g = mon h * linear T) :
    mon (divide h (g ++ [1])).val.1.dropLast = linear T := by
  have hd := divide_spec h (g ++ [1])
  rw [← mon, hg] at hd
  have hr : poly (divide h (g ++ [1])).val.2 = 0 := by
    refine eq_zero_of_dvd_of_degree_lt (p := mon h) ⟨linear T - poly (divide h (g ++ [1])).val.1,
      by linear_combination -hd⟩ ?_
    rw [degree_mon]
    exact (degree_poly_lt _).trans_le (by exact_mod_cast length_rem _ _)
  rw [hr, add_zero] at hd
  have hq := mul_left_cancel₀ (monic_mon h).ne_zero hd
  have hn := congrArg natDegree hg
  rw [(monic_mon h).natDegree_mul (monic_linear T), natDegree_mon, natDegree_mon] at hn
  have hl := length_quot h (g ++ [1])
  rw [List.length_append, List.length_singleton] at hl
  have hne : (divide h (g ++ [1])).val.1 ≠ [] := List.length_pos_iff.1 (by omega)
  have h1 : (divide h (g ++ [1])).val.1.getLastD 0 = 1 := by
    rw [← coeff_last hne, ← hq, show (divide h (g ++ [1])).val.1.length - 1 = (linear T).natDegree by
      omega]
    exact monic_linear T
  have h2 := eq_dropLast_append hne
  rw [h1] at h2
  rw [mon, ← h2, hq]

theorem split_spec [Fintype K] {e : ℕ} (hK : Fintype.card K = 2 ^ e)
    (h01 : ∀ b a : K, (trPoly e b).eval a = 0 ∨ (trPoly e b).eval a = 1) :
    ∀ (bs g : List K) (S : Finset K), mon g = linear S →
      (∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → ∃ b ∈ bs, (trPoly e b).eval a ≠ (trPoly e b).eval a') →
      (split e bs g).val.Nodup ∧ ∀ a, a ∈ (split e bs g).val ↔ a ∈ S
  | _, [], S, hg, _ => by
      have := congrArg natDegree hg
      rw [natDegree_mon, natDegree_linear] at this
      simp [split, Finset.card_eq_zero.1 this.symm]
  | _, [c], S, hg, _ => by
      have := congrArg natDegree hg
      rw [natDegree_mon, natDegree_linear] at this
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 this.symm
      have h : c = a := by simpa [mon_eq, linear] using hg
      simp [split, h]
  | [], c :: c' :: g, S, hg, hs => by
      have := congrArg natDegree hg
      rw [natDegree_mon, natDegree_linear] at this
      obtain ⟨a, ha, a', ha', hne⟩ := Finset.one_lt_card.1 (show 1 < S.card by rw [← this]; simp)
      simpa using hs a ha a' ha' hne
  | b :: bs, c :: c' :: g₀, S, hg, hs => by
      set g := c :: c' :: g₀ with hg₀
      set t := (trace g (e - 1) [0, b]).val with ht
      set h := (euclid e g t).val with hh
      have hv : (split e (b :: bs) g).val =
          (split e bs h).val ++ (split e bs (divide h (g ++ [1])).val.1.dropLast).val := by
        rw [hg₀, split]
        · simp only [val_bind, val_pure]; rfl
        all_goals simp
      have he : e - 1 + 1 = e := by
        rcases e with _ | e
        · exact absurd hK (by simpa using (Fintype.one_lt_card (α := K)).ne')
        · rfl
      have htr : mon g ∣ trPoly e b - poly t := by
        have := trace_spec g (e - 1) [0, b]
        rw [he] at this
        rwa [show poly [0, b] = C b * X by simp only [poly_cons, poly_nil, map_zero]; ring] at this
      have hA : mon h = linear (S.filter fun a => (trPoly e b).eval a = 0) := by
        refine eq_linear (monic_mon h) (fun c => ?_) (by
          convert (gcd_stmt K e 0 hK).2 S b)
        rw [hh, euclid_spec hK, ← hg]
        exact and_congr_right (dvd_congr htr)
      have hB := mon_quot (g := g) (h := h) (T := S.filter fun a => ¬ (trPoly e b).eval a = 0)
        (by rw [hg, hA, linear, linear, linear, Finset.prod_filter_mul_prod_filter_not])
      have part : ∀ T : Finset K, T ⊆ S →
          (∀ a ∈ T, ∀ a' ∈ T, (trPoly e b).eval a = (trPoly e b).eval a') →
          ∀ a ∈ T, ∀ a' ∈ T, a ≠ a' → ∃ b ∈ bs, (trPoly e b).eval a ≠ (trPoly e b).eval a' := by
        intro T hT hb a ha a' ha' hne
        obtain ⟨b', hb', hx⟩ := hs a (hT ha) a' (hT ha') hne
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact absurd (hb a ha a' ha') hx
        · exact ⟨b', hb', hx⟩
      obtain ⟨n1, m1⟩ := split_spec hK h01 bs _ _ hA (part _ (Finset.filter_subset _ _)
        fun a ha a' ha' => by rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 ha').2])
      obtain ⟨n2, m2⟩ := split_spec hK h01 bs _ _ hB (part _ (Finset.filter_subset _ _)
        fun a ha a' ha' => by rw [(h01 b a).resolve_left (Finset.mem_filter.1 ha).2,
          (h01 b a').resolve_left (Finset.mem_filter.1 ha').2])
      rw [hv]
      refine ⟨List.nodup_append.2 ⟨n1, n2, fun a ha a' ha' hx => ?_⟩, fun a => ?_⟩
      · subst hx
        exact (Finset.mem_filter.1 ((m2 a).1 ha')).2 (Finset.mem_filter.1 ((m1 a).1 ha)).2
      · rw [List.mem_append, m1, m2, Finset.mem_filter, Finset.mem_filter]; tauto

/-- What the routine needs of the field and of the list bs. -/
structure Parts (e : ℕ) (bs : List K) : Prop where
  len : bs.length = e
  card : Nat.card K = 2 ^ e
  bit : ∀ b a : K, (trPoly e b).eval a = 0 ∨ (trPoly e b).eval a = 1
  sep : ∀ a a' : K, a ≠ a' → ∃ b ∈ bs, (trPoly e b).eval a ≠ (trPoly e b).eval a'

theorem roots_spec {e : ℕ} {bs : List K} (P : Parts e bs) {f : List K} (hf : poly f ≠ 0) :
    (roots e bs f).val.Nodup ∧ ∀ a, a ∈ (roots e bs f).val ↔ (poly f).eval a = 0 := by
  have h0 : trim f ≠ [] := mt trim_eq_nil.1 hf
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [P.card]; positivity)
  have := Fintype.ofFinite K
  have hK : Fintype.card K = 2 ^ e := by rw [← Nat.card_eq_fintype_card, P.card]
  by_cases h : (trim f).length ≤ 1
  · have hd := natDegree_trim h0
    rw [show (trim f).length - 1 = 0 by omega] at hd
    rw [eq_C_of_natDegree_eq_zero hd] at hf ⊢
    simpa [roots, h] using hf
  · set g := (monic e (trim f)).val with hg
    set x := (divide g [0, 1]).val.2 with hx
    set h' := (euclid e g (add (frobenius g e x).val x)).val with hh
    have hv : (roots e bs f).val = (split e bs h').val := by
      simp only [roots, h, if_false, val_bind]; rfl
    have ha := mon_monic hK h0 (trim_last f h0)
    rw [poly_trim, ← hg] at ha
    have hX : mon g ∣ X - poly x := by
      refine ⟨poly (divide g [0, 1]).val.1, ?_⟩
      have := divide_spec g [0, 1]
      simp only [poly_cons, poly_nil, map_zero, map_one] at this
      linear_combination this
    have hY : mon g ∣ (X ^ 2 ^ e + X) - poly (add (frobenius g e x).val x) := by
      have := dvd_add (dvd_add (hX.trans (sub_dvd_pow_sub_pow _ _ (2 ^ e))) (frobenius_spec g e x)) hX
      convert this using 1
      rw [poly_add]; ring
    have hA : mon h' = linear (Finset.univ.filter fun a => (poly f).eval a = 0) := by
      refine eq_linear (monic_mon h') (fun c => ?_) (by convert (gcd_stmt K e (poly f) hK).1)
      rw [hh, euclid_spec hK, ← ha.dvd_iff_dvd_right]
      exact and_congr_right (dvd_congr hY)
    obtain ⟨n, m⟩ := split_spec hK P.bit bs _ _ hA fun a _ a' _ hne => P.sep a a' hne
    rw [hv]
    exact ⟨n, fun a => by simpa using m a⟩

omit [DecidableEq K] [CharP K 2] in
theorem charP_two [Algebra (ZMod 2) K] : CharP K 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2

omit [DecidableEq K] [CharP K 2] in
theorem parts_of_basis [Algebra (ZMod 2) K] {e : ℕ} (β : Module.Basis (Fin e) (ZMod 2) K) :
    Parts e (List.ofFn β) := by
  have hc : Nat.card K = 2 ^ e := by
    rw [Nat.card_congr β.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  have := Fintype.ofFinite K
  obtain ⟨h1, h2⟩ := trace_stmt K (Fin e) e (by rw [← Nat.card_eq_fintype_card, hc])
  refine ⟨List.length_ofFn, hc, fun b a => (h1 b a).2, fun a a' hne => ?_⟩
  obtain ⟨i, hi⟩ := h2 β a a' hne
  exact ⟨β i, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩

omit [CharP K 2] in
theorem cost_roots_le {e : ℕ} {bs : List K} (hb : bs.length = e) (f : List K) :
    (roots e bs f).cost ≤ rootsBound e (poly f).natDegree :=
  (cost_roots hb f).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (trim_pred_le f) 2))

theorem roots_stmt : RootsStmt := by
  intro K _ _ _ e β f hf
  have := charP_two (K := K)
  rw [ofPath_eq] at hf ⊢
  obtain ⟨n, m⟩ := roots_spec (parts_of_basis β) hf
  refine ⟨n, ?_, cost_roots_le List.length_ofFn f⟩
  ext a
  rw [List.mem_toFinset, m, Multiset.mem_toFinset, mem_roots hf, IsRoot]

end Aggregate.Roots

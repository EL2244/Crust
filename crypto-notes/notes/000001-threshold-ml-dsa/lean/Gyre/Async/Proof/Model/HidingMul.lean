import Gyre.Async.Proof.Model.HidingOpen
import Gyre.Async.Proof.Model.HidingPack
import Gyre.Async.Proof.Model.HidingProof
import Gyre.Async.Proof.Model.HidingShare

set_option linter.unusedSectionVars false

namespace Gyre.Async.Hiding

variable {K V : Type} [CommRing K] [AddCommGroup V] [Module K V]

theorem kings_solve (I : Nodes K) {C : List ℕ} (hC : Positions I.N C) {f : ℕ} (hf : C.length = f) :
    ∃ β : ℕ → ℕ → K, ∀ T : ℕ → V, ∀ k' ∈ C,
      ∑ g ∈ Finset.range f, ((k' : K) ^ (g + 1)) • ∑ k ∈ C.toFinset, β k (g + 1) • T k = T k' := by
  classical
  have hβ : ∀ k, ∃ b : ℕ → K, k ∈ C → ∀ Y : ℕ,
      I.w (0 :: C) k Y = ∑ g ∈ Finset.range (f + 1), ((Y : K) ^ g) • b g := by
    intro k
    by_cases hk : k ∈ C
    · have hlen : ((0 :: C).filter fun l => decide (l ≠ k)).length = f := by
        have hk0 : (0 : ℕ) ≠ k := fun e => hC.zero_notMem (e ▸ hk)
        have e : C.filter (fun l => decide (l ≠ k)) = C.erase k := by
          rw [hC.nodup.erase_eq_filter]
          exact List.filter_congr fun x _ => by by_cases h : x = k <;> simp [h]
        rw [List.filter_cons_of_pos (by simpa using hk0), List.length_cons, e, List.length_erase_of_mem hk, hf]
        have := List.length_pos_of_mem hk
        omega
      obtain ⟨b, hb⟩ := Alg.isPoly_prod_smul (R := K) ((0 :: C).filter fun l => decide (l ≠ k)) (I.invDiff k) (1 : K)
      refine ⟨b, fun _ Y => ?_⟩
      have := hb Y
      rw [hlen] at this
      simpa [Nodes.w] using this
    · exact ⟨0, fun h => absurd h hk⟩
  choose β hβ using hβ
  refine ⟨β, fun T k' hk' => ?_⟩
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have hw : ∀ k ∈ C.toFinset, ∑ g ∈ Finset.range f, (k' : K) ^ (g + 1) * β k (g + 1) = if k = k' then 1 else 0 := by
    intro k hk
    have hk := List.mem_toFinset.1 hk
    have h1 := hβ k hk k'
    have h0 := hβ k hk 0
    rw [Finset.sum_range_succ'] at h1 h0
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero _), zero_smul, Finset.sum_const_zero, zero_add, pow_zero,
      one_smul] at h0
    have hw0 : I.w (0 :: C) k 0 = 0 := Alg.w_other I (List.mem_cons_self ..) (fun e => hC.zero_notMem (e ▸ hk))
    simp only [smul_eq_mul, pow_zero, one_mul] at h1
    have hN := hC.le_zero
    by_cases hkk : k = k'
    · subst hkk
      rw [if_pos rfl, ← sub_eq_iff_eq_add.2 h1, Alg.w_self I hN (hN k (List.mem_cons_of_mem _ hk)), ← h0, hw0,
        sub_zero]
    · rw [if_neg hkk, ← sub_eq_iff_eq_add.2 h1, Alg.w_other I (List.mem_cons_of_mem _ hk') (Ne.symm hkk), ← h0, hw0,
        sub_zero]
  rw [Finset.sum_congr rfl fun k hk => by rw [hw k hk]]
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' C.toFinset k', if_pos (List.mem_toFinset.2 hk')]

theorem zeros_shift (I : Nodes K) {C : List ℕ} (hC : Positions I.N C) {f : ℕ} (hf : C.length = f) (δ : ℕ → ℕ → V)
    (hδ : ∀ g, IsPoly K (2 * f) (δ g)) (hδ0 : ∀ g, δ g 0 = 0) (hδC : ∀ g, ∀ c ∈ C, δ g c = 0) :
    ∃ ζ : ℕ → ℕ → ℕ → V, (∀ g i, IsPoly K f (ζ g i)) ∧ (∀ g i, ∀ c ∈ C, ζ g i c = 0) ∧
      ∀ k ∈ C, ∀ j : ℕ, ∑ g ∈ Finset.range (f + 1), ((k : K) ^ g) • δ g j +
        ∑ g ∈ Finset.range f, ((k : K) ^ (g + 1)) • ∑ i ∈ Finset.range f, ((j : K) ^ (i + 1)) • ζ (g + 1) (i + 1) j = 0 := by
  classical
  obtain ⟨β, hβ⟩ := kings_solve (V := V) I hC hf
  let T : ℕ → ℕ → V := fun k j => -∑ g ∈ Finset.range (f + 1), ((k : K) ^ g) • δ g j
  let E : ℕ → ℕ → V := fun g j => ∑ k ∈ C.toFinset, β k g • T k j
  have hT : ∀ k, IsPoly K (2 * f) (T k) := fun k =>
    (isPoly_finset_sum _ (fun g j => ((k : K) ^ g) • δ g j) fun g _ => (hδ g).smul _).neg
  have hE : ∀ g, IsPoly K (2 * f) (E g) := fun g => isPoly_finset_sum _ (fun k j => β k g • T k j) fun k _ => (hT k).smul _
  have hE0 : ∀ g, ∀ l ∈ 0 :: C, E g l = 0 := by
    intro g l hl
    refine Finset.sum_eq_zero fun k _ => ?_
    have : T k l = 0 := by
      rcases List.mem_cons.1 hl with rfl | hl
      · simp [T, hδ0]
      · simp [T, hδC _ l hl]
    rw [this, smul_zero]
  have hfac : ∀ g, ∃ r : ℕ → V, ∀ j : ℕ,
      E g j = ∑ i ∈ Finset.range f, ((j : K) ^ (i + 1)) • ((C.map fun l : ℕ => (j : K) - (l : K)).prod • r i) := by
    intro g
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · subst h0
      refine ⟨0, fun j => ?_⟩
      have hC0 : C = [] := List.eq_nil_of_length_eq_zero hf
      have := (hE g)
      simp only [Nat.mul_zero] at this
      obtain ⟨a, ha⟩ := this
      have h0' := hE0 g 0 (List.mem_cons_self ..)
      rw [ha 0] at h0'
      rw [ha j]
      simpa using h0'
    · obtain ⟨hnd, hN⟩ := Positions.cons_node I hC hC.zero_notMem (Nat.zero_le _)
      have hdeg : IsPoly K ((f - 1) + (0 :: C).length) (E g) := by
        rw [List.length_cons, hf, show f - 1 + (f + 1) = 2 * f by omega]
        exact hE g
      obtain ⟨G, hG, hGe⟩ := factor_zeros I (0 :: C) hnd hN hdeg (hE0 g)
      obtain ⟨r, hr⟩ := hG
      refine ⟨r, fun j => ?_⟩
      rw [hGe j, hr j, show f - 1 + 1 = f by omega, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [List.map_cons, List.prod_cons, Nat.cast_zero, sub_zero, smul_smul]
      ring_nf
  choose r hr using hfac
  refine ⟨fun g i j => (C.map fun l : ℕ => (j : K) - (l : K)).prod • r g (i - 1), fun g i => ?_, fun g i c hc => ?_,
    fun k hk j => ?_⟩
  · have := Alg.isPoly_prod_smul (R := K) C (fun _ => 1) (r g (i - 1))
    simp only [mul_one, hf] at this
    exact this
  · have : (C.map fun l : ℕ => (c : K) - (l : K)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.2 ⟨c, hc, sub_self _⟩)
    simp only [this, zero_smul]
  · have e : ∀ g, ∑ i ∈ Finset.range f, ((j : K) ^ (i + 1)) •
        ((C.map fun l : ℕ => (j : K) - (l : K)).prod • r (g + 1) (i + 1 - 1)) = E (g + 1) j := fun g => by
      rw [hr (g + 1) j]
      rfl
    simp only [e]
    have := hβ (fun k => T k j) k hk
    simp only [E] at this ⊢
    rw [this]
    simp only [T, add_neg_cancel]

theorem zeros_shift_in (I : Nodes K) {C : List ℕ} (hC : Positions I.N C) {f : ℕ} (hf : C.length = f) (hN : 2 * f ≤ I.N)
    (M : Submodule K V) (δ : ℕ → ℕ → V) (hM : ∀ g j, δ g j ∈ M) (hδ : ∀ g, IsPoly K (2 * f) (δ g))
    (hδ0 : ∀ g, δ g 0 = 0) (hδC : ∀ g, ∀ c ∈ C, δ g c = 0) :
    ∃ ζ : ℕ → ℕ → ℕ → V, (∀ g i j, ζ g i j ∈ M) ∧ (∀ g i, IsPoly K f (ζ g i)) ∧ (∀ g i, ∀ c ∈ C, ζ g i c = 0) ∧
      ∀ k ∈ C, ∀ j : ℕ, ∑ g ∈ Finset.range (f + 1), ((k : K) ^ g) • δ g j +
        ∑ g ∈ Finset.range f, ((k : K) ^ (g + 1)) • ∑ i ∈ Finset.range f, ((j : K) ^ (i + 1)) • ζ (g + 1) (i + 1) j = 0 := by
  obtain ⟨ζ, h1, h2, h3⟩ := zeros_shift I hC hf (fun g j => (⟨δ g j, hM g j⟩ : M))
    (fun g => isPoly_inside I M hN (hδ g) (hM g)) (fun g => Subtype.ext (hδ0 g)) fun g c hc => Subtype.ext (hδC g c hc)
  exact ⟨fun g i j => ζ g i j, fun g i j => (ζ g i j).2, fun g i => (h1 g i).map M.subtype,
    fun g i c hc => congrArg Subtype.val (h2 g i c hc), fun k hk j => by simpa using congrArg Subtype.val (h3 k hk j)⟩

variable {A P : Type} [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def zeroWire (c : Ctx K A P) (s : Sid P A) (ys : List Shape) (st : Step) (q g i : ℕ) : Wire :=
  c.circ.zero s ys st q g i

theorem list_sum_range {M : Type} [AddCommMonoid M] (n : ℕ) (F : ℕ → M) :
    ((List.range n).map F).sum = ∑ i ∈ Finset.range n, F i := by
  rw [List.range_eq_range', sum_range']
  simp

theorem zipIdx_map_range {α : Type} (F : ℕ → α) (n : ℕ) :
    ((List.range n).map F).zipIdx = (List.range n).map fun i => (F i, i) := by
  apply List.ext_getElem <;> simp [List.getElem_zipIdx]

theorem natPow_mul (k g : ℕ) (v : A) : (k : A) ^ g * v = ((k : K) ^ g) • v := by
  rw [Algebra.smul_def, map_pow, map_natCast]

theorem mulCols_eq (c : Ctx K A P) (s : Sid P A) (ys : List Shape) (st : Step) (j : ℕ) (xs : List A) (x : Wire → A) :
    c.mulCols s ys st j xs x = (List.range ((xs.length + s.f) / (s.f + 1))).map fun q =>
      (List.range (s.f + 1)).map fun g => xs.getD (q * (s.f + 1) + g) 0 +
        if g = 0 then 0 else ((List.range' 1 s.f).map fun i => (j : A) ^ i * x (zeroWire c s ys st q g i)).sum := by
  simp only [Ctx.mulCols, colsOf, zipIdx_map_range, List.map_map, Function.comp_def]
  refine List.map_congr_left fun q _ => List.map_congr_left fun g _ => ?_
  split_ifs <;> simp [zeroWire]

theorem evalCol_range (n k : ℕ) (F : ℕ → A) :
    evalCol ((List.range n).map F) k = ∑ g ∈ Finset.range n, (k : A) ^ g * F g := by
  rw [evalCol_eq, List.length_map, List.length_range, list_sum_range]
  refine Finset.sum_congr rfl fun g hg => ?_
  simp [List.getD_eq_getElem?_getD, Finset.mem_range.1 hg]

theorem colSum (f k j : ℕ) (v : ℕ → A) (z : ℕ → ℕ → A) :
    ∑ g ∈ Finset.range (f + 1), (k : A) ^ g *
        (v g + if g = 0 then 0 else ((List.range' 1 f).map fun i => (j : A) ^ i * z g i).sum) =
      ∑ g ∈ Finset.range (f + 1), ((k : K) ^ g) • v g +
        ∑ g ∈ Finset.range f, ((k : K) ^ (g + 1)) • ∑ i ∈ Finset.range f, ((j : K) ^ (i + 1)) • z (g + 1) (i + 1) := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun g _ => natPow_mul (K := K) (A := A) k g (v g)
  · rw [Finset.sum_range_succ']
    simp only [if_true, mul_zero, add_zero, Nat.add_one_ne_zero, if_false]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [natPow_mul (K := K) (A := A), sum_range']
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [natPow_mul (K := K) (A := A), add_comm 1 i]

theorem zipIdx_sum (F : ℕ → A → A) : ∀ (l : List A) (n : ℕ),
    ((l.zipIdx n).map fun x => F x.2 x.1).sum = ∑ i ∈ Finset.range l.length, F (n + i) (l.getD i 0)
  | [], n => by simp
  | a :: l, n => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, zipIdx_sum F l (n + 1), List.length_cons,
      Finset.sum_range_succ', Nat.add_zero, List.getD_cons_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_cons_succ, show n + 1 + i = n + (i + 1) by omega]

theorem weighted_eq (w : ℕ → A) (xs : List A) : weighted w xs = ∑ c ∈ Finset.range xs.length, w c * xs.getD c 0 := by
  unfold weighted
  rw [zipIdx_sum (fun i a => w i * a) xs 0]
  simp

theorem evalCol_sum (col : List A) (k : ℕ) : evalCol col k = ∑ g ∈ Finset.range col.length, (k : A) ^ g * col.getD g 0 := by
  unfold evalCol
  rw [zipIdx_sum (fun i a => (k : A) ^ i * a) col 0]
  simp

def tsOf (f : ℕ) (w : ℕ → A) (cols : List (List A)) (ms : List A) : List A :=
  (List.range (f + 1)).map fun g => ms.getD g 0 + weighted w (cols.map fun col => col.getD g 0)

theorem mkProof_ts (c : Ctx K A P) (s : Sid P A) (ys : List Shape) (pub : Pub P A) (st : Step) (j : ℕ) (cols : List (List A))
    (ms : List A) (x : Wire → A) (salts : List ℕ) :
    (c.mkProof s ys pub st j cols ms x salts).ts =
      tsOf s.f (c.weight s pub.deals st j (c.mkProof s ys pub st j cols ms x salts).hashes) cols ms := rfl

theorem lastEntry_eq {f : ℕ} (k : ℕ) (w : ℕ → A) (cols : List (List A)) (hcols : ∀ col ∈ cols, col.length = f + 1)
    (ms : List A) (hms : ms.length = f + 1) :
    evalCol ms k = evalCol (tsOf f w cols ms) k - weighted w (cols.map fun col => evalCol col k) := by
  rw [eq_sub_iff_add_eq, evalCol_sum, evalCol_sum, weighted_eq, hms]
  simp only [tsOf, List.length_map, List.length_range, weighted_eq, List.length_map]
  have e1 : ∀ g ∈ Finset.range (f + 1), (k : A) ^ g * ((List.range (f + 1)).map fun g =>
      ms.getD g 0 + ∑ c ∈ Finset.range cols.length, w c * (cols.map fun col => col.getD g 0).getD c 0).getD g 0 =
      (k : A) ^ g * ms.getD g 0 + ∑ c ∈ Finset.range cols.length, w c * ((k : A) ^ g * (cols.getD c []).getD g 0) := by
    intro g hg
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Finset.mem_range.1 hg), Option.map_some,
      Option.getD_some, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc := Finset.mem_range.1 hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD (l := cols), List.getElem?_eq_getElem hc]
    simp only [Option.map_some, Option.getD_some]
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc := Finset.mem_range.1 hc
  rw [← Finset.mul_sum, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc, Option.map_some,
    Option.getD_some, evalCol_sum, hcols _ (List.getElem_mem hc)]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [List.getD_eq_getElem?_getD (l := cols), List.getElem?_eq_getElem hc, Option.getD_some]

end Gyre.Async.Hiding

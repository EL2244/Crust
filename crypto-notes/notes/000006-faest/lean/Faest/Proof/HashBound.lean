import Faest.Proof.HashLin
import Faest.Proof.AvgEnum
/-! The universal hash families (`lem:hash` in the paper). -/
namespace Faest
open UPoly Enum

theorem rat_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  have := div_le_div_right' hb ha
  rwa [Rat.div_def 0, Rat.zero_mul] at this

theorem rat_mul_le_mul {a b c d : Rat} (h1 : a ≤ c) (h2 : b ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b ≤ c * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 hb) (Rat.mul_le_mul_of_nonneg_left h2 hc)

theorem avg_ind_and_prod {α β : Type} [Enum α] [Enum β] (P : α → Prop) (Q : β → Prop) :
    avg (fun p : α × β => ind (P p.1 ∧ Q p.2)) = avg (fun a => ind (P a)) * avg (fun b => ind (Q b)) := by
  rw [avg_prod]
  simp only [ind_and, avg_mul_left, avg_mul_right]

theorem avg_ind_and_prod_le {α β : Type} [Enum α] [Enum β] {P : α → Prop} {Q : β → Prop} {x y : Rat}
    (hx : avg (fun a => ind (P a)) ≤ x) (hy : avg (fun b => ind (Q b)) ≤ y) :
    avg (fun p : α × β => ind (P p.1 ∧ Q p.2)) ≤ x * y := by
  rw [avg_ind_and_prod]
  exact rat_mul_le_mul hx hy (avg_nonneg fun _ => ind_nonneg _)
    (Rat.le_trans (avg_nonneg fun _ => ind_nonneg _) hx)

theorem avg_ind_emb_le {β K : Type} [Enum β] (emb : β → K) (hi : ∀ a b, emb a = emb b → a = b)
    {q : K → Prop} {n : Nat} (h : ∀ l : List K, l.Nodup → (∀ x ∈ l, q x) → l.length < n) :
    avg (fun b => ind (q (emb b))) ≤ (n : Rat) / card β := by
  classical
  have h1 := avg_ind_le_length (p := fun b => q (emb b)) ((elems : List β).filter fun b => q (emb b))
    (fun a ha => List.mem_filter.2 ⟨complete a, by simpa using ha⟩)
  have h2 := h (((elems : List β).filter fun b => q (emb b)).map emb)
    (nodup_map_of_inj (nodup.filter _) hi) (fun x hx => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      simpa using (List.mem_filter.1 hb).2)
  rw [List.length_map] at h2
  exact Rat.le_trans h1 (div_le_div_right' Rat.natCast_nonneg (Rat.natCast_le_natCast.2 (by omega)))

section
variable {n : Nat} [hF : GF.IsField n]

theorem avg_lin_le {c : GF n} (hc : c ≠ 0) (d : GF n) :
    avg (fun r : GF n => ind (r * c + d = 0)) ≤ 1 / card (GF n) :=
  avg_ind_le_of_unique fun a b ha hb => by
    have h2 := GF.add_self d
    rcases hF.noZeroDiv (a + b) c (by grind) with h | h
    · exact GF.add_eq_zero_iff.1 h
    · exact absurd h hc

/-- the 64-bit evaluation point -/
def emb64 (n : Nat) (t : BitVec 64) : GF n := ⟨t.setWidth n⟩

omit hF in
theorem emb64_inj (h : 64 ≤ n) (a b : BitVec 64) (e : emb64 n a = emb64 n b) : a = b := by
  have e' : a.setWidth n = b.setWidth n := congrArg GF.val e
  apply bv_ext; intro i hi
  have := congrArg (·.getLsbD i) e'
  simpa [show i < n by omega] using this

/-- one coordinate of VOLEHash, for fixed `y₀` -/
theorem avg_coord_ne {β : Type} [Enum β] [Nonempty β] {y0 : GF n} (h : y0 ≠ 0) (g : β → GF n) (m : GF n) :
    avg (fun p : β × GF n => ind (p.2 * y0 + g p.1 + m = 0)) ≤ 1 / card (GF n) := by
  rw [avg_prod]
  exact avg_le fun s => by
    have := avg_lin_le h (g s + m)
    simpa only [GF.add_assoc] using this

theorem avg_coord_eq {β : Type} [Enum β] (emb : β → GF n) (hi : ∀ a b, emb a = emb b → a = b)
    {p : List (GF n)} (hp : ∃ a ∈ p.dropLast, a ≠ 0) (m : GF n) :
    avg (fun z : β × GF n => ind (z.2 * 0 + Ctx.horner (emb z.1) p + m = 0)) ≤ (p.length : Rat) / card β := by
  rw [avg_prod]
  have := avg_ind_emb_le emb hi (q := fun x => Ctx.horner x p = m)
    (fun l hl h => GF.horner_solutions_lt hp m hl h)
  refine Rat.le_trans (avg_mono fun s => avg_le fun r => ind_mono fun e => ?_) this
  rw [GF.mul_zero, GF.zero_add] at e
  exact GF.add_eq_zero_iff.1 e

theorem avg_root_le {β : Type} [Enum β] (emb : β → GF n) (hi : ∀ a b, emb a = emb b → a = b)
    {p : List (GF n)} (hp : ∃ a ∈ p, a ≠ 0) :
    avg (fun z : β => ind (Ctx.horner (emb z) p = 0)) ≤ (p.length : Rat) / card β :=
  avg_ind_emb_le emb hi (q := fun x => Ctx.horner x p = 0) (fun _ hl h => GF.horner_roots_lt hp hl h)

abbrev VT (n : Nat) := GF n × (GF n × GF n) × (GF n × GF n) × (GF n × GF n) × (BitVec 64 × GF n)

theorem vole_tuple (h64 : 64 ≤ n) {p : List (GF n)} (hp : ∃ a ∈ p, a ≠ 0) (m : Nat → GF n) :
    avg (fun z : VT n => ind (
      z.2.1.2 * Ctx.horner z.1 p + Ctx.horner z.2.1.1 p + m 0 = 0 ∧
      z.2.2.1.2 * Ctx.horner z.1 p + Ctx.horner z.2.2.1.1 p + m 1 = 0 ∧
      z.2.2.2.1.2 * Ctx.horner z.1 p + Ctx.horner z.2.2.2.1.1 p + m 2 = 0 ∧
      z.2.2.2.2.2 * Ctx.horner z.1 p + Ctx.horner (emb64 n z.2.2.2.2.1) p + m 3 = 0))
    ≤ (1 + (p.length : Rat) ^ 5 / 2 ^ 64) / 2 ^ (4 * n) := by
  rw [avg_prod]
  let N : Rat := card (GF n)
  let L : Rat := p.length
  let B : Rat := L / N * (L / N * (L / N * (L / card (BitVec 64))))
  have hN : 0 < N := card_pos'
  have hL : 0 ≤ L := Rat.natCast_nonneg
  have hLN : 0 ≤ L / N := rat_div_nonneg hL (Rat.le_of_lt hN)
  have hB : 0 ≤ B := Rat.mul_nonneg hLN (Rat.mul_nonneg hLN (Rat.mul_nonneg hLN
    (rat_div_nonneg hL Rat.natCast_nonneg)))
  have h1 : (0 : Rat) ≤ 1 / N := rat_div_nonneg (by decide) (Rat.le_of_lt hN)
  have hA : 0 ≤ 1 / N * (1 / N * (1 / N * (1 / N))) :=
    Rat.mul_nonneg h1 (Rat.mul_nonneg h1 (Rat.mul_nonneg h1 h1))
  refine Rat.le_trans (avg_mono (g := fun s => 1 / N * (1 / N * (1 / N * (1 / N)))
    + ind (Ctx.horner s p = 0) * B) fun s => ?_) ?_
  · by_cases h0 : Ctx.horner s p = 0
    · have hd := dropLast_ne_zero_of_root hp h0
      simp only [h0, ind_true, Rat.one_mul]
      have := avg_ind_and_prod_le (avg_coord_eq id (fun _ _ h => h) hd (m 0))
        (avg_ind_and_prod_le (avg_coord_eq id (fun _ _ h => h) hd (m 1))
        (avg_ind_and_prod_le (avg_coord_eq id (fun _ _ h => h) hd (m 2))
        (avg_coord_eq (emb64 n) (emb64_inj h64) hd (m 3))))
      refine Rat.le_trans this ?_
      show B ≤ _
      grind
    · rw [ind_false h0, Rat.zero_mul, Rat.add_zero]
      have := avg_ind_and_prod_le (avg_coord_ne h0 (fun x => Ctx.horner x p) (m 0))
        (avg_ind_and_prod_le (avg_coord_ne h0 (fun x => Ctx.horner x p) (m 1))
        (avg_ind_and_prod_le (avg_coord_ne h0 (fun x => Ctx.horner x p) (m 2))
        (avg_coord_ne h0 (fun x => Ctx.horner (emb64 n x) p) (m 3))))
      exact this
  · rw [avg_add, avg_const, avg_mul_right]
    have h2 := Rat.mul_le_mul_of_nonneg_right (avg_root_le (n := n) id (fun _ _ h => h) hp) hB
    refine Rat.le_trans (Rat.add_le_add_left.2 h2) (rat_le_of_eq ?_)
    have e1 : (2 : Rat) ^ (4 * n) = N * N * N * N := by
      simp only [N, card_gf, Rat.natCast_pow, Rat.natCast_ofNat]
      rw [show 4 * n = n + n + n + n by omega, Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add,
        Lean.Grind.Semiring.pow_add]
    have e2 : ((card (BitVec 64) : Nat) : Rat) = 2 ^ 64 := by
      simp only [card_bitVec, Rat.natCast_pow, Rat.natCast_ofNat]
    have hN' : N ≠ 0 := fun e => by rw [e] at hN; exact absurd hN (by decide)
    show 1 / N * (1 / N * (1 / N * (1 / N))) + L / N * B = (1 + L ^ 5 / 2 ^ 64) / _
    simp only [B]
    rw [e1, e2]
    grind

theorem zk_tuple (h64 : 64 ≤ n) {p : List (GF n)} (hp : ∃ a ∈ p, a ≠ 0) (hl : p.length ≤ 2 ^ 13) :
    avg (fun z : (GF n × BitVec 64) × GF n × GF n => ind (
      z.2.1 * Ctx.horner z.1.1 p + z.2.2 * Ctx.horner (emb64 n z.1.2) p + 0 = 0))
    ≤ (1 + 1 / 2 ^ 38) / 2 ^ n := by
  rw [avg_prod]
  let N : Rat := card (GF n)
  have hN : 0 < N := card_pos'
  have h1 : (0 : Rat) ≤ 1 / N := rat_div_nonneg (by decide) (Rat.le_of_lt hN)
  refine Rat.le_trans (avg_mono (g := fun s => 1 / N
    + ind (Ctx.horner s.1 p = 0 ∧ Ctx.horner (emb64 n s.2) p = 0)) fun s => ?_) ?_
  · have hi := ind_nonneg (Ctx.horner s.1 p = 0 ∧ Ctx.horner (emb64 n s.2) p = 0)
    by_cases h0 : Ctx.horner s.1 p = 0
    · by_cases ht : Ctx.horner (emb64 n s.2) p = 0
      · rw [ind_true ⟨h0, ht⟩]
        exact avg_le fun _ => Rat.le_trans (ind_le_one _) (by grind)
      · have := avg_coord_ne (β := GF n) ht (fun r => r * Ctx.horner s.1 p) 0
        refine Rat.le_trans (rat_le_of_eq (avg_congr fun z => ind_congr ?_)) (Rat.le_trans this (by grind))
        rw [GF.add_comm (z.1 * _)]
    · rw [avg_prod, avg_comm]
      refine avg_le fun r => Rat.le_trans ?_ (show 1 / N ≤ _ by grind)
      have := avg_lin_le h0 (r * Ctx.horner (emb64 n s.2) p + 0)
      simpa only [GF.add_assoc] using this
  · rw [avg_add, avg_const]
    have h2 := avg_ind_and_prod_le (avg_root_le (n := n) id (fun _ _ h => h) hp)
      (avg_root_le (emb64 n) (emb64_inj h64) hp)
    have hL : (p.length : Rat) ≤ 2 ^ 13 := by
      have := Rat.natCast_le_natCast.2 hl
      simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using this
    have h3 : (p.length : Rat) / N * (p.length / card (BitVec 64)) ≤ 2 ^ 13 / N * (2 ^ 13 / card (BitVec 64)) :=
      rat_mul_le_mul (div_le_div_right' (Rat.le_of_lt hN) hL) (div_le_div_right' Rat.natCast_nonneg hL)
        (rat_div_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (rat_div_nonneg (by decide) (Rat.le_of_lt hN))
    refine Rat.le_trans (Rat.add_le_add_left.2 (Rat.le_trans h2 h3)) (rat_le_of_eq ?_)
    have e1 : (2 : Rat) ^ n = N := by simp only [N, card_gf, Rat.natCast_pow, Rat.natCast_ofNat]
    have e2 : ((card (BitVec 64) : Nat) : Rat) = 2 ^ 64 := by
      simp only [card_bitVec, Rat.natCast_pow, Rat.natCast_ofNat]
    have hN' : N ≠ 0 := fun e => by rw [e] at hN; exact absurd hN (by decide)
    rw [e1, e2]
    grind
end

theorem bit_of_extract {M n s : Nat} {a b : BitVec M} (h : a.extractLsb' s n = b.extractLsb' s n)
    {i : Nat} (h1 : s ≤ i) (h2 : i < s + n) : a.getLsbD i = b.getLsbD i := by
  have := congrArg (·.getLsbD (i - s)) h
  simpa [show i - s < n by omega, show s + (i - s) = i by omega] using this

namespace Ctx
variable (C : Ctx) [hF : GF.IsField C.P.lam]

theorem voleHash_avg_ch (h64 : 64 ≤ C.P.lam) (x : Vector C.K C.P.ell) (m : Vector C.K 10)
    (hne : (∃ i, ∃ h : i < C.P.ell, x[i] ≠ 0) ∨ (∃ i, ∃ h : i < 10, m[i] ≠ 0)) :
    avg (fun ch : C.Ch1 => ind (∀ j (h : j < 4), (C.voleHash ch x m)[j] = 0))
      ≤ (1 + ((C.P.ell + 6 : Nat) : Rat) ^ 5 / 2 ^ 64) / 2 ^ (4 * C.P.lam) := by
  by_cases hp : ∃ a ∈ C.vh0 x m, a ≠ 0
  · have := vole_tuple h64 hp (fun j => m.getD (6 + j) 0)
    rw [vh0_length] at this
    let e : C.Ch1 → VT C.P.lam := fun ch => (C.chF ch 4, (C.chF ch 5, C.chF ch 0), (C.chF ch 6, C.chF ch 1),
      (C.chF ch 7, C.chF ch 2), (ch.extractLsb' (8 * C.P.lam) 64, C.chF ch 3))
    rw [← avg_inj_card e (by
        simp only [card_prod, card_gf, card_bitVec, ← Nat.pow_add]; congr 1; omega)
      (fun a b h => by
        simp only [e, chF, Prod.mk.injEq, GF.mk.injEq] at h
        obtain ⟨h4, ⟨h5, h0⟩, ⟨h6, h1⟩, ⟨h7, h2⟩, h8, h3⟩ := h
        apply bv_ext; intro i hi
        by_cases c0 : i < 1 * C.P.lam; · exact bit_of_extract h0 (by omega) (by omega)
        by_cases c1 : i < 2 * C.P.lam; · exact bit_of_extract h1 (by omega) (by omega)
        by_cases c2 : i < 3 * C.P.lam; · exact bit_of_extract h2 (by omega) (by omega)
        by_cases c3 : i < 4 * C.P.lam; · exact bit_of_extract h3 (by omega) (by omega)
        by_cases c4 : i < 5 * C.P.lam; · exact bit_of_extract h4 (by omega) (by omega)
        by_cases c5 : i < 6 * C.P.lam; · exact bit_of_extract h5 (by omega) (by omega)
        by_cases c6 : i < 7 * C.P.lam; · exact bit_of_extract h6 (by omega) (by omega)
        by_cases c7 : i < 8 * C.P.lam; · exact bit_of_extract h7 (by omega) (by omega)
        exact bit_of_extract h8 (by omega) (by omega))] at this
    refine Rat.le_trans (avg_mono fun ch => ind_mono fun h => ?_) this
    have h0 := h 0 (by omega); have h1 := h 1 (by omega)
    have h2 := h 2 (by omega); have h3 := h 3 (by omega)
    rw [voleHash_getElem] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · have hz : ∀ a ∈ C.vh0 x m, a = 0 := fun a ha => Classical.byContradiction fun h => hp ⟨a, ha, h⟩
    have hg : ∀ i, i < C.P.ell + 6 → (C.vh0 x m).getD i 0 = 0 := fun i hi => by
      have hi' : i < (C.vh0 x m).length := by rw [vh0_length]; exact hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      exact hz _ (List.getElem_mem hi')
    have : ∀ ch : C.Ch1, ¬ ∀ j (h : j < 4), (C.voleHash ch x m)[j] = 0 := fun ch h => by
      rcases hne with ⟨i, hi, hn⟩ | ⟨i, hi, hn⟩
      · have := hg i (by omega)
        rw [vh0_getD _ _ _ _ (by omega), ite_eq_left hi, vec_getD_eq _ _ hi] at this
        exact hn this
      · by_cases h6 : i < 6
        · have := hg (C.P.ell + i) (by omega)
          rw [vh0_getD _ _ _ _ (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
            vec_getD_eq _ _ hi] at this
          exact hn this
        · have := h (i - 6) (by omega)
          rw [voleHash_getElem, horner_eq, horner_eq, evalHigh_of_all_zero hz, evalHigh_of_all_zero hz,
            show 6 + (i - 6) = i by omega, vec_getD_eq _ _ hi, GF.mul_zero, GF.zero_add, GF.zero_add] at this
          exact hn this
    simp only [fun ch => ind_false (this ch), avg_zero]
    exact rat_div_nonneg (Rat.add_nonneg (by decide) (rat_div_nonneg (Rat.pow_nonneg Rat.natCast_nonneg)
      (Rat.pow_nonneg (by decide)))) (Rat.pow_nonneg (by decide))

theorem voleHash_avg (h64 : 64 ≤ C.P.lam) (x : Vector C.K C.P.ell) (m : Vector C.K 10)
    (hne : (∃ i, ∃ h : i < C.P.ell, x[i] ≠ 0) ∨ (∃ i, ∃ h : i < 10, m[i] ≠ 0)) :
    avg (fun a : C.Ans => ind (∀ j (h : j < 4), (C.voleHash (a.setWidth _) x m)[j] = 0))
      ≤ (1 + ((C.P.ell + 6 : Nat) : Rat) ^ 5 / 2 ^ 64) / 2 ^ (4 * C.P.lam) := by
  have e : ∀ a : C.Ans, (a.setWidth (8 * C.P.lam + 64) : C.Ch1) = a := fun a => BitVec.setWidth_eq a
  simp only [e]
  exact C.voleHash_avg_ch h64 x m hne

theorem zkHash_avg (h64 : 64 ≤ C.P.lam) (e : List C.K) (hlen : e.length ≤ 2 ^ 13) (hne : ∃ t ∈ e, t ≠ 0) :
    avg (fun a : C.Ans => ind (C.zkHash (a.setWidth _) e 0 = 0)) ≤ (1 + 1 / 2 ^ 38) / 2 ^ C.P.lam := by
  have := zk_tuple h64 hne hlen
  let f : C.Ans → ((C.K × BitVec 64) × C.K × C.K) × BitVec (5 * C.P.lam) := fun a =>
    (((C.chF a 2, a.extractLsb' (3 * C.P.lam) 64), C.chF a 0, C.chF a 1),
      a.extractLsb' (3 * C.P.lam + 64) _)
  have hM : C.P.M = 8 * C.P.lam + 64 := rfl
  have key := avg_inj_card f (by
      simp only [card_prod, card_gf, card_bitVec, ← Nat.pow_add]; congr 1; omega)
    (fun a b h => by
      simp only [f, chF, Prod.mk.injEq, GF.mk.injEq] at h
      obtain ⟨⟨⟨h2, h3⟩, h0, h1⟩, h4⟩ := h
      apply bv_ext; intro i hi
      by_cases c0 : i < 1 * C.P.lam; · exact bit_of_extract h0 (by omega) (by omega)
      by_cases c1 : i < 2 * C.P.lam; · exact bit_of_extract h1 (by omega) (by omega)
      by_cases c2 : i < 3 * C.P.lam; · exact bit_of_extract h2 (by omega) (by omega)
      by_cases c3 : i < 3 * C.P.lam + 64; · exact bit_of_extract h3 (by omega) (by omega)
      exact bit_of_extract h4 (by omega) (by omega))
    (fun z => ind (z.1.2.1 * horner z.1.1.1 e + z.1.2.2 * horner (emb64 _ z.1.1.2) e + 0 = 0))
  rw [avg_prod] at key
  simp only [avg_const] at key
  have ex : ∀ (a : C.Ans) s n, s + n ≤ 3 * C.P.lam + 64 →
      (a.setWidth (3 * C.P.lam + 64)).extractLsb' s n = a.extractLsb' s n := fun a s n h => by
    apply bv_ext; intro i hi
    simp [hi, show s + i < 3 * C.P.lam + 64 by omega]
  refine Rat.le_trans (rat_le_of_eq (Eq.trans (avg_congr fun a => ?_) key)) this
  simp only [zkHash_eq, chF, chT, f, emb64]
  rw [ex a _ _ (by omega), ex a _ _ (by omega), ex a _ _ (by omega), ex a _ _ (by omega)]

end Ctx
end Faest

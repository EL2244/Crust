import Refine.Pingo.Proof.Fold.Limbs
/-! # The product with the matrix -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open field ControlFlow Scalar

theorem flat_get {l : List I32} : ∀ {n : ℕ} (M : Fin n → Fin 257 → ℤ), ints l = (List.ofFn fun i => List.ofFn (M i)).flatten →
    l.length = n * 257 ∧ ∀ (i : Fin n) (p : Fin 257), (l[i.val * 257 + p.val]!).val = M i p := by
  intro n M h
  have len : ∀ {n : ℕ} (M : Fin n → Fin 257 → ℤ), (List.ofFn fun i => List.ofFn (M i)).flatten.length = n * 257 := by
    intro n M; simp only [List.length_flatten, List.map_ofFn, Function.comp_def, List.length_ofFn, List.sum_ofFn]; simp
  have get : ∀ {n : ℕ} (M : Fin n → Fin 257 → ℤ) (i : Fin n) (p : Fin 257),
      (List.ofFn fun i => List.ofFn (M i)).flatten[i.val * 257 + p.val]? = some (M i p) := by
    intro n
    induction n with
    | zero => exact fun _ i => i.elim0
    | succ n ih =>
      intro M i p
      rw [List.ofFn_succ, List.flatten_cons]
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [List.getElem?_append_left (by rw [List.length_ofFn]; simp), List.getElem?_ofFn]; simp
      · rw [List.getElem?_append_right (by rw [List.length_ofFn, Fin.val_succ]; omega), List.length_ofFn, Fin.val_succ,
          show (i.val + 1) * 257 + p.val - 257 = i.val * 257 + p.val by omega]
        exact ih (fun j => M j.succ) i p
  have ll : l.length = n * 257 := by rw [← ints_length, h, len]
  refine ⟨ll, fun i p => ?_⟩
  have lt : i.val * 257 + p.val < l.length := by have := i.isLt; have := p.isLt; nlinarith
  have := get M i p
  rw [← h, ints, List.getElem?_map, List.getElem?_eq_getElem lt] at this
  rw [getElem!_pos l _ lt]
  exact Option.some.inj this

theorem turn_spec (k : Slice Fe) (m : Slice I32) {a : Fin 257 → F} {M : Fin 257 → Fin 257 → ℤ} (hk : Holds k.val (List.ofFn a))
    (hm : ints m.val = (List.ofFn fun i => List.ofFn (M i)).flatten) (hb : ∀ i j, |M i j| < 2 ^ 25) :
    relation.turn k m ⦃ r => Holds r.val (List.ofFn fun t => ∑ i, (M i t : F) * a i) ⦄ := by
  unfold relation.turn
  have n : params.DIM.val = 257 := by simp [params.DIM]
  have lk : k.val.length = 257 := by rw [hk.length, List.length_ofFn]
  obtain ⟨lm, em⟩ := flat_get M hm
  let E (i p : ℕ) : ℤ := (m.val[i * 257 + p]!).val
  have bE : ∀ i < 257, ∀ p < 257, |E i p| < 2 ^ 25 := fun i hi p hp => by rw [show E i p = _ from em ⟨i, hi⟩ ⟨p, hp⟩]; exact hb ..
  have := @usize_big
  refine spec_bind (Pₘ := fun s => ∀ l < 9, ∀ p < 257, at2 s l p = ∑ i ∈ Finset.range 257, limbOf (whole k.val[i]!) l * E i p) ?_ fun s hs => ?_
  · unfold relation.turn_loop0
    refine index_loop _ (fun j (s : Sums) => ∀ l < 9, ∀ p < 257, at2 s l p = ∑ i ∈ Finset.range j, limbOf (whole k.val[i]!) l * E i p ∧
      |at2 s l p| ≤ j * 2 ^ 54) _ _ _ _ (by simp) (fun l hl p _ => ?_) ?_ ?_
    · rw [at2, Array.repeat_val, getElem!_pos (List.replicate _ _) _ (by simpa), List.getElem_replicate, zeros64]; simp
    · intro i it it' s hi e hs
      rw [n] at hi
      simp only [relation.turn_loop0.body, e, bind_tc_ok]
      step as ⟨f, hf⟩
      step as ⟨w, hw⟩
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      rw [n] at h1 h3
      step as ⟨row, hr, lr⟩
      have er : ∀ p < 257, (row.val[p]!).val = E i.val p := fun p hp => by
        rw [hr, List.getElem!_slice _ _ _ _ (by omega), h1]
      step with limbs_add s w row (by omega) (fun p hp => er p hp ▸ bE _ hi p hp)
        (fun l hl p hp => (hs l hl p hp).2.trans (by omega)) as ⟨s1, hs1⟩
      refine ⟨_, rfl, fun l hl p hp => ?_⟩
      have b1 : |(limbOf (whole w) l : ℤ) * E i.val p| ≤ 2 ^ 54 := by
        have : limbOf (whole w) l < 2 ^ 29 := Nat.mod_lt _ (by norm_num)
        have := mul_le_mul (show |(limbOf (whole w) l : ℤ)| ≤ 2 ^ 29 by rw [Nat.abs_cast]; omega) (bE _ hi p hp).le (abs_nonneg _) (by norm_num)
        rw [abs_mul]; omega
      have b2 := abs_add_le (at2 s l p) (limbOf (whole w) l * E i.val p)
      have b3 := (hs l hl p hp).2
      rw [hs1 l hl p hp, er p hp]
      refine ⟨by rw [Finset.sum_range_succ, (hs l hl p hp).1, hw, hf, getElem!_pos k.val], by push_cast; omega⟩
    · intro it it' s e hs
      simp only [relation.turn_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun l hl p hp => n ▸ (hs l hl p hp).1⟩
  have goal : ∀ p (hp : p < 257), ((∑ l ∈ Finset.range 9, at2 s l p * 2 ^ (29 * l) : ℤ) : F) = ∑ i, (M i ⟨p, hp⟩ : F) * a i := by
    intro p hp
    rw [Finset.sum_congr rfl fun l hl => by rw [hs l (Finset.mem_range.1 hl) p hp, Finset.sum_mul], Finset.sum_comm,
      ← Fin.sum_univ_eq_sum_range (fun i => ∑ l ∈ Finset.range 9, (limbOf (whole k.val[i]!) l : ℤ) * E i p * 2 ^ (29 * l)), Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hk.upto.2 i (by rw [List.length_ofFn]; exact i.isLt)).2
    dsimp only at this
    rw [getElem!_pos (List.ofFn a) _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn] at this
    rw [← em i ⟨p, hp⟩, ← this, fe, ← limbs_sum _ (Fd.whole_lt k.val[i.val]!)]
    push_cast
    rw [Finset.mul_sum, limbs_sum _ (Fd.whole_lt k.val[i.val]!)]
    exact Finset.sum_congr rfl fun l _ => by simp only [E]; ring
  obtain ⟨G, hG⟩ : ∃ G : List F, G = List.ofFn fun t => ∑ i, (M i t : F) * a i := ⟨_, rfl⟩
  have lG : G.length = 257 := by rw [hG, List.length_ofFn]
  rw [← hG]
  refine spec_bind (Pₘ := fun r => Holds r.val G) ?_ fun r hr => ?_
  · unfold relation.turn_loop1
    refine index_loop _ (fun j (r : alloc.vec.Vec Fe) => Holds r.val (G.take j)) _ _ _ _ (by simp) (by simp [Holds]) ?_ ?_
    · intro p it it' r hp e hr
      rw [n] at hp
      have lr : r.val.length = p.val := by rw [hr.length]; simp; omega
      simp only [relation.turn_loop1.body, e, bind_tc_ok]
      step with carry_spec s p hp as ⟨w, c, hc, hw⟩
      step as ⟨f, hf⟩
      have := abs_lt.1 hc
      step as ⟨c1, hc1⟩
      step as ⟨f1, hf1⟩
      step with add_is hf hf1 as ⟨f2, hf2⟩
      step as ⟨r1, hr1⟩
      step
      refine ⟨_, rfl, ?_⟩
      rw [hr1, List.take_succ_eq_append_getElem (by omega)]
      refine hr.snoc (hf2.congr ?_)
      simp only [hG, List.getElem_ofFn]
      rw [← goal p.val hp, ← hw, Fd.digits_eq, w.property, hc1, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_two]
      rw [show (2 : F) ^ 261 = 2 ^ 256 * 2 ^ 5 from pow_add 2 256 5, Fd.two256]
      norm_num
    · intro it it' r e hr
      simp only [relation.turn_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [n, ← lG, List.take_length] at hr⟩
  · obtain ⟨y, hy⟩ := Mldsa.array_zeroize_returns (Array.Insts.ZeroizeZeroize 257#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      (fun x => Mldsa.array_zeroize_returns _ (fun _ => ⟨_, rfl⟩) x) s
    simpa [hy] using hr

end Refine.Pingo

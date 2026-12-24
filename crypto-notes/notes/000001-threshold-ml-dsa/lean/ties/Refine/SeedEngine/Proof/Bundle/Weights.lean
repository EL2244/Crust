import Refine.SeedEngine.Proof.Keys.Keyed
import Refine.SeedEngine.Proof.Bundle.Code
import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Proof.Images
/-! # The weights of slots and covers -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof
open Finset
theorem prod_erase_succ {M : Type} [CommMonoid M] (f : ℕ → M) (s k : ℕ) :
    ∏ u ∈ (range (k + 1)).erase s, f u = (∏ u ∈ (range k).erase s, f u) * if k ≠ s then f k else 1 := by
  rw [← filter_ne', ← filter_ne', prod_filter, prod_filter, prod_range_succ]
theorem prod_outside_succ {M : Type} [CommMonoid M] (f : ℕ → M) (B k : ℕ) (hk : k < 32) :
    ∏ u ∈ range (k + 1) \ members B, f u = (∏ u ∈ range k \ members B, f u) * if B.testBit k then 1 else f k := by
  rw [sdiff_eq_filter, sdiff_eq_filter, prod_filter, prod_filter, prod_range_succ]
  cases h : B.testBit k <;> simp [mem_members, hk, h]
theorem zero_bit {ty} {U i b : UScalar ty} {k : ℕ} (ei : i.val = U.val >>> k) (eb : b.val = i.val &&& 1) : b.val = 0 ↔ ¬ U.val.testBit k := by
  rw [eb, ei, Nat.testBit, Nat.and_comm]
  simp [Nat.one_and_eq_mod_two]

theorem indicator_spec {y : K} (t : keys.Terms) (s : Usize) (x : U8) (h : Valid t) (hs : s.val < t.slots.val) (hx : IsE (degreeOf t) x y) :
    bundle.indicator t s x ⦃ r => IsE (degreeOf t) r (indicator t.slots.val (slotE t) s.val y) ⦄ := by
  unfold bundle.indicator
  refine spec_bind (small_spec t h) fun e he => ?_
  unfold bundle.indicator_loop
  refine index_loop _ (fun k (o : U8) => IsE (degreeOf t) o (∏ u ∈ (range k).erase s.val, (y - slotE t u) * Ring.inverse (slotE t s.val - slotE t u)))
    _ _ _ _ (by simp) (by simpa using isE_one he.1) ?_ ?_
  · intro u it it' o hu n ho
    simp only [bundle.indicator_loop.body, n, bind_tc_ok]
    show (if _ then _ else _) ⦃ _ ⦄
    split
    · have ne : u.val ≠ s.val := by scalar_tac
      refine spec_bind (slot_spec t u h hu) fun a ha => ?_
      simp only [lift, bind_tc_ok]
      refine spec_bind (slot_spec t s h hs) fun b hb => spec_bind (slot_spec t u h hu) fun c hc => ?_
      refine spec_bind (inverseE_spec e _ he (hb.xor hc)) fun d hd => spec_bind (mulE_spec e _ _ he (hx.xor ha) hd) fun f hf => ?_
      refine spec_bind (mulE_spec e _ _ he ho hf) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [prod_erase_succ, if_pos ne, CharTwo.sub_eq_add y, CharTwo.sub_eq_add (slotE t s.val)]
    · have ne : ¬ u.val ≠ s.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by rwa [prod_erase_succ, if_neg ne, mul_one]⟩
  · intro it it' o n ho
    simp only [bundle.indicator_loop.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩

theorem cast_point {j : Usize} (hj : j.val < 32) : (UScalar.cast .U8 j).val = j.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
theorem points_fit {t : keys.Terms} (h : Valid t) : t.n.val < 2 ^ degreeOf t := by
  have := (degree_of h).2
  have := h.2.2.2.2.1
  omega
theorem word_spec (t : keys.Terms) (crew : U32) (j : Usize) (h : Valid t) (hj : j.val < t.n.val) :
    bundle.word t crew j ⦃ r => IsE (degreeOf t) r (coverWord t.n.val t.slots.val (pointE (degreeOf t)) (slotE t) crew.val j.val) ⦄ := by
  have hn : t.n.val ≤ 31 := h.2.2.1
  unfold bundle.word
  refine spec_bind (small_spec t h) fun e he => ?_
  simp only [lift, bind_tc_ok]
  have cj := cast_point (j := j) (by omega)
  step as ⟨x, ex⟩
  have hx : IsE (degreeOf t) x (pointE (degreeOf t) j.val) := isE_point (points_fit h) hj (by omega)
  refine spec_bind (Pₘ := fun o => IsE (degreeOf t) o (∏ s ∈ range t.slots.val, (pointE (degreeOf t) j.val - slotE t s))) ?_ fun o0 h0 => ?_
  · unfold bundle.word_loop0
    refine index_loop _ (fun k (o : U8) => IsE (degreeOf t) o (∏ s ∈ range k, (pointE (degreeOf t) j.val - slotE t s)))
      _ _ _ _ (by simp) (by simpa using isE_one he.1) ?_ ?_
    · intro u it it' o hu n ho
      simp only [bundle.word_loop0.body, n, bind_tc_ok, prod_range_succ]
      refine spec_bind (slot_spec t u h hu) fun a ha => ?_
      simp only [lift, bind_tc_ok]
      refine spec_bind (mulE_spec e _ _ he ho (hx.xor ha)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [CharTwo.sub_eq_add]
    · intro it it' o n ho
      simp only [bundle.word_loop0.body, n, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ho⟩
  · unfold bundle.word_loop1
    refine index_loop _ (fun k (o : U8) => IsE (degreeOf t) o ((∏ s ∈ range t.slots.val, (pointE (degreeOf t) j.val - slotE t s)) *
      ∏ l ∈ range k \ members crew.val, (pointE (degreeOf t) j.val - pointE (degreeOf t) l))) _ _ _ _ (by simp) (by simpa using h0) ?_ ?_
    · intro l it it' o hl n ho
      simp only [bundle.word_loop1.body, n, bind_tc_ok, prod_outside_succ _ _ _ (show l.val < 32 by omega)]
      step as ⟨i, ei⟩
      step as ⟨b, eb⟩
      have hb := zero_bit ei (eb.trans (UScalar.val_and ..))
      split
      · have c : ¬ crew.val.testBit l.val := hb.1 (by scalar_tac)
        simp only [lift, bind_tc_ok]
        have cl := cast_point (j := l) (by omega)
        step as ⟨z, ez⟩
        have hz : IsE (degreeOf t) z (pointE (degreeOf t) l.val) := isE_point (points_fit h) hl (by omega)
        refine spec_bind (mulE_spec e _ _ he ho (hx.xor hz)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rwa [if_neg c, ← mul_assoc, CharTwo.sub_eq_add (pointE _ j.val) (pointE _ l.val)]
      · have c : crew.val.testBit l.val := by by_contra c; have := hb.2 c; scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, by rwa [if_pos c, mul_one]⟩
    · intro it it' o n ho
      simp only [bundle.word_loop1.body, n, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ho⟩

theorem slotE_eq (t : keys.Terms) (s : ℕ) : slotE t s = inE (degreeOf t) (if s = 0 then 0 else t.n.val + s) := by
  unfold slotE; split <;> simp [inE]
theorem range_eq_map {n : ℕ} : range n = (univ : Finset (Fin n)).map Fin.valEmbedding := by
  rw [Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
theorem slotsJoined_holds : SlotsJoined := by
  intro t h
  obtain ⟨hd, hb⟩ := degree_of h
  have hn := points_fit h
  obtain ⟨h1, h2, h3, -, h5, h6, -⟩ := h
  have hq : 100 < q := by norm_num
  have unit : ∀ a b, a < 2 ^ degreeOf t → b < 2 ^ degreeOf t → a ≠ b → IsUnit (inE (degreeOf t) a - inE (degreeOf t) b) :=
    fun a b ha hb ne => Rings.isUnit_K (sub_ne_zero.2 fun e => ne (inE_inj hd ha hb e))
  refine ⟨?_, ?_, fun n p => ?_, fun R _ π S x a hx ha => ⟨fun s z => ?_, fun B j => ?_⟩⟩
  · obtain ⟨π, hπ⟩ := (joined_holds t.n.val (by omega)).1 _ hd hn
    refine ⟨π, ⟨fun s => slotE t s, fun s j => ?_, fun s u ne => ?_⟩, hπ, fun _ => rfl⟩
    · rw [hπ, slotE_eq, pointE]
      exact unit _ _ (by split <;> omega) (by omega) (by split <;> omega)
    · rw [slotE_eq, slotE_eq]
      have := Fin.val_ne_of_ne ne
      exact unit _ _ (by split <;> omega) (by split <;> omega) (by split <;> split <;> omega)
  · obtain ⟨π, hπ⟩ := (joined_holds t.n.val (by omega)).2.1
    refine ⟨π, ⟨fun s => slotQ s, fun s j => ?_, fun s u ne => ?_⟩, hπ, fun _ => rfl⟩
    · have := Rings.isUnit_sub_q (a := 0) (b := s.val + (j.val + 1)) (by omega) (by omega) (by omega)
      rw [hπ, slotQ, pointQ]
      convert this using 1
      push_cast; ring
    · have := Rings.isUnit_sub_q (a := u.val) (b := s.val) (by omega) (by omega) (Fin.val_ne_of_ne ne).symm
      rw [slotQ, slotQ]
      convert this using 1
      ring
  · have e : ∀ s, slotZ t n s = digits (zetaL (degreeOf t) n) (if s = 0 then 0 else t.n.val + s) := fun s => by unfold slotZ; split <;> simp
    refine ⟨⟨fun j => pointZ (degreeOf t) n j, fun j l ne => ?_⟩, ⟨fun s => slotZ t n s, fun s j => ?_, fun s u ne => ?_⟩, fun _ => rfl, fun _ => rfl⟩
    · have := Fin.val_ne_of_ne ne
      exact unit_digitsZ hd p (by omega) (by omega) (by omega)
    · rw [e]
      exact unit_digitsZ hd p (by split <;> omega) (by omega) (by split <;> omega)
    · rw [e, e]
      have := Fin.val_ne_of_ne ne
      exact unit_digitsZ hd p (by split <;> omega) (by split <;> omega) (by split <;> split <;> omega)
  · rw [indicator, Slots.basis, range_eq_map, ← Fin.valEmbedding_apply, ← map_erase, prod_map]
    simp only [ha, Fin.valEmbedding_apply]
    congr!
  · rw [coverWord, Slots.word, ← Fin.prod_univ_eq_prod_range (fun s => x j - a s),
      show range t.n.val \ members B = (univ \ among t.n.val B).map Fin.valEmbedding from ?_, prod_map]
    · simp only [ha, hx, Fin.valEmbedding_apply]
      congr!
    · ext l
      simp only [mem_sdiff, mem_range, mem_members, mem_map, among, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
      exact ⟨fun ⟨u, v⟩ => ⟨⟨l, u⟩, fun c => v ⟨by omega, c⟩, rfl⟩, fun ⟨i, u, v⟩ => v ▸ ⟨i.2, fun c => u c.2⟩⟩

end Refine.SeedEngine.Batch.Proof

import Refine.Pingo.Proof.Steering.Cost
/-! # The cost of a choice, with the early stop -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Common (Bytes Dig Fq)
open Refine.Mldsa (Gives read)
open _root_.JointTest (Rules Chal Fit polyMul conjugate)
namespace Ch

open Finset
variable {N : Fin 6 ↪ Place6} {lo t : Common.Vec 6 ℤ}
/-- The move by the first n of the six places. -/
def moveTo (N : Fin 6 ↪ Place6) (lo : Common.Vec 6 ℤ) (j n : ℕ) (i : Place6) : ℤ :=
  if ∃ m : Fin 6, m.val < n ∧ N m = i ∧ j.testBit m then (if 0 ≤ lo i then 1 else -1) else 0
theorem moveTo_six (j) (i : Place6) : moveTo N lo j 6 i = moveOf N lo j i := by
  unfold moveTo moveOf; exact if_congr (exists_congr fun m => and_iff_right m.2) rfl rfl
theorem moveTo_other (j) (n : Fin 6) (i : Place6) (h : ¬ (N n = i ∧ j.testBit n)) : moveTo N lo j (n + 1) i = moveTo N lo j n i := by
  refine if_congr (exists_congr fun m => ⟨fun ⟨a, b⟩ => ⟨?_, b⟩, fun ⟨a, b⟩ => ⟨by omega, b⟩⟩) rfl rfl
  by_contra c
  obtain rfl : m = n := Fin.ext (by omega)
  exact h b
theorem moveTo_fresh (j) (n : Fin 6) : moveTo N lo j n (N n) = 0 :=
  if_neg fun ⟨m, a, b, _⟩ => by have := N.injective b; subst this; omega
theorem moveTo_new (j : ℕ) (n : Fin 6) (h : j.testBit n) : moveTo N lo j (n + 1) (N n) = if 0 ≤ lo (N n) then 1 else -1 :=
  if_pos ⟨n, by omega, rfl, h⟩
theorem bit_spec (c n : Usize) (hn : n.val < 6) : (c >>> n : Result Usize) ⦃ r => (r &&& 1#usize = 1#usize) ↔ c.val.testBit n.val ⦄ := by
  have : n.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨r, hr⟩
  rw [UScalar.eq_equiv, Scalar.and_low (k := 1) rfl, hr, Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]; simp
def place (k i : ℕ) (h : k < 6 ∧ i < 256) : Place6 := ⟨k * 256 + i, by omega⟩
theorem row_place (v : Common.Vec 6 ℤ) (k i h) : row v k i = v (place k i h) := dif_pos _

theorem moved_spec (r : Std.Array I32 256#usize) (near : Near) (hN : NearIs near N) (k c : Usize) (hk : k.val < 6) (hb : ∀ x, |lo x| ≤ 2 ^ 19)
    (hr : ∀ i < 256, (r.val[i]!).val = row lo k.val i) :
    steer.moved_row r near k c ⦃ m => ∀ i < 256, (m.val[i]!).val = row (fun x => lo x - 523776 * moveOf N lo c.val x) k.val i ⦄ := by
  unfold steer.moved_row steer.moved_row_loop
  refine index_loop _ (fun n (m : Std.Array I32 256#usize) => ∀ i < 256,
    (m.val[i]!).val = row (fun x => lo x - 523776 * moveTo N lo c.val n x) k.val i) _ _ _ _ (by simp)
    (fun i hi => by rw [hr i hi, row_place _ _ _ ⟨hk, hi⟩, row_place _ _ _ ⟨hk, hi⟩]; simp [moveTo]) ?_ ?_
  · intro n it it' m hn e hm
    have hn : n.val < 6 := hn
    obtain ⟨a1, a2⟩ := hN ⟨n.val, hn⟩
    dsimp only at a1 a2
    have bx := (N ⟨n.val, hn⟩).2
    have same (h : ∀ i (hi : i < 256), ¬ (N ⟨n.val, hn⟩ = place k.val i ⟨hk, hi⟩ ∧ c.val.testBit n.val)) : ∀ i < 256,
        (m.val[i]!).val = row (fun x => lo x - 523776 * moveTo N lo c.val (n.val + 1) x) k.val i := fun i hi => by
      rw [hm i hi, row_place _ _ _ ⟨hk, hi⟩, row_place _ _ _ ⟨hk, hi⟩, moveTo_other c.val ⟨n.val, hn⟩ _ (h i hi)]
    simp only [steer.moved_row_loop.body, e, bind_tc_ok, lift, gamma_eq]
    refine spec_bind (Mldsa.read_spec near n hn) ?_
    rintro ⟨x1, rw', x3⟩ e1
    refine spec_bind (Mldsa.read_spec near n hn) ?_
    rintro ⟨y1, y2, i⟩ e2
    rw [← e1] at a1; rw [← e2] at a2
    dsimp only [uncurry_apply_pair] at a1 a2 ⊢
    split
    · rename_i c1
      subst c1
      step with bit_spec c n hn as ⟨i1, b1⟩
      split
      · rename_i c2
        have tb := b1.1 c2
        have il : i.val < 256 := by omega
        have pe : N ⟨n.val, hn⟩ = place rw'.val i.val ⟨hk, il⟩ := Fin.ext (by simp only [place]; omega)
        have v0 : (m.val[i.val]!).val = lo (N ⟨n.val, hn⟩) := by
          rw [hm _ il, row_place _ _ _ ⟨hk, il⟩, ← pe, moveTo_fresh c.val ⟨n.val, hn⟩]; simp
        step with Mldsa.read_spec m i il as ⟨i3, e3⟩
        rw [← e3] at v0
        have g := gamma32
        have two : (if i3 ≥ 0#i32 then 2#i32 * IScalar.cast .I32 261888#i64 else (-2)#i32 * IScalar.cast .I32 261888#i64 : Result I32) ⦃ y =>
            y.val = 523776 * if 0 ≤ lo (N ⟨n.val, hn⟩) then 1 else -1 ⦄ := by
          rw [← v0]
          split
          · step as ⟨y, hy⟩; rw [hy, g, if_pos ‹_›]; rfl
          · step as ⟨y, hy⟩; rw [hy, g, if_neg ‹_›]; rfl
        step with two as ⟨i4, e4⟩
        step with Mldsa.read_spec m i il as ⟨i5, e5⟩
        obtain rfl : i5 = i3 := e5.trans e3.symm
        have b := abs_le.1 (hb (N ⟨n.val, hn⟩))
        have b4 : -523776 ≤ i4.val ∧ i4.val ≤ 523776 := by rw [e4]; split_ifs <;> simp
        step as ⟨i6, e6⟩
        step as ⟨a, ea⟩
        refine ⟨_, rfl, fun j hj => ?_⟩
        rw [ea, Mldsa.set_get _ _ _ _ il]
        split_ifs with c3
        · subst c3
          rw [e6, v0, e4, row_place _ _ _ ⟨hk, il⟩, ← pe, moveTo_new c.val ⟨n.val, hn⟩ tb]
        · rw [hm j hj, row_place _ _ _ ⟨hk, hj⟩, row_place _ _ _ ⟨hk, hj⟩, moveTo_other c.val ⟨n.val, hn⟩ _ fun h => c3 ?_]
          have := congrArg Fin.val (pe.symm.trans h.1); simp only [place] at this; omega
      · rename_i c2
        exact (spec_ok _).2 ⟨_, rfl, same fun i hi h => c2 (b1.2 h.2)⟩
    · rename_i c1
      refine (spec_ok _).2 ⟨_, rfl, same fun i hi h => c1 ?_⟩
      have := congrArg Fin.val h.1; simp only [place] at this; scalar_tac
  · intro it it' m e hm
    simp only [steer.moved_row_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun i hi => by rw [hm i hi]; simp only [show (6#usize).val = 6 from rfl, moveTo_six]⟩

/-- The cost of choice j with the challenge c. -/
def total (dev : ℕ) (N : Fin 6 ↪ Place6) (lo t : Common.Vec 6 ℤ) (j : ℕ) (c : Chal) : ℤ :=
  ∑ x, costOf ((dev : ℤ) * 24 / 10) (lo x - 523776 * moveOf N lo j x + Common.scale c t x)
theorem sum_rows (f : Common.Vec 6 ℤ) : ∑ x, f x = ∑ k ∈ range 6, ∑ i ∈ range 256, row f k i := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_range]
  exact sum_congr rfl fun i _ => by rw [row_place _ _ _ ⟨k.2, i.2⟩]; exact congrArg f (Fin.ext (by show i.val + 256 * k.val = k.val * 256 + i.val; omega))
theorem scale_terms (c : Chal) (hc : ∀ k, |c k| ≤ 1) (k i : ℕ) (h : k < 6 ∧ i < 256) :
    ((placesTo c 256).map fun q => ext (row t k) (q + i)).sum = Common.scale c t (place k i h) := by
  rw [sum_places c hc _ i h.2 256 le_rfl]
  have d : (place k i h).divNat = ⟨k, h.1⟩ := Fin.ext (by simp [place, Fin.divNat]; omega)
  have m : (place k i h).modNat = ⟨i, h.2⟩ := Fin.ext (by simp [place, Fin.modNat]; omega)
  have := product_terms c (fun e => t (finProdFinEquiv (⟨k, h.1⟩, e))) ⟨i, h.2⟩
  simp only [Common.scale, Common.ringMul, d, m, Int.cast_id]
  rw [this]
  refine sum_congr rfl fun j hj => congrArg _ ?_
  have q (n : ℕ) (hn : n < 256) : row t k n = at' (fun e => t (finProdFinEquiv (⟨k, h.1⟩, e))) n := by
    rw [row_place _ _ _ ⟨h.1, hn⟩, at', dif_pos hn]; exact congrArg t (Fin.ext (by show k * 256 + n = n + 256 * k; omega))
  have := mem_range.1 hj
  unfold turn; split_ifs <;> rw [q _ (by omega)]

theorem cost_spec {T : steer.Table} {dev : ℕ} (hT : LowRows T t dev) (hd : dev ≤ 50000) (ht : ∀ x, |t x| ≤ 2 ^ 12) (low) (hl : LowIs low lo) (hb : ∀ x, |lo x| ≤ 2 ^ 19)
    (near : Near) (hN : NearIs near N) (j : Usize) (c : Chal) (hc : ∀ k, |c k| ≤ 1) (p : Slice Usize) (hp : nats p.val = placesTo c 256) (best : I64) :
    steer.cost T low near j p best ⦃ r => (r.val < best.val ↔ total dev N lo t j.val c < best.val) ∧
      (r.val < best.val → r.val = total dev N lo t j.val c) ⦄ := by
  obtain ⟨t1, t2, t3⟩ := hT
  have r0 : 0 ≤ T.reach.val ∧ T.reach.val ≤ 120000 := by rw [t2]; omega
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, g = fun k => ∑ i ∈ range 256,
    row (fun x => costOf T.reach.val (lo x - 523776 * moveOf N lo j.val x + Common.scale c t x)) k i := ⟨_, rfl⟩
  have tot : total dev N lo t j.val c = ∑ k ∈ range 6, g k := by rw [total, ← t2, sum_rows, hg]
  have gb (k : ℕ) : 0 ≤ g k ∧ g k ≤ 2 ^ 43 := by
    have (i : ℕ) : 0 ≤ row (fun x => costOf T.reach.val (lo x - 523776 * moveOf N lo j.val x + Common.scale c t x)) k i ∧
        row (fun x => costOf T.reach.val (lo x - 523776 * moveOf N lo j.val x + Common.scale c t x)) k i ≤ 2 ^ 35 := by
      unfold row; split_ifs; exacts [costOf_range r0.1 r0.2 _, by simp]
    rw [hg]
    exact ⟨sum_nonneg fun i _ => (this i).1, (sum_le_card_nsmul _ _ _ fun i _ => (this i).2).trans (by simp)⟩
  have mono (k : ℕ) (hk : k ≤ 6) : ∑ n ∈ range k, g n ≤ ∑ n ∈ range 6, g n :=
    sum_le_sum_of_subset_of_nonneg (range_mono hk) fun n _ _ => (gb n).1
  unfold steer.cost steer.cost_loop
  refine loop.spec_decr_nat (fun x : I64 × Usize => 6 - x.2.val) (fun x => x.2.val ≤ 6 ∧ x.1.val = ∑ n ∈ range x.2.val, g n) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨s, k⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [steer.cost_loop.body, k_eq, bind_tc_ok]
  split
  · rename_i c1
    have hk : k.val < 6 := by scalar_tac
    split
    · step with Mldsa.read_spec low k hk as ⟨a, ea⟩
      step with moved_spec (lo := lo) a near hN k j hk hb (fun i hi => by
        have := hl (place k.val i ⟨hk, hi⟩)
        rw [row_place _ _ _ ⟨hk, hi⟩, ← this, ea]; simp only [place]
        rw [show (k.val * 256 + i) / 256 = k.val by omega, show (k.val * 256 + i) % 256 = i by omega]) as ⟨m, hm⟩
      step with hints_spec T r0.1 r0.2 (row t k.val) k (by rw [t1]; exact hk) (fun n => by unfold row; split_ifs; exacts [ht _, by simp]) (t3 _ hk) p _ hp
        (places_le c 256) (fun q hq => (place_range le_rfl hq).2) m _ (fun i hi => ⟨hm i hi, by
          rw [row_place _ _ _ ⟨hk, hi⟩]
          have := abs_le.1 (hb (place k.val i ⟨hk, hi⟩))
          rw [abs_le]; unfold moveOf; split_ifs <;> omega⟩) as ⟨y, hy⟩
      have vy : y.val = g k.val := by
        rw [hy, hg]
        exact sum_congr rfl fun i hi => by
          have := mem_range.1 hi
          rw [row_place _ _ _ ⟨hk, this⟩, row_place _ _ _ ⟨hk, this⟩, scale_terms c hc _ _ ⟨hk, this⟩]
      have sb : 0 ≤ s.val ∧ s.val ≤ 6 * 2 ^ 43 := by
        rw [h2]; exact ⟨sum_nonneg fun n _ => (gb n).1, (sum_le_card_nsmul _ _ _ fun n _ => (gb n).2).trans (by simp; omega)⟩
      have := gb k.val
      step as ⟨s', es⟩; step as ⟨k', ek⟩
      exact ⟨by omega, by rw [es, ek, sum_range_succ, h2, vy], by omega⟩
    · rename_i c2
      have := mono k.val h1
      have c2 : best.val ≤ s.val := by scalar_tac
      exact (spec_ok _).2 ⟨by rw [tot]; omega, by omega⟩
  · rename_i c1
    have : k.val = 6 := by scalar_tac
    rw [this, ← tot] at h2
    exact (spec_ok _).2 ⟨by rw [h2], fun _ => h2⟩

end Ch

end Refine.Pingo

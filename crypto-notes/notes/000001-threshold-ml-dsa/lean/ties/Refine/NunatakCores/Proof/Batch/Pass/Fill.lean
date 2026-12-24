import Refine.NunatakCores.Proof.Batch.Base
import Refine.SeedEngine.Proof.Digits
/-! # Points by place, from those of the slots -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)

/-- The lanes k with D k hold the points v, and the others hold zeros. -/
def Filled (m a : ℕ) (v : List K) (D : ℕ → Prop) (z : List U64) : Prop := z.length = m * a ∧ ∀ k < 64 * a,
  (D k → ∑ c ∈ Finset.range m, bitK (plane z a c k) * zeta m ^ c = v[k]!) ∧ (¬ D k → ∀ c < m, plane z a c k = false)
theorem Filled.zero (m a : ℕ) (v : List K) {z : List U64} (h : z = List.replicate (m * a) 0#u64) : Filled m a v (fun _ => False) z := by
  subst h
  refine ⟨by simp, fun k _ => ⟨False.elim, fun _ c _ => ?_⟩⟩
  rw [plane, SeedEngine.Proof.bit_eq]
  by_cases h : (64 * (c * a) + k) / 64 < m * a
  · rw [getElem!_pos _ _ (by simpa using h)]; simp
  · rw [getElem!_neg _ _ (by simpa using h)]; exact Nat.zero_testBit _
theorem Filled.congr {m a v D D' z} (h : Filled m a v D z) (e : ∀ k < 64 * a, D k ↔ D' k) : Filled m a v D' z :=
  ⟨h.1, fun k hk => by rw [← e k hk]; exact h.2 k hk⟩
theorem Filled.planes {m a v D z} (h : Filled m a v D z) (hv : v.length = 64 * a) (e : ∀ k < 64 * a, D k) : Planes m m v.length z v := by
  have w : (v.length + 63) / 64 = a := by omega
  refine ⟨by rw [w]; exact h.1, fun c _ i h1 h2 => by omega, List.ext_getElem (by simp) fun i h1 _ => ?_⟩
  rw [List.getElem_map, List.getElem_range, w, ← getElem!_pos v i h1, ← (h.2 i (by omega)).1 (e i (by omega))]
  rfl
theorem _root_.Refine.SeedEngine.Batch.Planes.at {m n : ℕ} {z : List U64} {y : List K} (h : Planes m m n z y) {i : ℕ} (hi : i < n) :
    ∑ c ∈ Finset.range m, bitK (plane z ((n + 63) / 64) c i) * zeta m ^ c = y[i]! := by
  rw [h.2.2, getElem!_pos _ i (by simpa using hi), List.getElem_map, List.getElem_range]; rfl

/-- The lanes of one slot in item number t. -/
theorem fill_slot (W : Words64) {p : Profile} (hp : Row p) {n s a t total : ℕ} (hn : Sized p n) (hs : s < p.slots.val) {v y : List K} {D : ℕ → Prop}
    (z part : Slice U64) (j i m : Usize) (u : alloc.vec.Vec (Usize × Usize)) (hm : m.val = deg p) (hu : pairs u = runs p n s)
    (hz : Filled m.val a v D z.val) (hy : Planes m.val m.val total part.val y) (ha : a ≤ 24) (ht : total < 2 ^ 24) (hj : j.val = t * n)
    (hb : (t + 1) * n ≤ 64 * a) (hi : i.val + (inSlot p n s).length ≤ total) (hD : ∀ l ∈ inSlot p n s, ¬ D (j.val + l))
    (hv : ∀ l ∈ inSlot p n s, v[j.val + l]! = y[i.val + (inSlot p n s).idxOf l]!) :
    values.scatter_bits z j part i m u ⦃ r => Filled m.val a v (fun k => D k ∨ j.val ≤ k ∧ k - j.val ∈ inSlot p n s) r.val ⦄ := by
  have d : 2 ≤ m.val ∧ m.val ≤ 8 := by have := hp.degree.1; rw [hm]; unfold Degree at this; omega
  have e := hp.spread_runs hn hs
  have within := hp.within hn hs
  have b1 : m.val * ((total + 63) / 64) < 2 ^ 32 := by nlinarith [show (total + 63) / 64 < 2 ^ 24 by omega]
  have b2 : m.val * a < 2 ^ 32 := by nlinarith
  refine spec_mono (scatter_bits_spec W ((total + 63) / 64) a z j part i m u (by omega) hy.1 hz.1 b1 b2 (by rw [hu, e]; omega)
    (fun x hx => by have := within x (hu ▸ hx); nlinarith) (by rw [hu, e]; exact inSlot_nodup ..) fun c hc l hl => ?_) fun r ⟨h1, h2⟩ => ?_
  · rw [hu, e] at hl
    have := (mem_inSlot.1 hl).1
    exact (hz.2 _ (by nlinarith)).2 (hD l hl) c hc
  · rw [hu, e] at h2
    refine ⟨h1.trans hz.1, fun k hk => ?_⟩
    by_cases c : j.val ≤ k ∧ k - j.val ∈ inSlot p n s
    · refine ⟨fun _ => ?_, fun h => (h (.inr c)).elim⟩
      have idx := List.idxOf_lt_length_of_mem c.2
      rw [Finset.sum_congr rfl fun x hx => by rw [h2 x (Finset.mem_range.1 hx) k hk, if_pos c], hy.at (by omega), ← hv _ c.2]
      congr 1; omega
    · refine ⟨fun h => ?_, fun h x hx => ?_⟩
      · rw [Finset.sum_congr rfl fun x hx => by rw [h2 x (Finset.mem_range.1 hx) k hk, if_neg c]]
        exact (hz.2 k hk).1 (h.resolve_right c)
      · rw [h2 x hx k hk, if_neg c]; exact (hz.2 k hk).2 (fun g => h (.inl g)) x hx

/-- What byPlaces reads and gives. -/
theorem byPlaces_ok {p : Profile} (hp : Row p) {y : State} {side count x : ℕ} {total wire : ℕ → ℕ} {v : List K} (hn : Sized p (size p side))
    (h : byPlaces p y side count x total wire = .ok v) :
    (∀ s < p.slots.val, planes y.x (wire s) (total s) = .ok (y.x.mem.points (wire s)).ks) ∧ v.length = count * size p side ∧
    ∀ t < count, ∀ s, ∀ l ∈ inSlot p (size p side) s, v[t * size p side + l]! =
      (y.x.mem.points (wire s)).ks[(x + t) * placesIn p side s + (inSlot p (size p side) s).idxOf l]! := by
  have pos : 0 < size p side := by have := hn.mem (.inl hp); simp at this; omega
  suffices H : ∀ k ≤ p.slots.val, ∀ v : List K, each k (List.replicate (count * size p side) 0) (fun all s => do
      pure (fromSlot p (size p side) s ((← planes y.x (wire s) (total s)).drop (x * placesIn p side s)) all)) = .ok v →
      (∀ s < k, planes y.x (wire s) (total s) = .ok (y.x.mem.points (wire s)).ks) ∧ v.length = count * size p side ∧
      ∀ t < count, ∀ s < k, ∀ l ∈ inSlot p (size p side) s, v[t * size p side + l]! =
        (y.x.mem.points (wire s)).ks[(x + t) * placesIn p side s + (inSlot p (size p side) s).idxOf l]! by
    obtain ⟨a, b, c⟩ := H _ le_rfl v h
    exact ⟨a, b, fun t ht s l hl => c t ht s ((mem_inSlot.1 hl).2 ▸ hp.slotOf_lt hn l) l hl⟩
  intro k
  induction k with
  | zero => rintro - v e; cases e; simp
  | succ k ih =>
    intro hk v e
    obtain ⟨u, e1, e2⟩ := each_succ.1 e
    obtain ⟨a, b, c⟩ := ih (by omega) u e1
    simp only [bind_ok, pure_ok] at e2
    obtain ⟨w, e2, rfl⟩ := e2
    have ew : w = (y.x.mem.points (wire k)).ks := by
      have := e2
      simp only [planes, bind_ok, pure_ok] at this
      obtain ⟨_, _, h⟩ := this; exact h.symm
    subst ew
    refine ⟨fun s hs => (Nat.lt_succ_iff_lt_or_eq.1 hs).elim (a s) fun h => h ▸ e2, by simp [fromSlot, scattered, b], fun t ht s hs l hl => ?_⟩
    have hl' := mem_inSlot.1 hl
    have lt : t * size p side + l < u.length := by rw [b]; nlinarith [hl'.1]
    have d1 : (t * size p side + l) / size p side = t := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hl'.1, Nat.zero_add]
    have d2 : (t * size p side + l) % size p side = l := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl'.1]
    rw [fromSlot, scattered, getElem!_pos _ _ (by simpa using lt), List.getElem_mapIdx, d1, d2,
      show u.length / size p side = count by rw [b, Nat.mul_div_cancel _ pos]]
    by_cases g : s = k
    · subst g
      rw [if_pos ⟨ht, hl⟩, List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD, placesIn]
      congr 1; ring
    · rw [if_neg fun h => g (hl'.2.symm.trans (mem_inSlot.1 h.2).2), ← getElem!_pos u _ lt]
      exact c t ht s (by omega) l hl

end Refine.NunatakCores.Prep

import Refine.MoulinMajorityFull.Proof.PackedSumsStarts
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full

def totF (f : ℕ → Bool) (r d D a : ℕ) : ℕ := ((List.range a).map (fun a' => ((List.range r).map (tellsF f r d D a')).sum)).sum
def startF (f : ℕ → Bool) (r d D x : ℕ) : ℕ :=
  totF f r d D (x / (r + 1)) + ((List.range (x % (r + 1))).map (tellsF f r d D (x / (r + 1)))).sum

theorem totF_le (f : ℕ → Bool) (r d D a : ℕ) (hD : D ≤ 2 ^ 39) (hr : 0 < r) (hr2 : r ≤ 128) :
    totF f r d D a ≤ a * (r * (r * 2 ^ 40)) := by
  unfold totF
  have h : ∀ a', ((List.range r).map (tellsF f r d D a')).sum ≤ r * (r * 2 ^ 40) := by
    intro a'
    have := List.sum_le_card_nsmul ((List.range r).map (tellsF f r d D a')) (r * 2 ^ 40) (by
      intro x hx; obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx; exact tellsF_le f _ _ _ _ _ hD hr hr2)
    simpa using this
  have := List.sum_le_card_nsmul ((List.range a).map (fun a' => ((List.range r).map (tellsF f r d D a')).sum))
    (r * (r * 2 ^ 40)) (by intro x hx; obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx; exact h g)
  simpa using this

theorem startF_block (f : ℕ → Bool) (r d D i : ℕ) :
    (List.range ((r + 1) * (i + 1))).map (startF f r d D) = (List.range ((r + 1) * i)).map (startF f r d D) ++
      ((List.range r).map (fun b => totF f r d D i + ((List.range b).map (tellsF f r d D i)).sum) ++
        [totF f r d D i + ((List.range r).map (tellsF f r d D i)).sum]) := by
  rw [show (r + 1) * (i + 1) = (r + 1) * i + (r + 1) by ring, List.range_add, List.map_append, List.map_map,
    List.range_succ, List.map_append]
  congr 1
  have key : ∀ b, b ≤ r → startF f r d D ((r + 1) * i + b) = totF f r d D i + ((List.range b).map (tellsF f r d D i)).sum := by
    intro b hb
    have h1 : ((r + 1) * i + b) / (r + 1) = i := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have h2 : ((r + 1) * i + b) % (r + 1) = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp only [startF, h1, h2]
  simp only [List.map_cons, List.map_nil, Function.comp]
  rw [key r le_rfl]
  congr 1
  apply List.map_congr_left
  intro b hb
  exact key b (by simp at hb; omega)

theorem sums_starts_outer_spec (hw64 : System.Platform.numBits = 64) (degree width count d r : Usize)
    (v v1 : alloc.vec.Vec U8) (v2 : alloc.vec.Vec Bool)
    (hr : v1.val.length = r.val) (hr0 : 0 < r.val) (f : ℕ → Bool)
    (hv2 : v2.val = (List.range (r.val * d.val * r.val)).map f) (hsm : r.val ≤ 128 ∧ d.val ≤ 128)
    (hD : dealingsN width.val count.val ≤ 2 ^ 39)
    (it : core.ops.range.Range Usize) (v3 : alloc.vec.Vec Usize) (total : Usize) (h1 : it.start.val ≤ d.val) (h2 : it.end = d)
    (h3 : v3.val.map (·.val) = (List.range ((r.val + 1) * it.start.val)).map (startF f r.val d.val (dealingsN width.val count.val)))
    (h4 : total.val = totF f r.val d.val (dealingsN width.val count.val) it.start.val) :
    packed.sums.Layout.new_loop1 it degree width count d r v v1 v2 v3 total ⦃ res =>
      res.val.map (·.val) = (List.range ((r.val + 1) * d.val)).map (startF f r.val d.val (dealingsN width.val count.val)) ⦄ := by
  have hmx := usize64 hw64
  set D := dealingsN width.val count.val with hDdef
  unfold packed.sums.Layout.new_loop1
  refine loop.spec_decr_nat (fun x => d.val - x.1.start.val)
    (fun x => x.1.start.val ≤ d.val ∧ x.1.end = d ∧
      x.2.1.val.map (·.val) = (List.range ((r.val + 1) * x.1.start.val)).map (startF f r.val d.val D) ∧
      x.2.2.val = totF f r.val d.val D x.1.start.val) _ _ _ ?_ ⟨h1, h2, h3, h4⟩
  rintro ⟨it', w, tot⟩ ⟨a1, a2, a3, a4⟩
  unfold packed.sums.Layout.new_loop1.body
  dsimp only at *
  by_cases hl : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hl as ⟨o, it'', ho, hs', he⟩
    subst ho
    simp only []
    have hi : it'.start.val < d.val := by rw [a2] at hl; exact hl
    have htb := totF_le f r.val d.val D it'.start.val hD hr0 hsm.1
    have hbase : totF f r.val d.val D it'.start.val ≤ 2 ^ 61 := by
      have : it'.start.val * (r.val * (r.val * 2 ^ 40)) ≤ 128 * (128 * (128 * 2 ^ 40)) := by
        have := hsm.1; have := hsm.2; gcongr; omega
      omega
    have hPl : ((List.range ((r.val + 1) * it'.start.val)).map (startF f r.val d.val D)).length + r.val + 1 ≤ 2 ^ 32 := by
      simp only [List.length_map, List.length_range]
      have : (r.val + 1) * it'.start.val ≤ 129 * 128 := by have := hsm.1; have := hsm.2; gcongr <;> omega
      omega
    step with sums_starts_middle_spec hw64 degree width count d r v v1 v2 it'.start hr hr0 hi f hv2 hsm hD
      (totF f r.val d.val D it'.start.val) hbase _ { start := 0#usize, «end» := r } w tot (by simp) rfl
      (by rw [a3]; simp) (by rw [a4]; simp) hPl as ⟨res, tt, hres1, hres2⟩
    step as ⟨w', hw'⟩
    · have e := congrArg List.length hres1
      simp only [List.length_map, List.length_append, List.length_range] at e
      have : (r.val + 1) * it'.start.val ≤ 129 * 128 := by have := hsm.1; have := hsm.2; gcongr <;> omega
      (try rw [hmx]); omega
    refine ⟨by omega, by rw [he, a2], ?_, ?_, by omega⟩
    · rw [hw', List.map_append, hres1, hs', startF_block]
      simp [hres2, hDdef]
    · rw [hres2, hs']
      simp [totF, List.range_succ, hDdef]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨o, it'', ho, hr'⟩
    subst ho
    simp only [spec_ok]
    have : it'.start.val = d.val := by rw [a2] at hl; omega
    rw [this] at a3
    exact a3
end Refine.MoulinMajorityFull.Packed

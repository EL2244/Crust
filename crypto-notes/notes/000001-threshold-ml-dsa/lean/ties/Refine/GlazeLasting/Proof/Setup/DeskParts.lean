import Refine.GlazeLasting.Proof.Setup.Request
import Refine.GlazeLasting.Proof.Setup.Sums
/-! # The small calls of the coordinator of a set-up -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open _root_.Moulin (P Fp)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Finset (range)
variable [X : glaze_lasting.Ext] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {L} {c : setup.coordinator.Coordinator E} {d : Desk} (w : Wide)

omit X in
theorem partner_lt {N i k : ℕ} (hk : k < N - 1) : partner i k < N := by unfold partner; split <;> omega
include w in
theorem add_values_spec {v} (s : Slice U64) (y : Slice U8) (hs : Holding s.val v) (hy : y.val.length = (44 * v.length + 7) / 8) (few : v.length ≤ 2 ^ 24) :
    setup.coordinator.add_values s y ⦃ r => Holding r.val (List.zipWith (· + ·) v (readMod P (bytes y.val))) ⦄ := by
  unfold Wide at w
  unfold setup.coordinator.add_values setup.coordinator.add_values_loop
  refine spec_bind (read_into_p y (v := []) rfl (by omega) (by simp)) fun u hu => ?_
  rw [List.nil_append] at hu
  generalize hx : readMod P (bytes y.val) = x at *
  have lx : v.length ≤ x.length := by rw [← hx, readMod, show bitsOf P = 44 from clog_p]; simp [unpack]; omega
  have ls := hs.size_eq; have lu := hu.size_eq
  refine index_loop _ (fun i (z : Slice U64) => z.val.length = v.length ∧ ∀ j (hj : j < z.val.length), Word z.val[j] (if j < i then v[j]! + x[j]! else v[j]!))
    _ _ _ _ (by simp) ⟨ls, fun j hj => by simpa using word_at hs hj⟩ ?_ ?_
  · intro i it it' z hi e ⟨lz, hz⟩
    have hi : i.val < v.length := by simpa [ls] using hi
    simp only [setup.coordinator.add_values_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    refine spec_bind (fp_add (hf ▸ hz i (by omega)) (hg ▸ word_at hu (by omega))) fun t ht => ?_
    step as ⟨z', hz'⟩
    refine ⟨z', rfl, by simp [hz', lz], fun j hj => ?_⟩
    have hj' : j < z.val.length := by simpa [hz'] using hj
    by_cases e : j = i.val
    · subst e; simpa [hz'] using ht
    · have := hz j hj'
      simp only [hz', Slice.set_val_eq, List.getElem_set_ne (Ne.symm e), show j < i.val + 1 ↔ j < i.val by omega]; exact this
  · intro it it' z e ⟨lz, hz⟩
    simp only [setup.coordinator.add_values_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨z, rfl, holding_of_get (by simp; omega) fun j hj => ?_⟩
    have := hz j hj
    rw [if_pos (by simp; omega), getElem!_pos v j (by omega), getElem!_pos x j (by omega)] at this
    rwa [getElem!_pos _ j (by simp; omega), List.getElem_zipWith]
omit X in
theorem size_le (hd : d.ask.Fits) (i k) : d.size i k ≤ 2 ^ 22 := by
  have := dealtBy_length (a := d.ask) i; have := linked_le d.round i (partner i (k - (d.ask.N - 1)))
  have : d.ask.handed (partner i k) ≤ 32 * 1296 := (offset_le _ _).trans (Nat.mul_le_mul_right _ hd.2.2.2)
  unfold Desk.size Desk.part Ask.summed Ask.sums; dsimp only; split_ifs <;> omega
omit X in
theorem sizes_le (hd : d.ask.Fits) (i k) : ∑ j ∈ range k, d.size i j ≤ k * 2 ^ 22 := by
  simpa using Finset.sum_le_card_nsmul (range k) _ _ fun j _ => size_le hd i j
variable (hs : ShapeIs c.shape d.ask) (hr : c.round.val = d.round) {i n : Usize} (hi : i.val < d.ask.N) (hn : d.round = 11 → n.val = (d.ask.dealtBy i.val).length)
include hs hr hn in
theorem part_spec (h : Usize) (hh : h.val < 2 ^ 16) : c.part I i h n ⦃ r => r.val = d.part i.val h.val ⦄ := by
  unfold setup.coordinator.Coordinator.part Desk.part
  have := deal_val; have := dealtBy_length (a := d.ask) i
  split
  · rw [if_pos (by scalar_tac)]
    have := hn (by scalar_tac)
    refine spec_bind (near_spec hs i h hh) fun b hb => ?_
    cases b
    · rw [if_neg (by simp), if_neg (by simpa using hb), ← this]; exact size_spec n (by omega)
    · rw [if_pos rfl, if_pos (hb.1 rfl)]; simp
  · rw [if_neg (by scalar_tac), ← hr]; exact summed_spec hs _ _
include w hs hr hn in
theorem starts_spec (cut : Usize) (hc : cut.val ≤ 2 ^ 62) : c.starts I i cut n ⦃ r => r.val.length = 2 * (d.ask.N - 1) + 1 ∧
    ∀ k (hk : k < r.val.length), r.val[k].val = cut.val + ∑ j ∈ range k, d.size i.val j ⦄ := by
  unfold Wide at w
  have ⟨_, _, hN, fits⟩ := hs
  have ⟨_, _, h4, h32⟩ := fits
  unfold setup.coordinator.Coordinator.starts setup.coordinator.Coordinator.starts_loop
  step as ⟨i0, h0⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec Usize × Usize) => x.1.val.length = k ∧ (∀ k (hk : k < x.1.val.length), x.1.val[k].val = cut.val + ∑ j ∈ range k, d.size i.val j) ∧
    x.2.val = cut.val + ∑ j ∈ range k, d.size i.val j) (fun x => x.1.val.length = i2.val ∧ (∀ k (hk : k < x.1.val.length), x.1.val[k].val = cut.val + ∑ j ∈ range k, d.size i.val j) ∧
    x.2.val = cut.val + ∑ j ∈ range i2.val, d.size i.val j) _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_) ?_
  · rintro k it it' ⟨v, t⟩ hk e ⟨lv, hv, ht⟩
    dsimp only at lv hv ht
    simp only [setup.coordinator.Coordinator.starts_loop.body, e, bind_tc_ok]
    step as ⟨j2, e2⟩; step as ⟨j3, e3⟩
    have : j3.val < d.ask.N - 1 := by rw [e3, e2, hN]; exact Nat.mod_lt _ (by omega)
    step as ⟨h, eh⟩; step as ⟨v', ev⟩; step as ⟨j4, e4⟩
    have := partner_lt (i := i.val) this
    have := sizes_le fits i.val k.val; have := size_le fits i.val k.val
    refine spec_bind (Pₘ := fun z : Usize => z.val = d.size i.val k.val) ?_ fun z hz => ?_
    · unfold Desk.size; dsimp only; split
      · rw [if_pos (by scalar_tac), show partner i.val k.val = h.val by rw [eh, e3, Nat.mod_eq_of_lt (by scalar_tac)]]
        exact part_spec (c := c) hs hr hn h (by omega)
      · rw [if_neg (by scalar_tac), show partner i.val (k.val - (d.ask.N - 1)) = h.val by
          rw [eh, e3, e2, hN, Nat.mod_eq_sub_mod (by scalar_tac), Nat.mod_eq_of_lt (by scalar_tac)], ← hr]
        exact linked_spec hs _ _ _
    step as ⟨t', ht'⟩
    refine ⟨(v', t'), rfl, by simp [ev, lv], fun m hm => ?_, by rw [Finset.sum_range_succ]; dsimp only; omega⟩
    dsimp only at hm ⊢
    simp only [ev, List.getElem_append]
    split
    · exact hv _ _
    · have : m = k.val := by simp [ev] at hm; omega
      subst this; simpa using ht
  · rintro it it' ⟨v, t⟩ e h
    simp only [setup.coordinator.Coordinator.starts_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
  · rintro ⟨v, t⟩ ⟨lv, hv, ht⟩
    dsimp only at lv hv ht ⊢
    step as ⟨v', ev⟩
    refine ⟨by simp [ev, lv]; omega, fun m hm => ?_⟩
    simp only [ev, List.getElem_append]
    split
    · exact hv _ _
    · have : m = i2.val := by simp [ev] at hm; omega
      subst this; simpa using ht
end Refine.GlazeLasting.Setup

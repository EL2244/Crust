import Refine.FrazilLarge.Proof.Profile.Seats
import Refine.FrazilLarge.Proof.Profile.Consts
import Refine.LargeEngine.Proof.Calls.Numbers
/-! Parts, ranks, pieces and panels. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open large_engine.points (Terms)
open seed_engine (Abort)
open Common (Bytes)
open Refine.LargeEngine.Calls Calls
namespace Proof

/-- Valid terms with the fields of a part are admitted. -/
theorem admitted_of_valid {k : Profile} (h : Listed k) {m : List ℕ} {slots : ℕ} {T : Terms} (hv : Valid T) (hb : T.base = k.terms.base)
    (hn : T.n.val = m.length) (hs : T.slots.val = slots) (hf : T.f = k.terms.f) (hr : Rising k.terms.n.val m) (c : k.few ∨ k.t.val ≤ m.length) :
    Admitted k m slots := by
  have a := hv.slots
  have b := hv.majority
  rw [hb, h.base, hs] at a
  rw [deg, hf, hs, hn] at b
  exact ⟨hr, c, a.1, a.2.1, b⟩

variable [W : Fact Words64]
theorem terms_among (k : Profile) (h : Listed k) (m : Slice Usize) (slots : Usize) : Terms.among k.terms m slots ⦃ T => T.base = k.terms.base ∧
    T.n.val = m.val.length ∧ T.slots = slots ∧ if Rising k.terms.n.val (nats m.val) then T = termsAmong k.terms (nats m.val) slots.val
      else ¬ Valid T ⦄ := by
  have s := h.sizes
  refine spec_mono (Terms.among_spec k.terms m slots) fun T ⟨hb, hn, hs, c⟩ => ⟨hb, hn, hs, ?_⟩
  simp only [h.whole, h.valid, true_and] at c
  split
  · rename_i r
    rw [if_pos r] at c
    have l := rising_length r
    refine terms_ext (by rw [hn, among_n _ (by omega), nats_length]) (by rw [c.1, among_f]) ?_ (by rw [hb, among_base]) fun j hj => ?_
    · rw [hs]; unfold termsAmong; split
      · omega
      · rw [word_self]
    · rw [c.2 j hj, among_number _ hj, nats_length, h.number hj]
      simp only [UScalar.eq_equiv]
      split
      · rfl
      · refine (Nat.mod_eq_of_lt ?_).symm
        by_cases d : j < (nats m.val).length
        · rw [List.getD_eq_getElem _ _ d]; have := r.2 _ (List.getElem_mem d); omega
        · rw [List.getD_eq_default _ _ (by omega)]; omega
  · rename_i r
    rw [if_neg r] at c
    exact fun v => by have := v.corrupt; omega
theorem among_spec (k : Profile) (h : Listed k) (m : Slice Usize) (slots : Usize) :
    Profile.among k m slots ⦃ r => r = among k (nats m.val) slots.val ⦄ := by
  have s := h.sizes
  have b := congrArg UScalar.val h.base
  unfold Profile.among
  step with terms_among k h as ⟨T, hb, hn, hs, hT⟩
  step with panels_at as ⟨a0, h0⟩
  step as ⟨c0, g0⟩
  step with panels_at as ⟨a1, h1⟩
  step as ⟨c1, g1⟩
  have last : (k.few ∨ k.t.val ≤ m.val.length) → (do
      let b ← Terms.valid T
      if b then .ok (some { k with terms := T, panels := Array.make 2#usize [c0, c1] }) else .ok none : Result (Option Profile))
        ⦃ r => r = among k (nats m.val) slots.val ⦄ := fun c => by
    step as ⟨v, hv⟩
    split
    · rename_i d
      have d := hv.1 d
      split at hT
      · rw [among, if_pos (admitted_of_valid h d hb (by simp [hn]) (by rw [hs]) (by rw [hT, among_f]) ‹_› (by simpa using c)), partOf, ← hT]
        have e0 : word (min (panelSize k 0) (nats m.val).length) = c0 := by rw [← word_self c0, g0, ← h0]; simp
        have e1 : word (min (panelSize k 1) (nats m.val).length) = c1 := by rw [← word_self c1, g1, ← h1]; simp
        simp only [e0, e1, spec_ok]
        rfl
      · exact absurd d hT
    · rename_i d
      rw [spec_ok, among, if_neg fun a => d (hv.2 ?_)]
      rw [if_pos a.1] at hT
      exact hT ▸ a.valid h
  split
  · exact last (.inr (by scalar_tac))
  split
  · exact last (.inl ‹_›)
  · rw [spec_ok, among, if_neg fun a => ?_]
    have := a.2.1
    simp only [nats_length] at this
    rcases this with c | c
    · contradiction
    · scalar_tac
theorem on_spec (k : Profile) (h : Listed k) (slots : Usize) (h1 : 1 ≤ slots.val) (h2 : slots.val ≤ k.terms.slots.val) :
    Profile.on k slots ⦃ r => r = onSlots k slots.val ∧ Part k r ⦄ := by
  have s := h.sizes
  have := usize_big
  have all : Profile.on_loop ⟨0#usize, k.terms.n⟩ (alloc.vec.Vec.with_capacity Usize k.terms.n) ⦃ r => nats r.val = List.range k.terms.n.val ⦄ := by
    unfold Profile.on_loop
    refine index_loop _ (fun i (x : alloc.vec.Vec Usize) => nats x.val = List.range i) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' x hi e hx
      have l : x.val.length = i.val := by simpa using congrArg List.length hx
      simp only [Profile.on_loop.body, e, bind_tc_ok]
      step as ⟨y, hy⟩
      exact ⟨_, rfl, by rw [hy, nats_append, hx, List.range_succ]; rfl⟩
    · intro it it' x e hx
      simp only [Profile.on_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx⟩
  refine spec_mono (P₀ := fun r => r = onSlots k slots.val) ?_ fun r e => ⟨e, e ▸ h.part_onSlots h1 h2⟩
  unfold Profile.on
  step with all as ⟨x, hx⟩
  split
  · simp [onSlots, termsAmong, *]
  · step with terms_among k h as ⟨T, _, _, _, hT⟩
    rw [deref_val, hx, if_pos (rising_range _)] at hT
    rw [hT]; rfl
omit W in
theorem wide_ceil_spec (x y : U128) (hy : 0 < y.val) : core.num.U128.div_ceil x y ⦃ r => r.val = upTo x.val y.val ⦄ := by
  exact Rust.roundUp_spec x y hy
omit W in
theorem first_cell_spec (d : U64) : profile.first_cell d ⦃ r => r.val = firstCell d.val ⦄ := by
  have := LEVEL_val
  have := CELLS_val
  unfold profile.first_cell firstCell
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have ha : a.val = d.val := by scalar_tac
  have hb : b.val = 6588621948905050795 := by scalar_tac
  step as ⟨c, hc⟩
  step as ⟨e, he⟩
  have he : e.val = 2 ^ 57 := by rw [he]; simp [U128.size, U128.numBits]
  step with wide_ceil_spec as ⟨g, hg⟩
  step as ⟨i, hi⟩
  have hi : i.val = 128 := by scalar_tac
  step as ⟨r, hr⟩
  rw [← ha, ← hb, ← hc, ← he, ← hg, ← hi, ← hr]
  have : r.val < 128 := by rw [hr, hi]; omega
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  exact this.trans_le (by rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e])
theorem members_spec (p : Profile) : Profile.members p ⦃ r => nats r.val = membersOf p ⦄ := by
  unfold Profile.members Profile.members_loop
  refine index_loop _ (fun i (x : alloc.vec.Vec Usize) => nats x.val = (List.range i).map (numberAt p.terms)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' x hi e hx
    have l : x.val.length = i.val := by simpa using congrArg List.length hx
    simp only [Profile.members_loop.body, e, bind_tc_ok]
    step as ⟨z, hz⟩
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [hy, nats_append, hx, List.range_succ, List.map_append]; simp [nats, hz]⟩
  · intro it it' x e hx
    simp only [Profile.members_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem rank_spec (p : Profile) (j : Usize) : Profile.rank p j ⦃ r => r.map (·.val) = rankOf p j.val ⦄ := by
  unfold Profile.rank Profile.rank_loop
  refine index_loop _ (fun i (x : Option Usize) => x.map (·.val) = ((List.range i).map (numberAt p.terms)).findIdx? (· = j.val)) _ _ _ _
    (by simp) rfl ?_ ?_
  · intro i it it' x hi e hx
    simp only [Profile.rank_loop.body, e, bind_tc_ok]
    rw [List.range_succ, List.map_append, List.findIdx?_append, ← hx]
    rcases x with _ | x
    · simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      step as ⟨z, hz⟩
      split
      · exact (spec_ok _).2 ⟨_, rfl, by subst j; simp [hz]⟩
      · have : numberAt p.terms i.val ≠ j.val := by scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, by simp [this]⟩
    · simp [core.option.Option.is_none]
  · intro it it' x e hx
    simp only [Profile.rank_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem holds_spec (p : Profile) (m : Slice Usize) : Profile.holds p m ⦃ r => (r = true ↔ ∀ j ∈ nats m.val, j ∈ membersOf p) ⦄ := by
  unfold Profile.holds Profile.holds_loop
  refine spec_mono (all_loop _ (fun i => (m.val[i]!).val ∈ membersOf p) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' x _ hi e
    simp only [Profile.holds_loop.body, e, bind_tc_ok]
    step as ⟨z, hz⟩
    step with rank_spec as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, ← rankOf_isSome, getElem!_pos m.val i.val (by scalar_tac), ← hz, ← ho]
    simp [core.option.Option.is_some]
  · intro it it' x e
    simp [Profile.holds_loop.body, e]
  · rw [hr]
    simp only [true_and, nats, List.forall_mem_map]
    refine ⟨fun h x hx => ?_, fun h i _ hi => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have := h i (by simp) (by simpa using hi)
      rwa [getElem!_pos m.val i hi] at this
    · rw [getElem!_pos m.val i (by simpa using hi)]
      exact h _ (List.getElem_mem _)
section
variable {p : Profile} (h : Seated p)
omit W
include h
theorem values_spec : Profile.values p ⦃ r => r.val = valuesOf p ⦄ := by
  have := h.sizes
  unfold Profile.values valuesOf; step*
theorem turns_spec : Profile.turns p ⦃ r => r.val = turnsOf p ⦄ := by
  have := h.sizes
  have l : Nat.log 2 p.terms.slots.val < 5 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  unfold Profile.turns turnsOf
  step as ⟨i, hi⟩
  rw [Nat.log2_eq_log_two] at hi
  have : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨r, hr⟩
  rw [hr, usize_shl (by omega), hi]
theorem bundles_spec : Profile.bundles p ⦃ r => r.val = bundles p ⦄ := by
  have := h.turns_le
  unfold Profile.bundles bundles
  rw [PLACES_zero, bind_tc_ok]
  step with turns_spec h as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr, hi]
theorem piece_spec (a k : Usize) (ha : a.val < 2) (hk : k.val < p.terms.n.val) :
    Profile.piece p a k ⦃ x y => x.val = cut p a.val k.val ∧ y.val = cut p a.val (k.val + 1) ⦄ := by
  have := h.sizes
  have := places_le a.val
  have := usize_big
  have b : places a.val * (k.val + 1) ≤ 1536 * 100 := Nat.mul_le_mul (by omega) (by omega)
  have b' : places a.val * k.val ≤ 1536 * 100 := Nat.mul_le_mul (by omega) (by omega)
  unfold Profile.piece cut
  step with PLACES_at as ⟨i, hi⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step with PLACES_at as ⟨j, hj⟩
  step as ⟨z, hz⟩
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  exact ⟨by rw [hy, hx, hi], by rw [hv, hu, hz, hj]⟩
theorem sends_spec (a first j : Usize) (ha : a.val < 2) (hj : j.val < p.terms.n.val) :
    Profile.sends p a first j ⦃ r => (r = true ↔ j.val ∈ panel p a.val first.val) ⦄ := by
  have := h.sizes
  have := Nat.mod_lt first.val (show 0 < p.terms.n.val by omega)
  unfold Profile.sends
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨u, hu⟩
  step with panels_at as ⟨v, hv⟩
  rw [h.mem_panel ha hj, ← hv, ← hy, ← hx, ← hz, ← hu]
  simp
end

end Proof
end Refine.FrazilLarge

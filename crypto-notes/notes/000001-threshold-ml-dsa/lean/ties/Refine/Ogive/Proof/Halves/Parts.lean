import Refine.Ogive.Proof.Halves.Words
import Refine.Mldsa.Proof.Ring
/-! # Parts and opened sums -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Poly Gives read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns} {x : params.Row} {ρ : Row}

/-- v holds the 1,536 values w of a nonce, which lie below q on cells and below m on a grid. -/
def IsValues (ρ : Row) (v : List Poly) (w : ℕ → ℕ) : Prop :=
  v.length = 6 ∧ ∀ p < 1536, word v p = w p ∧ w p < if ρ.L = 0 then q else ρ.m
omit X in
theorem bracket_lt (h : ρ ∈ rows) (y : ℕ) : ρ.bracket y < ρ.m := by
  have := Row.h_bounds h
  unfold Row.bracket
  split
  · rename_i e
    have : y % q < 8380417 := Nat.mod_lt _ (by decide)
    rw [Row.m, if_pos e]; omega
  · exact Nat.mod_lt _ (by omega)
omit X in
theorem partAt_shape (h : ρ ∈ rows) (f : Form) (p : ℕ) (a b : ℕ → ℕ) :
    (ρ.partAt f p a b).length = 768 ∧ ∀ v ∈ ρ.partAt f p a b, v < ρ.m := by
  have := Row.h_bounds h
  refine ⟨by simp [Row.partAt], fun v hv => ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_upTo.1 hv
  split_ifs
  · exact bracket_lt h _
  all_goals exact Nat.mod_lt _ (by omega)
theorem value_spec (v : Slice Poly) (p : Usize) (hl : v.val.length = 6) (hp : p.val < 1536) :
    halves.value v p ⦃ r => r.val = word v.val p.val ⦄ := by
  unfold halves.value
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨a, ha⟩
  step as ⟨r, hr⟩
  rw [word, hr, ha, ← hi, ← hj, getElem!_pos v.val i.val (by omega), getElem!_pos _ j.val (by simp; omega)]
theorem values_spec {v : Slice Poly} {a : ℕ → ℕ} (h : IsValues ρ v.val a) (p : Usize) (hp : p.val < 1536) :
    halves.value v p ⦃ r => r.val = a p.val ∧ r.val < if ρ.L = 0 then q else ρ.m ⦄ :=
  spec_mono (value_spec v p h.1 hp) fun r hr => by rw [hr, (h.2 _ hp).1]; exact ⟨rfl, (h.2 _ hp).2⟩
theorem bracket_spec (hr : IsRow x ρ) (y : U32) (hy : y.val < if ρ.L = 0 then q else ρ.m) :
    halves.bracket x y ⦃ r => r.val = ρ.bracket y.val ⦄ := by
  have g := hr.grid_val
  unfold halves.bracket Row.bracket
  split
  · rename_i e
    have e : ρ.L = 0 := by rw [← g, e]; rfl
    rw [if_pos e] at hy ⊢
    have : y.val < 8380417 := hy
    step as ⟨i, hi⟩
    simp only [lift, bind_tc_ok]
    step as ⟨r, hr⟩
    rw [hr, core.num.U32.wrapping_add_val_eq, size_eq, hi, Nat.mod_eq_of_lt hy, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)]
  · rename_i e
    have e : ¬ ρ.L = 0 := fun k => e (by scalar_tac)
    rw [if_neg e] at hy ⊢
    rw [spec_ok, Nat.mod_eq_of_lt hy]
theorem half_both_spec (hr : IsRow x ρ) (y z : U32) (hy : y.val < if ρ.L = 0 then q else ρ.m) (hz : z.val < if ρ.L = 0 then q else ρ.m) :
    halves.both x y z ⦃ r => r.val = ρ.bracket (y.val + z.val) ⦄ := by
  have g := hr.grid_val
  have := Row.h_bounds hr.1
  unfold halves.both
  split
  · rename_i e
    have e : ρ.L = 0 := by rw [← g, e]; rfl
    rw [if_pos e] at hy hz
    refine spec_bind (Pₘ := fun r => r.val = (y.val + z.val) % q) ?_ fun r h => ?_
    · exact spec_mono (Refine.Mldsa.add_spec y z hy hz) fun r h => by
        have := congrArg ZMod.val h.2
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt h.1, ← Nat.cast_add, ZMod.val_natCast] at this
    refine spec_mono (bracket_spec hr r (by rw [if_pos e, h]; exact Nat.mod_lt _ (by decide))) fun s hs => ?_
    rw [hs, h]; simp [Row.bracket, e]
  · rename_i e
    have e : ¬ ρ.L = 0 := fun k => e (by scalar_tac)
    rw [if_neg e] at hy hz
    refine spec_bind (half_modulus hr) fun m hm => spec_mono (add_spec y z m (by omega) (by omega)) fun r h => ?_
    rw [h, hm, Row.bracket, if_neg e]
theorem code_spec (hr : IsRow x ρ) (f : params.Form) (p : Usize) (led held : Slice Poly) (out : Slice U16) {a b : ℕ → ℕ}
    (hl : IsValues ρ led.val a) (hh : IsValues ρ held.val b) (ho : out.length = 768) :
    halves.code x f p led held out ⦃ r => nats r.val = ρ.partAt (form f) p.val a b ⦄ := by
  have := usize_big
  have hb := Row.h_bounds hr.1
  have lt := bracket_lt hr.1
  unfold halves.code halves.code_loop
  refine spec_bind (half_modulus hr) fun m hm => ?_
  rw [half_w, bind_tc_ok]
  refine index_loop _ (fun k (s : Slice U16) => Filled s.val 768 k fun i => (ρ.partAt (form f) p.val a b)[i]!) _ _ _ _ (by simp)
    ⟨ho, by simp⟩ ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < 768 := hi
    simp only [halves.code_loop.body, e, bind_tc_ok, half_w, form_ne, lift]
    step as ⟨j, hj⟩
    refine spec_bind (Pₘ := fun y => y.1 = it' ∧ y.2.val = (ρ.partAt (form f) p.val a b)[i.val]!) ?_ ?_
    · rw [Row.partAt, upTo_get _ hi]
      split
      · rename_i k
        rw [if_pos (show form f ≠ .three from of_decide_eq_true k)]
        step as ⟨u, hu⟩
        step as ⟨v, hv⟩
        step as ⟨w, hw⟩
        refine spec_bind (values_spec hl w (by omega)) fun y hy => spec_bind (bracket_spec hr y hy.2) fun z hz => (spec_ok _).2 ⟨rfl, ?_⟩
        rw [hz, hy.1, hw, hv, hu]
      · rename_i k
        rw [if_neg (show ¬ form f ≠ .three from fun c => k (decide_eq_true c))]
        split
        · rename_i k
          rw [if_pos (show p.val = 0 by rw [k]; rfl)]
          refine spec_bind (values_spec hl i (by omega)) fun y hy => spec_bind (values_spec hh i (by omega)) fun z hz =>
            spec_bind (half_both_spec hr y z hy.2 hz.2) fun u hu => spec_bind (values_spec hh j (by omega)) fun v hv =>
            spec_bind (bracket_spec hr v hv.2) fun w hw => spec_bind (sub_spec u w m (by rw [hu, hm]; exact lt _) (by rw [hw, hm]; exact lt _)
              (by omega)) fun r h => (spec_ok _).2 ⟨rfl, ?_⟩
          rw [h, hu, hw, hy.1, hz.1, hv.1, hm, hj]
        · rename_i k
          rw [if_neg (show ¬ p.val = 0 from fun c => k (by scalar_tac))]
          refine spec_bind (Pₘ := fun r => r.val = _) ?_ fun r h => (spec_ok _).2 ⟨rfl, h⟩
          by_cases k : p = 1#usize
          · rw [if_pos k, if_pos (show p.val = 1 by rw [k]; rfl)]
            refine spec_bind (values_spec hh j (by omega)) fun y hy => spec_bind (values_spec hl j (by omega)) fun z hz =>
              spec_bind (half_both_spec hr y z hy.2 hz.2) fun u hu => spec_bind (values_spec hl i (by omega)) fun v hv =>
              spec_bind (bracket_spec hr v hv.2) fun w hw => spec_mono (sub_spec u w m (by rw [hu, hm]; exact lt _)
                (by rw [hw, hm]; exact lt _) (by omega)) fun r h => ?_
            rw [h, hu, hw, hy.1, hz.1, hv.1, hm, hj]
          · rw [if_neg k, if_neg (show ¬ p.val = 1 from fun c => k (by scalar_tac))]
            refine spec_bind (values_spec hh i (by omega)) fun y hy => spec_bind (bracket_spec hr y hy.2) fun u hu =>
              spec_bind (values_spec hl j (by omega)) fun v hv => spec_bind (bracket_spec hr v hv.2) fun w hw =>
              spec_mono (add_spec u w m (by have := lt y.val; have := lt v.val; omega) (by omega)) fun r h => ?_
            rw [h, hu, hw, hy.1, hv.1, hm, hj]
    rintro ⟨_, y⟩ ⟨rfl, hy⟩
    have sh := partAt_shape hr.1 (form f) p.val a b
    have small : y.val < ρ.m := by
      rw [hy, getElem!_pos _ i.val (by omega)]; exact sh.2 _ (List.getElem_mem _)
    have l := hs.1
    step as ⟨t, ht⟩
    refine ⟨_, rfl, ?_⟩
    rw [ht, Slice.set_val_eq]
    exact hs.set hi (by rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)]; exact hy)
  · intro it it' s e hs
    simp only [halves.code_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Filled.nats hs, Row.partAt]
    exact List.map_congr_left fun i hi => upTo_get _ (List.mem_range.1 hi)
theorem poly_clone (a : Poly) : core.array.CloneArray.clone core.clone.CloneU32 a = ok a := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 a fun _ _ => rfl)
  exact e
theorem halves_open_spec (hr : IsRow x ρ) (v : Slice U16) (hl : v.length = 1536) (hv : ∀ y ∈ nats v.val, y < ρ.m) :
    halves.open x v ⦃ r => IsImage r.val (ρ.opened (nats v.val)) ⦄ := by
  have := usize_big
  have hb := Row.h_bounds hr.1
  have g := hr.grid_val
  have gs := Row.grids hr.1
  have hq : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
  let f (p : ℕ) : ℕ := if ρ.L = 0 then (2 * (nats v.val)[p]! + 2) * q / 2 ^ 11 % q else (nats v.val)[p]! * (523776 / ρ.L)
  unfold halves.open halves.open_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (poly_clone _)) fun w ⟨_, lw⟩ => ?_
  have lw : w.val.length = 6 := by rw [show w.val.length = params.K2.val from lw]; unfold params.K2; rfl
  refine spec_bind (core.cmp.Ord.max.trait_default_U32.spec _ _) fun d hd => ?_
  have hd : d.val = max ρ.L 1 := by rw [← g, hd]; simp only [core.cmp.impls.OrdU32.max]; split <;> scalar_tac
  step as ⟨st, hst⟩
  have hst : st.val = 523776 / max ρ.L 1 := by rw [hst, hd]; unfold params.CELL; rfl
  rw [half_w, bind_tc_ok]
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (u : alloc.vec.Vec Poly) => u.val.length = 6 ∧ ∀ p < k, word u.val p = f p ∧ f p < q) _ _ _ _ (by simp)
    ⟨lw, by simp⟩ ?_ ?_
  · intro i it it' u hi e ⟨lu, hu⟩
    have hi : i.val < 1536 := by omega
    simp only [halves.open_loop.body, e, bind_tc_ok, lift]
    have hl' : v.val.length = 1536 := hl
    step as ⟨y, hy⟩
    have ey : y.val = (nats v.val)[i.val]! := by rw [nats_get, hy, getElem!_pos v.val i.val (by omega)]
    have ly : y.val < ρ.m := hv _ (by rw [hy]; exact List.mem_map_of_mem (List.getElem_mem _))
    have c : (core.convert.num.FromU64U16.from y).val = y.val := by simp
    have cq : (core.convert.num.FromU64U32.from mldsa.ring.Q).val = 8380417 := by simp [hq]
    refine spec_bind (Pₘ := fun r => r.val = f i.val ∧ f i.val < q) ?_ fun r hr => ?_
    · split
      · rename_i k
        have k : ρ.L = 0 := by rw [← g, k]; rfl
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        step as ⟨c', hc⟩
        step as ⟨s, hs⟩
        step as ⟨t, ht⟩
        have lt : t.val < q := by rw [ht, cq]; exact Nat.mod_lt _ (by decide)
        have e : t.val = f i.val := by
          simp only [f, if_pos k]; rw [ht, hs, hc, hb, ha, c, cq, ey, Nat.shiftRight_eq_div_pow]
        exact ⟨by rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt.trans (by decide)), e], e ▸ lt⟩
      · rename_i k
        have k : ¬ ρ.L = 0 := fun c => k (by scalar_tac)
        have c' : (UScalar.cast .U32 (core.convert.num.FromU64U16.from y)).val = y.val := by
          rw [UScalar.cast_val_eq, c, Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)]
        rw [Row.m, if_neg k] at ly
        have hst : st.val = 523776 / ρ.L := by rw [hst, max_eq_left (by omega)]
        have lt : y.val * (523776 / ρ.L) < 8380417 := by
          rcases gs with z | z | z | z <;> simp only [z] at ly ⊢ <;> omega
        step as ⟨t, ht⟩
        have e : t.val = f i.val := by simp only [f, if_neg k]; rw [ht, c', hst, ey]
        exact ⟨e, by rw [← e, ht, c', hst]; exact lt⟩
    step as ⟨l, hl⟩
    step as ⟨a, back, ha, hback⟩
    step as ⟨j, hj⟩
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, by simp [hback, lu], fun p hp => ?_⟩
    by_cases c : p = i.val
    · subst c
      refine ⟨?_, hr.2⟩
      rw [← hr.1, word, hback, ← hl, ← hj, ha']
      simp_lists [alloc.vec.Vec.set_val_eq, Array.set_val_eq]
    · refine ⟨?_, (hu p (by omega)).2⟩
      rw [← (hu p (by omega)).1, word, word, hback, alloc.vec.Vec.set_val_eq]
      by_cases c' : p / 256 = l.val
      · rw [c', ha', ha]
        have : p % 256 ≠ j.val := by omega
        simp_lists [Array.set_val_eq]
      · simp_lists
  · intro it it' u e ⟨lu, hu⟩
    simp only [halves.open_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, lu, ⟨lu.ge, fun l hl j hj => ?_⟩, funext fun p => ?_⟩
    · have := hu (256 * l + j) (by omega)
      rw [word, show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega] at this
      rw [this.1]; exact this.2
    · rw [fqs, (hu p.val (by have := p.isLt; omega)).1, Row.opened]
      simp only [f]
      split
      · exact ZMod.natCast_mod _ _
      · rfl
end Refine.Ogive

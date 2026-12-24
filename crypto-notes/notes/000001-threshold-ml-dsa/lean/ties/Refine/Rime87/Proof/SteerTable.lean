import Refine.Rime87.Proof.SteerBase
/-! # steer.rs: the rows of the tables, the phases of W and the offset -/
namespace Rime.Mldsa87.MaskedForm.Tie.Steer
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust rime

/-- The phase of a value in [0, q). -/
def ph (x : ℤ) : ZMod (2 ^ 16) := ((x.toNat * 2 ^ 16 + q / 2) / q : ℕ)
theorem ph_val {x : ℤ} (h : 0 ≤ x ∧ x < q) : ph x = (((x : Fq).val * 2 ^ 16 + q / 2) / q : ℕ) := by
  have : (((x : Fq).val : ℕ) : ℤ) = x := by rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt h.1 h.2
  rw [ph, show x.toNat = (x : Fq).val by omega]
theorem phase_spec (x : I32) (h : 0 ≤ x.val ∧ x.val < q) : rime.steer.phase x ⦃ r => ((r.val : ℕ) : ZMod (2 ^ 16)) = ph x.val ⦄ := by
  have hq := steer_q
  have hx : (IScalar.hcast .U64 x).val = x.val.toNat := by
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt h.1 (by simp only [q] at h; simp; omega)]
  have hb : x.val.toNat < 8380417 := by simp only [q] at h; omega
  unfold rime.steer.phase
  simp only [Std.lift, bind_tc_ok]
  step as ⟨a, ha⟩
  have ha' : a.val = 65536 := by rw [ha]; simp [U64.size, U64.numBits]
  step as ⟨b, hb'⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨f, hf⟩
  rw [UScalar.cast_val_eq]
  refine (ZMod.natCast_mod _ _).trans ?_
  rw [ph, hf, hd, hc, hb', ha', hx, hq]; rfl
theorem co_spec (v : U16) : rime.steer.co v ⦃ r => r.val = co (v.val : ℕ) ⦄ := by
  unfold rime.steer.co
  step*
  have e : ((v.val : ZMod (2 ^ 16)) + 8).val = (v.val + 8) % 2 ^ 16 := by
    rw [← ZMod.val_natCast]; push_cast; rfl
  simp only [co, UScalar.cast_val_eq, *, Nat.shiftRight_eq_div_pow, core.num.U16.wrapping_add_val_eq]
  simp [U16.size, U16.numBits]
theorem phases_spec (p : Poly) (h : In1 0 q p) :
    rime.steer.phases p ⦃ r => ∀ k < 256, (((r.val[k]!).val : ℕ) : ZMod (2 ^ 16)) = ph (co1 p k) ⦄ := by
  unfold rime.steer.phases rime.steer.phases_loop
  refine spec_mono (fill_loop _ (fun k (x : U16) => ((x.val : ℕ) : ZMod (2 ^ 16)) = ph (co1 p k)) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' o _ hi e _ _
    unfold rime.steer.phases_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index p i hi) fun x hx => spec_bind (phase_spec x (hx ▸ h _ hi)) fun y hy => ?_
    exact spec_bind (Array.update_spec o i y (by simpa using hi)) fun o1 h1 => (spec_ok _).2 ⟨y, by rw [hy, hx]; rfl, by rw [h1]⟩
  · intro it it' o e
    unfold rime.steer.phases_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
theorem column_row_spec (p : Poly) (h : In1 0 q p) : rime.steer.column_row p ⦃ r => ∀ k < 256, ∀ j < 3,
    (((r.val[256 * j + k]!).val : ℕ) : ZMod (2 ^ 16)) = if j = 1 then ph (co1 p k) else -ph (co1 p k) ⦄ := by
  have hneg : ∀ x : U16, (((core.num.U16.wrapping_sub 0#u16 x).val : ℕ) : ZMod (2 ^ 16)) = -((x.val : ℕ) : ZMod (2 ^ 16)) := fun x => by
    have hx : x.val ≤ 2 ^ 16 := by scalar_tac
    have : (core.num.U16.wrapping_sub 0#u16 x).val = (2 ^ 16 - x.val) % 2 ^ 16 := by
      simp [core.num.U16.wrapping_sub_val_eq, U16.size, U16.numBits]
    rw [this, ZMod.natCast_mod, Nat.cast_sub hx, ZMod.natCast_self, zero_sub]
  unfold rime.steer.column_row rime.steer.column_row_loop
  refine spec_bind (phases_spec p h) fun a ha => ?_
  refine range_loop _ 256 (fun i (x : Array U16 768#usize) => ∀ k < i, ∀ j < 3,
    (((x.val[256 * j + k]!).val : ℕ) : ZMod (2 ^ 16)) = if j = 1 then ph (co1 p k) else -ph (co1 p k)) _ _ _ rfl (by simp)
    none_yet ?_ ?_
  · intro i it it' o hi e h3
    unfold rime.steer.column_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (array_index a i hi) fun x hx => spec_bind (Array.update_spec o i _ (by scalar_tac)) fun o1 h1 => ?_
    refine spec_bind (array_index a i hi) fun y hy => ?_
    step as ⟨i1, hi1⟩
    refine spec_bind (Array.update_spec o1 i1 _ (by scalar_tac)) fun o2 h2 => spec_bind (array_index a i hi) fun z hz => ?_
    step as ⟨i2, hi2⟩
    refine spec_bind (Array.update_spec o2 i2 _ (by scalar_tac)) fun o3 h4 => (spec_ok _).2 ⟨_, rfl, fun m hm j hj => ?_⟩
    rw [h4, array_set _ _ (by scalar_tac), h2, array_set _ _ (by scalar_tac), h1, array_set _ _ (by scalar_tac)]
    by_cases c : m = i.val
    · subst c
      have := ha _ hi
      subst hx hy hz
      split_ifs <;> first | omega | exact this | rw [hneg, this]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact h3 m (by omega) j hj
  · intro it o e h3
    unfold rime.steer.column_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h3⟩
theorem coarse_row_spec (r : Array U16 768#usize) :
    rime.steer.coarse_row r ⦃ o => ∀ i < 768, (o.val[i]!).val = co ((r.val[i]!).val : ℕ) ⦄ := by
  unfold rime.steer.coarse_row rime.steer.coarse_row_loop
  refine spec_mono (fill_loop _ (fun i (x : U8) => x.val = co ((r.val[i]!).val : ℕ)) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' s _ hi e _ _
    unfold rime.steer.coarse_row_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index r i hi) fun x hx => spec_bind (co_spec x) fun y hy => ?_
    exact spec_bind (Array.update_spec s i y (by simpa using hi)) fun o1 h1 => (spec_ok _).2 ⟨y, hx ▸ hy, by rw [h1]⟩
  · intro it it' s e
    unfold rime.steer.coarse_row_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
theorem fine_spec (x : I32) (h : -4096 ≤ x.val ∧ x.val < 4097) :
    rime.steer.fine x ⦃ r => r.val = (x.val * 2 ^ 19 + q / 2) / q ∧ r.val.natAbs ≤ 257 ⦄ := by
  have hq := steer_q
  have h0 : (IScalar.cast .I64 x).val = x.val := by simp
  have h1 : (UScalar.hcast .I64 rime.steer.Q).val = 8380417 := by unfold rime.steer.Q; rfl
  unfold rime.steer.fine
  simp only [Std.lift, bind_tc_ok]
  step as ⟨a, ha⟩
  have h2 : ((IScalar.hcast .U64 a).val : ℤ) = x.val + 8380417 := by
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by simp; omega)]; omega
  step as ⟨b, hb⟩
  have hb' : b.val = 524288 := by rw [hb]; simp [U64.size, U64.numBits]
  clear hb
  refine spec_bind (U64.mul_spec (by rw [hb', U64.max_eq]; omega)) fun c hc => ?_
  rw [hb'] at hc
  step as ⟨d, hd⟩
  refine spec_bind (U64.add_spec (by rw [U64.max_eq]; omega)) fun e he => ?_
  step as ⟨f, hf⟩
  rw [he, hd, hc, hq] at hf
  have h3 : (UScalar.hcast .I64 f).val = f.val := by
    rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
  step as ⟨g, hg⟩
  have hg' : g.val = 524288 := by rw [hg]; simp [I64.size, I64.numBits]; rfl
  clear hg
  step as ⟨k, hk⟩
  have h4 : (IScalar.cast .I16 k).val = k.val := by
    rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  rw [h4]; simp only [q]; omega
theorem low_row_spec (p : Poly) (h : In1 (-4096) 4097 p) : rime.steer.low_row p ⦃ r => ∀ k < 256, ∀ j < 3,
    (r.val[256 * j + k]!).val = if j = 1 then (co1 p k * 2 ^ 19 + q / 2) / q else -((co1 p k * 2 ^ 19 + q / 2) / q) ⦄ := by
  unfold rime.steer.low_row rime.steer.low_row_loop
  refine range_loop _ 256 (fun i (x : Array I16 768#usize) => ∀ k < i, ∀ j < 3,
    (x.val[256 * j + k]!).val = if j = 1 then (co1 p k * 2 ^ 19 + q / 2) / q else -((co1 p k * 2 ^ 19 + q / 2) / q))
    _ _ _ rfl (by simp) none_yet ?_ ?_
  · intro i it it' o hi e h3
    unfold rime.steer.low_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index p i hi) fun x hx => spec_bind (fine_spec x (hx ▸ h _ hi)) fun y hy => ?_
    obtain ⟨hy, hb⟩ := hy
    refine spec_bind (HNeg.hNeg.step y fun e => by scalar_tac) fun z hz => ?_
    refine spec_bind (Array.update_spec o i z (by scalar_tac)) fun o1 h1 => ?_
    step as ⟨i1, hi1⟩
    refine spec_bind (Array.update_spec o1 i1 y (by scalar_tac)) fun o2 h2 => ?_
    step as ⟨i2, hi2⟩
    refine spec_bind (HNeg.hNeg.step y fun e => by scalar_tac) fun z' hz' => ?_
    refine spec_bind (Array.update_spec o2 i2 z' (by scalar_tac)) fun o3 h4 => (spec_ok _).2 ⟨_, rfl, fun m hm j hj => ?_⟩
    rw [h4, array_set _ _ (by scalar_tac), h2, array_set _ _ (by scalar_tac), h1, array_set _ _ (by scalar_tac)]
    by_cases c : m = i.val
    · subst c
      have hx' : x.val = co1 p i.val := by rw [hx]; rfl
      rw [← hx']
      split_ifs <;> omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact h3 m (by omega) j hj
  · intro it o e h3
    unfold rime.steer.low_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h3⟩
theorem vec_phases_spec (w : Slice Poly) {W : Vec 8 Fq} (hw : IsVq 8 w.val W) :
    rime.steer.vec_phases w ⦃ r => Phased r.val (phase W) ⦄ := by
  obtain ⟨hl, hr, rfl⟩ := hw
  unfold rime.steer.vec_phases rime.steer.vec_phases_loop
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun o ho => ?_
  have hol : o.val.length = 8 := by simp [ho, hl]
  refine spec_mono (fill_list (fun x : alloc.vec.Vec (Array U16 256#usize) => x.val) _ (fun l x => ∀ k < 256,
    (((x.val[k]!).val : ℕ) : ZMod (2 ^ 16)) = ph (co1 w.val[l]! k)) _ _ _ (by simp) (by simp [hol, hl]) ?_ ?_) fun r hr' => ⟨hr'.1.trans hol, fun p => ?_⟩
  · intro i it it' s _ hi e hs _ _
    have hi' : i.val < 8 := by simpa [hl] using hi
    unfold rime.steer.vec_phases_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index w i (by omega)) fun x hx => spec_bind (phases_spec x (hx ▸ hr _ (get_mem (by omega)))) fun y hy => ?_
    refine spec_bind (vec_put s i (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hb⟩
    exact (spec_ok _).2 ⟨_, y, hx ▸ hy, hb y, rfl⟩
  · intro it it' s e
    unfold rime.steer.vec_phases_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
  · have d := p.divNat.isLt
    exact (hr'.2.1 _ (Nat.zero_le _) (by simpa [hl] using d) _ p.modNat.isLt).trans
      (ph_val (hr _ (get_mem (by omega)) _ p.modNat.isLt))
theorem monomial_spec (e : Usize) (h : e.val < 512) : rime.steer.monomial e ⦃ r => ∀ k < 256,
    co1 r k = if e.val = k then 1 else if e.val = k + 256 then -1 else 0 ⦄ := by
  have h0 : ∀ k < 256, ((Array.repeat 256#usize 0#i32).val[k]!).val = 0 := fun k hk => by rw [repeat_get _ _ hk]; rfl
  have hc : e < 256#usize ↔ e.val < 256 := Iff.rfl
  unfold rime.steer.monomial
  dsimp only
  generalize Array.repeat 256#usize 0#i32 = z at h0 ⊢
  by_cases c : e.val < 256 <;> simp only [hc, c, if_true, if_false, bind_tc_ok] <;> step as ⟨j, hj⟩ <;>
    refine spec_mono (Array.update_spec _ j _ (by scalar_tac)) fun r hr k hk => ?_ <;>
    rw [hr, co1, array_set _ _ (by scalar_tac), apply_ite IScalar.val, h0 k hk] <;> split_ifs <;> first | rfl | omega
end Rime.Mldsa87.MaskedForm.Tie.Steer

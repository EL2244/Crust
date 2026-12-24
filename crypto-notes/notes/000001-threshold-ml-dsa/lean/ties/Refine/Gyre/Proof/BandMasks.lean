import Refine.Gyre.Proof.Band
/-! # The masks: added to the responses, opened on the band, and taken off again -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre.Band (Inside verdict)
variable {b : band.Band} {pz pr : ℕ → Prop} {d w1 psi m m2 : Slice U32} {e : Slice I64} {D P M M' : ℕ → Fq}
  {W : ℕ → ZMod 16} {E : ℕ → ℤ}

theorem len_spec (hz : Lists b.z.val 1280 pz) (hr : Lists b.r.val 1536 pr) :
    band.Band.len b ⦃ n => n.val = b.z.val.length + b.r.val.length ⦄ := by
  unfold band.Band.len
  have := hz.length_le; have := hr.length_le
  step as ⟨n, hn⟩
  simpa using hn
theorem opens_spec (hz : Lists b.z.val 1280 pz) (hr : Lists b.r.val 1536 pr) :
    band.Band.opens b ⦃ s => s = true ↔ b.z.val.length + b.r.val.length ≤ 120 ⦄ := by
  unfold band.Band.opens
  have : band.CAP.val = 120 := by unfold band.CAP; rfl
  refine spec_bind (len_spec hz hr) fun n hn => (spec_ok _).2 ?_
  rw [decide_eq_true_iff, ← hn]
  show n.val ≤ band.CAP.val ↔ _
  omega
theorem is_empty_spec (hz : Lists b.z.val 1280 pz) (hr : Lists b.r.val 1536 pr) :
    band.Band.is_empty b ⦃ s => s = true ↔ b.z.val.length + b.r.val.length = 0 ⦄ := by
  unfold band.Band.is_empty
  refine spec_bind (len_spec hz hr) fun n hn => (spec_ok _).2 ?_
  rw [decide_eq_true_iff, ← hn]
  exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
theorem shares_spec (hz : Lists b.z.val 1280 pz) (hr : Lists b.r.val 1536 pr) (hm : Reads m.val 1280 M) (hm2 : Reads m2.val 1536 M') :
    band.Band.shares b m m2 ⦃ r => Holds r.val (b.z.val.map (fun i => M i.val) ++ b.r.val.map fun k => M' k.val) ⦄ := by
  unfold band.Band.shares band.Band.shares_loop0 band.Band.shares_loop1
  have := hz.length_le; have := hr.length_le
  refine spec_bind (len_spec hz hr) fun n _ => ?_
  step as ⟨o, eo⟩
  have step1 {l : List Usize} {F : ℕ → Fq} {k : ℕ} (hk : k < l.length) (w : List Fq) :
      w ++ (l.take (k + 1)).map (fun i => F i.val) = w ++ (l.take k).map (fun i => F i.val) ++ [F (l[k]!).val] := by
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.append_assoc, getElem!_pos l k hk]; rfl
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32) => Holds s.val ([] ++ (b.z.val.take k).map fun i => M i.val))
    (fun s => Holds s.val (b.z.val.map fun i => M i.val)) _ _ _ (by simp) (eo ▸ holds_nil) ?_ ?_) fun o1 h1 => ?_
  · intro k it it' s hk en h
    have hk : k.val < b.z.val.length := hk
    simp only [band.Band.shares_loop0.body, en, bind_tc_ok]
    refine spec_bind (read_place _ k hk) fun i hi => spec_bind (read_slice hm rfl (hi ▸ hz.lt hk)) fun y hy => ?_
    have := h.length
    simp only [List.nil_append, List.length_map, List.length_take] at this
    step as ⟨s', es⟩
    exact ⟨_, rfl, by rw [es, step1 hk, ← hi]; exact h.push hy⟩
  · intro it it' s en h
    simp only [band.Band.shares_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec U32) => Holds s.val (b.z.val.map (fun i => M i.val) ++
    (b.r.val.take k).map fun i => M' i.val)) _ _ _ _ (by simp) (by simpa using h1) ?_ ?_
  · intro k it it' s hk en h
    have hk : k.val < b.r.val.length := hk
    simp only [band.Band.shares_loop1.body, en, bind_tc_ok]
    refine spec_bind (read_place _ k hk) fun i hi => spec_bind (read_slice hm2 rfl (hi ▸ hr.lt hk)) fun y hy => ?_
    have := h.length
    simp only [List.length_append, List.length_map, List.length_take] at this
    step as ⟨s', es⟩
    exact ⟨_, rfl, by rw [es, step1 hk, ← hi]; exact h.push hy⟩
  · intro it it' s en h
    simp only [band.Band.shares_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem masked_spec {s : Slice U32} (hs : Has s.val 2816 P) (hm : Reads m.val 1280 M) (hm2 : Reads m2.val 1536 M') :
    band.masked s m m2 ⦃ r => Has r.val 2816 fun i => if i < 1280 then P i + 8 * M i else P i + 16 * M' (i - 1280) ⦄ := by
  unfold band.masked band.masked_loop0 band.masked_loop1
  have h1 := N1_val; have h2 := N2_val
  refine spec_bind (index_loop _ (fun k (x : Slice U32) => Has x.val 2816 fun i => if i < k then P i + 8 * M i else P i)
    (fun x => Has x.val 2816 fun i => if i < 1280 then P i + 8 * M i else P i) _ _ _ (by simp) (by simpa using hs) ?_ ?_)
    fun x hx => ?_
  · intro k it it' x hk en h
    simp only [band.masked_loop0.body, en, bind_tc_ok]
    refine spec_bind (read_slice h.reads rfl (by omega)) fun y hy => spec_bind (read_slice hm rfl (by omega)) fun u hu =>
      spec_bind (mul_is (is_lit 8#u32 8 rfl (by decide)) hu) fun v hv => spec_bind (add_is hy hv) fun w hw => ?_
    have := h.1
    step as ⟨x', ex⟩
    refine ⟨_, rfl, ?_⟩
    rw [ex, Slice.set_val_eq]
    refine (h.set (i := k.val) hw).congr fun i _ => ?_
    by_cases c : i = k.val
    · subst c; simp
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' x en h
    simp only [band.masked_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1 ▸ h⟩
  refine index_loop _ (fun k (x : Slice U32) => Has x.val 2816 fun i => if i < 1280 then P i + 8 * M i
    else if i < 1280 + k then P i + 16 * M' (i - 1280) else P i) _ _ _ _ (by simp)
    (hx.congr fun i _ => by split_ifs <;> first | rfl | (simp at *; omega)) ?_ ?_
  · intro k it it' x hk en h
    simp only [band.masked_loop1.body, en, bind_tc_ok]
    step as ⟨j, ej⟩
    refine spec_bind (read_slice h.reads (k := 1280 + k.val) (by omega) (by omega)) fun y hy =>
      spec_bind (read_slice hm2 rfl (by omega)) fun u hu =>
      spec_bind (mul_is (is_lit 16#u32 16 rfl (by decide)) hu) fun v hv => spec_bind (add_is hy hv) fun w hw => ?_
    have := h.1
    step as ⟨j', ej'⟩
    step as ⟨x', ex⟩
    refine ⟨_, rfl, ?_⟩
    rw [ex, Slice.set_val_eq, show j'.val = 1280 + k.val by omega]
    refine (h.set hw).congr fun i _ => ?_
    by_cases c : i = 1280 + k.val
    · subst c; simp
    · rw [Function.update_of_ne c]; exact if_congr Iff.rfl rfl (if_congr (by omega) rfl rfl)
  · intro it it' x en h
    simp only [band.masked_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.congr fun i hi => if_congr Iff.rfl rfl (if_pos (by omega))⟩
/-- A word modulo `2^k`, as the code forms it. -/
theorem cut_spec {x k : U32} {v : Fq} (hx : Is x v) (hk : k.val ≤ 15) {β : Type} (f : U32 → Result β) {Q : β → Prop}
    (h : ∀ y, Is y ((v.val % 2 ^ k.val : ℕ) : Fq) → f y ⦃ Q ⦄) : (do let i ← 1#u32 <<< k; let y ← x % i; f y) ⦃ Q ⦄ := by
  have hp : 2 ^ k.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) hk
  have h0 : 0 < 2 ^ k.val := by positivity
  step as ⟨i, ei⟩
  have ei : i.val = 2 ^ k.val := by
    rw [ei, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U32.size, U32.numBits]; omega
  step as ⟨y, ey⟩
  refine h y (is_lit y _ (by rw [ey, ei, hx.val]) ?_)
  have := Nat.mod_lt v.val h0
  unfold q; omega
theorem response_spec (hp : Reads psi.val 1280 P) (hm : Reads m.val 1280 M) : band.response psi m ⦃ r => Has r.val 1280
    fun i => (((P i - 8 * (((M i).val % 32768 : ℕ) : Fq)).val / 8 : ℕ) : Fq) - 523776 ⦄ := by
  unfold band.response band.response_loop
  have h1 := N1_val; have := CENTRE_val
  have m1 : band.MASK_BITS.val = 15 := by unfold band.MASK_BITS; rfl
  refine index_loop _ (fun k (s : alloc.vec.Vec U32) => Has s.val k
    fun i => (((P i - 8 * (((M i).val % 32768 : ℕ) : Fq)).val / 8 : ℕ) : Fq) - 523776) _ _ _ _ (by simp) has_nil ?_ ?_
  · intro k it it' s hk en h
    simp only [band.response_loop.body, en, bind_tc_ok, lift]
    refine spec_bind (read_slice hp rfl (by omega)) fun y hy => spec_bind (read_slice hm rfl (by omega)) fun u hu =>
      cut_spec hu (by omega) _ fun v hv => spec_bind (mul_is (is_lit 8#u32 8 rfl (by decide)) hv) fun w hw =>
      spec_bind (sub_is hy hw) fun x hx => ?_
    rw [m1] at hx
    obtain ⟨x1, x2⟩ := hx.wide
    push_cast at x1 x2
    generalize hX : (P k.val - 8 * (((M k.val).val % 32768 : ℕ) : Fq)).val = X at x1 x2
    step as ⟨i7, e7⟩
    have e7 : i7.val = (X / 8 : ℕ) := by rw [e7, x1, Int.tdiv_eq_ediv_of_nonneg (by omega)]; push_cast; rfl
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    refine spec_bind (rem_euclid_spec i8 i9 (by omega)) fun r hr => ?_
    have r1 : 0 ≤ r.val ∧ r.val < 8380417 := by rw [hr, e9]; omega
    have r2 : ((IScalar.hcast .U32 r).val : ℤ) = r.val := by
      rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
    refine spec_bind (push_has h ⟨by unfold q; omega, ?_⟩ (by omega)) fun s' hs => (spec_ok _).2 ⟨_, rfl, hs⟩
    rw [← Int.cast_natCast, r2, hr, e9, hX, show (8380417 : ℤ) = (q : ℕ) from rfl, ZMod.intCast_mod, e8, e7, this]
    push_cast; rfl
  · intro it it' s en h
    simp only [band.response_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1 ▸ h⟩
end Refine.Gyre

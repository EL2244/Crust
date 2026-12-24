import Refine.Pingo.Proof.Engine.Small
import Refine.Pingo.Proof.Wire.Reader
/-! # Tables of words, and vectors -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
variable {T : Type} [Inhabited T] (τ : Tower)

theorem bang_set (l : List T) (i j : ℕ) (x : T) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · subst j; rw [getElem!_pos _ _ (by simpa using h), List.getElem_set_self]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
/-- Entry i of row c. -/
def g2 {N M : Usize} (a : Std.Array (Std.Array T N) M) (c i : ℕ) : T := (a.val[c]!).val[i]!
theorem g2_row {N M : Usize} (a : Std.Array (Std.Array T N) M) (c : Usize) (hc : c.val < M.val) (r : Std.Array T N) (d i : ℕ) :
    g2 (a.set c r) d i = if d = c.val then r.val[i]! else g2 a d i := by
  unfold g2
  rw [Array.set_val_eq, bang_set _ _ _ _ (by simpa using hc)]
  split <;> rfl
theorem row_set {N : Usize} (r : Std.Array T N) (k : Usize) (hk : k.val < N.val) (x : T) (i : ℕ) :
    (r.set k x).val[i]! = if i = k.val then x else r.val[i]! := by
  rw [Array.set_val_eq, bang_set _ _ _ _ (by simpa using hk)]
theorem idx {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) : Array.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩; rw [hx, getElem!_pos _ _ (by simpa using h)]
theorem idx_mut {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_mut_usize a i ⦃ x b => x = a.val[i.val]! ∧ b = a.set i ⦄ := by
  step as ⟨x, b, hx, hb⟩; exact ⟨by rw [hx, getElem!_pos _ _ (by simpa using h)], hb⟩
theorem setSlice_bang (s t : List T) (i j : ℕ) (h : i + t.length ≤ s.length) :
    (s.setSlice! i t)[j]! = if i ≤ j ∧ j < i + t.length then t[j - i]! else s[j]! := by
  split
  · exact List.getElem!_setSlice!_middle _ _ _ _ (by omega)
  · by_cases c : j < i
    · exact List.getElem!_setSlice!_prefix _ _ _ _ c
    · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)
omit [Inhabited T] in
theorem vec_setSlice (q : alloc.vec.Vec T) (i : ℕ) (w : List T) : (q.setSlice! i w).val = q.val.setSlice! i w := by
  unfold alloc.vec.Vec.setSlice!; exact alloc.vec.Vec.from_val ..
theorem upd {N : Usize} (a : Std.Array T N) (i : Usize) (x : T) (h : i.val < N.val) : Array.update a i x ⦃ b => b = a.set i x ⦄ := by
  step*
theorem repeat_bang {N : Usize} (x : T) (i : ℕ) (h : i < N.val) : (Array.repeat N x).val[i]! = x := by
  rw [Array.repeat_val, getElem!_pos _ _ (by simpa using h), List.getElem_replicate]
theorem g2_repeat {N M : Usize} (x : T) (c i : ℕ) (hc : c < M.val) (hi : i < N.val) : g2 (Array.repeat M (Array.repeat N x)) c i = x := by
  rw [g2, repeat_bang _ _ hc, repeat_bang _ _ hi]
theorem side : check.SIDE.val = 32 := by simp [check.SIDE]
theorem plane_zero : plane τ 0 = 0 := by simp [plane, bitE]
theorem planes_zero {p : ℕ → ℕ} (h : ∀ c < 8, p c = 0) : planes τ p = 0 :=
  Finset.sum_eq_zero fun c hc => by rw [h c (Finset.mem_range.1 hc), plane_zero, mul_zero]

/-- Word i of plane c of a vector. -/
def vat (v : check.Vector) (c i : ℕ) : U32 := (v.planes.val[c]!).val[i]!
def Long (v : check.Vector) (n : ℕ) : Prop := ∀ c < 8, (v.planes.val[c]!).length = n
theorem room_spec {inst : core.marker.Copy T} {d : core.default.Default T} {x : T} (hd : d.default = ok x) (hc : inst.cloneInst.clone x = ok x)
    (n : Usize) : check.room inst d n ⦃ r => ∃ v, r = .Ok v ∧ v.val = List.replicate n.val x ⦄ := by
  unfold check.room
  simp only [alloc.vec.Vec.try_reserve_exact, core.result.Result.is_err, bind_tc_ok, hd, uncurry_apply_pair, Bool.false_eq_true, if_false]
  step as ⟨v, hv⟩
  exact ⟨v, rfl, by simpa [List.resize] using hv⟩
theorem vector_zero_spec (n : Usize) : check.Vector.zero n ⦃ r => ∃ v, r = .Ok v ∧ Long v n.val ∧ ∀ c < 8, ∀ i, (vat v c i).val = 0 ⦄ := by
  obtain ⟨r, e, v, rfl, hv⟩ := spec_imp_exists (room_spec (inst := core.marker.CopyU32) (d := core.default.DefaultU32) (x := 0#u32) rfl rfl n)
  unfold check.Vector.zero
  simp only [e, branch_ok, bind_tc_ok, spec_ok]
  have : ∀ c < 8, (Array.make 8#usize [v, v, v, v, v, v, v, v]).val[c]! = v := fun c hc => by interval_cases c <;> rfl
  refine ⟨_, rfl, fun c hc => by rw [this c hc]; simp [hv], fun c hc i => ?_⟩
  rw [vat, this c hc, hv]
  by_cases h : i < n.val
  · rw [getElem!_pos _ _ (by simpa using h)]; simp
  · rw [getElem!_neg _ _ (by simpa using h)]; rfl
theorem vector_runs_words {v n} (h : Long v n) (s k : Usize) (hk : k.val ≤ 32) : check.Vector.runs v s k ⦃ r =>
    ∀ c < 8, ∀ i < 32, (g2 r c i).val = if i < k.val ∧ s.val + i < n then (vat v c (s.val + i)).val else 0 ⦄ := by
  unfold check.Vector.runs
  step with idx as ⟨p, hp⟩
  have l : p.len.val = n := by rw [hp]; simpa using h 0 (by norm_num)
  have : (if s >= p.len then ok 0#usize else do let i ← p.len - s; if i < k then p.len - s else ok k) ⦃ m => m.val = min k.val (n - s.val) ⦄ := by
    split
    · simp only [spec_ok]; scalar_tac
    · step as ⟨i, hi⟩
      split
      · step as ⟨j, hj⟩; scalar_tac
      · simp only [spec_ok]; scalar_tac
  step with this as ⟨m, hm⟩
  unfold check.Vector.runs_loop
  refine index_loop _ (fun d (o : Runs) => ∀ c < 8, ∀ i < 32, (g2 o c i).val = if c < d ∧ i < m.val then (vat v c (s.val + i)).val else 0)
    _ _ _ _ (by simp) (fun c hc i hi => by rw [g2_repeat _ _ _ hc hi]; simp) ?_ ?_
  · intro d it it' o hd e ih
    have hd : d.val < 8 := by simpa using hd
    simp only [check.Vector.runs_loop.body, e, bind_tc_ok]
    split
    · have lv := h d.val hd
      step with idx_mut as ⟨a, b, ha, hb⟩
      step as ⟨t, back, h1, h2, h3⟩
      step with idx as ⟨q, hq⟩
      have lq : q.val.length = n := by rw [hq]; exact lv
      have big : n ≤ Usize.max := lq ▸ q.property
      have fit : s.val + m.val ≤ n := by scalar_tac
      step as ⟨j, hj⟩
      step as ⟨u, hu, hu'⟩
      have lu : u.val.length = m.val := by simpa [hj] using hu'
      have lt : t.length = u.length := by rw [h2]; exact lu.symm
      step as ⟨w, hw⟩
      refine ⟨_, rfl, fun c hc i hi => ?_⟩
      rw [hb, g2_row _ _ (by simpa using hd)]
      split
      · subst c
        rw [h3, hw, setSlice_bang _ _ _ _ (by simp [lu]; omega), lu]
        by_cases c1 : i < m.val
        · rw [if_pos (by omega), if_pos (by omega), hu, List.getElem!_slice _ _ _ _ (by omega), vat, ← hq]; rfl
        · have := ih d.val hd i hi
          rw [if_neg (by omega)] at this
          rw [if_neg (by omega), if_neg (by omega), ha]; exact this
      · rw [ih c hc i hi]; congr 1; simp; omega
    · refine (spec_ok _).2 ⟨_, rfl, fun c hc i hi => ?_⟩
      rw [ih c hc i hi, if_neg (by scalar_tac), if_neg (by scalar_tac)]
  · intro it it' o e ih
    simp only [check.Vector.runs_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, fun c hc i hi => ?_⟩
    rw [ih c hc i hi]; congr 1; simp; omega
theorem vector_runs_spec {v n X} (h : IsVector τ v n X) (s k : Usize) (hk : k.val ≤ 32) :
    check.Vector.runs v s k ⦃ r => ∀ i < 32, runAt τ r i = if i < k.val then X (s.val + i) else 0 ⦄ :=
  spec_mono (vector_runs_words h.1 s k hk) fun r hr i hi => by
    by_cases c : i < k.val ∧ s.val + i < n
    · rw [if_pos c.1, ← h.2.1 _ c.2]; exact planes_congr τ fun d hd => by have := hr d hd i hi; rwa [if_pos c] at this
    · rw [show (if i < k.val then X (s.val + i) else 0) = 0 by split; exact h.2.2 _ (by omega); rfl]
      exact planes_zero τ fun d hd => by have := hr d hd i hi; rwa [if_neg c] at this
theorem vector_put_spec {v n} (h : Long v n) (s : Usize) (x : Runs) (k : Usize) (hk : k.val ≤ 32) (hs : s.val + k.val ≤ n) :
    check.Vector.put v s x k ⦃ r => Long r n ∧ ∀ c < 8, ∀ i, vat r c i = if s.val ≤ i ∧ i < s.val + k.val then g2 x c (i - s.val) else vat v c i ⦄ := by
  unfold check.Vector.put check.Vector.put_loop
  refine index_loop _ (fun d (o : check.Vector) => Long o n ∧ ∀ c < 8, ∀ i,
    vat o c i = if c < d ∧ s.val ≤ i ∧ i < s.val + k.val then g2 x c (i - s.val) else vat v c i) _ _ _ _ (by simp) ⟨h, by simp⟩ ?_ ?_
  · rintro d it it' o hd e ⟨il, ih⟩
    have hd : d.val < 8 := by simpa using hd
    simp only [check.Vector.put_loop.body, e, bind_tc_ok]
    step with idx_mut as ⟨q, b, hq, hb⟩
    have lq : q.val.length = n := by rw [hq]; exact il d.val hd
    have big : n ≤ Usize.max := lq ▸ q.property
    step as ⟨j, hj⟩
    step as ⟨t, back, h1, h2, h3⟩
    step with idx as ⟨a, ha⟩
    step as ⟨u, hu, hu'⟩
    have lt : t.length = u.length := by rw [h2, hu', hj]; simp
    step as ⟨w, hw⟩
    have lw : w.val.length = k.val := by rw [hw]; simpa using hu'
    have row (c) : (b (back w)).val[c]! = if c = d.val then back w else o.planes.val[c]! := by
      rw [hb, Array.set_val_eq, bang_set _ _ _ _ (by simpa using hd)]
    refine ⟨_, rfl, fun c hc => ?_, fun c hc i => ?_⟩
    · rw [row]; split
      · simp [h3, lq]
      · exact il c hc
    · rw [vat, row]
      split
      · subst c
        have e3 : (back w).val = q.val.setSlice! s.val w.val := by rw [h3]; exact vec_setSlice ..
        rw [e3, setSlice_bang _ _ _ _ (by omega), lw]
        by_cases c1 : s.val ≤ i ∧ i < s.val + k.val
        · rw [if_pos c1, if_pos ⟨by omega, c1⟩, hw, hu, List.getElem!_slice _ _ _ _ (by simp; omega), g2, ← ha]; simp
        · have := ih d.val hd i
          rw [if_neg (by omega)] at this
          rw [if_neg c1, if_neg (by omega), ← this, vat, ← hq]
      · rw [← vat, ih c hc i]; congr 1; simp; omega
  · rintro it it' o e ⟨il, ih⟩
    simp only [check.Vector.put_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, il, fun c hc i => by rw [ih c hc i]; congr 1; simp; omega⟩
theorem vector_set_spec {v n} (h : Long v n) (s : Usize) (x : ext.Ext) (hs : s.val < n) :
    check.Vector.set v s x ⦃ r => Long r n ∧ ∀ c < 8, ∀ i, vat r c i = if i = s.val then x.val[c]! else vat v c i ⦄ := by
  unfold check.Vector.set check.Vector.set_loop
  refine index_loop _ (fun d (o : check.Vector × ext.Ext) => o.2 = x ∧ Long o.1 n ∧ ∀ c < 8, ∀ i,
    vat o.1 c i = if c < d ∧ i = s.val then x.val[c]! else vat v c i) _ _ _ _ (by simp) ⟨rfl, h, by simp⟩ ?_ ?_
  · rintro d it it' ⟨o, _⟩ hd e ⟨rfl, il, ih⟩
    have hd : d.val < 8 := by simpa using hd
    simp only [check.Vector.set_loop.body, e, bind_tc_ok]
    step with idx as ⟨a, ha⟩
    step with idx_mut as ⟨q, b, hq, hb⟩
    have lq : q.val.length = n := by rw [hq]; exact il d.val hd
    step as ⟨t, back, h1, h2⟩
    have row (c) : (b (back a)).val[c]! = if c = d.val then back a else o.planes.val[c]! := by
      rw [hb, Array.set_val_eq, bang_set _ _ _ _ (by simpa using hd)]
    refine ⟨_, rfl, rfl, fun c hc => ?_, fun c hc i => ?_⟩
    · rw [row]; split
      · simp [h2, lq]
      · exact il c hc
    · rw [vat, row]
      split
      · subst c
        have := ih d.val hd i
        rw [if_neg (by omega)] at this
        rw [h2, alloc.vec.Vec.set_val_eq, bang_set _ _ _ _ (by omega)]
        by_cases c1 : i = s.val
        · rw [if_pos c1, if_pos ⟨by omega, c1⟩, ha]
        · rw [if_neg c1, if_neg (by omega), ← this, vat, ← hq]
      · rw [← vat, ih c hc i]; congr 1; simp; omega
  · rintro it it' ⟨o, _⟩ e ⟨rfl, il, ih⟩
    simp only [check.Vector.set_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, il, fun c hc i => by rw [ih c hc i]; congr 1; simp; omega⟩
theorem vector_first_spec {v n X} (h : IsVector τ v n X) (hn : 0 < n) : check.Vector.first v ⦃ r => extVal τ r = X 0 ⦄ := by
  unfold check.Vector.first check.Vector.first_loop
  refine spec_bind (Pₘ := fun r => extVal τ r = X 0) ?_ fun r hr => (spec_ok _).2 hr
  refine index_loop _ (fun d (o : Std.Array U32 8#usize) => ∀ c < d, o.val[c]! = vat v c 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro d it it' o hd e ih
    have hd : d.val < 8 := by simpa using hd
    simp only [check.Vector.first_loop.body, e, bind_tc_ok]
    step with idx as ⟨q, hq⟩
    have lq : q.val.length = n := by rw [hq]; exact h.1 d.val hd
    step as ⟨a, ha⟩
    step with upd as ⟨b, hb⟩
    refine ⟨_, rfl, fun c hc => ?_⟩
    rw [hb, row_set _ _ (by simpa using hd)]
    split
    · subst c; rw [ha, vat, ← hq, getElem!_pos _ _ (by omega)]
    · exact ih c (by omega)
  · intro it it' o e ih
    simp only [check.Vector.first_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [← h.2.1 0 hn]; exact planes_congr τ fun c hc => by rw [ih c (by simpa using hc)]; rfl⟩

end Refine.Pingo.Eng

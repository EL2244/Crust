import NistP.Small.Aeneas.Portable.Inner
/-! # One turn of words::steps -/
namespace NistP.Small.Aeneas.Port
open _root_.Aeneas _root_.Aeneas.Std WP fastp

variable {E : Type} {L : Usize} {inst : words.Element E L} {prog tables : Slice U64} {in0 in1 : Slice U8}

def scans (L w v : ℕ) : List Op :=
  (List.range (w / 2 ^ 8 % 256)).map fun i => .scan (w / 2 ^ 16 % 65536 + L * i) (w / 2 ^ 32 % 65536 + L * i) (w / 2 ^ 48 + i) (v % 2 ^ 32) (v / 2 ^ 32)

abbrev Turn := ControlFlow (machine.Memory × Slice U8 × Usize × Usize × Usize × U64) (machine.Memory × Slice U8 × U64 × Usize)
def go (s : St) (pc start turns : Usize) : Turn := .cont (s.m, s.out, pc, start, turns, s.ok)

theorem fourth (x : U64) (h : x.val < 256) : core.num.U64.pow x 4#u32 ⦃ y => y.val = x.val ^ 4 ⦄ := by
  have : x.val ^ 4 < 256 ^ 4 := Nat.pow_lt_pow_left h (by decide)
  have b : UScalar.check_bounds .U64 (x.val ^ 4) := by simp [UScalar.check_bounds]; omega
  show UScalar.tryMk .U64 (x.val ^ 4) ⦃ _ ⦄
  simp only [UScalar.tryMk, UScalar.tryMkOpt, dif_pos b, Result.ofOption, spec_ok]; simp

theorem mul_code : words.steps.MUL ⦃ x => x = 14641#u64 ⦄ := by
  have : machine.MUL ⦃ x => x = 11#u64 ⦄ := by unfold machine.MUL; step*
  unfold words.steps.MUL
  exact andThen this fun _ h => h ▸ spec_mono (fourth _ (by decide)) fun _ e => UScalar.eq_of_val_eq e

theorem root {x y : U64} (k : U64) (h : y.val = x.val ^ 4) (e : y.val = k.val ^ 4) : x = k :=
  UScalar.eq_of_val_eq (Nat.pow_left_injective (by decide) (h.symm.trans e))

macro "rooted " h:ident : tactic => do
  let alts ← (Array.range 22).mapM fun k => `(tactic| cases root (UScalar.ofNat $(Lean.quote k)) $h (by decide))
  `(tactic| first $[| $alts:tactic]*)

theorem cast_small (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (h.trans_le (by rcases System.Platform.numBits_eq with e | e <;> simp [e]))

theorem mask {ty} (x c : UScalar ty) (k : ℕ) (h : c.val = 2 ^ k - 1) : (x &&& c).val = x.val % 2 ^ k := by
  rw [UScalar.val_and, h, Nat.and_two_pow_sub_one_eq_mod]

theorem At.mono {s N a} {P R : _ → Prop} (h : At s N a P) (k : ∀ x, P x → R x) : At s N a R := ⟨h.1, fun x e => k x (h.2 x e)⟩

theorem done {s : St} {pc q start turns : Usize} {P : Turn → Prop} (e : q.val = pc.val + 1) (h : U (pc.val + 1) fun q => P (go s q start turns)) :
    Result.ok (.cont (s.m, s.out, q, start, turns, s.ok)) ⦃ r => P r ⦄ := (spec_ok _).2 (h q e)

@[step] theorem wipe_spec (x : Slice U64) : system.wipe core.marker.CopyU64 core.default.DefaultU64 x ⦃ _ => True ⦄ := by
  unfold system.wipe arch.escape
  refine andThen (P := fun _ => True) (by simp [core.default.DefaultU64]) fun t _ => andThen (core.slice.Slice.fill.spec _ x t (by simp)) fun _ _ => by simp

theorem wiped {s : St} {pc q start turns d : Usize} {z : Nine} {P : Turn → Prop} (e : q.val = pc.val + 1) (h : To s d.val z.val fun s => U (pc.val + 1) fun q => P (go s q start turns)) :
    (do let v ← modulus.put (Array.to_slice s.m) d (Array.to_slice z)
        let _ ← system.wipe core.marker.CopyU64 core.default.DefaultU64 (Array.to_slice z)
        Result.ok (ControlFlow.cont (Array.from_slice s.m v, s.out, q, start, turns, s.ok) : Turn)) ⦃ r => P r ⦄ :=
  andThen (h.put _ (by simp)) fun v hv => andThen (wipe_spec _) fun _ _ => done (s := { s with m := Array.from_slice s.m v }) e hv

theorem body_spec (hL : L.val ≤ 9) {s : St} {pc start turns : Usize} {op : U64} (ht : turns.val < 256) (e : prog.val[pc.val]? = some op) {P : Turn → Prop}
    (h0 : op.val % 256 = 0 → U (op.val / 2 ^ 8 % 256) fun n => P (.done (s.m, s.out, s.ok, n)))
    (h18 : op.val % 256 = 18 → ∃ v : U64, prog.val[pc.val + 1]? = some v ∧ 0 < op.val / 2 ^ 8 % 256 ∧
      wps inst tables in0 in1 (fun t => U (pc.val + 2) fun q => P (go t q start turns)) (scans L.val op.val v.val) s)
    (h19 : op.val % 256 = 19 → 0 < op.val / 2 ^ 8 % 256 ∧ U (pc.val + 1) fun q => U (op.val / 2 ^ 8 % 256 - 1) fun t => P (go s q q t))
    (h20 : op.val % 256 = 20 → if turns.val = 0 then U (pc.val + 1) fun q => P (go s q start turns) else U (turns.val - 1) fun t => P (go s start start t))
    (hp : op.val % 256 ∉ [0, 18, 19, 20] → ∃ ops, plain L.val turns.val op.val = some ops ∧
      wps inst tables in0 in1 (fun t => U (pc.val + 1) fun q => P (go t q start turns)) ops s) :
    words.steps_loop0.body inst prog tables in0 in1 s.m s.out pc start turns s.ok ⦃ r => P r ⦄ := by
  obtain ⟨lt, e'⟩ := List.getElem?_eq_some_iff.1 e
  unfold words.steps_loop0.body
  step as ⟨op', eo⟩
  obtain rfl : op = op' := by rw [eo, e']
  iterate 10 step
  step as ⟨i10, e10⟩
  step as ⟨n, en⟩
  step as ⟨d, ed⟩
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨pc1, ep⟩
  step as ⟨code, ec⟩
  have lo : op.val < 2 ^ 64 := op.hBounds
  have hn : n.val = op.val / 2 ^ 8 % 256 := by
    have : i1.val = op.val / 2 ^ 8 % 256 := by rw [i1_post, mask _ _ 8 rfl, i_post, Nat.shiftRight_eq_div_pow]; rfl
    simp only [en, Array.make_val, List.getElem_cons_zero, i2_post]; rw [cast_small _ (by omega), this]
  have hd : d.val = op.val / 2 ^ 16 % 65536 := by
    have : i4.val = op.val / 2 ^ 16 % 65536 := by rw [i4_post, mask _ _ 16 rfl, i3_post, Nat.shiftRight_eq_div_pow]; rfl
    simp only [ed, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, i5_post]; rw [cast_small _ (by omega), this]
  have ha : a.val = op.val / 2 ^ 32 % 65536 := by
    have : i7.val = op.val / 2 ^ 32 % 65536 := by rw [i7_post, mask _ _ 16 rfl, i6_post, Nat.shiftRight_eq_div_pow]; rfl
    simp only [ea, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, i8_post]; rw [cast_small _ (by omega), this]
  have hb : b.val = op.val / 2 ^ 48 := by
    have : i9.val = op.val / 2 ^ 48 := by rw [i9_post, Nat.shiftRight_eq_div_pow]
    simp only [eb, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, e10]; rw [cast_small _ (by omega), this]
  have hc : op.val % 256 = code.val := by rw [ec, mask _ _ 8 rfl]; rfl
  have small : n.val < 256 ∧ d.val < 2 ^ 16 ∧ a.val < 2 ^ 16 ∧ b.val < 2 ^ 16 := by omega
  simp only [plain, scans, ← hn, ← hd, ← ha, ← hb, hc] at h0 h18 h19 h20 hp
  clear * - hL ht small h0 h18 h19 h20 hp ep
  have nb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> simp [e]
  have hr : code.val ≤ 21 := by
    by_contra c
    obtain ⟨_, e, -⟩ := hp (by simp; omega)
    split at e <;> first | omega | cases e
  refine andThen (fourth code (by omega)) fun c4 h4 => ?_
  simp only [arch.opaque, bind_tc_ok]
  split
  all_goals try rooted h4
  · exact (spec_ok _).2 (h0 rfl n rfl)
  all_goals try (obtain ⟨_, ⟨⟩, w⟩ := hp (of_decide_eq_true rfl))
  · simp only [lift, bind_tc_ok]
    exact andThen (At.el w) fun x hx => andThen hx.el fun y hy => andThen hy fun r hr => done (s := { s with ok := r }) ep hr
  · have w2 := w.2
    have w1 := w.1
    have same : a = 0#usize ↔ a.val = 0 := UScalar.eq_equiv ..
    split <;> rename_i z <;> rw [same] at z <;> [rw [if_pos z] at w1 w2; rw [if_neg z] at w1 w2] <;> rw [bind_tc_ok] <;> step as ⟨i, ei⟩ <;> step as ⟨x, p1, p2⟩ <;>
      exact andThen (w2 x (by simp [p1, List.slice, ei, seg])) fun r hr => by simp only [lift, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair]; exact wiped ep hr
  · have w1 := w.1
    step as ⟨i, ei⟩
    step as ⟨o, back, p1, p2, p3⟩
    simp only [lift, bind_tc_ok]
    refine andThen w.2.el fun x hx => andThen (hx o (by simp [p1, ei, seg, List.slice])) fun r hr => ?_
    refine done (s := { s with out := back r }) ep (hr.2 _ ?_)
    have := hr.1
    simp [p3, put, List.setSlice!]
    rw [min_eq_left (by simp only [Slice.length] at *; omega), List.take_length]
  · simp only [lift, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair]
    exact andThen (At.el w) fun x hx => andThen hx.el fun y hy => andThen hy fun r hr => wiped ep hr
  · simp only [lift, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair]
    exact andThen (At.el w) fun x hx => andThen hx.el fun y hy => andThen hy fun r hr => wiped ep hr
  · simp only [lift, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair]
    refine andThen (At.el w) fun x hx => andThen hx.el fun y hy => ?_
    have := hy.1
    step as ⟨t, p1, p2⟩
    exact andThen (hy.2 t (by simpa using p1) n rfl) fun r hr => wiped ep hr
  · rw [lift, bind_tc_ok]
    refine andThen (At.el w) fun x hx => ?_
    have := hx.1
    step as ⟨t, p1, p2⟩
    step as ⟨c, ec⟩
    step as ⟨k, ek⟩
    step as ⟨j, ej⟩
    have := hx.2 t (by simpa using p1) c (by rw [ec, mask _ _ 4 rfl]; rfl) k (by rw [ek, Nat.shiftRight_eq_div_pow])
    rw [show (n.val / 16 == 1) = decide (j = 1#usize) by simp [UScalar.eq_equiv, ej, Nat.shiftRight_eq_div_pow]; rfl, show d.val % 2048 = (d &&& 2047#usize).val from (mask _ _ 11 rfl).symm] at this
    exact andThen this fun r hr => by simp only [lift, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair]; exact wiped ep hr
  · refine andThen (At.nine w) fun x hx => ?_
    step as ⟨l, el⟩
    step as ⟨t, et⟩
    exact andThen (hx d rfl n rfl l (by rw [el, mask _ _ 8 rfl]; rfl) t (by rw [et, Nat.shiftRight_eq_div_pow])) fun m hm => done (s := { s with m := m }) ep hm
  · refine andThen (each_spec _ _ (fun _ => .set d.val a.val) s d d d _ _ hL (by simp; omega) w (fun i t R hi h => ?_)) fun m hm => done (s := { s with m := m }) ep hm
    obtain rfl : i = 0 := by simpa using hi
    refine ⟨h.1, fun x _ => ⟨h.1, fun y _ => ?_⟩⟩
    exact andThen (m := modulus.number (Array.to_slice t.m) a) (by simpa [machine.Memory.number, lift] using h.2.nine) fun z hz => hz
  · simp only [lift, bind_tc_ok]
    exact andThen (At.el w) fun x hx => andThen hx fun r hr => andThen hr.nine fun m hm => done (s := { s with m := m }) ep hm
  · refine andThen mul_code fun _ h => h ▸ ?_
    rw [if_pos rfl]
    exact andThen (each_spec _ _ _ s d a b L n hL (by omega) w (fun i t R _ h => h)) fun m hm => done (s := { s with m := m }) ep hm
  · refine andThen mul_code fun _ h => h ▸ ?_
    rw [if_neg (by decide)]
    exact andThen (each_spec _ _ _ s d a b 0#usize n hL (by simp; omega) w (fun i t R _ h => At.mono h fun x hx => by rw [show b.val + (0#usize).val * i = b.val by simp]; exact hx)) fun m hm => done (s := { s with m := m }) ep hm
  · exact andThen (each_spec _ _ _ s d a a L n hL (by omega) w (fun i t R _ h => At.mono h fun x hx => ⟨h.1, fun _ _ => hx⟩)) fun m hm => done (s := { s with m := m }) ep hm
  · exact andThen (each_spec _ _ _ s d a b L n hL (by omega) w (fun i t R _ h => h)) fun m hm => done (s := { s with m := m }) ep hm
  · exact andThen (each_spec _ _ _ s d a b L n hL (by omega) w (fun i t R _ h => h)) fun m hm => done (s := { s with m := m }) ep hm
  · exact andThen (each_spec _ _ _ s d a a L n hL (by omega) w (fun i t R _ h => At.mono h fun x hx => ⟨h.1, fun _ _ => (spec_ok _).2 hx⟩)) fun m hm => done (s := { s with m := m }) ep hm
  · have : b.val * turns.val ≤ 2 ^ 16 * 256 := Nat.mul_le_mul small.2.2.2.le ht.le
    step as ⟨i, ei⟩
    step as ⟨j, ej⟩
    rw [← ei, ← ej] at w
    refine andThen (each_spec _ _ _ s d d j 0#usize n hL (by simp; omega) w (fun i t R _ h => ?_)) fun m hm => done (s := { s with m := m }) ep hm
    obtain ⟨y, -, hy⟩ := At.get h
    exact ⟨by simpa using hy.1, fun _ _ => by rw [show j.val + (0#usize).val * i = j.val by simp]; exact At.mono h fun x hx => (spec_ok _).2 hx⟩
  · obtain ⟨v, e, h1, w⟩ := h18 rfl
    obtain ⟨lt, e'⟩ := List.getElem?_eq_some_iff.1 (ep ▸ e)
    step as ⟨v', ev⟩
    obtain rfl : v = v' := by rw [ev, e']
    step as ⟨i, ei⟩
    step as ⟨off, eo⟩
    have ho : off.val = v.val % 2 ^ 32 := by simp [eo, ei, UScalar.cast_val_eq]; rcases System.Platform.numBits_eq with e | e <;> simp [e]; omega
    have : off.val ≤ tables.length := by
      obtain ⟨k, hk⟩ : ∃ k, n.val = k + 1 := ⟨n.val - 1, by omega⟩
      rw [hk, List.range_succ_eq_map] at w
      have := w.2.1
      omega
    step as ⟨t, p1, p2⟩
    step as ⟨j, ej⟩
    step as ⟨size, es⟩
    step as ⟨q, eq⟩
    have hs : size.val = v.val / 2 ^ 32 := by
      have := v.hBounds
      rw [es, cast_small _ (by rw [ej, Nat.shiftRight_eq_div_pow]; simp at this; omega), ej, Nat.shiftRight_eq_div_pow]
    rw [← hs, ← ho] at w
    exact andThen (scans_spec s d a b size n _ t p1 hL (by omega) w) fun m hm => (spec_ok _).2 (hm q (by omega))
  · obtain ⟨_, e, w⟩ := hp (by decide)
    change (if n.val = 0 then none else some _) = _ at e
    split at e <;> cases e
    step as ⟨i, ei⟩
    step as ⟨j, ej⟩
    rw [← ei, ← ej] at w
    exact andThen (twice_spec s j n hL (by omega) w) fun m hm => done (s := { s with m := m }) ep hm
  · obtain ⟨h1, w⟩ := h19 rfl
    step as ⟨t, et⟩
    exact w pc1 ep t (by omega)
  · have w := h20 rfl
    split <;> rename_i z
    · rw [if_neg (by scalar_tac)] at w
      step as ⟨t, et⟩
      exact w t (by omega)
    · rw [if_pos (by scalar_tac)] at w
      exact done ep w
  · exfalso
    have : ∀ k ≤ 21, code.val = k → c4 = ⟨.ofNat 64 (k ^ 4)⟩ := fun k hk e => UScalar.eq_of_val_eq ((e ▸ h4).trans (Nat.mod_eq_of_lt ((Nat.pow_le_pow_left hk 4).trans_lt (by decide))).symm)
    have := this _ hr rfl
    interval_cases code.val <;> contradiction

end NistP.Small.Aeneas.Port

import Refine.MoulinMajorityFull.Proof.CheckLongSum
open Moulin moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)

theorem weighted_spec {x : Slice Kp} {y : Slice field.Fp} {n m : ℕ} {xs : ℕ → E4} {ys : ℕ → Moulin.Fp} (hx : Tab Is4 x.val n xs)
    (hy : Tab IsP y.val m ys) (hm : n ≤ m) (hn : n ≤ 2 ^ 25) : check.weighted x y ⦃ r => Is4 r (∑ i ∈ range n, ys i • xs i) ⦄ := by
  have lx := hx.len; have ly := hy.len
  have el : (Slice.len x).val = n := by simp [lx]
  unfold check.weighted
  refine spec_bind long_default fun s hs => ?_
  step as ⟨y1, e1, _⟩
  have hy1 : Tab IsP y1.val n ys := by
    rw [e1, el]; exact (hy.slice (a := 0) hm).congr fun i _ => by simp
  refine spec_bind (Pₘ := fun r => LongIs n r (∑ i ∈ range n, ys i • xs i)) ?_ fun r hr => long_reduced_spec hr (by omega)
  unfold check.weighted_loop
  refine span_loop _ (fun k s => LongIs k s (∑ i ∈ range k, ys i • xs i)) _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
  · intro i it it' s _ hi e h
    simp only [check.weighted_loop.body, e, bind_tc_ok]
    refine spec_bind (tab_slice _ _ hx (by omega)) fun _ a => spec_bind (tab_slice _ _ hy1 (by omega)) fun _ b => ?_
    refine spec_bind (add_scaled_spec h a b (by omega)) fun r hr => ?_
    exact (spec_ok _).2 ⟨r, rfl, by rwa [sum_range_succ]⟩
  · intro it it' s e h
    simp only [check.weighted_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, el ▸ h⟩

variable {xs ys : Slice check.Long} {x w : Slice Kp} {y : Slice field.Fp} {k k1 k2 n m : ℕ} {f g u W : ℕ → E4} {v : ℕ → Moulin.Fp}
theorem add_piece_spec {c : Kp} {t : E4} (hxs : Tab (LongIs k) xs.val k2 f) (hys : Tab (LongIs k) ys.val k2 g) (hc : Is4 c t)
    (hx : Tab Is4 x.val n u) (hy : Tab IsP y.val m v) (hn : k2 ≤ n) (hm : k2 ≤ m) (hk : k ≤ 2 ^ 25) :
    check.add_piece xs ys c x y ⦃ r => Tab (LongIs (k + 1)) r.1.val k2 (fun i => f i + t * u i) ∧
      Tab (LongIs (k + 1)) r.2.val k2 fun i => g i + v i • t ⦄ := by
  have := hxs.len; have lys := hys.len; have := hx.len; have := hy.len
  have el : (Slice.len xs).val = k2 := by simp [*]
  unfold check.add_piece
  refine spec_bind (kp_matrix hc) fun mx hmx => ?_
  step as ⟨ys1, back, e1, _, eb⟩
  step as ⟨x1, e2, _⟩
  step as ⟨y1, e3, _⟩
  rw [el] at e1 e2 e3
  have hys1 : Tab (LongIs k) ys1.val k2 g := by rw [e1]; exact (hys.slice (a := 0) le_rfl).congr fun i _ => by simp
  have hx1 : Tab Is4 x1.val k2 u := by rw [e2]; exact (hx.slice (a := 0) hn).congr fun i _ => by simp
  have hy1 : Tab IsP y1.val k2 v := by rw [e3]; exact (hy.slice (a := 0) hm).congr fun i _ => by simp
  let R (s : check.Long) (p : ℕ × E4) : Prop := LongIs p.1 s p.2
  refine spec_bind (Pₘ := fun r => Tab (LongIs (k + 1)) r.1.val k2 (fun i => f i + t * u i) ∧
      Tab (LongIs (k + 1)) r.2.val k2 fun i => g i + v i • t) ?_ ?_
  · unfold check.add_piece_loop
    refine span_loop _ (fun j (s : Slice check.Long × Slice check.Long) =>
      Tab R s.1.val k2 (fun i => if i < j then (k + 1, f i + t * u i) else (k, f i)) ∧
      Tab R s.2.val k2 (fun i => if i < j then (k + 1, g i + v i • t) else (k, g i))) _ _ _ _ (by simp) ⟨hxs, hys1⟩ ?_ ?_
    · rintro i it it' ⟨s1, s2⟩ _ hi e ⟨h1, h2⟩
      simp only [check.add_piece_loop.body, e, bind_tc_ok]
      refine spec_bind (tab_slice_mut _ _ h1 (by omega)) fun ⟨l, b1⟩ ⟨a1, e1⟩ => ?_
      refine spec_bind (tab_slice _ _ hx1 (by omega)) fun _ a => ?_
      rw [if_neg (lt_irrefl _)] at a1
      refine spec_bind (add_under_spec a1 a hmx hk) fun r1 hr1 => ?_
      refine spec_bind (tab_slice_mut _ _ h2 (by omega)) fun ⟨l', b2⟩ ⟨a2, e2⟩ => ?_
      refine spec_bind (tab_slice _ _ hy1 (by omega)) fun _ b => ?_
      rw [if_neg (lt_irrefl _)] at a2
      refine spec_bind (add_scaled_spec a2 hc b hk) fun r2 hr2 => ?_
      refine (spec_ok _).2 ⟨(b1 r1, b2 r2), rfl, ?_, ?_⟩
      · rw [e1]; exact h1.set (by simp only [Nat.lt_succ_self, if_true, R]; exact hr1) fun j _ _ => if_congr (by omega) rfl rfl
      · rw [e2]; exact h2.set (by simp only [Nat.lt_succ_self, if_true, R]; exact hr2) fun j _ _ => if_congr (by omega) rfl rfl
    · rintro it it' ⟨s1, s2⟩ e ⟨h1, h2⟩
      simp only [check.add_piece_loop.body, e, bind_tc_ok]
      rw [el] at h1 h2
      exact (spec_ok _).2 ⟨(s1, s2), rfl, ⟨h1.1, fun i hi => by simpa [R, h1.1 ▸ hi] using h1.2 i hi⟩,
        ⟨h2.1, fun i hi => by simpa [R, h2.1 ▸ hi] using h2.2 i hi⟩⟩
  · rintro ⟨s1, s2⟩ ⟨h1, h2⟩
    refine (spec_ok _).2 ⟨h1, ?_⟩
    have : (back s2).val = s2.val := by
      rw [eb]; have := h2.len
      simp [List.setSlice!, lys, this]
    exact this ▸ h2
theorem add_pieces_spec (hxs : Tab (LongIs 0) xs.val k2 fun _ => 0) (hys : Tab (LongIs 0) ys.val k2 fun _ => 0)
    (h1 : k1 ≤ 2 ^ 16) (h2 : k1 * k2 ≤ 2 ^ 25) (hw : Tab Is4 w.val k1 W) (hx : Tab Is4 x.val (k1 * k2) u)
    (hy : Tab IsP y.val (k1 * k2) v) : check.add_pieces xs ys w x y ⦃ r =>
      Tab (LongIs k1) r.1.val k2 (fun n => ∑ j ∈ range k1, W j * u (j * k2 + n)) ∧
      Tab (LongIs k1) r.2.val k2 fun n => ∑ j ∈ range k1, v (j * k2 + n) • W j ⦄ := by
  have := hxs.len; have := hw.len; have := hx.len; have := hy.len
  have el : (Slice.len xs).val = k2 := by simp [*]
  have ew : (Slice.len w).val = k1 := by simp [*]
  unfold check.add_pieces check.add_pieces_loop
  refine span_loop _ (fun j (s : Slice check.Long × Slice check.Long) =>
    Tab (LongIs j) s.1.val k2 (fun n => ∑ j ∈ range j, W j * u (j * k2 + n)) ∧
    Tab (LongIs j) s.2.val k2 fun n => ∑ j ∈ range j, v (j * k2 + n) • W j) _ _ _ _ (by simp) ⟨hxs, hys⟩ ?_ ?_
  · rintro i it it' ⟨s1, s2⟩ _ hi e ⟨a1, a2⟩
    have hb : k2 * i.val + k2 ≤ k1 * k2 := by nlinarith
    simp only [check.add_pieces_loop.body, e, bind_tc_ok]
    refine spec_bind (tab_slice _ _ hw (by omega)) fun _ a => ?_
    step as ⟨p, ep⟩
    step as ⟨x1, e1, _⟩
    step as ⟨q, eq⟩
    step as ⟨y1, e2, _⟩
    rw [el] at ep eq
    refine spec_bind (add_piece_spec a1 a2 a (e1 ▸ hx.drop p.val) (e2 ▸ hy.drop q.val) (by omega) (by omega) (by omega)) ?_
    rintro ⟨r1, r2⟩ ⟨b1, b2⟩
    exact (spec_ok _).2 ⟨(r1, r2), rfl, b1.congr fun n _ => by rw [sum_range_succ, ep, mul_comm k2],
      b2.congr fun n _ => by rw [sum_range_succ, eq, mul_comm k2]⟩
  · rintro it it' ⟨s1, s2⟩ e h
    simp only [check.add_pieces_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ew ▸ h⟩
theorem reduced_spec {c : Kp} {t : E4} (hc : Is4 c t) (hs : Tab (LongIs k) xs.val k2 f) (hk : k ≤ 2 ^ 26) (h2 : k2 ≤ 2 ^ 25) :
    check.reduced c xs ⦃ r => Tab Is4 r.val (k2 + 1) fun | 0 => t | n + 1 => f n ⦄ := by
  have := hs.len
  have el : (Slice.len xs).val = k2 := by simp [*]
  unfold check.reduced
  step as ⟨i1, e1⟩
  step as ⟨v0, e0⟩
  refine spec_bind (secret_push _ _ _ (by rw [e0]; show 0 < Usize.max; scalar_tac)) fun v1 e2 => ?_
  unfold check.reduced_loop
  refine span_loop _ (fun j (s : alloc.vec.Vec Kp) => Tab Is4 s.val (j + 1) fun | 0 => t | n + 1 => f n) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [e2, e0]; exact (Tab.nil _).push hc
  · intro i it it' s _ hi e h
    have := h.len
    simp only [check.reduced_loop.body, e, bind_tc_ok]
    refine spec_bind (tab_slice _ _ hs (by omega)) fun _ a => spec_bind (long_reduced_spec a hk) fun _ b => ?_
    step as ⟨r, er⟩
    exact ⟨r, rfl, er ▸ h.push b⟩
  · intro it it' s e h
    simp only [check.reduced_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, el ▸ h⟩

theorem fold_spec {w x : Slice Kp} {y : Slice field.Fp} {pair : Array Kp 2#usize} {k1 k2 : ℕ} {W xs : ℕ → E4}
    {ys : ℕ → Moulin.Fp} {x₀ y₀ : E4} (h0 : 0 < k1) (h1 : k1 ≤ 2 ^ 16) (h2 : k1 * k2 ≤ 2 ^ 25) (hw : Tab Is4 w.val k1 W)
    (hx : Tab Is4 x.val (k1 * k2) xs) (hy : Tab IsP y.val (k1 * k2) ys)
    (hp : Tab Is4 pair.val 2 fun i => if i = 0 then x₀ else y₀) : check.fold w x y pair ⦃ r =>
      Tab Is4 r.1.val (k2 + 1) (fun | 0 => x₀ | n + 1 => ∑ j ∈ range k1, W j * xs (j * k2 + n)) ∧
      Tab Is4 r.2.val (k2 + 1) fun | 0 => y₀ | n + 1 => ∑ j ∈ range k1, ys (j * k2 + n) • W j ⦄ := by
  have := hw.len; have := hy.len
  have hk : k2 ≤ 2 ^ 25 := by nlinarith
  unfold check.fold
  step as ⟨k, ek⟩
  have ek : k.val = k2 := by simp [*]
  refine spec_bind long_default fun l hl => spec_bind (alloc.vec.from_elem_spec _ l k rfl) fun v ⟨ev, _⟩ => ?_
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, secret.Secret.Insts.CoreOpsDerefDeref.deref,
    alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind long_default fun l' hl' => spec_bind (alloc.vec.from_elem_spec _ l' k rfl) fun v' ⟨ev', _⟩ => ?_
  rw [ek] at ev ev'
  have a1 : Tab (LongIs 0) v.slice.val k2 fun _ => 0 := (show v.slice.val = _ from ev) ▸ Tab.replicate fun _ _ => hl
  have a2 : Tab (LongIs 0) v'.slice.val k2 fun _ => 0 := (show v'.slice.val = _ from ev') ▸ Tab.replicate fun _ _ => hl'
  refine spec_bind (add_pieces_spec a1 a2 h1 h2 hw hx hy) fun ⟨s1, s2⟩ ⟨b1, b2⟩ => ?_
  refine spec_bind (tab_array _ _ hp (by decide)) fun _ p0 => ?_
  refine spec_bind (reduced_spec p0 (Tab.deref b1) (by omega) hk) fun r1 c1 => ?_
  refine spec_bind (tab_array _ _ hp (by decide)) fun _ p1 => ?_
  refine spec_bind (reduced_spec p1 (Tab.deref b2) (by omega) hk) fun r2 c2 => ?_
  exact (spec_ok _).2 ⟨c1, c2⟩
end Refine.MoulinMajorityFull.Check

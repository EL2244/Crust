import Refine.Yedoma.Proof.Sorting.FollowBase
/-! # The code follows the steps on lists of vectors -/
namespace Refine.Yedoma.Proof.Sorting
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop} {c : C} {s t : σ}

theorem cut_f (T : Tracks I G R) (h : R c s) {w : W} {i len : Usize} {k n b} (run : G.cut w k n s = some (b, t)) (ei : i.val = k)
    (en : len.val = n) : sort.cut I c w i len ⦃ a c' => a = b ∧ R c' t ⦄ := by
  subst ei en
  obtain ⟨x, u, r1, e⟩ := run_map.1 run
  cases e
  have hs := ((concat_small T r1).2 _ (List.mem_singleton.2 rfl)).1
  have := big16
  have := lanes_le
  simp only [lanes] at this
  unfold sort.cut
  step as ⟨i1, h1⟩
  step as ⟨l, hl⟩
  step with concat_f T h r1 as ⟨w', c', e1, e2⟩
  · simp [runs, hl, h1]
  · exact ⟨by rw [e1], e2⟩
theorem cuts_f (T : Tracks I G R) (h : R c s) {w : W} {i len : Usize} {k n b} (run : G.cuts w k n s = some (b, t)) (ei : i.val = k)
    (en : len.val = n) : sort.cuts I c w i len ⦃ a c' => a.val = b ∧ R c' t ∧ b.length = k ⦄ := by
  subst ei en
  have hb : b.length = i.val := by simpa using mapM_length run
  unfold sort.cuts sort.cuts_loop
  refine spec_mono (map_follows _ _ _ (fun x y u => x.2.val = y ∧ R x.1 u) (fun r => r.1.val = b ∧ R r.2 t) i _ (by simp) run ⟨rfl, h⟩ ?_ ?_)
    fun ⟨_, _⟩ h => ⟨h.1, h.2, hb⟩
  · rintro k it it' ⟨c1, out⟩ y u z u' hk e hy ⟨rfl, h1⟩ r1
    simp only [sort.cuts_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    simp only [List.length_range, List.getElem_range] at hk r1
    step with cut_f T h1 r1 as ⟨a, c2, e1, e2⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [ho, e1], e2⟩
  · rintro it it' ⟨c1, out⟩ e ⟨h1, h2⟩
    simp only [sort.cuts_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem join_f (T : Tracks I G R) (h : R c s) {l : Slice (Member W)} {len : Usize} {L n b} (run : G.join L n s = some (b, t))
    (e : l.val = L) (en : len.val = n) : sort.join I c l len ⦃ a c' => a = b ∧ R c' t ⦄ := by
  subst e en
  obtain ⟨ws, u, r1, r2⟩ := run_bind.1 run
  unfold sort.join sort.join_loop
  refine spec_bind (map_follows _ _ _ (fun x y u => x.2.val = y.map (·, 0#usize, len) ∧ R x.1 u)
    (fun r => r.2.val = ws.map (·, 0#usize, len) ∧ R r.1 u) _ _ (by simp) r1 ⟨rfl, h⟩ ?_ ?_) ?_
  · rintro k it it' ⟨c1, out⟩ y u z u' hk e hy ⟨ho, h1⟩ r1
    simp only [sort.join_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have : out.val.length = k.val := by dsimp only at ho; rw [ho]; simpa using hy
    step as ⟨x, hx⟩
    step with wire_f T h1 r1 as ⟨a, c2, e1, e2⟩
    step as ⟨o, ho'⟩
    exact ⟨_, rfl, by dsimp only at ho; simp [ho', ho, e1], e2⟩
  · rintro it it' ⟨c1, out⟩ e ⟨h1, h2⟩
    simp only [sort.join_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
  · rintro ⟨c1, out⟩ ⟨h1, h2⟩
    exact concat_f T h2 r2 (by dsimp only at h1; simp [runs, h1])
theorem sums_f (T : Tracks I G R) (h : R c s) {l : Slice (Member W)} {L b} (run : G.sums L s = some (b, t)) (e : l.val = L) :
    sort.sums I c l ⦃ a c' => a.val = b ∧ R c' t ∧ b.length = L.length ⦄ := by
  subst e
  obtain ⟨⟨b', x⟩, u, r1, e⟩ := run_map.1 run
  cases e
  unfold sort.sums sort.sums_loop
  refine list_follows _ _ _ (fun k x y u => x.2.1.val = y.1 ∧ x.2.2 = y.2 ∧ R x.1 u ∧ y.1.length = k) _ 0#usize _ _ (by simp) r1
    ⟨rfl, rfl, h, rfl⟩ ?_ ?_
  · rintro k it it' ⟨c1, out, sum⟩ ⟨y, y'⟩ u z u' - hk e ⟨rfl, rfl, h1, hy⟩ hk' r1
    obtain ⟨a, u'', r1, e'⟩ := run_bind.1 r1
    cases e'
    simp only [sort.sums_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    dsimp only at hy hk
    step as ⟨x, hx⟩
    step as ⟨l', hl'⟩
    step with xor_f T h1 r1 (l := l') (by simp [hl', hx]) (by simp) as ⟨a', c2, e1, e2⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by simp [ho, e1], e1, e2, by simp [hy]⟩
  · rintro it it' ⟨c1, out, sum⟩ e ⟨h1, -, h2, h3⟩
    simp only [sort.sums_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, by simpa using h3⟩
theorem lower_f (T : Tracks I G R) (h : R c s) {l : Slice (Member W)} {step : Usize} {L k b} (run : G.lowerBy L k s = some (b, t))
    (e : l.val = L) (ek : step.val = k) (hk : k ≤ l.val.length) :
    sort.lower I c l step ⦃ c' a => a.val = b ∧ R c' t ∧ b.length = L.length ⦄ := by
  subst e ek
  unfold sort.lower sort.lower_loop
  step as ⟨n, hn⟩
  refine range_follows _ _ (fun _ x y u => x.2.val = y ∧ R x.1 u ∧ y.length = l.val.length) _ n _ (by simpa using hn) run ⟨rfl, h, rfl⟩ ?_ ?_
  · rintro k it it' ⟨c1, out⟩ y u z u' hk' e ⟨rfl, h1, hy⟩ r1
    simp only [sort.lower_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    dsimp only at hy h1 r1
    step as ⟨i, hi⟩
    have hi : i.val = k.val &&& step.val := by rw [hi]; simp
    split
    · next h0 =>
      rw [if_pos (by rw [← hi, h0]; rfl)] at r1
      obtain ⟨a, u'', r1, e'⟩ := run_map.1 r1
      cases e'
      step as ⟨x, hx⟩
      step as ⟨j, hj⟩
      step as ⟨x', hx'⟩
      step as ⟨l', hl'⟩
      step with xor_f T h1 r1 (l := l') (by rw [hl', hx, hx', ← hj]; simp_lists) (by simp) as ⟨a', c2, e1, e2⟩
      step as ⟨o, ho⟩
      exact ⟨_, rfl, by simp [ho, e1], e2, by simp [hy]⟩
    · next h0 =>
      rw [if_neg (by rw [← hi]; intro h; exact h0 (by scalar_tac))] at r1
      cases r1
      exact (spec_ok _).2 ⟨_, rfl, rfl, h1, hy⟩
  · rintro it it' ⟨c1, out⟩ e ⟨h1, h2, h3⟩
    simp only [sort.lower_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3⟩
theorem hot_f (T : Tracks I G R) (h : R c s) {l : Slice (Member W)} {L b} (run : G.hot L s = some (b, t)) (e : l.val = L)
    (hl : L.length < 2 ^ 16) : sort.hot I c l ⦃ a c' => a.val = b ∧ R c' t ∧ b.length = L.length ⦄ := by
  subst e
  have := big16
  unfold sort.hot sort.hot_loop
  step with to_vec_f T as ⟨v, hv⟩
  refine loop.spec_decr_nat (fun x => l.val.length - x.2.2.val)
    (fun x => ∃ i y u, x.2.2.val = 2 ^ i ∧ i ≤ Nat.clog 2 l.val.length ∧ x.2.1.val = y ∧ y.length = l.val.length ∧ R x.1 u ∧
      (List.range' i (Nat.clog 2 l.val.length - i)).foldlM (fun l i => G.lowerBy l (2 ^ i)) y u = some (b, t)) _ _ _ ?_
    ⟨0, l.val, s, rfl, Nat.zero_le _, hv, rfl, h, by simpa [Gates.hot, List.range_eq_range'] using run⟩
  rintro ⟨c1, out, step⟩ ⟨i, y, u, hs, hi, rfl, hy, h1, rest⟩
  dsimp only at hs hy h1
  simp only [sort.hot_loop.body]
  split
  · next hlt =>
    have hlt : step.val < l.val.length := by scalar_tac
    have hi : i < Nat.clog 2 l.val.length := (Nat.lt_clog_iff_pow_lt (by decide)).2 (hs ▸ hlt)
    rw [show Nat.clog 2 l.val.length - i = (Nat.clog 2 l.val.length - (i + 1)) + 1 by omega, List.range'_succ] at rest
    obtain ⟨z, u', r1, rest⟩ := run_foldlM_cons.1 rest
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    step with lower_f T h1 r1 (l := out.slice) (step := step) rfl hs (by rw [← hs]; exact hlt.le.trans hy.ge) as ⟨c2, s1, e1, e2, e3⟩
    step as ⟨step1, hstep⟩
    have : 0 < step.val := by rw [hs]; positivity
    exact ⟨⟨i + 1, z, u', by rw [hstep, hs, pow_succ], hi, e1, by omega, e2, rest⟩, by omega⟩
  · next hlt =>
    have hlt : l.val.length ≤ 2 ^ i := by rw [← hs]; scalar_tac
    rw [show Nat.clog 2 l.val.length - i = 0 by have := Nat.clog_le_of_le_pow hlt; omega] at rest
    cases rest
    exact (spec_ok _).2 ⟨rfl, h1, hy⟩
theorem more_f (T : Tracks I G R) (h : R c s) {l : Slice (Member W)} {L b} (run : G.more L s = some (b, t)) (e : l.val = L)
    (hl : 1 ≤ L.length) : sort.above I c l ⦃ a c' => a.val = b ∧ R c' t ∧ b.length = L.length - 1 ⦄ := by
  subst e
  unfold sort.above sort.above_loop
  step as ⟨l1, h1, _⟩
  step with to_vec_f T as ⟨v, hv⟩
  have hv : v.val = l.val.tail := by rw [hv, h1]; simp
  refine from_follows _ _ (fun _ x y u => x.2.val = y ∧ R x.1 u ∧ y.length = l.val.length - 1) _ 1#usize _ _ run rfl
    (by simp [hv]; omega) ⟨hv, h, by simp⟩ ?_ ?_
  · rintro k it it' ⟨c1, out⟩ y u z u' hk0 hk' e ⟨rfl, h1, hy⟩ r1
    simp only [sort.above_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    dsimp only at hy h1 r1
    have hk : 1 ≤ k.val ∧ k.val < l.val.length - 1 := ⟨hk0, by omega⟩
    obtain ⟨a, u'', r1, e'⟩ := run_map.1 r1
    cases e'
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    step as ⟨j', hj'⟩
    step as ⟨x', hx'⟩
    step as ⟨l', hl'⟩
    have e1 : j.val = l.val.length - 2 - k.val := by scalar_tac
    have e2 : j'.val = l.val.length - 1 - k.val := by scalar_tac
    step with xor_f T h1 r1 (l := l') (by rw [hl', hx, hx', ← e1, ← e2]; simp_lists) (by simp) as ⟨a', c2, e3, e4⟩
    step as ⟨o, back, ho, hback⟩
    exact ⟨_, rfl, by simp [hback, e3, e1], e4, by simp [hy]⟩
  · rintro it it' ⟨c1, out⟩ e ⟨h1, h2, h3⟩
    simp only [sort.above_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3⟩
theorem pairs_at_f (i : core.marker.Copy W) (a b : Slice (Member W)) (k : Usize) : sort.pairs_at i a b k ⦃ r => r.val =
    ((List.range a.val.length).filter fun i => i ≤ k.val ∧ k.val - i < b.val.length).map fun i => (a.val[i]!, b.val[k.val - i]!) ⦄ := by
  unfold sort.pairs_at sort.pairs_at_loop
  refine index_loop _ (fun n x => x.val = ((List.range n).filter fun i => i ≤ k.val ∧ k.val - i < b.val.length).map
    fun i => (a.val[i]!, b.val[k.val - i]!)) _ 0#usize _ _ (by simp) rfl ?_ ?_
  · rintro j it it' out hj e ho
    have hj : j.val < a.val.length := by simpa using hj
    have : out.val.length ≤ j.val := by
      rw [ho]; exact (List.length_map ..).le.trans ((List.length_filter_le ..).trans (by simp))
    simp only [sort.pairs_at_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · next h1 =>
      have h1 : j.val ≤ k.val := by scalar_tac
      step as ⟨d, hd⟩
      split
      · next h2 =>
        have h2 : k.val - j.val < b.val.length := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨d', hd'⟩
        step as ⟨x', hx'⟩
        step as ⟨o, ho'⟩
        refine ⟨_, rfl, ?_⟩
        rw [ho', ho, hx, hx', List.range_succ, List.filter_append]
        simp [h1, h2, hd', hj]
      · next h2 =>
        have h2 : ¬ k.val - j.val < b.val.length := by scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, by rw [ho, List.range_succ, List.filter_append]; simp [h2]⟩
    · next h1 =>
      have h1 : ¬ j.val ≤ k.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by rw [ho, List.range_succ, List.filter_append]; simp [h1]⟩
  · rintro it it' out e ho
    simp only [sort.pairs_at_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
theorem both_f (T : Tracks I G R) (h : R c s) {x y : Slice (Member W)} {X Y b} (run : G.both X Y s = some (b, t)) (ex : x.val = X)
    (ey : y.val = Y) (hx : 1 ≤ X.length ∧ X.length < 2 ^ 15) (hy : Y.length < 2 ^ 15) :
    sort.both I c x y ⦃ a c' => a.val = b ∧ R c' t ∧ b.length = X.length + Y.length - 1 ⦄ := by
  subst ex ey
  have := big16
  have hb : b.length = x.val.length + y.val.length - 1 := by simpa using mapM_length run
  unfold sort.both sort.both_loop
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine spec_mono (map_follows _ _ _ (fun x y u => x.2.val = y ∧ R x.1 u) (fun r => r.1.val = b ∧ R r.2 t) j _ (by simp; scalar_tac) run
    ⟨rfl, h⟩ ?_ ?_) fun ⟨_, _⟩ h => ⟨h.1, h.2, hb⟩
  · rintro k it it' ⟨c1, out⟩ y u z u' hk e hy ⟨rfl, h1⟩ r1
    simp only [sort.both_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    simp only [List.length_range, List.getElem_range] at hk r1
    step with pairs_at_f as ⟨v, hv⟩
    step as ⟨l', hl'⟩
    step with place_f T h1 r1 (p := v.deref) (l := l') (by simpa using hv) (by rw [hl']; exact empty_val)
      (lt_of_le_of_lt ((List.length_map ..).le.trans (List.length_filter_le ..)) (by simp; omega)) (by simp) as ⟨a, c2, e1, e2⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [ho, e1], e2⟩
  · rintro it it' ⟨c1, out⟩ e ⟨h1, h2⟩
    simp only [sort.both_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem lesser_f (a b : Usize) : sort.lesser a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold sort.lesser
  split <;> simp <;> scalar_tac
theorem pairs_f (i : core.marker.Copy W) (a b : Slice (Member W)) : sort.pairs i a b ⦃ r => r.val = a.val.zip b.val ⦄ := by
  unfold sort.pairs sort.pairs_loop
  step with lesser_f as ⟨n, hn⟩
  have hn : n.val = min a.val.length b.val.length := by simpa using hn
  refine index_loop _ (fun n x => x.val = (a.val.zip b.val).take n) _ 0#usize _ _ (by simp) rfl ?_ ?_
  · rintro j it it' out hj e ho
    have : out.val.length ≤ j.val := by rw [ho]; simp
    simp only [sort.pairs_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨x', hx'⟩
    step as ⟨o, ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', ho, hx, hx', List.take_succ_eq_append_getElem (by simp; omega)]
    simp
  · rintro it it' out e ho
    simp only [sort.pairs_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, List.take_of_length_le (by simp [hn])]⟩
theorem inner_f (T : Tracks I G R) (h : R c s) {x y : Slice (Member W)} {X Y b} (run : G.inner X Y s = some (b, t)) (ex : x.val = X)
    (ey : y.val = Y) (hx : X.length < 2 ^ 16) : sort.inner I c x y ⦃ a c' => a = b ∧ R c' t ⦄ := by
  subst ex ey
  unfold sort.inner
  step with pairs_f as ⟨v, hv⟩
  step as ⟨l', hl'⟩
  exact place_f T h run (by simpa using hv) (by rw [hl']; exact empty_val) (by simp; omega) (by simp)
theorem fill_f (T : Tracks I G R) (h : R c s) {l : alloc.vec.Vec (Member W)} {ν : Member W} {L b} (run : G.fill ν L s = some (b, t))
    (e : l.val = L) (hl : 1 ≤ L.length ∧ L.length < 2 ^ 16) : sort.fill I c ν l ⦃ a c' => a.val = b ∧ R c' t ∧ b.length = L.length ⦄ := by
  subst e
  obtain ⟨a, u, r1, e⟩ := run_map.1 run
  cases e
  unfold sort.fill
  step as ⟨x, back, _, hback⟩
  step with xor_f T h r1 (l := (back ν).deref) (by simp [hback]) (by simpa using hl.2) as ⟨a', c2, e3, e4⟩
  have : (back ν).val.length = l.val.length := by simp [hback]
  step as ⟨x', back', _, hback'⟩
  exact ⟨by simp [hback, hback', e3], e4, by simp⟩
theorem gaps_f (T : Tracks I G R) (h : R c s) {x y : Slice (Member W)} {X Y b} (run : G.gaps X Y s = some (b, t)) (ex : x.val = X)
    (ey : y.val = Y) : sort.gaps I c x y ⦃ a c' => a.val = b ∧ R c' t ∧ b.length = X.length ⦄ := by
  subst ex ey
  have hb : b.length = x.val.length := by simpa using mapM_length run
  unfold sort.gaps sort.gaps_loop
  refine spec_mono (map_follows _ _ _ (fun x y u => x.2.val = y ∧ R x.1 u) (fun r => r.1.val = b ∧ R r.2 t) _ _ (by simp) run
    ⟨rfl, h⟩ ?_ ?_) fun ⟨_, _⟩ h => ⟨h.1, h.2, hb⟩
  · rintro k it it' ⟨c1, out⟩ y u z u' hk e hy ⟨rfl, h1⟩ r1
    simp only [sort.gaps_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    simp only [List.length_range, List.getElem_range] at hk r1
    dsimp only at hy
    refine spec_bind (?_ : _ ⦃ (a : C × Member W) => a.2 = z ∧ R a.1 u' ⦄) ?_
    · split
      · next h0 =>
        have h0 : k.val < y.val.length := by scalar_tac
        rw [if_pos h0] at r1
        step as ⟨p, hp⟩
        step as ⟨p', hp'⟩
        step as ⟨l', hl'⟩
        step with xor_f T h1 r1 (l := l') (by rw [hl', hp, hp']; simp_lists) (by simp) as ⟨a', c2, e3, e4⟩
        exact ⟨e3, e4⟩
      · next h0 =>
        rw [if_neg (by scalar_tac)] at r1
        cases r1
        step as ⟨p, hp⟩
        exact ⟨by rw [hp]; simp_lists, h1⟩
    · rintro ⟨c2, a⟩ ⟨rfl, e4⟩
      simp only [uncurry_apply_pair]
      step as ⟨o, ho⟩
      exact ⟨_, rfl, ho, e4⟩
  · rintro it it' ⟨c1, out⟩ e ⟨h1, h2⟩
    simp only [sort.gaps_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem blocks_f (T : Tracks I G R) (h : R c s) {w : W} {len cap : Usize} {n k b} (run : G.blocks w n k s = some (b, t))
    (en : len.val = n) (ek : cap.val = k) (hk : k ≤ 8) : sort.blocks I c w len cap ⦃ a c' => a.val = b ∧ R c' t ∧ b.length = k + 1 ⦄ := by
  subst en ek
  have := big16
  have h8 : sort.BLOCK.val = 8 := by simp [sort.BLOCK]
  obtain ⟨col, u1, r1, run⟩ := run_bind.1 run
  obtain ⟨d, u2, r2, run⟩ := run_bind.1 run
  obtain ⟨e, u3, r3, run⟩ := run_bind.1 run
  obtain ⟨o, u4, r4, run⟩ := run_bind.1 run
  cases run
  have hd := add_length r2
  unfold sort.blocks
  step with cuts_f T h r1 h8 rfl as ⟨col', c1, e1, h1, l1⟩
  step as ⟨y, hy⟩
  step as ⟨l', hl'⟩
  step with add_f T h1 r2 (l := l') (n := 4#usize) (by simp [hl', columnsOf, e1]) rfl (by simp) (by simp [hl', e1, l1])
    as ⟨d', sp, c2, e2, _, h2⟩
  step as ⟨i, hi⟩
  have loop' : sort.blocks_loop I ⟨1#usize, i⟩ c2 (alloc.slice.Slice.into_vec y) d' ⦃ c' x => x.val = e ∧ R c' u3 ∧ e.length = 9 ⦄ := by
    unfold sort.blocks_loop
    refine from_follows _ _ (fun k x y u => x.2.val = y ∧ R x.1 u ∧ y.length = k) _ 1#usize _ _ r3 rfl (by omega) ⟨by simp [hy, alloc.slice.Slice.into_vec], h2, rfl⟩ ?_ ?_
    · rintro k it it' ⟨c1, out⟩ y u z u' hk0 hk' e ⟨rfl, h1, hy⟩ r1
      simp only [sort.blocks_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      dsimp only at hy h1 r1
      have hk : 1 ≤ k.val ∧ k.val < 9 := ⟨hk0, by omega⟩
      have hlog : k.val.log2 < 4 ∧ 2 ^ k.val.log2 ≤ k.val :=
        ⟨(Nat.log2_lt (by omega)).2 (by omega), Nat.log2_self_le (by omega)⟩
      obtain ⟨a, u'', r1, e'⟩ := run_bind.1 r1
      cases e'
      step as ⟨j, hj⟩
      step as ⟨j1, hj1⟩
      have hj1 : j1.val = k.val.log2 := by rw [hj1, UScalar.cast_val_eq, hj]; exact Nat.mod_eq_of_lt (by scalar_tac)
      step as ⟨x, hx⟩
      have : j1.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
      step as ⟨j2, hj2⟩
      have hj2 : j2.val = 2 ^ k.val.log2 := by
        rw [hj2, hj1, Nat.shiftLeft_eq]; simp only [one_mul]; exact Nat.mod_eq_of_lt (by scalar_tac)
      step as ⟨j3, hj3⟩
      have : 0 < j2.val := by rw [hj2]; positivity
      step as ⟨x', hx'⟩
      step with mul_f T h1 r1 (x := x) (y := x') (by rw [hx, ← e2, ← hj1]; simp_lists) (by rw [hx', ← hj2, ← hj3]; simp_lists)
        as ⟨a', c2, e3, e4⟩
      step as ⟨o, ho⟩
      exact ⟨_, rfl, by rw [ho, e3], e4, by simp [hy]⟩
    · rintro it it' ⟨c1, out⟩ e ⟨h1, h2, h3⟩
      simp only [sort.blocks_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3⟩
  step with loop' as ⟨c3, e', e3, h3, l3⟩
  step with hot_f T h3 r4 (l := e'.deref) (by simpa using e3) (by omega) as ⟨o', c4, e4, h4, l4⟩
  step as ⟨k, hk'⟩
  step as ⟨o'', ho⟩
  exact ⟨by rw [ho, e4, hk'], h4, by simp; omega⟩
end Refine.Yedoma.Proof.Sorting

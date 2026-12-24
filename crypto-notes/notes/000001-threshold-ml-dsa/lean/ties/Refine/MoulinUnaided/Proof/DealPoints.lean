import Refine.MoulinUnaided.Proof.DealLists
import Refine.MoulinUnaided.Proof.Dealing
/-! # src/deal.rs: one-time encryption of points, and the test values -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
set_option linter.constructorNameAsVariable false

/-! ## Steps that can only fail in one way -/
theorem mapM_snoc {α β ε} (f : α → Except ε β) (l : List α) (a : α) :
    (l ++ [a]).mapM f = l.mapM f >>= fun xs => f a >>= fun y => pure (xs ++ [y]) := by
  simp [List.mapM_append]
theorem erase_snoc (a k j : ℕ) :
    (List.range' a (k + 1)).erase j = (List.range' a k).erase j ++ if a + k = j then [] else [a + k] := by
  rw [List.range'_concat, one_mul]
  split_ifs with c
  · have m : j ∉ List.range' a k := by simp; omega
    rw [List.erase_append_right _ m, List.erase_of_not_mem m, c]; simp
  · by_cases m : j ∈ List.range' a k
    · exact List.erase_append_left _ m
    · rw [List.erase_of_not_mem (by simp at m ⊢; omega), List.erase_of_not_mem m]
theorem zip_cut {α} (c : ℕ) : ∀ (l : List α) (y : Bytes) (k : ℕ), l.zip (cut (l.map fun _ => c) (y.drop (c * k))) =
    (l.zipIdx k).map fun x => (x.1, (y.drop (c * x.2)).take c)
  | [], _, _ => rfl
  | a :: l, y, k => by
    rw [List.map_cons, cut, List.zip_cons_cons, List.drop_drop, ← Nat.mul_succ, zip_cut c l y (k + 1)]; rfl
def isOk {T E} : core.result.Result T E → Bool | .Ok _ => true | .Err _ => false
theorem is_ok_eq {T E} (r : core.result.Result T E) : core.result.Result.is_ok r = ok (isOk r) := by cases r <;> rfl
theorem uniform_error {m n f e} (h : uniform m n f = .error e) : e = .Draw := by
  unfold uniform at h; split at h <;> cases h; rfl
theorem veils_error {O ch i j e} (h : veils O ch i j = .error e) : e = .Draw := by
  unfold veils at h
  rcases e1 : uniform P 5901 _ with a | ⟨x, s⟩ <;> rw [e1] at h
  · cases h; exact uniform_error e1
  · rcases e2 : uniform q 1301 s with a | b <;> simp only [ok_bind, e2] at h <;> cases h
    exact uniform_error e2

variable [X : Ext] {ty : UScalarTy} {I : moulin_core.field.Scalar (UScalar ty)} {m k : ℕ}
theorem uniform_ends (U : Uniform I m) {s f} (h : Yields s f) {c : Usize} (hc : c.val = k) (hk : k ≤ 2 ^ 30) :
    hash.uniform I s c ⦃ r => Ends (fun (v : alloc.vec.Vec _) x => Below m v.val x.1 ∧ Yields r.2 x.2) r.1 (uniform m k f) ⦄ := by
  refine spec_mono (U s f c k h hc hk) fun r ⟨h1, h2⟩ => ?_
  unfold uniform
  rcases e : draw m k f with _ | x <;> rw [e] at h2
  · rw [h2]; rfl
  · obtain ⟨v, e', hv⟩ := h2
    have full : k ≤ (kept m (2 * k + 1024) f).length := by
      unfold draw at e; split_ifs at e with c; exact c
    have : {j | k ≤ (kept m j f).length ∨ j = 2 * k + 1024} = {j | k ≤ (kept m j f).length} :=
      Set.ext fun j => ⟨fun c => c.elim id fun c => c ▸ full, .inl⟩
    unfold afterDraw at h1
    rw [e', ← this]; exact ⟨hv, h1⟩
theorem encrypt_spec (L : ScalarLaws I m) (U : Uniform I m)
    (write : ∀ (x : Slice _) (v : List (ZMod m)), Holding x.val v → v.length ≤ 2 ^ 20 → moulin_core.pack.write_values I x ⦃ r => bytes r.val = packMod v ⦄)
    (out : alloc.vec.Vec U8) {v : Slice (UScalar ty)} {x : Fin k → ZMod m} (hv : Below m v.val x) (hk : k ≤ 2 ^ 20)
    (room : out.val.length + (k * bitsOf m + 7) / 8 ≤ Usize.max) {s f} (h : Yields s f) :
    deal.encrypt I out v s ⦃ r => match uniform m k f with
      | .ok y => r.1 = .Ok () ∧ bytes r.2.1.val = bytes out.val ++ packMod (List.ofFn (y.1 + x)) ∧ Yields r.2.2 y.2
      | .error _ => r.1 = .Err .Draw ∧ r.2.1 = out ⦄ := by
  unfold deal.encrypt deal.encrypt_loop
  refine spec_bind (uniform_ends U h (c := v.len) hv.length (by omega)) fun ⟨r, s'⟩ hr => ?_
  rcases e : uniform m k f with a | y <;> rw [e] at hr <;> cases r <;> simp only [Ends] at hr <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 ⟨by rw [hr, uniform_error e], rfl⟩
  refine spec_bind (set_loop Word (fun s : alloc.vec.Vec _ => s.val) y.1 (y.1 + x) _ (b := v.len) hv.length hr.1.upto ?_ ?_) fun z hz => ?_
  · intro i it it' s hi len e hs
    simp only [deal.encrypt_loop.body, e, bind_tc_ok, secret_deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
      Std.uncurry_apply_pair]
    step as ⟨a, ha⟩
    refine spec_bind (hv.upto.slice_index hi) fun b hb => ?_
    refine spec_bind (L.add (ha ▸ hs) hb) fun c hc => ?_
    step as ⟨_, back, _, hback⟩
    exact ⟨_, c, rfl, by simp [hback], hc⟩
  · intro it it' s e; simp only [deal.encrypt_loop.body, e, bind_tc_ok]; rfl
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (write _ _ (by simpa using Holding.of hz.below) (by simpa using hk)) fun u hu => ?_
  have lu : u.val.length = (k * bitsOf m + 7) / 8 := by rw [← bytes_length, hu, packed_length, List.length_ofFn]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o ho => (spec_ok _).2 ⟨rfl, ?_, hr.2⟩
  rw [ho, deref_val, ← hu]; simp [bytes]
theorem decrypt_spec (L : ScalarLaws I m) (U : Uniform I m)
    (read : ∀ (y : Slice U8), y.val.length ≤ 2 ^ 20 →
      moulin_core.pack.read_into I y (alloc.vec.Vec.new _) ⦃ r => Holding r.val (readMod m (bytes y.val)) ⦄)
    {v : Slice (UScalar ty)} {x : Fin k → ZMod m} (hv : Below m v.val x) (hk : k ≤ 2 ^ 20) {y : Slice U8}
    (hy : y.val.length ≤ 2 ^ 20) (count : 8 * y.val.length / bitsOf m = k) {s f} (h : Yields s f) :
    deal.decrypt I v y s ⦃ r => match uniform m k f with
      | .ok z => r.1 = .Ok () ∧ Below m r.2.1.val (x + (fun i : Fin k => (readMod m (bytes y.val)).getD i.val 0) - z.1) ∧ Yields r.2.2 z.2
      | .error _ => r.1 = .Err .Draw ∧ r.2.1 = v ⦄ := by
  unfold deal.decrypt deal.decrypt_loop
  refine spec_bind (uniform_ends U h (c := v.len) hv.length (by omega)) fun ⟨r, s'⟩ hr => ?_
  rcases e : uniform m k f with a | z <;> rw [e] at hr <;> cases r <;> simp only [Ends] at hr <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 ⟨by rw [hr, uniform_error e], rfl⟩
  refine spec_bind (read y hy) fun u hu => ?_
  have hb := hu.below (n := k) (by rw [readMod_length, bytes_length, count])
  refine spec_bind (set_loop Word (fun s : Slice _ => s.val) x _ _ (b := v.len) hv.length hv.upto ?_ ?_) fun t ht =>
    (spec_ok _).2 ⟨rfl, ht.below, hr.2⟩
  · intro i it it' s hi len e hs
    simp only [deal.decrypt_loop.body, e, bind_tc_ok, secret_deref]
    step as ⟨a, ha⟩
    refine spec_bind (hb.upto.vec_index hi) fun b hb => ?_
    refine spec_bind (L.add (ha ▸ hs) hb) fun c hc => ?_
    refine spec_bind (hr.1.upto.vec_index hi) fun d hd => ?_
    refine spec_bind (L.sub hc hd) fun g hg => ?_
    step as ⟨s1, h1⟩
    exact ⟨_, g, rfl, by simp [h1], hg⟩
  · intro it it' s e; simp only [deal.decrypt_loop.body, e, bind_tc_ok]; rfl

theorem dealt_p_size : rounds.DEALT_P ⦃ i => i.val = 5901 ⦄ := by unfold rounds.DEALT_P share.SHARE_P rounds.TESTS_P placement.DEAL_SUMS; step*
theorem dealt_q_size : rounds.DEALT_Q ⦃ i => i.val = 1301 ⦄ := by
  unfold rounds.DEALT_Q share.SHARE_Q rounds.TESTS_Q moulin_core.fips.LEN_L moulin_core.fips.L moulin_core.fips.N; step*
theorem zero_below {n : Usize} {z : UScalar ty} [NeZero m] (hz : z.val = 0) (hn : n.val = k) :
    Below m (List.replicate n.val z) (0 : Fin k → ZMod m) := by
  subst hn; exact List.ext_getElem (by simp [nats]) fun i _ _ => by simp [nats, hz]
theorem points_zero' : deal.Points.zero ⦃ p => PointsIs p 0 ⦄ := by
  unfold deal.Points.zero
  refine spec_bind dealt_p_size fun i hi => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ i rfl) fun v hv => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind dealt_q_size fun j hj => spec_bind (alloc.vec.from_elem_spec _ _ j rfl) fun u hu => (spec_ok _).2 ?_
  exact ⟨hv.1 ▸ zero_below fp_zero hi, hu.1 ▸ zero_below (by unfold moulin_core.field.Fq.ZERO; rfl) hj⟩
theorem inner_spec {a b : Slice U64} {g : Fin 5895 → Fp} {x : Fin 5901 → Fp} (ha : Below P a.val g) (hb : Below P b.val x) :
    deal.inner a b ⦃ r => Word r (∑ i : Fin 5895, g i * x (i.castLE (by norm_num))) ⦄ := by
  unfold deal.inner deal.inner_loop
  refine spec_mono (sum_loop Word (fun i : Fin 5895 => g i * x (i.castLE (by norm_num))) _ (o := 0) rfl
    (by simpa using ha.length) fp_zero ?_ ?_) fun r hr => hr.congr (zero_add _)
  · intro i j it it' s y hi e hs
    have lt : i.val < 5895 := by omega
    obtain rfl : j = ⟨i.val, lt⟩ := Fin.ext (by simp; omega)
    simp only [deal.inner_loop.body, e, bind_tc_ok]
    refine spec_bind (ha.upto.slice_index (by omega)) fun u hu => ?_
    refine spec_bind (hb.upto.slice_index (i := i) (by omega)) fun v hv => ?_
    refine spec_bind (fp_mul hu hv) fun z hz => spec_bind (fp_add hs hz) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' s e; simp only [deal.inner_loop.body, e, bind_tc_ok]; rfl

variable (w : Wide)
include w
theorem dealing_weights_spec (t : toss.Coin) : keygen.program.dealing_weights t ⦃ r => Ends (fun (v : alloc.vec.Vec (alloc.vec.Vec U64)) gs =>
    List.Forall₂ (fun (a : alloc.vec.Vec U64) g => Below P a.val g) v.val gs ∧ gs.length = 6) r (dealWeights calls (coinOf t)) ⦄ := by
  have km : placement.KEY_WITH_MACS ⦃ i => i.val = 5895 ⦄ := by unfold placement.KEY_WITH_MACS placement.KEY_VECTOR; step*
  obtain ⟨c, ec, hc⟩ := spec_imp_exists km
  have one (i : Usize) (hi : i.val < 2 ^ 16) := uniform_ends uniform_p
    (MoulinUnaided.yields_opened 136#usize (by decide) ((coinOf t).stream calls i.val 0)) hc (by norm_num)
  unfold keygen.program.dealing_weights dealWeights
  simp only [coin_stream t (i := 1#usize) (r := 0#usize) (by simp), coin_stream t (i := 2#usize) (r := 0#usize) (by simp),
    coin_stream t (i := 3#usize) (r := 0#usize) (by simp), coin_stream t (i := 4#usize) (r := 0#usize) (by simp),
    coin_stream t (i := 5#usize) (r := 0#usize) (by simp), coin_stream t (i := 6#usize) (r := 0#usize) (by simp), ec, bind_tc_ok,
    show List.range' 1 6 = [1, 2, 3, 4, 5, 6] from rfl, List.mapM_cons, List.mapM_nil]
  refine spec_bind (one 1#usize (by simp)) fun ⟨r1, _⟩ h1 => ?_
  replace h1 : Ends _ r1 (uniform P 5895 ((coinOf t).stream calls 1 0)) := h1
  rcases e1 : uniform P 5895 ((coinOf t).stream calls 1 0) with a | y1 <;> rw [e1] at h1 <;> cases r1 <;> simp only [Ends] at h1 <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 h1
  refine spec_bind (one 2#usize (by simp)) fun ⟨r2, _⟩ h2 => ?_
  replace h2 : Ends _ r2 (uniform P 5895 ((coinOf t).stream calls 2 0)) := h2
  rcases e2 : uniform P 5895 ((coinOf t).stream calls 2 0) with a | y2 <;> rw [e2] at h2 <;> cases r2 <;> simp only [Ends] at h2 <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 h2
  refine spec_bind (one 3#usize (by simp)) fun ⟨r3, _⟩ h3 => ?_
  replace h3 : Ends _ r3 (uniform P 5895 ((coinOf t).stream calls 3 0)) := h3
  rcases e3 : uniform P 5895 ((coinOf t).stream calls 3 0) with a | y3 <;> rw [e3] at h3 <;> cases r3 <;> simp only [Ends] at h3 <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 h3
  refine spec_bind (one 4#usize (by simp)) fun ⟨r4, _⟩ h4 => ?_
  replace h4 : Ends _ r4 (uniform P 5895 ((coinOf t).stream calls 4 0)) := h4
  rcases e4 : uniform P 5895 ((coinOf t).stream calls 4 0) with a | y4 <;> rw [e4] at h4 <;> cases r4 <;> simp only [Ends] at h4 <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 h4
  refine spec_bind (one 5#usize (by simp)) fun ⟨r5, _⟩ h5 => ?_
  replace h5 : Ends _ r5 (uniform P 5895 ((coinOf t).stream calls 5 0)) := h5
  rcases e5 : uniform P 5895 ((coinOf t).stream calls 5 0) with a | y5 <;> rw [e5] at h5 <;> cases r5 <;> simp only [Ends] at h5 <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 h5
  refine spec_bind (one 6#usize (by simp)) fun ⟨r6, _⟩ h6 => ?_
  replace h6 : Ends _ r6 (uniform P 5895 ((coinOf t).stream calls 6 0)) := h6
  rcases e6 : uniform P 5895 ((coinOf t).stream calls 6 0) with a | y6 <;> rw [e6] at h6 <;> cases r6 <;> simp only [Ends] at h6 <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 h6
  simp only [secret_deref, bind_tc_ok, Std.lift]
  refine spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun a ha => spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun b hb =>
    spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun d hd => spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun e he =>
    spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun f hf => spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun g hg => (spec_ok _).2 ⟨?_, rfl⟩
  rw [deref_val] at ha hb hd he hf hg
  exact .cons (ha ▸ h1.1) (.cons (hb ▸ h2.1) (.cons (hd ▸ h3.1) (.cons (he ▸ h4.1) (.cons (hf ▸ h5.1) (.cons (hg ▸ h6.1) .nil)))))
theorem test_values_of {p x} (h : PointsIs p x) (t) : deal.Points.test_values p t ⦃ r =>
    Ends (fun y z => bytes y.val = z ∧ y.val.length = 33) r (testValues calls (coinOf t) x) ⦄ := by
  have big := usize_big
  unfold deal.Points.test_values deal.Points.test_values_loop testValues
  refine spec_bind (dealing_weights_spec w t) fun r hr => ?_
  rcases e : dealWeights calls (coinOf t) with a | gs <;> rw [e] at hr <;> cases r <;> simp only [Ends] at hr <;>
    simp only [asks, bind_tc_ok]
  · exact (spec_ok _).2 hr
  rename_i v
  obtain ⟨hv, l3⟩ := hr
  have lv : v.val.length = 6 := hv.length_eq.trans l3
  refine spec_bind (push_loop Word (fun s : alloc.vec.Vec _ => s.val) (fun l : Fin 6 =>
    x.1 (.ofNat _ (5895 + l)) + ∑ i : Fin 5895, (gs[l.val]'(by omega)) i * x.1 (i.castLE (by norm_num))) _ (tests_p w) rfl ?_ ?_) fun u hu => ?_
  · intro i it it' s hi e len
    simp only [deal.Points.test_values_loop.body, e, bind_tc_ok, secret_deref]
    have sp : share.SHARE_P.val = 5895 := by unfold share.SHARE_P; rfl
    step as ⟨j, hj⟩
    refine spec_bind (h.1.upto.vec_index (i := j) (by omega)) fun a ha => ?_
    step as ⟨g, hg⟩
    refine spec_bind (inner_spec (g := gs[i.val]'(by omega)) (x := x.1) (by
      rw [deref_val, hg]; exact (List.forall₂_iff_get.1 hv).2 i.val _ _) (by simpa using h.1)) fun b hb => ?_
    refine spec_bind (fp_add ha hb) fun c hc => ?_
    step as ⟨s', hs'⟩
    exact ⟨_, c, rfl, hs', hc.congr (congrArg (x.1 · + _) (Fin.ext (by simp [hj, sp]; omega)))⟩
  · intro it it' s e; simp only [deal.Points.test_values_loop.body, e, bind_tc_ok]; rfl
  refine spec_bind (write_values_p (by simpa using Holding.of hu.below) (by simp; omega)) fun y hy => (spec_ok _).2 ⟨hy.trans ?_, ?_⟩
  · match gs, l3 with
    | [_, _, _, _, _, _], _ => rfl
  · rw [← bytes_length, hy, packed_length]; simp [bitsOf_P]

/-! ## Dealing and taking points -/
omit X w in
theorem uniform_some {m n f x} (e : draw m n f = some x) : uniform m n f = .ok (x, afterDraw m n f) := by
  have full : n ≤ (kept m (2 * n + 1024) f).length := by
    unfold draw at e; split_ifs at e with c; exact c
  have : {j | n ≤ (kept m j f).length ∨ j = 2 * n + 1024} = {j | n ≤ (kept m j f).length} :=
    Set.ext fun j => ⟨fun c => c.elim id fun c => c ▸ full, .inl⟩
  unfold uniform afterDraw; rw [e, this]
omit X w in
theorem shareOut_eq {m k} (x : Fin k → ZMod m) (t n : ℕ) (f : Stream) : shareOut x t n f =
    if ∀ e < t - 1, (draw m k ((afterDraw m k)^[e] f)).isSome then .ok fun j => if j < n then
      x + ∑ e ∈ Finset.range (t - 1), ((j + 1 : ℕ) : ZMod m) ^ (t - 1 - e) • (draw m k ((afterDraw m k)^[e] f)).getD 0 else 0
    else .error .Draw := by
  have fold (r : ℕ) : (List.range r).foldlM (fun (z : (ℕ → Fin k → ZMod m) × Stream) _ => (do
      let y ← uniform m k z.2
      pure (fun j => ((j + 1 : ℕ) : ZMod m) • (z.1 j + y.1), y.2) : Except Abort _)) (fun _ => 0, f) =
      if ∀ e < r, (draw m k ((afterDraw m k)^[e] f)).isSome then .ok (fun j =>
        acc (fun e => (draw m k ((afterDraw m k)^[e] f)).getD 0) r ((j + 1 : ℕ) : ZMod m), (afterDraw m k)^[r] f)
      else .error .Draw := by
    induction r with
    | zero => simp [acc]; rfl
    | succ r ih =>
      rw [List.range_succ, List.foldlM_append, ih]
      by_cases c : ∀ e < r, (draw m k ((afterDraw m k)^[e] f)).isSome
      · rw [if_pos c, ok_bind, List.foldlM_cons]
        rcases e : draw m k ((afterDraw m k)^[r] f) with _ | y
        · rw [if_neg fun a => by simpa [e] using a r r.lt_succ_self]; simp only [uniform, e]; rfl
        · rw [if_pos fun a ha => (Nat.lt_succ_iff_lt_or_eq.1 ha).elim (c a) fun b => by rw [b, e]; rfl, uniform_some e,
            Function.iterate_succ_apply']
          simp only [acc_succ, e]; rfl
      · rw [if_neg c, if_neg fun a => c fun e he => a e (he.trans r.lt_succ_self)]; rfl
  refine (congrArg (· >>= _) (fold (t - 1))).trans ?_
  split_ifs
  · exact congrArg Except.ok (funext fun j => if_congr Iff.rfl (add_comm ..) rfl)
  · rfl
theorem share_out_ends (D : Deal I m) {v : Slice (UScalar ty)} {x : Fin k → ZMod m} (hv : Below m v.val x) (hk : k ≤ 2 ^ 30) {t n : Usize}
    (hn : n.val ≤ 128) {s f} (h : Yields s f) : convert.share_out I v t n s ⦃ r => Ends (fun (p : alloc.vec.Vec (alloc.vec.Vec _)) g =>
      p.val.length = n.val ∧ ∀ j (hj : j < p.val.length), Below m p.val[j].val (g j)) r.1 (shareOut x t.val n.val f) ⦄ := by
  refine spec_mono (D k v x t n s f hv hk hn h) fun r ⟨_, hr⟩ => ?_
  rw [shareOut_eq]
  split_ifs at hr ⊢
  · obtain ⟨p, e, hp⟩ := hr
    have len : p.val.length = n.val := by simpa using hp.length_eq
    rw [e]
    refine ⟨len, fun j hj => ?_⟩
    have := (List.forall₂_iff_get.1 hp).2 j hj (by simpa [len] using hj)
    simpa [len ▸ hj] using this
  · rw [hr]; rfl

variable {n : channel.Channel} {ch : Chan} (hn : ChannelIs n ch) (hp : ch.party)
include hn hp
theorem key_stream_spec {j : Usize} (hj : j.val ∈ ch.parties.others .all ch.place) (b : Bool) :
    channel.Channel.key_stream n j b ⦃ s => Yields s (calls.prf (ch.key j.val) (purpose "encrypt")
      [ch.sid, ch.parties.number (if b then ch.place else j.val), ch.parties.number (if b then j.val else ch.place)]) ⦄ := by
  have lab : bytes labels.ENCRYPT.val = purpose "encrypt" := by unfold labels.ENCRYPT; rw [toStr_bytes _ (by decide)]; decide
  have me : n.place.val ∈ ch.parties.places .all := hn.place ▸ (hn.keys hp).1
  have it := (mem_others.1 hj).2
  have are : PartiesAre n.parties ch.parties := ⟨hn.parties, hn.fine⟩
  unfold channel.Channel.key_stream
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
  all_goals
    refine spec_bind (number_bytes_spec are (by assumption)) fun a ha => spec_bind (number_bytes_spec are (by assumption)) fun c hc => ?_
    refine spec_bind (key_spec hn hp hj) fun y hy => spec_mono (answers.prf _ _ _) fun s hs => ?_
    rw [hy, lab] at hs
    simpa [parts, ha, hc, hn.sid, hn.place] using hs
/-- The points that an entry hides. -/
def veiled (e : Bytes) : Points := (fun i => (readMod P (e.take 32456)).getD i 0, fun i => (readMod q (e.drop 32456)).getD i 0)
theorem add_from_spec {p x} (h : PointsIs p x) {j : Usize} (hj : j.val ∈ ch.parties.others .all ch.place) {e : Slice U8}
    (he : e.val.length = 36197) : deal.Points.add_from p n j e ⦃ r => match veils calls ch j.val ch.place with
      | .ok v => r.1 = .Ok () ∧ PointsIs r.2 (x + (veiled (bytes e.val) - v))
      | .error _ => r.1 = .Err .Draw ∧ ∃ z, PointsIs r.2 z ⦄ := by
  have big := usize_big
  unfold deal.Points.add_from veils
  refine spec_bind dealt_p_size fun i hi => spec_bind (vector_values i) fun v hv => ?_
  have c1 : v.count.val = 5901 := (congrArg Form.count hv).trans hi
  have c2 : v.bits.val = 44 := (congrArg Form.bits hv).trans bitsOf_P
  refine spec_bind (vector_len (by rw [c1, c2]; omega)) fun c hc => ?_
  replace hc : c.val = 32456 := by rw [hc, hv, hi]; simp [Form.len, Form.mod, bitsOf_P]
  refine spec_bind (key_stream_spec w hn hp hj false) fun s hs => ?_
  rw [if_neg (mem_others.1 hj).1]
  simp only [Bool.false_eq_true, if_false] at hs
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok,
    Std.uncurry_apply_pair]
  step as ⟨a, ha⟩
  have ha' : a.val = e.val.take 32456 := by rw [ha, hc]; simp [List.slice]
  refine spec_bind (decrypt_spec laws_p uniform_p (fun y hy => by
    simpa using read_into_p y (out := alloc.vec.Vec.new _) (v := []) rfl (by omega) (by simp)) (x := x.1)
    h.1 (by norm_num) (y := a) (by simp [ha', he]) (by simp [ha', he, bitsOf_P]) hs) ?_
  rintro ⟨r, u, s'⟩ hr
  generalize uniform P 5901 _ = z at hr ⊢
  rcases z with _ | ⟨y1, g⟩
  · obtain ⟨rfl, rfl⟩ := hr
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, x, h.1, h.2⟩
  obtain ⟨rfl, hu, hs'⟩ := hr
  simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, ok_bind]
  step as ⟨b, hb⟩
  have hb' : b.val = e.val.drop 32456 := by rw [hb, hc]
  refine spec_bind (decrypt_spec laws_q uniform_q (fun y hy => by
    simpa using read_into_q y (out := alloc.vec.Vec.new _) (v := []) rfl (by omega) (by simp)) (x := x.2)
    h.2 (by norm_num) (y := b) (by simp [hb', he]) (by simp [hb', he, bitsOf_q]) hs') ?_
  rintro ⟨r, u', _⟩ hr
  generalize uniform q 1301 _ = z at hr ⊢
  rcases z with _ | ⟨y2, _⟩
  · obtain ⟨rfl, rfl⟩ := hr
    exact (spec_ok _).2 ⟨rfl, (_, x.2), hu, h.2⟩
  obtain ⟨rfl, hu', -⟩ := hr
  rw [ha', bytes, List.map_take] at hu
  rw [hb', bytes, List.map_drop] at hu'
  refine (spec_ok _).2 ⟨rfl, ?_, ?_⟩
  · rw [add_sub_assoc] at hu; exact hu
  · rw [add_sub_assoc] at hu'; exact hu'
theorem encrypt_to_spec {j : Usize} (hj : j.val ∈ ch.parties.others .all ch.place) {a : Slice U64} {b : Slice U32} {x : Points}
    (ha : Below P a.val x.1) (hb : Below q b.val x.2) (out : alloc.vec.Vec U8) (room : out.val.length ≤ 2 ^ 30) :
    deal.encrypt_to n j a b out ⦃ r => r.2.val.length ≤ out.val.length + 36197 ∧ match veils calls ch ch.place j.val with
      | .ok v => r.1 = .Ok () ∧ bytes r.2.val = bytes out.val ++ (packMod (List.ofFn (v.1 + x.1)) ++ packMod (List.ofFn (v.2 + x.2)))
      | .error _ => r.1 = .Err .Draw ⦄ := by
  have big := usize_big
  unfold deal.encrypt_to veils
  refine spec_bind (key_stream_spec w hn hp hj true) fun s hs => ?_
  rw [if_pos rfl]
  simp only [if_true] at hs
  refine spec_bind (encrypt_spec laws_p uniform_p (fun y v h l => write_values_p h (by omega)) out ha (by norm_num)
    (by rw [bitsOf_P]; omega) hs) ?_
  rintro ⟨r, o, s'⟩ hr
  generalize uniform P 5901 _ = z at hr ⊢
  rcases z with _ | ⟨y1, g⟩
  · obtain ⟨rfl, rfl⟩ := hr
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨Nat.le_add_right .., rfl⟩
  obtain ⟨rfl, ho, hs'⟩ := hr
  have lo : o.val.length = out.val.length + 32456 := by
    rw [← bytes_length, ho, List.length_append, packed_length, bytes_length, List.length_ofFn, bitsOf_P]
  simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, ok_bind]
  refine spec_bind (encrypt_spec laws_q uniform_q (fun y v h l => write_values_q h (by omega)) o hb (by norm_num)
    (by rw [bitsOf_q]; omega) hs') ?_
  rintro ⟨r, o', _⟩ hr
  generalize uniform q 1301 _ = z at hr ⊢
  rcases z with _ | ⟨y2, _⟩
  · obtain ⟨rfl, rfl⟩ := hr
    exact (spec_ok _).2 ⟨by dsimp only at lo ⊢; omega, rfl⟩
  obtain ⟨rfl, ho', -⟩ := hr
  refine (spec_ok _).2 ⟨?_, rfl, by rw [← List.append_assoc, ← ho]; exact ho'⟩
  dsimp only at ho' ⊢
  rw [← bytes_length, ho', List.length_append, packed_length, bytes_length, List.length_ofFn, bitsOf_q, lo]
omit X w hn hp in
theorem erase_le {a k c j : ℕ} (h : k ≤ c) : ((List.range' a k).erase j).length ≤ ((List.range' a c).erase j).length :=
  ((List.range'_sublist_right.2 h).erase j).length_le
omit hn hp in
theorem dealt_entry_spec {L l fs s} {i k : Usize} (hl : Heard ch fs L l) (hf : fs[i.val]? = some (dealt s)) {c : ℕ}
    (hc : (l.own.getD i.val []).length = 36197 * c) (hk : k.val < c) (few : c ≤ 256) : channel.Landed.handed L i k ⦃ y =>
      bytes y.val = ((l.own.getD i.val []).drop (36197 * k.val)).take 36197 ∧ y.val.length = 36197 ⦄ := by
  obtain ⟨h, -, rfl⟩ := hl
  obtain ⟨hi, ef⟩ := List.getElem?_eq_some_iff.1 hf
  have hi' : i.val < L.fields.val.length := h.fields.size ▸ hi
  have big := usize_big
  unfold channel.Landed.handed
  step as ⟨f, e⟩
  have ent : formsOf f.entry.val = [.mod P 5901, .mod q 1301] := congrArg Field.entry ((e ▸ h.fields.get hi' : fieldOf f = _).trans ef)
  have l36 : len [.mod P 5901, .mod q 1301] = 36197 := by simp [len, Form.len, Form.mod, bitsOf_P, bitsOf_q]
  refine spec_bind (len_spec (l := f.entry.deref) (by
    rw [deref_val, ent]; simp [Form.mod, bitsOf_P, bitsOf_q]; omega) (by rw [deref_val, ent, l36]; omega)) fun z hz => ?_
  rw [deref_val, ent, l36] at hz
  refine spec_bind (private_spec w h hi) fun y hy => ?_
  have ly : y.val.length = 36197 * c := by rw [← hc, ← hy, bytes_length]
  have m1 : z.val * k.val = 36197 * k.val := by rw [hz]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have m2 : z.val * b.val = 36197 * (k.val + 1) := by rw [hz, hb]
  step as ⟨d, hd⟩
  step as ⟨u, hu, lu⟩
  refine ⟨?_, by scalar_tac⟩
  rw [hu, ← hy, List.slice, bytes, bytes, List.map_take, List.map_drop, show d.val - a.val = 36197 by omega, ha, m1]
theorem add_dealt_of {p x s L l fs} {i : Usize} (h : PointsIs p x) (hl : Heard ch fs L l) (hi : i.val + 1 = fs.length)
    (hf : fs[i.val]? = some (dealt s)) (gets : ch.place ∈ ch.parties.places s) :
    deal.Points.add_dealt p n L i ⦃ r => Ends (fun _ z => PointsIs r.2 z) r.1 (addDealt calls ch x (l.tail 1)) ⦄ := by
  have big := usize_big
  have few := others_le hn.fine .signers ch.place
  have ns : n.parties.signers.val.length = ch.parties.signers.length := PartiesAre.signers ⟨hn.parties, hn.fine⟩
  have small := hn.fine.1
  have others : ch.parties.others .signers ch.place = (List.range' 0 ch.parties.signers.length).erase ch.place := by
    rw [← List.range_eq_range']; rfl
  have own : (l.own.getD i.val []).length = 36197 * (ch.parties.others .signers ch.place).length := by
    have := ((hl.2.1.2 i _ (hl.2.2 ▸ hf)).2 hp).1
    rw [this]
    simp [Field.own, dealt, plain, gets, len, Form.len, Form.mod, bitsOf_P, bitsOf_q, mul_comm]
  have tail : l.tail 1 = l.own.getD i.val [] := by
    have c : l.own.length = i.val + 1 := by rw [hl.1.counts.2, hl.2.2, hi]
    rw [Landed.tail, hl.2.2, ← hi, Nat.add_sub_cancel, List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega),
      List.getD_eq_getElem _ _ (by omega)]; simp
  set y := l.own.getD i.val []
  let F (z : ℕ × ℕ) : Except Abort Points := veils calls ch z.1 ch.place >>= fun v =>
    pure (veiled ((y.drop (36197 * z.2)).take 36197) - v)
  have spec : addDealt calls ch x (l.tail 1) =
      (ch.parties.others .signers ch.place).zipIdx.mapM F >>= fun t => pure (x + t.sum) := by
    have := zip_cut 36197 (ch.parties.others .signers ch.place) y 0
    rw [Nat.mul_zero, List.drop_zero] at this
    rw [tail, addDealt]
    simp only [show 32456 + 3741 = 36197 from rfl, this, List.mapM_map]; rfl
  rw [spec, others]
  unfold deal.Points.add_dealt deal.Points.add_dealt_loop
  refine spec_bind (index_loop _ (fun k (z : deal.Points × Usize × Bool) =>
      z.2.1.val = ((List.range' 0 k).erase ch.place).length ∧ match ((List.range' 0 k).erase ch.place).zipIdx.mapM F with
      | .ok t => z.2.2 = true ∧ PointsIs z.1 (x + t.sum) | .error e => e = .Draw ∧ z.2.2 = false ∧ ∃ u, PointsIs z.1 u)
    (fun z => match ((List.range' 0 ch.parties.signers.length).erase ch.place).zipIdx.mapM F with
      | .ok t => z.2 = true ∧ PointsIs z.1 (x + t.sum) | .error e => e = .Draw ∧ z.2 = false)
    _ _ _ (by simp) ⟨rfl, rfl, by simpa using h⟩ ?_ ?_) ?_
  · rintro j it it' ⟨p', k, drawn⟩ hj e ⟨hk, inv⟩
    replace hj : j.val < ch.parties.signers.length := ns ▸ hj
    dsimp only at hk inv
    simp only [deal.Points.add_dealt_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have step := erase_snoc 0 j.val ch.place
    rw [Nat.zero_add] at step
    split
    swap
    · have c : j.val = ch.place := by rw [← hn.place]; scalar_tac
      rw [if_pos c, List.append_nil] at step
      exact (spec_ok _).2 ⟨_, rfl, by rw [step]; exact ⟨hk, inv⟩⟩
    have c : j.val ≠ ch.place := by rw [← hn.place]; scalar_tac
    rw [if_neg c] at step
    have room := erase_le (a := 0) (j := ch.place) (show j.val + 1 ≤ ch.parties.signers.length from hj)
    rw [step, List.length_append, List.length_singleton, ← others] at room
    refine spec_bind (dealt_entry_spec w hl hf own (k := k) (by omega) few) fun u ⟨hu, lu⟩ => ?_
    replace hu : bytes u.val = (y.drop (36197 * k.val)).take 36197 := hu
    have mem : j.val ∈ ch.parties.others .all ch.place := others_all (s := .signers) (mem_others.2 ⟨c, List.mem_range.2 hj⟩)
    obtain ⟨x', hx', same⟩ : ∃ x', PointsIs p' x' ∧ ∀ t, ((List.range' 0 j.val).erase ch.place).zipIdx.mapM F = .ok t → x' = x + t.sum := by
      generalize List.mapM F _ = o at inv
      rcases o with _ | t
      · obtain ⟨-, -, u, hu⟩ := inv; exact ⟨u, hu, fun _ e => by cases e⟩
      · exact ⟨_, inv.2, fun _ e => by rw [Except.ok.inj e]⟩
    refine spec_bind (add_from_spec w hn hp hx' mem lu) ?_
    rintro ⟨r, p''⟩ hr
    simp only [Std.uncurry_apply_pair, is_ok_eq, bind_tc_ok]
    refine spec_bind (Usize.add_spec (x := k) (y := 1#usize) (show k.val + 1 ≤ _ by omega)) fun k' hk' => (spec_ok _).2 ?_
    refine ⟨_, rfl, by rw [step, List.length_append, ← hk]; exact hk', ?_⟩
    rw [step, List.zipIdx_append, List.zipIdx_singleton, mapM_snoc, Nat.zero_add, ← hk]
    generalize List.mapM F _ = o at inv same ⊢
    simp only [F, ← hu]
    have err := @veils_error calls ch j.val ch.place
    generalize veils calls ch j.val ch.place = v at hr err
    rcases o with a | t <;> rcases v with b | v
    · exact ⟨inv.1, by simp [inv.2.1], hr.2⟩
    · exact ⟨inv.1, by simp [inv.2.1], _, hr.2⟩
    · exact ⟨err rfl, by simp [show r = _ from hr.1, isOk], hr.2⟩
    · obtain rfl := same t rfl
      refine ⟨by simp [inv.1, show r = _ from hr.1, isOk], ?_⟩
      rw [List.sum_append, List.sum_singleton, ← add_assoc]; exact hr.2
  · rintro it it' ⟨p', k, drawn⟩ e ⟨-, inv⟩
    simp only [deal.Points.add_dealt_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show (alloc.vec.Vec.len n.parties.signers).val = ch.parties.signers.length from ns] at inv
    generalize List.mapM F _ = o at inv ⊢
    rcases o with _ | _
    exacts [⟨inv.1, inv.2.1⟩, inv]
  rintro ⟨p', drawn⟩ inv
  simp only [Std.uncurry_apply_pair, check_eq, bind_tc_ok]
  generalize List.mapM F _ = o at inv ⊢
  rcases o with _ | _
  · obtain ⟨rfl, rfl⟩ := inv; exact (spec_ok _).2 rfl
  · obtain ⟨rfl, hz⟩ := inv; exact (spec_ok _).2 hz
theorem deal_of' {c C} (hc : CoinsIs c C) {r R} (hr : ComIs r R) (s) (hs : (ch.parties.places (sideOf s)).length = R.N) {m : Slice U64} {x}
    (hm : Below P m.val x) {v : Slice I128} {z} (hv : IntsAre v.val z) (small : size z ≤ 2 ^ 61) : deal.deal n c s r m v ⦃ y =>
      Ends (fun a b => bytes a.1.val = b.1 ∧ PointsIs a.2 b.2 ∧ b.1.length = 36197 * (ch.parties.others (sideOf s) ch.place).length) y
      (dealOut calls ch C (sideOf s) R x z) ⦄ := by
  have big := usize_big
  have few : R.N ≤ 128 := hr.2.2.2.2.1
  have two : 2 ≤ R.N := hr.2.2.1.trans hr.2.2.2.1
  have lv : v.val.length = 1301 := hv.length
  unfold deal.deal deal.deal_loop0 dealOut
  simp only [secret_new, bind_tc_ok, Std.lift, secret_deref]
  refine spec_bind (push_loop Word (fun s : alloc.vec.Vec U32 => s.val) (fun i : Fin 1301 => (z i : Fq)) _ (b := v.len) lv rfl ?_ ?_)
    fun u hu => ?_
  · intro i it it' s hi e len
    simp only [deal.deal_loop0.body, e, bind_tc_ok]
    refine spec_bind (hv.upto.slice_index hi) fun a ha => ?_
    have : (z ⟨i.val, hi⟩).natAbs ≤ size z := Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ _)
    refine spec_bind (of_wide_spec laws_q (by norm_num) (by norm_num) (w := a) (by rw [ha, Int.abs_eq_natAbs]; omega)) fun b hb => ?_
    refine spec_bind (secret_push _ s b (by omega)) fun s' hs' => (spec_ok _).2 ⟨_, b, rfl, hs', ha ▸ hb⟩
  · intro it it' s e; simp only [deal.deal_loop0.body, e, bind_tc_ok]; rfl
  obtain ⟨h1, h2, -⟩ := com_numbers w hr
  refine spec_bind h1 fun t ht => spec_bind h2 fun k hk => ?_
  refine spec_bind (places_spec ⟨hn.parties, hn.fine⟩ s) fun ⟨a, b⟩ ⟨r1, r2, r3⟩ => ?_
  dsimp only at r1 r2 r3
  have width : b.val - a.val = R.N := by rw [← hs, r3, List.length_range']
  rw [width] at r3
  have first : (ch.parties.places (sideOf s)).headD 0 = a.val := by
    rw [r3]; obtain ⟨d, e⟩ : ∃ d, R.N = d + 1 := ⟨R.N - 1, by omega⟩; rw [e]; rfl
  have word : bytes (Array.make 4#usize [100#u8, 101#u8, 97#u8, 108#u8]).to_slice.val = ascii "deal" := by decide
  refine spec_bind (early_spec hc word 0#u16) fun o ho => ?_
  replace ho : Ends _ o (C.stream calls .early "deal" 0 []) := ho
  generalize C.stream calls .early "deal" 0 [] = f at ho ⊢
  rcases f with _ | f <;> cases o <;> simp only [Ends] at ho <;> simp only [asks, bind_tc_ok, ok_bind, err_bind]
  · exact (spec_ok _).2 ho
  subst ho
  refine spec_bind (share_out_ends w deals.1 hm (by norm_num) (by omega) (MoulinUnaided.yields_opened _ (by decide) f)) fun ⟨o, _⟩ ho => ?_
  rw [ht, hk] at ho
  generalize shareOut x R.T R.N f = g at ho ⊢
  rcases g with _ | g <;> cases o <;> simp only [Ends] at ho <;> simp only [asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 ho
  rename_i pp
  refine spec_bind (early_spec hc word 1#u16) fun o ho' => ?_
  replace ho' : Ends _ o (C.stream calls .early "deal" 1 []) := ho'
  generalize C.stream calls .early "deal" 1 [] = f' at ho' ⊢
  rcases f' with _ | f' <;> cases o <;> simp only [Ends] at ho' <;> simp only [asks, bind_tc_ok, ok_bind, err_bind]
  · exact (spec_ok _).2 ho'
  subst ho'
  refine spec_bind (share_out_ends w deals.2 (v := u.deref) (x := fun i => (z i : Fq)) (by simpa using hu.below) (by norm_num) (by omega)
    (MoulinUnaided.yields_opened _ (by decide) f')) fun ⟨o, _⟩ ho' => ?_
  rw [ht, hk] at ho'
  generalize shareOut (fun i => (z i : Fq)) R.T R.N f' = g' at ho' ⊢
  rcases g' with _ | g' <;> cases o <;> simp only [Ends] at ho' <;> simp only [asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 ho'
  rename_i qq
  refine spec_bind points_zero' fun own hown => ?_
  let F (j : ℕ) : Except Abort Bytes := veils calls ch ch.place j >>= fun v =>
    pure (packMod (List.ofFn (v.1 + g (j - a.val))) ++ packMod (List.ofFn (v.2 + g' (j - a.val))))
  have others : ch.parties.others (sideOf s) ch.place = (List.range' a.val R.N).erase ch.place := by rw [← r3]; rfl
  rw [first, others, r3]
  unfold deal.deal_loop1
  let Inv (i : ℕ) (y : alloc.vec.Vec U8 × deal.Points × Bool) : Prop := y.1.val.length ≤ 36197 * i ∧
    PointsIs y.2.1 (if ch.place ∈ List.range' a.val i then (g (ch.place - a.val), g' (ch.place - a.val)) else 0) ∧
    match ((List.range' a.val i).erase ch.place).mapM F with
    | .ok t => y.2.2 = true ∧ bytes y.1.val = t.flatten ∧ t.flatten.length = 36197 * ((List.range' a.val i).erase ch.place).length
    | .error e => e = .Draw ∧ y.2.2 = false
  refine spec_bind (index_loop _ Inv (Inv R.N) _ _ _ (by simp) ⟨by simp, by simpa using hown, rfl, rfl, rfl⟩ ?_ ?_) ?_
  · rintro j it it' ⟨out, own, drawn⟩ hj e ⟨lo, ho1, inv⟩
    dsimp only at lo ho1 inv
    rw [hk] at hj
    simp only [deal.deal_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref,
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Std.lift]
    step as ⟨i, hi⟩
    have step := erase_snoc a.val j.val ch.place
    have jp : j.val < pp.val.length := by rw [ho.1]; exact hj
    have jq : j.val < qq.val.length := by rw [ho'.1]; exact hj
    split
    · have c : a.val + j.val = ch.place := by rw [← hn.place]; scalar_tac
      rw [if_pos c, List.append_nil] at step
      step as ⟨p1, e1⟩
      have b1 := e1 ▸ ho.2 j.val jp
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by
        show own.mod_p.val.length = (alloc.vec.Vec.deref p1).val.length
        rw [deref_val]; exact ho1.1.length.trans b1.length.symm)) fun _ c1 => ?_
      step as ⟨p2, e2⟩
      have b2 := e2 ▸ ho'.2 j.val jq
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by
        show own.mod_q.val.length = (alloc.vec.Vec.deref p2).val.length
        rw [deref_val]; exact ho1.2.length.trans b2.length.symm)) fun _ c2 => ?_
      subst c1 c2
      refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, ?_, by rw [step]; exact inv⟩
      rw [if_pos (by simp; omega), show ch.place - a.val = j.val by omega]
      exact ⟨by simpa using b1, by simpa using b2⟩
    have c : a.val + j.val ≠ ch.place := by rw [← hn.place]; scalar_tac
    rw [if_neg c] at step
    step as ⟨i', hi'⟩
    step as ⟨p1, e1⟩
    step as ⟨p2, e2⟩
    have mem : i'.val ∈ ch.parties.others .all ch.place :=
      others_all (s := sideOf s) (mem_others.2 ⟨by omega, by rw [r3, List.mem_range'_1]; omega⟩)
    refine spec_bind (encrypt_to_spec w hn hp mem (x := (g j.val, g' j.val)) (by simpa [e1] using ho.2 j.val jp)
      (by simpa [e2] using ho'.2 j.val jq) out (by omega)) ?_
    rintro ⟨res, out'⟩ ⟨lo', hres⟩
    simp only [Std.uncurry_apply_pair, is_ok_eq, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by dsimp only at lo' ⊢; omega, ?_, ?_⟩
    · rw [if_congr (show ch.place ∈ List.range' a.val (j.val + 1) ↔ ch.place ∈ List.range' a.val j.val by simp; omega) rfl rfl]
      exact ho1
    rw [step, mapM_snoc, List.length_append, List.length_singleton]
    generalize List.mapM F _ = o at inv ⊢
    simp only [F, Nat.add_sub_cancel_left]
    rw [hi'] at hres
    have err := @veils_error calls ch ch.place (a.val + j.val)
    generalize veils calls ch ch.place (a.val + j.val) = y at hres err
    rcases o with _ | t <;> rcases y with _ | y
    · exact ⟨inv.1, by simp [inv.2]⟩
    · exact ⟨inv.1, by simp [inv.2]⟩
    · exact ⟨err rfl, by simp [show res = _ from hres, isOk]⟩
    · refine ⟨by simp [inv.1, show res = _ from hres.1, isOk], ?_, ?_⟩
      · rw [List.flatten_append, List.flatten_singleton, ← inv.2.1]; exact hres.2
      · rw [List.flatten_append, List.flatten_singleton, List.length_append, inv.2.2, List.length_append, packed_length, packed_length,
          List.length_ofFn, List.length_ofFn, bitsOf_P, bitsOf_q]
        omega
  · rintro it it' y e inv
    simp only [deal.deal_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hk ▸ inv⟩
  rintro ⟨out, own, drawn⟩ ⟨-, ho1, inv⟩
  simp only [Std.uncurry_apply_pair, check_eq, bind_tc_ok]
  change _ ⦃ y => Ends _ y (List.mapM F _ >>= _) ⦄
  generalize List.mapM F _ = o at inv ⊢
  rcases o with _ | _
  · obtain ⟨rfl, rfl⟩ := inv
    simp only [asks, if_false, bind_tc_ok]; exact (spec_ok _).2 rfl
  · obtain ⟨rfl, a1, a2⟩ := inv
    simp only [asks, if_true, bind_tc_ok]; exact (spec_ok _).2 ⟨a1, ho1, a2⟩
end Refine.MoulinUnaided.Wire

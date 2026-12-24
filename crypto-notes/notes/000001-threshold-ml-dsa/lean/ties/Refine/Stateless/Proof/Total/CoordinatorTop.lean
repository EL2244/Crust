import Refine.Stateless.Proof.Total.Coordinator
/-! # The claims on the coordinator -/
namespace Refine.Stateless.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open coordinator

variable {pk msg : Bytes} (W : Words64)
theorem triples_fit_ret (o : Slice (Std.Array Usize 3#usize)) :
    triples_fit o ⦃ r => r = true → ∀ x ∈ o.val, ∀ y ∈ x.val, y.val < 4 ⦄ := by
  unfold triples_fit triples_fit_loop
  refine index_loop _ (fun j (r : Bool) => r = true → ∀ x ∈ o.val.take j, ∀ y ∈ x.val, y.val < 4) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi en hr
    have hi : i.val < o.val.length := by simpa using hi
    obtain ⟨x, g, ex⟩ := spec_imp_exists (Slice.index_usize_spec o i hi)
    obtain ⟨x0, g0, -, e0⟩ := spec_imp_exists (arr_get x 0#usize (by simp))
    obtain ⟨x1, g1, -, e1⟩ := spec_imp_exists (arr_get x 1#usize (by simp))
    obtain ⟨x2, g2, -, e2⟩ := spec_imp_exists (arr_get x 2#usize (by simp))
    have next (h0 : x0 < params.PARTIES) (h1 : x1 < params.PARTIES) (h2 : x2 < params.PARTIES) (e : r = true) :
        ∀ z ∈ o.val.take (i.val + 1), ∀ y ∈ z.val, y.val < 4 := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, ← ex]
      refine fun z hz => (List.mem_append.1 hz).elim (hr e z) fun u y hy => ?_
      obtain rfl : z = x := by simpa using u
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
      have : j < 3 := by simpa using (List.getElem?_eq_some_iff.1 hj).1
      have p := parties
      interval_cases j
      · obtain rfl := Option.some.inj (hj.symm.trans e0); scalar_tac
      · obtain rfl := Option.some.inj (hj.symm.trans e1); scalar_tac
      · obtain rfl := Option.some.inj (hj.symm.trans e2); scalar_tac
    simp only [triples_fit_loop.body, en, g, g0, g1, g2, bind_tc_ok, Std.uncurry_apply_pair]
    by_cases h0 : x0 < params.PARTIES <;> by_cases h1 : x1 < params.PARTIES <;> by_cases h2 : x2 < params.PARTIES <;>
      simp only [h0, h1, h2, if_true, if_false, decide_true, decide_false, bind_tc_ok, Std.uncurry_apply_pair,
        Bool.false_eq_true]
    · split_ifs
      iterate 3 exact (spec_ok _).2 ⟨_, rfl, by simp⟩
      exact (spec_ok _).2 ⟨_, rfl, next h0 h1 h2⟩
    all_goals exact (spec_ok _).2 ⟨_, rfl, by simp⟩
  · intro it it' r en hr
    simp only [triples_fit_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩
/-- A refusal is written and read without fail. -/
theorem stop_encode_ret (s : link.Stop) : link.Stop.encode s ⦃ r => r.val.length = 65 ⦄ := by
  unfold link.Stop.encode
  simp only [lift, bind_tc_ok]
  refine spec_bind (vec_add _ _ (by simp [alloc.vec.Vec.with_capacity])) fun v ev => ?_
  have : v.val.length = 1 := by simp [ev, alloc.vec.Vec.with_capacity]
  step as ⟨w, ew⟩
  simp [ew, this]
theorem stop_decode_ret (x : Slice U8) : link.Stop.decode x ⦃ _ => True ⦄ := by
  unfold link.Stop.decode
  refine spec_bind (read_byte_spec x _) fun ⟨r, a⟩ hr => ?_
  have ha : a.val ≤ x.val.length := by
    split at hr
    · rename_i u; have := hr.2; simp at u this; omega
    · simp [show a = _ from hr.2]
  simp only [Std.uncurry_apply_pair]
  rcases r with c | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (Pₘ := fun _ => True) (by unfold link.reason_of; split <;> simp) fun y _ => ?_
  rcases y with y | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  simp only [bind_tc_ok]
  refine spec_bind (got_view x a ha) fun ⟨z, a'⟩ _ => ?_
  rcases z with z | e
  · simp only [Std.uncurry_apply_pair, bind_tc_ok]
    split_ifs <;> simp
  · simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
include W in
theorem new_ret (p : Slice U8) (kd) (ctx m : Slice U8) (fresh plan) (live spare attempts : Usize) (order) :
    Coordinator.new p kd ctx m fresh plan live spare attempts order ⦃ r => ∀ c, r = .Ok c →
      bytes fresh.val ≠ List.replicate 32 0 ∧ ∃ ap ∈ formed (bytes ctx.val) (bytes m.val),
      order.val.length < 2 ^ 20 → Keeps (bytes p.val) ap 0 0 c ⦄ := by
  have := wide W
  have span : params.NONCE_SPAN = 4#u32 := by unfold params.NONCE_SPAN; rfl
  unfold Coordinator.new
  refine spec_bind (Mldsa.public_expand_spec .MlDsa65 p) fun o ⟨_, ho⟩ => ?_
  cases o with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some key =>
    obtain ⟨es, hk⟩ := ho key rfl
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, span]
    step as ⟨s, e4⟩
    have e4 : s.val = 4 := by rw [e4]; simp
    by_cases l0 : live = 0#usize
    · simp [l0]
    by_cases l4 : live > s
    · simp [l0, l4]
    rw [if_neg l0, if_neg l4]
    have l4 : live.val ≤ 4 := by scalar_tac
    by_cases s8 : spare > 8#usize
    · simp [s8]
    rw [if_neg s8]
    have s8 : spare.val ≤ 8 := by scalar_tac
    step as ⟨i, ei⟩
    by_cases l8 : i > 8#usize
    · simp [l8]
    by_cases a0 : attempts = 0#usize
    · simp [a0]
    by_cases a16 : attempts > 16#usize
    · simp [a16]
    rw [if_neg l8, if_neg a0, if_neg a16]
    step as ⟨x, ex⟩
    by_cases ne : x = true
    · simp [ne]
    rw [if_neg ne]
    refine spec_bind (triples_fit_ret order.deref) fun y hy => ?_
    split_ifs with fit
    · simp
    swap
    · simp
    simp only [lift, bind_tc_ok]
    refine spec_bind (code_same_spec _ _) fun z hz => ?_
    split_ifs with zero
    · simp
    refine spec_bind (formatted_spec ctx m) fun o ho => ?_
    rcases o with _ | v
    · simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    simp only [bind_tc_ok]
    refine spec_bind (Mldsa.mu_internal_spec key.tr v.deref) fun mu emu => ?_
    simp only [link.boxed, Counts.Insts.CoreDefaultDefault.default, SESSIONS_CAP, bind_tc_ok]
    step as ⟨cap, _⟩
    rintro c ec
    cases ec
    refine ⟨fun e => zero (hz.2 (by simp only [Std.Array.val_to_slice, e]; decide)), _, ho.symm, fun hl => ?_⟩
    rw [deref_val] at emu
    refine ⟨⟨fun σ => spec_mono (Mldsa.verify_mu_spec key mu σ hk) fun r hr e => ?_,
      ⟨by simpa using formed_length ho.symm, l4, by scalar_tac, by scalar_tac, hl⟩,
      ⟨⟨fun e => ne (by simp [ex, e]), by simpa using hy fit⟩, by simp⟩, by simp,
      by unfold Counted; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩, by simp, by simp⟩, by simp⟩
    have := hr.1 e
    rwa [es, emu, hk.2.2.2.2] at this
variable [nunatak_stateless.Ext] {O : Oracles} {T : Streams} (R : Runs O) (D : Draws T)
include W R D
theorem take_ret {b k c} (h : Keeps pk msg b k c) (hb : b < 2 ^ 57) (hk : k < 2 ^ 29) (e) (rq : Slice U8) (y)
    (hl : rq.val.length < 2 ^ 40) : Coordinator.take c e rq y ⦃ _ c' => Keeps pk msg (b + 2 ^ 17) (k + 2) c' ⦄ := by
  unfold Coordinator.take
  refine spec_bind (answers_ok W R _ rq (by omega)) fun d _ => ?_
  cases y <;> simpa using take_named_ret W D h hb hk _ _
omit R D [nunatak_stateless.Ext] in
theorem cookie_ret {b k c} (h : Keeps pk msg b k c) (hb : b < 2 ^ 59) (e f x) :
    Coordinator.file_cookie c e f x ⦃ Keeps pk msg (b + 1) k ⦄ :=
  spec_mono (file_cookie_ret W h.1 hb e f x) fun _ ⟨u, v⟩ => ⟨u, v ▸ h.2⟩
theorem steered {n c} (h : Steered pk msg n c) (hn : n ≤ 2 ^ 20) : Keeps pk msg (n * 2 ^ 27) (2 * n) c := by
  induction h with
  | new ep em ho e =>
    subst ep
    rename_i p ctx m kd fresh plan live spare attempts order c
    have := new_ret W p kd ctx m fresh plan live spare attempts order
    rw [e] at this
    obtain ⟨-, ap, ea, k⟩ := (spec_ok _).1 this _ rfl
    cases em.symm.trans ea
    simpa using k ho
  | requests _ e ih =>
    have := (spec_ok _).1 (e ▸ requests_ret W R (ih (by omega)) (by omega) (by omega))
    exact this.mono (by omega) (by omega)
  | take _ e ih =>
    have := (spec_ok _).1 (e ▸ take_named_ret W D (ih (by omega)) (by omega) (by omega) _ _)
    exact this.mono (by omega) (by omega)
  | answer _ hl e ih =>
    have := (spec_ok _).1 (e ▸ take_ret W R D (ih (by omega)) (by omega) (by omega) _ _ _ hl)
    exact this.mono (by omega) (by omega)
  | cookie _ e ih =>
    have := (spec_ok _).1 (e ▸ cookie_ret W (ih (by omega)) (by omega) _ _ _)
    exact this.mono (by omega) (by omega)
  | rekeyed _ e ih =>
    have := (spec_ok _).1 (e ▸ rekeyed_ret W (ih (by omega)) (by omega) _ _)
    exact this.mono (by omega) (by omega)
theorem total_calls (pk msg n c) (h : Steered pk msg n c) (hn : n < 2 ^ 20) : Coordinator.requests c ⦃ _ => True ⦄ ∧
    (∀ e y, Coordinator.take_named c e y ⦃ _ => True ⦄) ∧ (∀ e (rq : Slice U8) y, rq.val.length < 2 ^ 40 →
      Coordinator.take c e rq y ⦃ _ => True ⦄) ∧ (∀ e f x, Coordinator.file_cookie c e f x ⦃ _ => True ⦄) ∧
    ∀ e d, Coordinator.rekeyed c e d ⦃ _ => True ⦄ :=
  have k := steered W R D h hn.le
  ⟨spec_mono (requests_ret W R k (by omega) (by omega)) fun _ _ => trivial,
    fun e y => spec_mono (take_named_ret W D k (by omega) (by omega) e y) fun _ _ => trivial,
    fun e rq y hl => spec_mono (take_ret W R D k (by omega) (by omega) e rq y hl) fun _ _ => trivial,
    fun e f x => spec_mono (cookie_ret W k (by omega) e f x) fun _ _ => trivial,
    fun e d => spec_mono (rekeyed_ret W k (by omega) e d) fun _ _ => trivial⟩
theorem total_signed (pk msg n c σ) (h : Steered pk msg n c) (hn : n ≤ 2 ^ 20) (e : c.status = .Signed σ) :
    Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used pk msg (bytes σ.val) = some true :=
  (steered W R D h hn).1.signed σ e

end Refine.Stateless.Steer

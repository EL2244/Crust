import Refine.Stateless.Proof.Total.CoordinatorRead
/-! # The coordinator's plan of a session -/
namespace Refine.Stateless.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open coordinator

section Lists
variable (c : Coordinator) (h : Shape c.order c.jars)
include h
theorem least_open_ret : Coordinator.least_open c ⦃ r => r.val ≤ 1024 ⦄ := by
  unfold Coordinator.least_open Coordinator.least_open_loop
  refine span_loop steps32 _ (fun _ (r : U32) => r.val ≤ 1024) _ _ _ _ (by simp [limit]) ?_ ?_
  · intro i it it' r _ hi en hr
    rw [limit] at hi
    simp only [Coordinator.least_open_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    split_ifs
    · refine spec_bind (both_ret c h _) fun b _ => ?_
      split_ifs
      all_goals exact (spec_ok _).2 (.inl ⟨_, rfl, by omega⟩)
    · exact (spec_ok _).2 (.inl ⟨_, rfl, hr⟩)
  · intro it it' r en hr
    simp only [Coordinator.least_open_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem live_nonces_ret (hl : c.live.val ≤ 4) (b : U32) (hb : b.val ≤ 1024) :
    Coordinator.live_nonces c b ⦃ v => v.val.length ≤ 4 ∧ ∀ x ∈ v.val, x.val < 1024 ⦄ := by
  unfold Coordinator.live_nonces
  step as ⟨i, ei⟩
  have ei : i.val = c.live.val := by rw [ei]; simp; omega
  step as ⟨j, ej⟩
  step with min32 as ⟨e, ee⟩
  rw [limit] at ee
  unfold Coordinator.live_nonces_loop
  refine span_loop steps32 _ (fun k (v : alloc.vec.Vec U32) => v.val.length + b.val ≤ k ∧ ∀ x ∈ v.val, x.val < 1024) _ _ _ _
    (by simp) ?_ ?_
  · intro k it it' v _ hk en ⟨hv, hx⟩
    simp only [Coordinator.live_nonces_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (both_ret c h _) fun b _ => ?_
    split_ifs
    · exact (spec_ok _).2 (.inl ⟨_, rfl, by omega, hx⟩)
    · refine spec_bind (vec_add v k (by omega)) fun w ew => (spec_ok _).2 (.inl ⟨_, rfl, by simp [ew]; omega, fun x u => ?_⟩)
      rcases List.mem_append.1 (ew ▸ u) with u | u
      exacts [hx x u, by rw [List.mem_singleton.1 u]; omega]
  · intro it it' v en ⟨hv, hx⟩
    simp only [Coordinator.live_nonces_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by omega, hx⟩
omit h in
/-- Items, at most n of them, on nonces below 1024. -/
def Items (n : ℕ) (v : alloc.vec.Vec (U32 × U32)) : Prop := v.val.length ≤ n ∧ ∀ x ∈ v.val, x.1.val < 1024
omit h in
theorem Items.push {n v} (hv : Items n v) (hn : n < 2 ^ 30) (x : U32 × U32) (hx : x.1.val < 1024) :
    alloc.vec.Vec.push v x ⦃ Items (n + 1) ⦄ := by
  refine spec_mono (vec_add v x (hv.1.trans_lt hn)) fun w e => ⟨by simp [e, hv.1], fun y hy => ?_⟩
  rcases List.mem_append.1 (e ▸ hy) with u | u
  exacts [hv.2 y u, List.mem_singleton.1 u ▸ hx]
omit h in
theorem Items.mono {n k v} (hv : Items n v) (e : n ≤ k) : Items k v := ⟨hv.1.trans e, hv.2⟩
theorem unrounded_ret (hl : c.live.val + c.spare.val ≤ 8) (b : U32) (hb : b.val ≤ 1024) (l : Slice U32) (h4 : l.val.length ≤ 4)
    (hx : ∀ x ∈ l.val, x.val < 1024) : Coordinator.unrounded c b l ⦃ Items 64 ⦄ := by
  unfold Coordinator.unrounded
  refine spec_bind (Pₘ := Items 4) ?_ fun v hv => ?_
  · unfold Coordinator.unrounded_loop0
    refine index_loop _ (fun j v => Items j v) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
    · intro i it it' v hi en hv
      have hi : i.val < l.val.length := by simpa using hi
      obtain ⟨y, get, ey⟩ := spec_imp_exists (Slice.index_usize_spec l i hi)
      simp only [Coordinator.unrounded_loop0.body, en, get, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (has_rounding_ret c h _) fun b _ => ?_
      split_ifs
      · exact (spec_ok _).2 ⟨_, rfl, hv.mono (by omega)⟩
      · exact spec_bind (hv.push (by omega) _ (hx y (ey ▸ List.getElem_mem _))) fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
    · intro it it' v en hv
      simp only [Coordinator.unrounded_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hv.mono (by simpa using h4)⟩
  step as ⟨e, _⟩
  split_ifs
  · exact (spec_ok _).2 (hv.mono (by omega))
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have e2 : i2.val = i1.val := by rw [e2]; simp; omega
  step as ⟨i3, e3⟩
  step with min32 as ⟨z, ez⟩
  rw [limit] at ez
  step as ⟨i4, e4⟩
  have e4 : i4.val = c.live.val := by rw [e4]; simp; omega
  step as ⟨i5, e5⟩
  unfold Coordinator.unrounded_loop1
  refine span_loop steps32 _ (fun k v => Items (4 + (k - i5.val)) v) _ _ _ _ (hv.mono (by omega)) ?_ ?_
  · intro k it it' v hk hk' en hv
    simp only [Coordinator.unrounded_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (both_ret c h _) fun b _ => ?_
    split_ifs
    · exact (spec_ok _).2 (.inl ⟨_, rfl, hv.mono (by omega)⟩)
    refine spec_bind (has_rounding_ret c h _) fun b _ => ?_
    split_ifs
    · exact (spec_ok _).2 (.inl ⟨_, rfl, hv.mono (by omega)⟩)
    · exact spec_bind (hv.push (by omega) (k, 0#u32) (by dsimp only; omega)) fun w hw =>
        (spec_ok _).2 (.inl ⟨_, rfl, hw.mono (by omega)⟩)
  · intro it it' v en hv
    simp only [Coordinator.unrounded_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hv.mono (by omega)⟩
theorem next_attempt_ret (ν : U32) : Coordinator.next_attempt c ν ⦃ r => r.val ≤ 1024 ⦄ := by
  unfold Coordinator.next_attempt Coordinator.next_attempt_loop
  refine loop.spec_decr_nat (fun x : U32 => 1024 - x.val) (fun x => x.val ≤ 1024) _ _ _ ?_ (by simp)
  intro x hx
  simp only [Coordinator.next_attempt_loop.body]
  split_ifs with u
  · have u : x.val < 1024 := by rw [← limit]; exact u
    refine spec_bind (both_ret c h _) fun b _ => ?_
    split_ifs
    · step as ⟨y, ey⟩
      omega
    · exact (spec_ok _).2 hx
  · exact (spec_ok _).2 hx
theorem next_attempts_ret (ha : c.attempts.val ≤ 16) (l : Slice U32) (h4 : l.val.length ≤ 4) (hx : ∀ x ∈ l.val, x.val < 1024) :
    Coordinator.next_attempts c l ⦃ Items 64 ⦄ := by
  unfold Coordinator.next_attempts Coordinator.next_attempts_loop0
  refine index_loop _ (fun j v => Items (16 * j) v) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · intro i it it' v hi en hv
    have hi : i.val < l.val.length := by simpa using hi
    obtain ⟨y, get, ey⟩ := spec_imp_exists (Slice.index_usize_spec l i hi)
    simp only [Coordinator.next_attempts_loop0.body, en, get, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (next_attempt_ret c h _) fun n hn => ?_
    step as ⟨i2, e2⟩
    have e2 : i2.val = c.attempts.val := by rw [e2]; simp; omega
    step as ⟨i3, e3⟩
    step with min32 as ⟨z, ez⟩
    refine spec_bind (Pₘ := Items (16 * (i.val + 1))) ?_ fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
    unfold Coordinator.next_attempts_loop0_loop0
    refine span_loop steps32 _ (fun k v => Items (16 * i.val + (k - n.val)) v) _ _ _ _ (hv.mono (by omega)) ?_ ?_
    · intro k it it' v hk hk' en hv
      simp only [Coordinator.next_attempts_loop0_loop0.body, en, get, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec_bind (hv.push (by omega) (y, k) (hx y (ey ▸ List.getElem_mem _))) fun w hw =>
        (spec_ok _).2 (.inl ⟨_, rfl, hw.mono (by omega)⟩)
    · intro it it' v en hv
      simp only [Coordinator.next_attempts_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hv.mono (by omega)⟩
  · intro it it' v en hv
    simp only [Coordinator.next_attempts_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    have : (Slice.len l).val ≤ 4 := by simpa using h4
    exact (spec_ok _).2 ⟨_, rfl, hv.mono (by omega)⟩
end Lists

/-! ## The invariant -/

/-- σ verifies on the message. -/
def Verifies (pk msg σ : Bytes) : Prop := Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used pk msg σ = some true
/-- Each counter is at most b. -/
def Counted (b : ℕ) (n : Counts) : Prop := n.sessions.val ≤ b ∧ n.nonce_sessions.val ≤ b ∧ n.rounds.val ≤ b ∧ n.attempts.val ≤ b ∧
  n.failed_triples.val ≤ b ∧ n.replays.val ≤ b
/-- All but the session in progress: the fixed values, sizes at most b, and a signature that verifies. -/
structure Base (pk msg : Bytes) (b : ℕ) (c : Coordinator) : Prop where
  sound : ∀ σ : Slice U8, mldsa.verify.PublicKey.verify_mu c.public c.mu σ ⦃ r => r = true → Verifies pk msg (bytes σ.val) ⦄
  fixed : c.message.val.length ≤ 2 ^ 16 ∧ c.live.val ≤ 4 ∧ c.live.val + c.spare.val ≤ 8 ∧ c.attempts.val ≤ 16 ∧
    c.order.val.length < 2 ^ 20
  shape : Shape c.order c.jars
  jars : c.jars.val.length ≤ b
  counts : Counted b c.counts
  sizes : c.triple.val ≤ b ∧ c.sessions_in_triple.val ≤ b ∧ c.failed.val.length ≤ b ∧ c.refusals.val.length ≤ b
  signed : ∀ σ, c.status = .Signed σ → Verifies pk msg (bytes σ.val)
theorem Base.mono {pk msg b k c} (h : Base pk msg b c) (e : b ≤ k) : Base pk msg k c :=
  have := h.counts; have := h.sizes
  { h with jars := h.jars.trans e, counts := by unfold Counted at *; omega, sizes := by omega }
/-- A reply as its reader gives it. -/
def Heard (r : link.Reply) : Prop := (∀ z ∈ r.out.val, ∀ m ∈ z, m.val.length ≤ 2 ^ 26) ∧ r.report.val.length ≤ 4096 ∧
  ∀ z ∈ r.report.val, Formed z.fact
/-- The session in progress, in a round up to k, with at most 4096 facts told a round. -/
structure Cur (k : ℕ) (u : Current) : Prop where
  session : (∀ x ∈ u.session.roles.val, x.val < 4) ∧ u.session.message.val.length ≤ 2 ^ 16 ∧ u.session.items.val.length ≤ 64
  given : ∀ v ∈ u.given.val, Gave (2 ^ 17) v
  round : u.round.val ≤ k
  told : u.exchanges.val ≤ 6 ∧ ∀ v ∈ u.told.val, v.val.length ≤ 4096 * k
  deliveries : ∀ v ∈ u.deliveries.val, v.val.length ≤ u.round.val ∧ ∀ d ∈ v.val, ∀ z ∈ d.inbox.val, ∀ m ∈ z, m.val.length ≤ 2 ^ 26
  live : ∀ m : ℕ, u.done.val[m]? = some false → ∀ v ∈ u.deliveries.val[m]?, v.val.length = u.round.val
  replies : ∀ o ∈ u.replies.val, ∀ r ∈ o, Heard r
theorem Cur.mono {k j u} (h : Cur k u) (e : k ≤ j) : Cur j u :=
  { h with round := h.round.trans e, told := ⟨h.told.1, fun v x => (h.told.2 v x).trans (by omega)⟩ }
/-- The invariant, after k answers. -/
def Keeps (pk msg : Bytes) (b k : ℕ) (c : Coordinator) : Prop := Base pk msg b c ∧ ∀ u ∈ c.current, Cur k u
theorem Keeps.mono {pk msg b k b' k' c} (h : Keeps pk msg b k c) (e : b ≤ b') (e' : k ≤ k') : Keeps pk msg b' k' c :=
  ⟨h.1.mono e, fun u x => (h.2 u x).mono e'⟩

variable {pk msg : Bytes} {b k : ℕ} (W : Words64)
theorem has_failed_ret (c : Coordinator) (r) : Coordinator.has_failed c r ⦃ _ => True ⦄ := by
  unfold Coordinator.has_failed Coordinator.has_failed_loop
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' s hi en _
    have hi : i.val < c.failed.val.length := by simpa using hi
    obtain ⟨x, get, -⟩ := spec_imp_exists (vec_get c.failed i hi)
    obtain ⟨y, e⟩ := sizes_eq x r
    simp only [Coordinator.has_failed_loop.body, en, alloc.vec.Vec.index_slice_index, get, e, bind_tc_ok, Std.uncurry_apply_pair]
    split_ifs <;> simp
  · intro it it' s en _
    simp [Coordinator.has_failed_loop.body, en]
theorem out_of_passes_ret (c : Coordinator) (h : c.order.val ≠ []) : Coordinator.out_of_passes c ⦃ _ => True ⦄ := by
  have := List.length_pos_iff.2 h
  unfold Coordinator.out_of_passes
  split_ifs
  · step
  · simp
include W in
theorem fail_triple_ret {c : Coordinator} (h : Base pk msg b c) (hb : b < 2 ^ 60) :
    Coordinator.fail_triple c ⦃ c' => Base pk msg (b + 1) c' ∧ c'.current = none ∧ c'.order = c.order ⦄ := by
  have := wide W
  have := h.counts; have := h.sizes
  unfold Counted at *
  unfold Coordinator.fail_triple
  step as ⟨i, ei⟩
  refine spec_bind (roles_ret _ h.shape) fun r _ => ?_
  refine spec_bind (has_failed_ret _ r) fun x _ => ?_
  refine spec_bind (Pₘ := fun v => v.val.length ≤ b + 1) ?_ fun v hv => ?_
  · split_ifs
    · exact (spec_ok _).2 (by omega)
    · exact spec_mono (vec_add' W _ _ (by omega)) fun w e => by simp [e]; omega
  step as ⟨t, et⟩
  refine spec_bind (out_of_passes_ret _ h.shape.order.1) fun x _ => ?_
  have j := (h.mono (Nat.le_succ b)).jars
  split_ifs
  · exact (spec_ok _).2 ⟨{ h with
      jars := j, counts := by unfold Counted; dsimp only; omega, sizes := by simp; omega, signed := by simp }, rfl, rfl⟩
  · exact (spec_ok _).2 ⟨{ h with jars := j, counts := by unfold Counted; dsimp only; omega, sizes := by simp; omega }, rfl, rfl⟩

variable [nunatak_stateless.Ext] {O : Oracles} (R : Runs O)
include W R in
theorem plan_session_ret {c : Coordinator} (h : Base pk msg b c) (hc : c.current = none) (hb : b < 2 ^ 60) :
    Coordinator.plan_session c ⦃ c' => Keeps pk msg (b + 64) k c' ∧ c'.order = c.order ⦄ := by
  have := wide W
  have := h.counts; have := h.sizes; have := h.fixed
  have failed : Coordinator.fail_triple c ⦃ c' => Keeps pk msg (b + 64) k c' ∧ c'.order = c.order ⦄ :=
    spec_mono (fail_triple_ret W h hb) fun c' ⟨u, v, w⟩ => ⟨⟨u.mono (by omega), by simp [v]⟩, w⟩
  have ended : Keeps pk msg (b + 64) k { c with status := .Failed } :=
    ⟨{ h.mono (k := b + 64) (by omega) with signed := by simp }, by simp [hc]⟩
  unfold Counted at *
  unfold Coordinator.plan_session
  refine spec_bind (out_of_passes_ret _ h.shape.order.1) fun x _ => ?_
  split_ifs
  · exact (spec_ok _).2 ⟨ended, rfl⟩
  · exact failed
  refine spec_bind (least_open_ret c h.shape) fun base hbase => ?_
  split_ifs
  · exact (spec_ok _).2 ⟨ended, rfl⟩
  refine spec_bind (live_nonces_ret c h.shape (by omega) base hbase) fun live ⟨l4, lx⟩ => ?_
  refine spec_bind (unrounded_ret c h.shape (by omega) base hbase live.deref (by simpa using l4) (by simpa using lx))
    fun items hi => ?_
  step as ⟨b1, _⟩
  refine spec_bind (Pₘ := fun y => Items 64 y.2) ?_ fun ⟨kind, items1⟩ hi1 => ?_
  · split_ifs
    · exact spec_bind (next_attempts_ret c h.shape (by omega) live.deref (by simpa using l4) (by simpa using lx))
        fun w hw => (spec_ok _).2 hw
    · exact (spec_ok _).2 hi
  simp only [Std.uncurry_apply_pair]
  step as ⟨b2, _⟩
  split_ifs
  · exact failed
  have hl := hi1.1
  dsimp only at hl
  step as ⟨b3, _⟩
  refine spec_bind (Pₘ := fun y => y.1.val ≤ b + 64 ∧ y.2.val ≤ b + 64) ?_ fun ⟨i, i1⟩ ⟨u, u1⟩ => ?_
  · split_ifs
    · step as ⟨x, ex⟩
      omega
    · step as ⟨x, ex⟩
      simp at ex
      omega
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (roles_ret _ h.shape) fun r hr => ?_
  rw [clone_vec _ (fun _ => rfl), bind_tc_ok]
  step as ⟨b4, _⟩
  have close (given : Std.Array (alloc.vec.Vec link.Given) 3#usize) (hg : ∀ v ∈ given.val, Gave (2 ^ 17) v) (view i2 i3 i4 a4)
      (x : Usize) (hx : x.val ≤ 6)
      (e3 : i3.val = c.sessions_in_triple.val + 1) (e4 : i4.val = c.counts.sessions.val + 1) : Keeps pk msg (b + 64) k { c with
        sessions_in_triple := i3, before := i2,
        current := some ⟨⟨kind, c.plan, r, c.message, items1⟩, given, x, .make 3#usize [.new _, .new _, .new _], 0#usize, view,
          .make 3#usize [.new _, .new _, .new _], .repeat 3#usize false, .make 3#usize [none, none, none],
          .repeat 3#usize false, a4, .repeat 3#usize false⟩,
        counts := { c.counts with sessions := i4, nonce_sessions := i, attempts := i1 } } := by
    refine ⟨{ h.mono (k := b + 64) (by omega) with
      counts := by unfold Counted; dsimp only at *; omega, sizes := by dsimp only; omega }, fun w e => ?_⟩
    obtain rfl := Option.some.inj e
    refine ⟨⟨hr, by dsimp only; omega, hl⟩, hg, by simp, ⟨hx, by simp⟩, by simp, fun m _ v hv => ?_, by simp⟩
    have := List.mem_of_getElem? hv
    simp at this
    simp [this]
  have nil : Gave (2 ^ 17) (alloc.vec.Vec.new link.Given) := ⟨by simp, by simp⟩
  split_ifs
  · refine spec_bind (Pₘ := fun g => ∀ v ∈ g.val, Gave (2 ^ 17) v) ?_ fun given hg => ?_
    · unfold Coordinator.plan_session_loop
      refine index_loop _ (fun _ (g : Std.Array (alloc.vec.Vec link.Given) 3#usize) => ∀ v ∈ g.val, Gave (2 ^ 17) v) _ _ _ _
        (by simp) (by simpa using nil) ?_ ?_
      · intro m it it' g hm en hg
        have hm : m.val < 3 := by simpa using hm
        simp only [Coordinator.plan_session_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
        refine spec_bind (facts_for_ret _ h.shape m hm _ hl hi1.2) fun v hv => ?_
        step
        step as ⟨x, back, ex, eb⟩
        step as ⟨a, ea⟩
        refine ⟨_, rfl, fun w hw => ?_⟩
        rw [ea, eb] at hw
        rcases List.mem_or_eq_of_mem_set (by simpa using hw) with u | rfl
        exacts [hg _ u, hv]
      · intro it it' g en hg
        simp only [Coordinator.plan_session_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, hg⟩
    refine spec_bind (first_view_spec R _ _ _ (by dsimp only; omega)) fun view _ => ?_
    refine spec_bind (adder_plan_spec _) fun o _ => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (plan_of_spec _) fun pl hp => spec_bind (exchanges_spec pl hp) fun x hx => ?_
    refine spec_bind (progress_ret _ h.shape) fun i2 _ => ?_
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    exact close given hg view i2 i3 i4 _ x hx e3 e4
  · refine spec_bind (first_view_spec R _ _ _ (by dsimp only; omega)) fun view _ => ?_
    refine spec_bind (adder_plan_spec _) fun o _ => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (plan_of_spec _) fun pl hp => spec_bind (exchanges_spec pl hp) fun x hx => ?_
    refine spec_bind (progress_ret _ h.shape) fun i2 _ => ?_
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    refine close _ (fun v hv => ?_) view i2 i3 i4 _ x hx e3 e4
    simp at hv
    exact hv ▸ nil

end Refine.Stateless.Steer

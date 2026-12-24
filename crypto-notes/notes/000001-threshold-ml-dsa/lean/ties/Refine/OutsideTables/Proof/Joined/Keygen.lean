import Refine.OutsideTables.Statement.Joined
import Refine.OutsideTables.Proof.Keys
import Refine.Frazil.Proof.Joined
import Refine.Frazil.Proof.Joined.Holds
/-! # Key generation runs on -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Batch Classical
open outside_tables.key (Keygen Host)
open seed_engine.run (Run)
open seed_engine.keys (Keys)
open Refine.Frazil (Listed Serves ShareOn GroupOn)
open Refine.Frazil.Joined (KeyWet engine larger run_send)
open Refine.Frazil.Joined.Key (Inv Leads Lays ok_eq inv_new planned_ok between_meets gifts waits)
open Refine.Frazil.Keygen.Proof (starts_holds steps_holds finishes_holds)
namespace Making
variable [X : Ext] {aes : Cipher} (A : Standard X aes) (Al : Aligns X.toFrazil.toSeedEngine) {k : Keys} (hk : Fit k)

include A Al hk in
/-- A step keeps the row. -/
theorem step_row {K} (h : Inv aes k K) (b : Slice U8) (wet : KeyWet aes k K b) :
    frazil.keygen.Keygen.step K k b ⦃ _ K' => K'.profile = K.profile ⦄ := by
  have S := (steps_holds aes A K k b h.fixed.1 hk).2 h.fixed.2.1 h.fixed.2.2
  have refused {e} (t : frazil.keygen.Keygen.step K k b ⦃ r K' => r = .Err e ∧ K' = Frazil.Keygen.ended K ⦄) :
      frazil.keygen.Keygen.step K k b ⦃ _ K' => K'.profile = K.profile ⦄ := spec_mono t fun ⟨_, _⟩ t => by obtain ⟨-, rfl⟩ := t; rfl
  cases ew : K.waiting with
  | some y =>
    obtain ⟨s, G⟩ := y
    have S := S.1 s G ew
    split at S
    · exact refused S
    rename_i q eq
    have body : q.body.val.length < 2 ^ 32 := by
      unfold Frazil.Keygen.requestOf at eq
      split at eq
      · split at eq <;> cases eq
        rename_i c; rw [c]; norm_num
      · cases eq
    obtain ⟨x, ex, -⟩ := spec_imp_exists (engine.joins A.words k s q (alloc.vec.Vec.new U8).deref G hk (h.waiting _ ew).1 body)
    have S := S _ x rfl ex
    obtain ⟨r, out⟩ | e := x
    exacts [spec_mono S fun ⟨_, _⟩ t => by obtain ⟨-, rfl⟩ := t; rfl, refused S]
  | none =>
    cases er : K.run with
    | none => exact refused ((S.2 ew).1 er)
    | some r₀ =>
      obtain ⟨x, o⟩ := h.run r₀ er
      obtain ⟨a, r, e, t⟩ := o.take engine larger A Al hk b ((wet r₀ er).1 x o.reached o.runs)
      have S := (S.2 ew).2 r₀ a r er e
      obtain ⟨⟨⟩⟩ | _ := a
      swap
      · exact refused S
      obtain ⟨x', h', R', e1, e3, sv, σ, g, bf, lv⟩ := t rfl
      have S := S.2 σ g bf sv
      split at S
      · exact refused S
      rename_i g' r' eb
      obtain ⟨gs, eg, ok, -⟩ := between_meets h.fixed.1.1.toLoose h.fixed.1.2.1 (fun c => by
        simpa [Frazil.Keygen.points, Frazil.Keygen.residues] using
          (sv.1 (K.layout.gamma.2, 128) (by simp [c, Frazil.Keygen.reads])).1) lv eb
      obtain ⟨y, hy, Ry, -⟩ := gifts larger gs h' R' (e1 ▸ o.lays) e3 (R'.view.2.2.1 ▸ ok)
      rw [← show r' = _ from eg] at Ry
      obtain ⟨a, r'', c, y', c1, -⟩ := run_send engine A.words A.cipher Al hy Ry hk ((wet r₀ er).2 r σ g _ y e bf eb hy Ry)
      have S := S a r'' c1
      obtain out | _ := a
      exacts [spec_mono S fun ⟨_, _⟩ t => by obtain ⟨-, w, rfl, -⟩ := t; rfl, refused S]

variable {x : Pairs} (hx : FitPairs x)
/-- The state of the base holds its invariant, on the row and the names of the pair keys. -/
structure Good (aes : Cipher) (k : Keys) (x : Pairs) (K : Keygen) : Prop where
  inv : Inv aes k K.inner
  row : K.inner.profile = x.profile.inner
  names : k.terms.holders = x.helpers ∧ k.me = x.me
include A hk hx in
theorem good_new (fresh) : Keygen.new k x fresh ⦃ r => ∀ K out, r = .Ok (K, out) → Good aes k x K ⦄ := by
  have G := (generates_holds aes A k x hk hx).1 fresh
  split at G
  · rw [G, spec_ok]; exact fun _ _ e => nomatch e
  rename_i c
  push Not at c
  have old : Frazil.Keygen.Older x.profile.inner := fun _ => hx.row.base.1
  obtain ⟨a, ea, ta⟩ := inv_new engine larger A hk starts_holds _ fresh old
  obtain ⟨z, ez, -⟩ := spec_imp_exists (planned_ok engine larger A.words x.profile.inner k.terms)
  obtain ⟨a', ea', tb⟩ := spec_imp_exists (starts_holds A.words _ k fresh z old hk ez)
  cases ok_eq (ea'.symm.trans ea)
  let kid : Digest := arr 64#usize (fix 64 (standIn x.profile k.terms (tie x)))
  obtain ⟨y, ey, ty⟩ := spec_imp_exists ((named_holds A.words).2.1 _ k kid fresh a ea)
  refine spec_mono (G kid y ((bytes_arr ..).trans (ofFn_fix _ _ (by simp [standIn, digest, Refine.Mldsa.read]))) ey) ?_
  rintro _ h K out rfl
  obtain ⟨K₀, o⟩ | e := a
  swap
  · subst ty; cases h
  obtain ⟨s, o', rfl, -⟩ := ty
  obtain ⟨st, ⟨⟩, -⟩ := h
  have i := ta K₀ o rfl
  refine ⟨⟨i.fixed, fun w hw => ?_, fun r hr => let ⟨y, o⟩ := i.run r hr; ⟨y, o.reached, o.runs, o.lays, o.phase⟩⟩, ?_, c⟩
  · obtain ⟨v, hv, rfl⟩ := Option.mem_map.1 hw
    exact i.waiting v hv
  · obtain ⟨G, l⟩ | _ := z
    swap
    · cases tb
    dsimp only at tb
    split at tb
    · cases tb
    obtain ⟨K', _, s, ⟨⟩, -, -, e, -⟩ := tb
    exact e
include A Al hk hx in
theorem Good.step {K} (h : Good aes k x K) (b : Slice U8) (wet : KeyWet aes k K.inner b) : ∃ y, Keygen.step K k b = .ok y ∧ Good aes k x y.2 := by
  obtain ⟨a, K', e, i, -⟩ := h.inv.step engine larger A Al hk steps_holds b wet
  have r := step_row A Al hk h.inv b wet
  rw [e, spec_ok] at r
  refine ⟨(a, { K with inner := K' }), ?_, i, r.trans h.row, h.names⟩
  rw [((generates_holds aes A k x hk hx).2 K b).2.1, e]; exact bind_tc_ok ..
include A Al hk hx in
theorem makes_good {K} (h : Joined.Makes aes k x K) : Good aes k x K := by
  induction h with
  | new fresh K out e => have := good_new A hk hx fresh; rw [e, spec_ok] at this; exact this K out rfl
  | step K b r K' _ wet e ih => obtain ⟨y, e', t⟩ := ih.step A Al hk hx b wet; cases ok_eq (e'.symm.trans e); exact t
include A hk in
theorem base_finish {K} (h : Inv aes k K) (b : Slice U8) (fresh) : frazil.keygen.Keygen.finish K k b fresh ⦃ r => ∀ base, r = .Ok base →
    ShareOn Listed base ∧ base.group.profile = K.profile ∧ base.group.holders = k.terms.holders ∧ base.group.setup = k.«name» ⦄ := by
  have F := finishes_holds aes A K k b fresh h.fixed.1 hk
  cases er : K.run with
  | none => exact spec_mono (F.2.2.1 (.inl er)) fun _ e _ c => nomatch e.symm.trans c
  | some r₀ =>
    cases ew : K.work with
    | none => exact spec_mono (F.2.2.1 (.inr (.inl ew))) fun _ e _ c => nomatch e.symm.trans c
    | some w =>
      obtain ⟨x, o⟩ := h.run r₀ er
      obtain ⟨a, r, e, t⟩ := o.finish engine larger A h.fixed.1.1 b
      have S := F.2.2.2 r₀ w a r er ew h.fixed.2.1 e
      obtain g | _ := a
      swap
      · exact spec_mono S fun _ e _ c => nomatch e.symm.trans c
      obtain ⟨en, w', hw, σ, g', d, hd, H⟩ := t g rfl
      cases ew.symm.trans hw
      refine spec_mono (S σ d g' h.fixed.2.2 hd H en) ?_
      rintro _ ⟨_ | g, a, c⟩ base rfl
      · cases c
      obtain ⟨sh, ⟨⟩, rfl, i⟩ := c
      exact ⟨i.fit.1, a.2.1, a.2.2.1, a.2.2.2.1⟩
include A hk hx in
theorem Good.finish {K} (h : Good aes k x K) (b : Slice U8) (fresh) : Keygen.finish K k x b fresh ⦃ r => ∀ sh, r = .Ok sh →
    FitShare sh ∧ MadeOn sh k x ∧ sh.record.group.setup = k.«name» ∧ Serves k.terms (pro sh).inner ⦄ := by
  have G := ((generates_holds aes A k x hk hx).2 K b).2.2 fresh
  split at G
  · rw [G, spec_ok]; exact fun _ e => nomatch e
  obtain ⟨y, ey, ty⟩ := spec_imp_exists (base_finish A hk h.inv b fresh)
  have G := G y ey
  obtain base | e := y
  swap
  · rw [show Keygen.finish K k x b fresh = _ from G, spec_ok]; exact fun _ e => nomatch e
  obtain ⟨t1, t2, t3, t4⟩ := ty base rfl
  refine spec_mono (G t1 (t2 ▸ h.inv.fixed.2.2)) ?_
  rintro _ m sh rfl
  cases e : claimed x.profile (tie x) (Frazil.groupBytes base.group) with
  | error _ => rw [e] at m; cases m
  | ok g =>
    rw [e] at m
    have R := Keys.claimed_ok e
    obtain ⟨f1, rfl, f3, f4⟩ := m.fit
    have eg : sh.record.group = base.group := Frazil.Proof.group_inj (Keys.read_of R.1.group.1) (Keys.read_of t1.group) R.2.2.2
    exact ⟨f1, ⟨R.2.1, by rw [eg, t3, h.names.1], f3.symm, by rw [f3, h.names.2], f4⟩, eg ▸ t4, by rw [pro, R.2.1, ← h.row]; exact h.inv.fixed.2.2⟩

/-! ## The coordinator -/
theorem leads_new (W : Words64) (p t setup tie) : Host.new p t setup tie ⦃ r => ∀ H, r = .Ok H → Leads H.inner ∧ H.inner.relay = none ⦄ := by
  have S := (hosts_holds W).1 p t setup tie
  split_ifs at S with row
  swap
  · rw [S, spec_ok]; intro _ e; cases e
  obtain ⟨z, ez, t'⟩ := spec_imp_exists (planned_ok engine larger W p.inner t)
  obtain ⟨a, ea, ta⟩ := spec_imp_exists ((Frazil.Keygen.Proof.hosts_holds W).1 p.inner t setup z (fun _ => row.1.base.1) ez)
  obtain ⟨G, l⟩ | _ := z
  swap
  · subst ta
    refine spec_mono (S _ ea) ?_
    rintro _ rfl _ e; cases e
  obtain ⟨rfl, c⟩ := ta
  obtain ⟨-, -, b, -, d⟩ := t' _ _ rfl
  refine spec_mono (S _ ea) ?_
  rintro _ ⟨kid, rfl, -⟩ H ⟨⟩
  exact ⟨⟨c, by rintro _ ⟨⟩; exact ⟨b.plain, d, ez⟩, (fun _ h => nomatch h)⟩, rfl⟩
theorem leads_named (W : Words64) {H} (h : Leads H) (kid : Digest) (m : Messages) :
    ∃ a H', frazil.keygen.Host.named H kid m = .ok (a, H') ∧ Leads H' := by
  have S := (named_holds W).2.2 H kid m h.fixed.1 h.fixed.2
  have refused {e} (t : frazil.keygen.Host.named H kid m ⦃ r H' => r = .Err e ∧ H' = { H with plan := none } ⦄) :
      ∃ a H', frazil.keygen.Host.named H kid m = .ok (a, H') ∧ Leads H' :=
    let ⟨⟨a, H'⟩, e, t⟩ := spec_imp_exists t; ⟨a, H', e, t.2 ▸ ⟨h.fixed, nofun, h.relay⟩⟩
  cases ep : H.plan with
  | none => exact refused (S.1 (.inl ep))
  | some G =>
    by_cases c : m.val.length = H.terms.n.val
    swap
    · exact refused (S.1 (.inr c))
    have S := S.2 G ep c
    by_cases c' : ∃ x ∈ m.val, x.val.length ≠ 64
    · exact refused (S.1 c')
    push Not at c'
    obtain ⟨pl, la, pn⟩ := h.plan G ep
    have n := h.fixed.1.sizes
    have lt : Frazil.everyone H.profile < 2 ^ 32 := (Frazil.Proof.everyone_lt _).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    let q : seed_engine.name.Request := ⟨kid, H.setup, Frazil.Script.set (Frazil.everyone H.profile), 0#u32,
      .new U8, .from (m.val.attach.map fun x => .from x.1.val (by simpa using c' x.1 x.2)) (by simp)⟩
    let id : Array U8 64#usize := arr 64#usize (fix 64 (rid q []))
    obtain ⟨v, e1, co⟩ := spec_imp_exists ((engine.relays W G pl).1 id)
    obtain ⟨⟨a, H'⟩, e, -, rfl⟩ := spec_imp_exists (S.2 q id v rfl rfl (Nat.mod_eq_of_lt lt) rfl rfl
      (by simp [q]) ((bytes_arr ..).trans (ofFn_fix _ _ (by simp [rid, digest, Refine.Mldsa.read]))) e1)
    refine ⟨a, _, e, h.fixed, nofun, ?_⟩
    rintro _ ⟨⟩
    exact ⟨G, _, pl, la, co, by rintro _ ⟨⟩ q _ t; omega, pn⟩
theorem leads_round (W : Words64) {H : Host} (h : Leads H.inner) (m) : ∃ y, Host.round H m = .ok y ∧ Leads y.2.inner := by
  rw [((hosts_holds W).2 H).1 m]
  cases H.kid with
  | none => obtain ⟨a, H', e, t⟩ := h.round engine W Frazil.Keygen.Proof.hosts_holds m; exact ⟨_, by rw [e]; exact bind_tc_ok .., t⟩
  | some kid => obtain ⟨a, H', e, t⟩ := leads_named W h kid m; exact ⟨_, by dsimp only; rw [e]; exact bind_tc_ok .., t⟩
theorem hosted_leads (W : Words64) {H} (h : Joined.Hosted H) : Leads H.inner := by
  induction h with
  | new p t s tie H e => have := leads_new W p t s tie; rw [e, spec_ok] at this; exact (this H rfl).1
  | round H m r H' _ e ih => obtain ⟨y, e', t⟩ := leads_round W ih m; cases ok_eq (e'.symm.trans e); exact t
theorem leads_group (W : Words64) {H} (h : Leads H) : frazil.keygen.Host.group H ⦃ r => ∀ g, r = some g → GroupOn Listed g ⦄ := by
  have S := ((Frazil.Keygen.Proof.hosts_holds W).2 H h.fixed.1 h.fixed.2).2
  cases ev : H.relay with
  | none => exact spec_mono (S.1 ev) fun _ e _ c => nomatch e.symm.trans c
  | some v =>
    obtain ⟨c, e, t⟩ := h.ended engine W ev
    cases c
    · exact spec_mono ((S.2 v _ ev e).1 rfl) fun _ e _ c => nomatch e.symm.trans c
    · exact spec_mono ((S.2 v _ ev e).2 rfl (t rfl).1 (t rfl).2) fun _ a g e => by subst e; exact a.1
end Making
open Making

theorem makesOn_holds [outside_tables.Ext] : Joined.MakesOn := by
  rintro aes ⟨A, Al⟩
  have W := A.words
  refine ⟨fun k x hk hx => ⟨fun fresh => let ⟨y, e, _⟩ := spec_imp_exists (good_new A hk hx fresh); ⟨y, e⟩, fun K b hK => ?_⟩,
    fun p t s tie => let ⟨y, e, _⟩ := spec_imp_exists (leads_new W p t s tie); ⟨y, e⟩, fun H hH => ?_⟩
  · have g := makes_good A Al hk hx hK
    have h := g.inv
    refine ⟨⟨h.fixed.1, h.fixed.2.1, h.fixed.2.2, g.row⟩, fun r₀ er r wet e => ?_, fun r₀ er d r e => ?_, fun fresh base e => ?_,
      fun wet => let ⟨y, e, _⟩ := g.step A Al hk hx b wet; ⟨y, e⟩, fun D r₀ er => ?_, ?_, g.finish A hk hx b⟩
    · obtain ⟨y, o⟩ := h.run r₀ er
      obtain ⟨a, r', e', t⟩ := o.take engine larger A Al hk b ((wet r₀ er).1 y o.reached o.runs)
      cases ok_eq (e'.symm.trans e)
      obtain ⟨_, -, -, -, -, sv, σ, g, bf, -⟩ := t rfl
      exact ⟨sv, σ, g, bf⟩
    · obtain ⟨y, o⟩ := h.run r₀ er
      obtain ⟨a, r', e', t⟩ := o.finish engine larger A h.fixed.1.1 b
      cases ok_eq (e'.symm.trans e)
      exact t d rfl
    · have := base_finish A hk h b fresh
      rw [e, spec_ok] at this
      exact ⟨(this base rfl).1, (this base rfl).2.1.trans g.row⟩
    · obtain ⟨y, o⟩ := h.run r₀ er
      have n : r₀.plan.link = none := o.runs.fixed.1 ▸ o.lays.closed.2
      have M {r x} (h : Reached aes x) (R : Runs r x) (n : r.plan.link = none) := Frazil.Joined.Dry.machine (k := k) D engine W h (R.fixed.1 ▸ n)
      exact ⟨fun x h R => (M h R n).2 _, fun r σ g z y e _ w h R => (M h R (by
        rw [(Frazil.Chained.between_frame w).1.1, Frazil.Joined.Dry.taken_plan e o.runs.seals.1]; exact n)).1⟩
    · have F := finishes_holds aes A K.inner k b (Array.repeat 32#usize 0#u8) h.fixed.1 hk
      cases er : K.inner.run with
      | none => exact ⟨_, F.1 er⟩
      | some r => exact ⟨_, (F.2.1 r er).trans (waits r)⟩
  · have h := hosted_leads W hH
    obtain ⟨y, ey, ty⟩ := spec_imp_exists (leads_group W h)
    refine ⟨⟨h.fixed.1, h.fixed.2, fun v hv e => ?_⟩, fun g e => ty g (ok_eq (ey.symm.trans e)), fun m => let ⟨y, e, _⟩ := leads_round W h m; ⟨y, e⟩, ?_⟩
    · obtain ⟨c, e', t⟩ := h.ended engine W hv
      exact t (ok_eq (e'.symm.trans e))
    · have S := ((hosts_holds W).2 H).2 y ey
      rcases y with _ | g
      · rw [show Host.record H = _ from S, spec_ok]; exact fun _ e => nomatch e
      refine spec_mono (S (ty g rfl)) ?_
      rintro _ m r rfl
      cases e : claimed H.profile (bytes H.tie.val) (Frazil.groupBytes g) with
      | error _ => rw [e] at m; cases m
      | ok r' => rw [e] at m; cases m; exact ⟨(Keys.claimed_ok e).1, (Keys.claimed_ok e).2.1⟩

end Refine.OutsideTables.Proof

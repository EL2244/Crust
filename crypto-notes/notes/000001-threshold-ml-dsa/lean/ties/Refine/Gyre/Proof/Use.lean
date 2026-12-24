import Refine.Gyre.Proof.UseAsk
import Refine.Gyre.Proof.StepApi
import Refine.Gyre.Proof.Late
/-! # A locked member takes a message -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre _root_.Gyre.Engine _root_.Gyre.Circuit
variable [X : gyre.Ext] {O : Party.Oracles} {keyed : Bool} {x : member.Member} {y : Party.Member} {r : Party.Run}

theorem used_stage : UsedStage := by
  intro keyed x y r h
  unfold Used at h
  unfold Locked
  generalize x.stage = s at h ⊢
  cases s <;> simp_all
theorem stage_is (a b : member.Stage) : member.Stage.Insts.CoreCmpPartialEqStage.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [member.Stage.Insts.CoreCmpPartialEqStage.eq, read_discriminant, member.Stage.read_discriminant]
theorem takes_use_spec (s : member.Stage) (k : U8) : online.takes_use s k ⦃ b => b = true ↔ ((k.val = 7 ∨ k.val = 10) ∧ s = .Locked) ∨
    (k.val = 5 ∧ s = .EchoedUse) ∨ (k.val = 6 ∧ (s = .ShownFirst ∨ s = .ShownSecond ∨ s = .ShownThird)) ⦄ := by
  unfold online.takes_use
  split
  · generalize hn : UScalar.val (ty := .U8) _ = n
    obtain rfl : n = 7 := hn.symm
    simp [stage_is]
  · generalize hn : UScalar.val (ty := .U8) _ = n
    obtain rfl : n = 10 := hn.symm
    simp [stage_is]
  · generalize hn : UScalar.val (ty := .U8) _ = n
    obtain rfl : n = 5 := hn.symm
    simp [stage_is]
  · generalize hn : UScalar.val (ty := .U8) _ = n
    obtain rfl : n = 6 := hn.symm
    cases s <;> simp
  · rename_i h1 h2 h3 h4
    have (n : ℕ) (z : U8) (e : z.val = n) (h : k = z → False) : k.val ≠ n := fun c => h (UScalar.eq_of_val_eq (c.trans e.symm))
    simp [this 7 _ rfl h1, this 10 _ rfl h2, this 5 _ rfl h3, this 6 _ rfl h4]
section Run
variable {id : Party.Identity} {b : Bytes} (hl : r.locked = true)
include hl
theorem use_asked {k} (hp : r.plan = .ask k) : y.run O E Ends (some id) r 7 b = if y.approved = some (O.digest 20 b) then
    .ok ({ y with approved := none }.enter O E Ends (some id) ⟨[], []⟩ { r with view := O.view r.view 7 b } (k b)) else .error .notApproved := by
  simp only [Party.Member.run, hl, hp]; rfl
theorem use_signed {k} (hp : r.plan = .ask k) : y.run O E Ends (some id) r 10 b = (y.approvals O b).elim (.error .notApproved) fun i =>
    .ok (y.enter O E Ends (some id) ⟨[], []⟩ { r with view := O.view r.view 7 (b.drop i) } (k (b.drop i))) := by
  simp only [Party.Member.run, hl, hp]; rfl
theorem use_echoed {k} (hp : r.plan = .echo k) : y.run O E Ends (some id) r 5 b = if y.Quorum O r 3 b then
    .ok (y.enter O E Ends (some id) ⟨[], []⟩ { r with view := O.view r.view 5 [] } k) else .error .tooFew := by
  simp only [Party.Member.run, Party.Member.echoKind, hl, hp]; rfl
theorem use_opened {v note k} (hp : r.plan = .show v note k) : y.run O E Ends (some id) r 6 b =
    (y.opened O r (3 + r.shown) v b).elim (.error .tooFew) fun o =>
      .ok (y.enter O E Ends (some id) ⟨[], []⟩ { r with view := O.view r.view 6 (Party.pack o) } (k o)) := by
  simp only [Party.Member.run, Party.Member.showKind, hl, hp]; rfl
theorem use_out {kind : ℕ} (h1 : ∀ k, r.plan = .ask k → kind ≠ 7 ∧ kind ≠ 10) (h2 : ∀ k, r.plan = .echo k → kind ≠ 5)
    (h3 : ∀ v note k, r.plan = .show v note k → kind ≠ 6) : y.run O E Ends (some id) r kind b = .error .outOfTurn := by
  unfold Party.Member.run
  rw [if_neg (by simp)]
  split <;> first | rfl | simp_all
end Run
theorem Live.viewed (h : Live O keyed x y r) {v : Array U8 64#usize} {w : Bytes} (e : bytes v.val = w) :
    Live O keyed { x with view := v } y { r with view := w } :=
  ⟨{ h.base with }, { h.joined with }, h.many, h.vote, h.locked, { h.links with }, e⟩
theorem gives_ok {s} {c : Result (alloc.vec.Vec U8 × member.Member)} (h : c ⦃ v x' => Says O keyed x s v x' ⦄) :
    (do let (v, x') ← c; ok (core.result.Result.Ok v, x') : Result (core.result.Result _ message.Abort × _)) ⦃ res x' =>
      Gives O keyed x y (.ok s) res x' ⦄ := spec_bind h fun ⟨_, _⟩ h => (spec_ok _).2 h
/-- An opening, and the step `f` on the opened values. -/
theorem opened_then (hW : Words64) (hA : Answers O) (hi : Inv O keyed x y) (h : Live O keyed x y r) {v note k} (hp : r.plan = .show v note k)
    (hv : Holds x.local.val v) (hl : v.length < 2 ^ 24) {kind : U8} (hk : kind.val = 3 + r.shown) {id} (b : Slice U8)
    (hb : b.val.length < 2 ^ 32) {f : alloc.vec.Vec U32 → member.Member → Result (core.result.Result _ message.Abort × member.Member)}
    (hf : ∀ (o : alloc.vec.Vec U32) u (vw : Array U8 64#usize), Holds o.val u → u.length = v.length →
      Live O keyed { x with view := vw } y { r with view := O.view r.view 6 (Party.pack u) } → f o { x with view := vw } ⦃ res x' =>
        Gives O keyed x y (.ok (y.enter O E Ends (some id) ⟨[], []⟩ { r with view := O.view r.view 6 (Party.pack u) } (k u))) res x' ⦄) :
    (do let (res, x1) ← member.Member.opened x kind b
        let cf ← core.result.Result.Insts.CoreOpsTry.branch res
        match cf with
        | .Continue val => f val x1
        | .Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (alloc.vec.Vec U8)
            (core.convert.FromSame message.Abort) residual
          ok (r1, x1)) ⦃ res x' => Gives O keyed x y (y.run O E Ends (some id) r 6 (bytes b.val)) res x' ⦄ := by
  rw [use_opened h.locked hp, ← hk]
  refine spec_bind (opened_spec hW hA h.talks kind v hv hl b (by omega)) ?_
  rintro ⟨res, x1⟩ h1
  cases e : y.opened O r kind.val v (bytes b.val) with
  | none =>
    rw [e] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [Std.uncurry_apply_pair, tb_branch_err, tb_residual_err, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, hi⟩
  | some u =>
    rw [e] at h1
    obtain ⟨o, vw, rfl, h2, h3, rfl⟩ := h1
    simp only [Std.uncurry_apply_pair, tb_branch_ok, bind_tc_ok]
    exact hf o u vw h2 (opened_length e) (h.viewed h3)
theorem map_zip_take {α β : Type} {l : List α} {m : List β} (e : m.length = l.length) (n : β → ℕ) (i : ℕ) :
    (((l.zip m).take i).map fun a => n a.2) = (m.take i).map n := by
  rw [show (fun a : α × β => n a.2) = n ∘ Prod.snd from rfl, ← List.map_map, List.map_take (f := Prod.snd), List.map_snd_zip e.le]
theorem zip_of {α β : Type} {l : List α} {m : List β} (e : m.length = l.length) {i : ℕ} {b} (h : m[i]? = some b) :
    ∃ a, l[i]? = some a ∧ (l.zip m)[i]? = some (a, b) :=
  have := (List.getElem?_eq_some_iff.1 h).1
  ⟨_, List.getElem?_eq_getElem (e ▸ this), List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem _, h⟩⟩
theorem opened_use_spec (hW : Words64) (hA : Answers O) (hi : Inv O true x y) (h : Live O true x y r) (hu : Used true x y r)
    (hs : x.stage = .ShownFirst ∨ x.stage = .ShownSecond ∨ x.stage = .ShownThird) (id : task.Identity) (b : Slice U8)
    (hb : b.val.length < 2 ^ 32) : online.Member.opened_use x id b ⦃ res x' =>
      Gives O true x y (y.run O E Ends (some (caller x id)) r 6 (bytes b.val)) res x' ⦄ := by
  unfold online.Member.opened_use
  unfold Used at hu
  have share {A B} (hi : InSet true x y A B) : ∃ s, x.task.sharing = some s :=
    let ⟨_, _, _, _, _, hs, _⟩ := hi; (h.base.sharing hs).imp fun _ h => h.1
  rcases hs with hs | hs | hs <;> rw [hs] at hu ⊢
  · obtain ⟨hn, ⟨k, hk, hv, hp⟩ | ⟨A, B, hi', hP⟩⟩ := hu
    · obtain ⟨kk, e, -⟩ := key_rounds k
      refine opened_then hW hA hi h (hp.trans (by rw [e]; rfl)) hv (by simp) (by unfold message.ON_FIRST; rw [hn]; rfl) b hb
        fun o u vw ho hl live => ?_
      simp only [kind_eq, hk.1, kindIdx, bind_tc_ok]
      exact gives_ok (says_public hW hA live hn hk e (deref_val o ▸ ho) (by simpa using hl))
    · obtain ⟨s, hx⟩ := share hi'
      obtain ⟨v, note, next, hp, hv, hl, hP⟩ := hP s hx
      obtain ⟨-, h8, -⟩ := hi'.short h.base
      have l0 : v.length = (setOf x).length * 308 := by simpa using hl
      refine opened_then hW hA hi h hp hv (by omega) (by unfold message.ON_FIRST; rw [hn]; rfl) b hb fun o u vw ho hl' live => ?_
      obtain ⟨h1, h2⟩ := hP u (hl'.trans hl)
      simp only [kind_eq, hi'.1, kindIdx, bind_tc_ok]
      exact gives_ok (says_responses hW hA live hn hi' (deref_val o ▸ ho) (hl'.trans l0) h1 hx fun i a ha =>
        sum_const _ 308 i (List.getElem?_eq_some_iff.1 ha).1.le ▸ h2 i a ha)
  · obtain ⟨hn, ⟨k, v, g, hk, hv, hl, hp, hg⟩ | ⟨A, B, hi', hc, hP⟩⟩ := hu
    · refine opened_then hW hA hi h hp hv (by omega) (by unfold message.ON_SECOND; rw [hn]; rfl) b hb fun o u vw ho hl' live => ?_
      simp only [kind_ne, hk.1, kindIdx, bind_tc_ok]
      rw [hg o.deref u (deref_val o ▸ ho) (hl'.trans hl)]
      exact gives_ok (says_store hA live hk id (deref_val o ▸ ho) (hl'.trans hl))
    · obtain ⟨s, hx⟩ := share hi'
      obtain ⟨v, note, next, hp, hv, hl, hP⟩ := hP s hx
      obtain ⟨-, h8, -⟩ := hi'.short h.base
      have lz : ((setOf x).zip x.challenges.val).length = (setOf x).length := by simp [hc]
      have l0 : v.length = (setOf x).length * 2816 := by simpa [hc] using hl
      refine opened_then hW hA hi h hp hv (by omega) (by unfold message.ON_SECOND; rw [hn]; rfl) b hb fun o u vw ho hl' live => ?_
      obtain ⟨h1, h2⟩ := hP u (hl'.trans hl)
      replace h2 := fun i a ha => sum_const _ 2816 i (List.getElem?_eq_some_iff.1 ha).1.le ▸ h2 i a ha
      simp only [kind_ne, hi'.1, kindIdx, bind_tc_ok]
      refine spec_bind (form_eq _ _) fun w hw => ?_
      rcases hf : x.task.form with _ | _ <;> rw [hf] at hw h2
      · rw [if_neg (mt hw.1 nofun)]
        refine gives_ok (says_settle hW hA live hi' (h1.trans lz) hx ?_)
        rw [if_neg (by rw [hf]; nofun), h1, lz, ← hc, ← deref_val x.challenges]
        refine first_accepted_spec _ _ (deref_val o ▸ ho) (by rw [deref_val, hc, hl', l0]) fun i ch hch sl hsl => ?_
        obtain ⟨a, ha, hz⟩ := zip_of hc (deref_val x.challenges ▸ hch)
        obtain ⟨c, e1, e2⟩ := h2 i _ hz
        exact spec_mono (e2 sl hsl) fun p hp => ⟨c, e1, by
          show Told (maskOf x.task.form (setOf x)[i]?) (maskLen x.task.form) c p
          rw [ha, hf]; exact hp⟩
      · rw [if_pos (hw.2 rfl)]
        exact gives_ok (says_band hW hA live hn hi' hf hc (deref_val o ▸ ho) (hl'.trans l0) (h1.trans lz) hx h2)
  · obtain ⟨hn, hf, A, B, hi', hc, hd, v, note, next, hp, hv, hl, hP⟩ := hu
    obtain ⟨s, hx⟩ := share hi'
    obtain ⟨-, h8, -⟩ := hi'.short h.base
    have lz : ((setOf x).zip x.doubts.val).length = (setOf x).length := by simp [hc]
    have l0 : v.length = (x.doubts.val.map opensOf).sum := by
      rw [hl, show (fun a : circuit.Ready × finish.Doubt => opensOf a.2) = opensOf ∘ Prod.snd from rfl, ← List.map_map, List.map_snd_zip hc.le]
    have := sum_le_of (l := x.doubts.val) (n := opensOf) fun d hd' => (hd d hd').2
    refine opened_then hW hA hi h hp hv (by omega) (by unfold message.ON_THIRD; rw [hn]; rfl) b hb fun o u vw ho hl' live => ?_
    obtain ⟨h1, h2⟩ := hP u (hl'.trans hl)
    refine gives_ok (says_settle hW hA live hi' (h1.trans lz) hx ?_)
    rw [if_pos hf, h1, lz, ← hc, ← deref_val x.doubts]
    refine first_cleared_spec _ (deref_val o ▸ ho) (by rw [deref_val, hl', l0]) (fun d hd' => (hd d (deref_val x.doubts ▸ hd')).1)
      fun i d hd' sl hsl => ?_
    rw [deref_val] at hd' hsl
    obtain ⟨a, ha, hz⟩ := zip_of hc hd'
    obtain ⟨c, e1, e2⟩ := h2 i _ hz
    exact spec_mono (e2 sl (by rw [map_zip_take hc]; exact hsl)) fun p hp => ⟨c, e1, by
      show Told (maskOf x.task.form (setOf x)[i]?) (maskLen x.task.form) c p
      rw [ha, hf]; exact hp⟩
theorem Inv.forget (h : Inv O keyed x y) (hp : y.phase = .running r) (hv : r.vote = .none) (hl : r.locked = true) :
    Inv O keyed { x with approved := none } { y with approved := none } := by
  obtain ⟨hb, h⟩ := h
  refine ⟨{ hb with approved := rfl }, ?_⟩
  unfold Phase at h ⊢
  dsimp only
  rw [hp] at h ⊢
  obtain ⟨h1, h2, h⟩ := h
  refine ⟨{ h1 with }, h2, ?_⟩
  rw [hv] at h ⊢
  obtain ⟨h3, h4, h5⟩ := (if_pos hl).mp h
  exact (if_pos hl).mpr ⟨{ h3 with }, Used.congr (y := y) h4 rfl rfl, h5⟩
theorem asked_spec (hA : Answers O) (hi : Inv O true x y) (h : Live O true x y r) (hk : x.task.kind = .Sign) (hl : Left x y none r.plan)
    {id} (b : Slice U8) : online.Member.asked x b ⦃ res x' => Gives O true x y (y.run O E Ends (some id) r 7 (bytes b.val)) res x' ⦄ := by
  unfold online.Member.asked
  dsimp only
  rcases hl.waits with ⟨hf, s, hs, k, e, hk'⟩ | ⟨hf, e⟩
  swap
  · rw [if_pos (by scalar_tac), use_out h.locked (by simp [e]) (by simp [e]) (by simp [e])]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, hi⟩
  rw [if_neg (by scalar_tac), use_asked h.locked e]
  refine spec_bind (digest_spec hA _ _) fun d hd => ?_
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec
    (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) (fun a b => array_eq a b) x.approved (some d))
  rw [ne_of_eq _ ec, bind_tc_ok, hc]
  have iff : x.approved = some d ↔ y.approved = some (O.digest 20 (bytes b.val)) := by
    rw [← h.base.approved, ← of_request_val, ← hd]
    exact ⟨fun e => by rw [e]; rfl, fun e => by
      obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 e
      rw [ha, (Aeneas.Std.Array.eq_iff _ _).2 (bytes_injective e)]⟩
  by_cases ca : x.approved = some d
  swap
  · rw [if_pos (by simpa using ca), if_neg (mt iff.2 ca)]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, hi⟩
  rw [if_neg (by simpa using ca), if_pos (iff.1 ca)]
  refine spec_bind (bind_spec (me := some id) (req := ⟨[], []⟩) hA h hk hs b (hk' _) hf) ?_
  rintro ⟨_, x'⟩ ⟨v, rfl, h1, h2, h3, h4⟩
  simp only [Std.uncurry_apply_pair, tb_branch_ok, bind_tc_ok]
  exact (spec_ok _).2 ⟨h1, h2, h3, h4.forget rfl h.vote h.locked⟩
theorem signed_spec (hW : Words64) (hA : Answers O) (hi : Inv O true x y) (h : Live O true x y r) (hk : x.task.kind = .Sign)
    (hl : Left x y none r.plan) {id} (b : Slice U8) (hb : b.val.length < 2 ^ 32) : online.Member.asked_with_approvals x b ⦃ res x' =>
      Gives O true x y (y.run O E Ends (some id) r 10 (bytes b.val)) res x' ⦄ := by
  unfold online.Member.asked_with_approvals
  dsimp only
  rcases hl.waits with ⟨hf, s, hs, k, e, hk'⟩ | ⟨hf, e⟩
  swap
  · rw [if_pos (by scalar_tac), use_out h.locked (by simp [e]) (by simp [e]) (by simp [e])]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, hi⟩
  rw [if_neg (by scalar_tac), use_signed h.locked e]
  refine spec_bind (approvals_spec hW hA h.base hs b hb) ?_
  rintro (_ | i) ⟨h1, h2⟩ <;> rw [← h1] <;>
    simp only [core.option.Option.ok_or, tb_branch_ok, tb_branch_err, tb_residual_err, bind_tc_ok]
  · exact (spec_ok _).2 ⟨rfl, rfl, rfl, hi⟩
  refine spec_bind (bytes_from (h2 i rfl)) fun m em => spec_mono (bind_spec (me := some id) (req := ⟨[], []⟩) hA h hk hs m (hk' _) hf) ?_
  rintro ⟨_, x'⟩ ⟨v, rfl, h3⟩
  rw [em, bytes_drop] at h3
  exact h3
theorem echoed_spec (hW : Words64) (hA : Answers O) (hi : Inv O true x y) (h : Live O true x y r) (hu : Used true x y r)
    (hs : x.stage = .EchoedUse) (id : task.Identity) (b : Slice U8) (hb : b.val.length < 2 ^ 32) :
    online.Member.echoed_use x id b ⦃ res x' => Gives O true x y (y.run O E Ends (some (caller x id)) r 5 (bytes b.val)) res x' ⦄ := by
  unfold Used Next at hu
  rw [hs] at hu
  obtain ⟨k, e⟩ : ∃ k, r.plan = .echo k := by
    rcases hu with ⟨h1, -, h2, h3⟩ | ⟨-, -, _, -, _, k, e, -⟩
    · generalize x.task.kind = c at h1 h2
      rcases c with _ | _ | _
      · exact (h2.resolve_left fun h => h3 h.2).elim fun _ h => ⟨_, h.2⟩
      · exact absurd rfl h1
      · exact let ⟨_, _, _, _, _, _, e⟩ := h2; ⟨_, e⟩
    · exact ⟨k, e⟩
  unfold online.Member.echoed_use
  have t := h.talks
  refine spec_bind (topic_spec t _) fun tp htp => spec_bind (links_quorum_spec hW hA h.links _ t.who tp _ htp b (by omega)
    fun i hi => ⟨(t.members.2 i hi).1, (t.members.2 i hi).2.2⟩) fun q hq => ?_
  rw [show message.ON_USE.val = 3 by unfold message.ON_USE; rfl] at hq
  rw [use_echoed h.locked e]
  split
  swap
  · rw [if_neg (mt hq.2 (by assumption))]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, hi⟩
  rw [if_pos (hq.1 (by assumption))]
  step as ⟨em, eem⟩
  refine spec_bind (view_spec hA _ _ _) fun vw hv => ?_
  have live := h.viewed (v := vw) (w := O.view r.view 5 []) (by rw [hv, h.view, eem]; unfold message.ECHOED; rfl)
  rcases hk : x.task.kind with _ | _ | _ <;> rw [hk] at hu <;> dsimp only
  · obtain ⟨-, h0, h2, h3⟩ := hu.resolve_right fun h => nomatch h.1
    obtain ⟨m, h4, h5⟩ := h2.resolve_left fun h => h3 h.2
    obtain rfl := Plan.echo.inj (e.symm.trans h5)
    obtain ⟨kk, ek, -⟩ := key_rounds m
    obtain ⟨l0, l1, -⟩ := key_parts m
    have := h4.length
    step as ⟨s1, e1, _⟩
    refine spec_bind (to_vec32 s1) fun v1 e2 => ?_
    have hv1 : Holds v1.val (List.ofFn m.rho) := by rw [e2, e1, ← l1]; exact h4.take 16
    rw [show byShows (fun a : Rho × Vec 6 Fq => (.store a.1 a.2 m.s1 : Plan Fq)) (keyFinish E m) =
      .show (List.ofFn m.rho) [] fun o => byShows (fun a => .store a.1 a.2 m.s1) (kk o) by rw [ek]; rfl]
    exact gives_ok (says_show hW hA live hv1 (by simp) (n := 1) (by rw [if_pos rfl, h0]) (by unfold message.ON_FIRST; rfl)
      fun _ _ => ⟨rfl, .inl ⟨m, ⟨hk, h4⟩, hv1, by rw [ek]; rfl⟩⟩)
  · obtain ⟨-, -, s, hs', m, k', e', h1, h2, h3⟩ := hu.resolve_left fun h => h.1 rfl
    obtain rfl := Plan.echo.inj (e.symm.trans e')
    exact gives_ok (says_digits hW hA live hk hs' h1 h2 h3)
  · obtain ⟨-, -, ⟨c, hc, τ, n, h1, h2, h3⟩, -⟩ := hu.resolve_right fun h => nomatch h.1
    obtain rfl := Plan.echo.inj (e.symm.trans h3)
    exact gives_ok (says_give hA live hk id hc h1.1 h1.2 h2)
/-- The node at which the program stands tells the stage. -/
theorem Used.node (h : Used keyed x y r) (hb : Base O keyed x y) : (∀ k, r.plan = .ask k → x.stage = .Locked) ∧
    (∀ k, r.plan = .echo k → x.stage = .EchoedUse) ∧
    ∀ v note k, r.plan = .show v note k → x.stage = .ShownFirst ∨ x.stage = .ShownSecond ∨ x.stage = .ShownThird := by
  have share {A B} (hi : InSet keyed x y A B) : ∃ s, x.task.sharing = some s :=
    let ⟨_, _, _, _, _, hs, _⟩ := hi; (hb.sharing hs).imp fun _ h => h.1
  unfold Used Next at h
  generalize x.stage = s at h ⊢
  cases s <;> try exact h.elim
  · rcases h.2.waits with ⟨-, -, -, k, e, -⟩ | ⟨-, e⟩ <;> simp [e]
  · rcases h with ⟨h1, -, h2, h3⟩ | ⟨-, -, _, -, _, k, e, -⟩
    · generalize x.task.kind = c at h1 h2
      rcases c with _ | _ | _
      · obtain ⟨_, -, e⟩ := h2.resolve_left fun h => h3 h.2
        simp [e]
      · exact absurd rfl h1
      · obtain ⟨_, -, _, _, -, -, e⟩ := h2
        simp [e]
    · simp [e]
  · obtain ⟨-, ⟨k, -, -, e⟩ | ⟨A, B, hi, hP⟩⟩ := h
    · obtain ⟨kk, ek, -⟩ := key_rounds k
      rw [ek] at e; simp [e, byShows]
    · obtain ⟨s, hs⟩ := share hi
      obtain ⟨_, _, _, e, -⟩ := hP s hs
      simp [e]
  · obtain ⟨-, ⟨_, _, _, -, -, -, e, -⟩ | ⟨A, B, hi, -, hP⟩⟩ := h
    · simp [e]
    · obtain ⟨s, hs⟩ := share hi
      obtain ⟨_, _, _, e, -⟩ := hP s hs
      simp [e]
  · obtain ⟨-, -, _, _, -, -, -, _, _, _, e, -⟩ := h
    simp [e]
  · simp [show r.plan = .stop from h]
theorem use_spec : UseSpec O := by
  intro hW hA keyed x y r me kind b hi hp hv hl hme hb
  unfold online.Member.handle_use
  rcases me with _ | id <;> simp only [core.option.Option.ok_or, tb_branch_ok, tb_branch_err, tb_residual_err, bind_tc_ok]
  · unfold Party.Member.run
    dsimp only
    rw [if_pos ⟨hl, rfl⟩]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, hi⟩
  obtain rfl : keyed = true := by
    cases keyed
    · exact nomatch hme rfl
    · rfl
  obtain ⟨hu, live⟩ := hi.used hp hv hl
  obtain ⟨n1, n2, n3⟩ := hu.node hi.1
  refine spec_bind (takes_use_spec _ _) fun t ht => ?_
  rw [Option.map_some]
  split
  swap
  · have c := mt ht.2 (by assumption)
    rw [use_out hl (fun k e => ⟨fun h => c (.inl ⟨.inl h, n1 k e⟩), fun h => c (.inl ⟨.inr h, n1 k e⟩)⟩)
      (fun k e h => c (.inr (.inl ⟨h, n2 k e⟩))) fun v n k e h => c (.inr (.inr ⟨h, n3 v n k e⟩))]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, hi⟩
  have c := ht.1 (by assumption)
  have locked (e : x.stage = .Locked) : x.task.kind = .Sign ∧ Left x y none r.plan := by unfold Used at hu; rwa [e] at hu
  split
  · have e : x.stage = .Locked := by
      generalize hn : UScalar.val (ty := .U8) _ = n at c
      obtain rfl : n = 7 := hn.symm
      simpa using c
    exact asked_spec hA hi (live (by simp [e])) (locked e).1 (locked e).2 b
  · have e : x.stage = .Locked := by
      generalize hn : UScalar.val (ty := .U8) _ = n at c
      obtain rfl : n = 10 := hn.symm
      simpa using c
    exact signed_spec hW hA hi (live (by simp [e])) (locked e).1 (locked e).2 b hb
  · have e : x.stage = .EchoedUse := by
      generalize hn : UScalar.val (ty := .U8) _ = n at c
      obtain rfl : n = 5 := hn.symm
      simpa using c
    exact echoed_spec hW hA hi (live (by simp [e])) hu e id b hb
  · rename_i h1 h2 h3
    have ne (n : ℕ) (z : U8) (e : z.val = n) (h : kind = z → False) : kind.val ≠ n := fun c => h (UScalar.eq_of_val_eq (c.trans e.symm))
    obtain ⟨e, hs⟩ : kind.val = 6 ∧ _ := (c.resolve_left fun h => h.1.elim (ne 7 _ rfl h1) (ne 10 _ rfl h2)).resolve_left
      fun h => ne 5 _ rfl h3 h.1
    rw [e]
    exact opened_use_spec hW hA hi (live (by rcases hs with h | h | h <;> simp [h])) hu hs id b hb
theorem lock_spec : LockSpec O := fun _ hA _ _ _ _ _ _ _ hb hj hv _ _ hl hw hm hK h0 => locks hA hb hj hm hv hl hw h0 hK
end Refine.Gyre

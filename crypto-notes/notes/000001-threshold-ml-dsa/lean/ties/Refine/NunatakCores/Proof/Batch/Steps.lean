import Refine.NunatakCores.Proof.Batch.Work
import Refine.NunatakCores.Proof.Batch.Pass
import Refine.NunatakCores.Proof.Batch.Join
import Refine.NunatakCores.Proof.Batch.Fixed
import Refine.NunatakCores.Proof.Layout
/-! # The claims on a preparer -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
open Terms

/-- What Layout::new returns. -/
theorem laid (W : Words64) (p terms A o) (ho : attempts o ≤ 64) : ∃ l, layout.Layout.new p terms A o = .ok l ∧
    ∀ a P, l = .Ok (a, P) → P.terms = terms ∧ Lays p o A a P ∧ RunOk P ∧ FlowOk P ∧
      ∀ k : keys.Keys, p.sealed = k.«seal».isSome → GuardedAs P k := by
  obtain ⟨l, e, h⟩ := spec_imp_exists (laysOut_holds W p terms A o ho)
  refine ⟨l, e, fun a P c => ?_⟩
  subst c
  split at h
  · exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · cases h

theorem starts_holds : Starts := by
  intro W sh k salt request o held places fresh _ hk hb ho hp hr
  obtain ⟨l, e, h⟩ := laid W sh.group.profile k.terms request.preparers o ho
  exact spec_mono (begin_spec W sh k salt request o held places fresh 0#u64 hk hb hp hr l e
    fun a P c => ⟨(h a P c).1, (h a P c).2.1, (h a P c).2.2.1⟩) fun r m => ⟨l, e, m⟩

theorem turn_bind {α β : Type} {t : Halts (Move α)} {f : α × Party → Work β} {e : Except Abort β} (h : (turn t >>= f) = .ok e) :
    ∃ c x, t = .ok (c, x) ∧ match c with
      | .ok a => f (a, x) = .ok e
      | .error c => e = .error c := by
  rcases t with _ | ⟨_ | a, x⟩
  · cases h
  · exact ⟨_, x, rfl, (Except.ok.inj h).symm⟩
  · exact ⟨_, x, rfl, h⟩
/-- A turn of the engine keeps the state of a batch. -/
theorem Prepares.turn {sh b y r x} (h : Prepares sh b y) (R : Runs r x) (e : x.plan = y.x.plan ∧ x.me = y.x.me ∧ x.rid = y.x.rid) :
    Prepares sh { b with run := r } { y with x } :=
  ⟨⟨R, e.1 ▸ h.run.2.1, e.2.1.trans h.run.2.2⟩, ⟨h.layout.1, e.1 ▸ h.layout.2⟩, h.rank, h.nonce, h.core, h.carried, h.g, h.own, h.masks,
    h.joint, h.difference⟩

theorem steps_holds [X : nunatak_cores.Ext] : Steps := by
  intro W aes A L sh b y reply hs h
  refine ⟨(tells W _ _ h.run.2.1 h.run.1).2.2.2.1, fun k e hk he => ?_, fun e he => ?_⟩
  · obtain ⟨c, x, e1, e2⟩ := turn_bind he
    unfold batch.Batch.step
    step with takes W _ aes A L _ _ k reply c x h.run.2.1 h.run.1 hk e1 as ⟨o, r, m, R⟩
    have h1 := h.turn R (take_fixed aes k _ _ e1)
    obtain u | u := o <;> obtain c | c := c <;> simp only [Matches] at m
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      rcases work_bind.1 e2 with ⟨y2, e3, e4⟩ | ⟨c, e3, rfl⟩
      · step with work_spec W hs h1 e3 as ⟨o, b2, m⟩
        obtain u | u := o <;> simp only [Matches] at m
        obtain ⟨d, z, e5, e6⟩ := turn_bind e4
        simp only [bind_tc_ok]
        step with sends W _ aes A L _ _ k d z m.1.run.2.1 m.1.run.1 hk e5 as ⟨o, r, n, R⟩
        have h3 := m.1.turn R (send_fixed aes k _ e5)
        obtain v | v := o <;> obtain d | d := d <;> simp only [Matches] at n
        · rw [work_pure.1 e6]; exact ⟨n, h3⟩
        · rw [e6]; exact n
      · step with work_spec W hs h1 e3 as ⟨o, b2, m⟩
        obtain u | u := o <;> simp only [Matches] at m
        simpa [core.result.Result.Insts.CoreOpsTry.branch, Matches,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using m
    · subst e2
      simpa [core.result.Result.Insts.CoreOpsTry.branch, Matches,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using m
  · obtain ⟨c, x, e1, e2⟩ := turn_bind he
    have e0 : y.x.finish (bytes reply.val) = (c, x) := Except.ok.inj e1
    unfold batch.Batch.finish
    step with (finishes W _ _ h.run.2.1 h.run.1).2.2 reply as ⟨o, r, m, R⟩
    have h1 := h.turn R (finish_fixed _)
    rw [e0] at m h1
    obtain u | u := o <;> obtain c | c := c <;> simp only [Matches] at m
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      obtain ⟨made, e3, e4⟩ := lift_bind.1 e2
      obtain ⟨ready, e5, e6⟩ := lift_bind.1 e4
      step with made_spec W h1 u e3 e5 as ⟨z, hz⟩
      rw [work_pure.1 e6, ← m]
      exact hz
    · subst e2
      simpa [core.result.Result.Insts.CoreOpsTry.branch, Matches,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using m

end Refine.NunatakCores.Prep

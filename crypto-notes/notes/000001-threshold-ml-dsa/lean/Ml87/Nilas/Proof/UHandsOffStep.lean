import Ml87.Nilas.Proof.UHandsOffKept
import Ml87.Nilas.Proof.UHandsOffLive
import Ml87.Nilas.Proof.UHandsOffer
-- A copy of `Nilas.Proof.UHandsOffStep` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: a move off run `u` -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z}
  {n u : ℕ}

theorem desk_ext {d d' : Desk P I U} (h1 : d.s = d'.s) (h2 : d.b = d'.b) (h3 : d.grp = d'.grp) (h4 : d.keys = d'.keys)
    (h5 : d.slots = d'.slots) (h6 : d.mus = d'.mus) (h7 : d.flag = d'.flag) : d = d' := by
  cases d; cases d'; simp_all
/-- The right desk is the left one with run `u`'s record, key and slots put back. -/
theorem putBack_self {dL dR : Desk P I U} {tL tR : Signers P} (R : Same n u γ dL dR tL tR) : putBack u dR dL = dR := by
  obtain ⟨k1, k2, k3, k4⟩ := R.state
  refine desk_ext ?_ R.box R.grp ?_ ?_ R.mus (R.fair.1.trans R.fair.2.symm)
  · refine Prod.ext R.held (state_ext k1 k2 (funext fun ℓ => ?_) k3 k4)
    by_cases e : ℓ = u
    · subst e; exact update_self ..
    · exact (update_of_ne e ..).trans (R.runs ℓ e)
  · funext ℓ
    by_cases e : ℓ = u
    · subst e; exact update_self ..
    · exact (update_of_ne e ..).trans (R.keys ℓ e)
  · funext ℓ
    by_cases e : ℓ = u
    · subst e; exact update_self ..
    · exact (update_of_ne e ..).trans (R.slots ℓ e)
theorem agree_of {dL dR : Desk P I U} {tL tR : Signers P} (R : Same n u γ dL dR tL tR) : Agree u tL tR :=
  ⟨R.matrix.1.trans R.matrix.2.symm, R.table, R.many.2.2, fun ℓ st h => (R.targets ℓ h).1 st, R.many.1, R.many.2.1⟩

/-- **A move off run `u`.** -/
theorem offStep : OffStep P I U := by
  intro W n u γ x eL eR R off
  obtain ⟨dL, tL⟩ := eL
  obtain ⟨dR, tR⟩ := eR
  dsimp only at R off ⊢
  have hw : (dR.s.2.runs u).map wipe = (dL.s.2.runs u).map wipe := R.runU
  have hf := host_frame (dR := dR) x dL hw off
  rw [putBack_self R] at hf
  rw [stepAt_eq, stepAtL_eq, hf, runAt_map,
    (runAt_agree (W := W) (γ := γ) (u + 1) (u + 1) u (above_host u _ _ x dL) tL tR (agree_of R)).1, PMF.map_comp,
    PMF.map_comp]
  refine follows_map fun y hy => ⟨rfl, ?_⟩
  have K : Kept u x dL y.1.2 := leaves_fixed γ (leaves_out (kept_host (ofRun P U u) (u + 1) x dL off) _ _) y hy
  have ag := (runAt_agree (W := W) (γ := γ) (u + 1) (u + 1) u (above_host u _ _ x dL) tL tR (agree_of R)).2 y hy
  have hgr : ∀ g, dL.grp = some g → ∃ r, dL.s.2.runs u = some r := fun g e => let ⟨_, r, hr, _⟩ := R.group g e; ⟨r, hr⟩
  have hgu : ∀ r, dL.s.2.runs u = some r → dL.grp = some (r.p, rank r.L r.i) := fun r hr => by
    cases e : dL.grp with
    | none => rw [R.early e] at hr; cases hr
    | some g => obtain ⟨-, q, hq, eg⟩ := R.group g e; cases hr.symm.trans hq; rw [eg]
  have iv := invL_step W u x dL tL ⟨⟨(made_of_desk dL).2 R.made, R.used, R.written, R.good⟩, R.twins⟩ hgu hgr y hy
  have sg := off_signers R off y hy
  show y.1.2.flag = .lost ∨ Good n (putBack u dR y.1.2, glue u tR y.2) ∨ Same n u γ y.1.2 (putBack u dR y.1.2) y.2 (glue u tR y.2)
  obtain ⟨⟨rep, d⟩, t⟩ := y
  dsimp only at K ag iv sg ⊢
  by_cases lost : d.flag = .lost
  · exact .inl lost
  by_cases clash : d.flag = .clash
  · obtain ⟨g, eg⟩ := Option.ne_none_iff_exists'.1 (K.clash R.fair.1 clash)
    exact .inr (.inl ⟨clash, g, (R.group g eg).1, K.grp.trans eg⟩)
  have f : d.flag = .fair := by cases e : d.flag <;> simp_all
  obtain ⟨⟨made, used, written, good⟩, twins⟩ := iv.resolve_left (not_not.2 f)
  obtain ⟨T, live⟩ := sg f
  obtain ⟨st, hs, h0, h1⟩ := R.signer
  have eu : (putBack u dR d).s.2.runs u = dR.s.2.runs u := update_self ..
  have ek : (putBack u dR d).keys u = dR.keys u := update_self ..
  have es : (putBack u dR d).slots u = dR.slots u := update_self ..
  have em : (putBack u dR d).mus u = dR.mus u := K.mus.trans (congrFun R.mus u)
  have ea : tR.1 = d.s.1.1 := R.matrix.2.trans (congrArg Prod.fst K.held).symm
  refine .inr (.inr ⟨rfl, ⟨ag.a.trans ea, ea⟩, ⟨rfl, rfl, rfl, rfl⟩, fun ℓ e => (putBack_runs d e).symm,
    by rw [eu, K.runU]; exact hw, rfl, rfl, fun ℓ e => (update_of_ne e ..).symm, fun ℓ e => (update_of_ne e ..).symm, rfl,
    ⟨f, f⟩, rfl, ⟨ag.next, ag.shifts, ag.slots⟩, fun e => K.runU.trans (R.early (K.grp.symm.trans e)),
    fun g e => by rw [K.runU]; exact R.group g (K.grp.symm.trans e), (made_of_desk d).1 made, K.state.keyed R.keyed, twins,
    ⟨st, (if_neg (lt_irrefl u)).trans hs, fun e => ?_, fun r e => ?_⟩, fun ℓ l => ⟨fun st => ag.notReal ℓ st l, ?_, ?_⟩,
    fun r e => ?_, fun ℓ le => ?_, by rw [K.state.keys]; exact R.count, used, good, written⟩)
  · rw [ek]; exact h0 (K.runU.symm.trans e)
  · obtain ⟨D, lv⟩ := h1 r (K.runU.symm.trans e)
    refine ⟨D, ?_⟩
    rw [ek, es, em, K.held]
    exact live r st D (K.runU.symm.trans e) lv
  · intro p tt ss e key k
    exact (T ℓ l).1 p tt ss ((ag.slots ℓ l).trans e) key ((update_of_ne l.ne' ..).symm.trans k)
  · intro r key ⟨q, hq, gq⟩ e k
    rw [putBack_runs d l.ne'] at hq e
    obtain ⟨k1, k2⟩ := (T ℓ l).2 r key ⟨q, hq, gq⟩ e k
    exact ⟨(update_of_ne l.ne' ..).trans k1, k2⟩
  · obtain ⟨a, b⟩ := R.alive r (K.runU.symm.trans e)
    refine ⟨lt_of_lt_of_le a K.state.next, fun m => (K.state.corrupt _ m).elim b fun ex => ?_⟩
    subst ex
    exact off r (K.runU.symm.trans e) rfl
  · cases e : d.s.2.runs ℓ with
    | none => rfl
    | some r => have := (good ℓ r e).1; omega
end Nilas.U.Hands

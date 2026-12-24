import Gyre.Async.Proof.Signing.From
import Gyre.Async.Statement.Game.Values
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Fallback
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {σ σf : State ℕ (V L)}

section Acts
open Gyre.Async.Basic Gyre.Async.Opening
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P}
variable {au : P → Signed P A → Bool} {x : Proc P A} {r : Res P A} {s : Sid P A} {st : Step} {pub : Pub P A} {y : ℕ × Share A}
theorem got_joined (c : Ctx K A P) : ∀ σ, c.From .none σ → ∀ (a : ℕ) x, σ.procs[a]? = some x → ∀ s h pay,
    .got s h pay ∈ x.mem → ∃ j sh, .joined s j sh ∈ x.mem := by
  refine reach_inductF c .none (fun σ h a x hx => by simp [h.1] at hx) fun σ σ' act _ I h a x' hx' s i pay hz => ?_
  cases hx : σ.procs[a]? with
  | none =>
    rw [(step_new h hx hx').2.2.1] at hz
    cases hz
  | some x =>
    rcases step_row h hx hx' with rfl | ⟨-, -, rfl⟩ | ⟨-, fs, rfl, hA⟩ | ⟨w, e, -, -, -, rfl⟩
    · exact I a _ hx s i pay hz
    · exact I a x hx s i pay hz
    · suffices ∃ j sh, Fact.joined s j sh ∈ x.mem from this.imp fun _ k => k.imp fun _ k => List.mem_append_right _ k
      rcases List.mem_append.1 hz with hz | hz
      · have take : ∀ {q m}, fs = c.take .none (c.auth σ) x q m → ∃ j sh, Fact.joined s j sh ∈ x.mem := fun e => by
          obtain ⟨-, -, -, -, -, ⟨y, hy, -⟩, -⟩ := take_got (e ▸ hz)
          exact ⟨_, _, (live_some hy).2⟩
        cases act with
        | approve b t =>
          rw [hA.2.2, List.mem_singleton] at hz
          cases hz
        | loc b l =>
          obtain ⟨-, r, hr, rfl⟩ := hA
          obtain ⟨y, hy, -⟩ := act_got_own hr hz
          exact ⟨_, _, (live_some hy).2⟩
        | arrive b idx =>
          obtain ⟨-, m, -, -, e⟩ := hA
          exact take e
        | inject b q m => exact take hA.2.2
        | _ => exact hA.elim
      · exact I a x hx s i pay hz
    · exact I a x hx s i pay hz
theorem mulOn_run {run : ℕ} (hm : c.mulOn .none x s st run = some pub) :
    x.startedOn s st run = some pub ∧ c.modeOn .none s pub st = .mul := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hm
  exact ⟨h1, (of_decide_eq_true h2).1⟩
theorem mulSend_facts {salts} (hr : c.act .none au x (.arith (.mulSend s st salts)) = some r) (hl : c.live x s = some y)
    (hg : c.gate .none x s st 2 = some pub) :
    .used s st 2 pub ∈ r.facts ∧ .proved s st 2 y.1 (c.proofOn .none s pub st y.1 (c.myPt x s) salts) ∈ r.facts := by
  simp only [Ctx.act, Ctx.actCalc, Ctx.actMulSend, hl, hg, Option.bind_some, flag_off, Bool.false_eq_true, if_false,
    Option.ite_none_right_eq_some, Option.some.injEq] at hr
  obtain ⟨-, rfl⟩ := hr
  exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
theorem mulKing_positions {js k zs} (hr : c.act .none au x (.arith (.mulKing s st js k)) = some r) (hl : c.live x s = some y)
    (hm : c.mulOn .none x s st 2 = some pub)
    (hz : (js.mapM fun j => (c.takeVec .none x s st y.1 pub.deals k j).map fun z => (j, z)) = some zs) :
    positionSet s.n js = true ∧ js.length = 2 * s.f + 1 := by
  simp only [Ctx.act, Ctx.actCalc, Ctx.actMulKing, hl, hm, hz, Option.bind_some, flag_off, Bool.false_or,
    Option.ite_none_right_eq_some, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact ⟨hr.1.1.2, by simpa [Ctx.quorum, Faults.none] using hr.1.2⟩
variable {σ : State P A}
theorem check_hashes (H : Premises c σ) (hx : x ∈ σ.procs) {j pf}
    (h : x.firstProof s st 1 j = some pf ∨ x.heldProof s st 1 j = some pf) (hj : c.honest s j = true) : pf.hashes = [] := by
  have hg : .got s j (proofPay st 1 pf) ∈ x.mem :=
    h.elim firstProof_mem fun h => (H.inv.facts x hx _ (H.inv.facts x hx _ (heldProof_mem h))).1
  obtain ⟨-, -, -, ⟨pub, dg, -, -, -, -, -, rfl⟩, -⟩ := H.inv.facts x hx _ hg rfl hj
  rfl
theorem held_true (H : Premises c σ) (hx : x ∈ σ.procs) (hM : c.PrescribedM .none σ s st pub) {j pf}
    (h : x.heldProof s st 2 j = some pf) (hj : c.honest s j = true) :
    ∃ salts, pf = c.proofOn .none s pub st j (c.truePt s j) salts := by
  obtain ⟨-, -, -, ⟨pub', salts, hp, e⟩, -⟩ := H.inv.facts x hx _
    (H.inv.facts x hx _ (H.inv.facts x hx _ (heldProof_mem h))).1 rfl hj
  exact ⟨salts, prescM_unique H.good H.oneDec hp hM ▸ e⟩
end Acts

end Gyre.Async.Fallback

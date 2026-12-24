import Gyre.Async.Proof.Fallback.MapMFactsKeygen
import Gyre.Async.Proof.Keys.MapStepK
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Classical Gyre.Async.Game
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I} {σ : State ℕ (V L)}
variable {s : Sd L} {k j : ℕ} {pub : Pub ℕ (V L)} {pf : Proof ℕ (V L)}

structure MulAt (E : Env L) (ω : Ω I) (σ : State ℕ (V L)) (s : Sd L) (k : ℕ) (pub : Pub ℕ (V L)) : Prop
    extends ListAt E ω σ s k pub where
  deals : dealsM σ s = some pub.deals
  all : ∀ b D, pub.deals[b]? = some D → σ.Had (.held (.deal s (b + 1) D))
  reads : (E.c ω).readsM s ((E.c ω).shapes .none s pub.deals) = true
  yields : ∀ y ∈ (E.c ω).shapes .none s pub.deals, s.t - s.f ≤ y.eta
  pub : pubM σ s k = some pub
theorem pubM_had (h : pubM σ s k = some pub) : σ.Had (.used s (.pre k) 2 pub) := by
  unfold pubM at h
  split at h
  · next hx => exact Option.some.inj h ▸ hx.choose_spec
  · cases h
theorem proofM_had (h : proofM E σ s k j = some pf) :
    ∃ pf', (σ.Had (.proved s (.pre k) 2 j pf') ∨ σ.Had (.proofHeld s (.pre k) 2 j pf')) ∧ pf = E.p.veil s j pf' := by
  unfold proofM at h
  split at h
  · next hx => exact Option.some.inj h ▸ hx.choose_spec
  · cases h
theorem step_mul (hp : (E.c ω).PrescribedM .none σ s (.pre k) pub) :
    k < E.p.counts.nsteps s ∧ E.p.counts.isMul s k = true :=
  (c_fits E ω).steps s ((E.c ω).shapeOn .none s pub.first) k (pre_lt (c := E.c ω) hp.1.1.2.2.2.2.1) hp.1.2
theorem mulAt (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) (hu : σ.Had (.used s (.pre k) 2 pub)) :
    MulAt E ω σ s k pub := by
  have hG := (Env.good (ω := ω) hE).1
  have hD := Ctx.always_oneDecisionF _ hG σ (from_of_reach h.reach)
  have hp := Checks.used_prescM hG (from_of_reach h.reach) hn hu
  have h0 : pub.deals ≠ [] := fun e => by
    have := hp.1.1.1
    simp [Pub.first, e] at this
  obtain ⟨hlt, hmul⟩ := step_mul hp
  refine ⟨⟨heldAt hE h (hp.2.1.1 0 _ (Opening.deal_get h0)), h0, hlt, hmul⟩, ?_, hp.2.1.1, hp.2.2, fun y hy => ?_, ?_⟩
  · have e : ∃ Ds, ∃ k pub, σ.Had (.used s (.pre k) 2 pub) ∧ pub.deals = Ds := ⟨_, k, pub, hu, rfl⟩
    rw [dealsM, dif_pos e]
    obtain ⟨k', pub', h1, h2⟩ := e.choose_spec
    exact congrArg some (h2.symm.trans (Checks.dealsM_unique hD (Checks.used_prescM hG (from_of_reach h.reach) hn h1) hp))
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have e : eta s (Ctx.counted Faults.none s (z.2 + 1) z.1) = (Ctx.counted Faults.none s (z.2 + 1) z.1).length - s.f := by
      unfold eta
      rfl
    simp only [Ctx.shape, yieldOf_none, e]
    exact Nat.sub_le_sub_right (Checks.held_count (from_of_reach h.reach) (hp.2.1.1 z.2 z.1 (List.mem_zipIdx_iff_getElem?.1 hz))) _
  · have e : ∃ pub, σ.Had (.used s (.pre k) 2 pub) := ⟨pub, hu⟩
    rw [pubM, dif_pos e]
    exact congrArg some (Opening.prescM_unique hG hD (Checks.used_prescM hG (from_of_reach h.reach) hn e.choose_spec) hp)
theorem proofM_eq (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ)
    (hp : σ.Had (.proved s (.pre k) 2 j pf) ∨ σ.Had (.proofHeld s (.pre k) 2 j pf)) :
    proofM E σ s k j = some (E.p.veil s j pf) := by
  have e : ∃ pf, ∃ pf', (σ.Had (.proved s (.pre k) 2 j pf') ∨ σ.Had (.proofHeld s (.pre k) 2 j pf')) ∧ pf = E.p.veil s j pf' :=
    ⟨_, pf, hp, rfl⟩
  rw [proofM, dif_pos e]
  obtain ⟨pf', h1, h2⟩ := e.choose_spec
  rw [h2, Checks.one_proof_run (Env.good hE).1 (from_of_reach h.reach) hn h1 hp]
theorem proved_mul (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) (hu : σ.Had (.used s (.pre k) 2 pub))
    (hp : σ.Had (.proved s (.pre k) 2 j pf)) : (E.c ω).honest s j = true ∧ j ∈ s.members ∧
      pf = (E.c ω).proofOn .none s pub (.pre k) j ((E.c ω).truePt s j) (s.positions.map fun l => ω.ς (s, .pre k, j, l)) := by
  obtain ⟨h1, h2, salts, e⟩ := Checks.proved_true_two (Env.good hE).1 (from_of_reach h.reach) hn hu hp
  exact ⟨h1, h2, e.trans (Checks.proofOn_salts _ salts (e ▸ h.salts s _ j pf hp))⟩
theorem held_mul (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) (hp : σ.Had (.proofHeld s (.pre k) 2 j pf)) :
    j ∈ s.members ∧ ((E.c ω).honest s j = true → σ.Had (.proved s (.pre k) 2 j pf)) :=
  Checks.held_two (Env.good hE).1 (from_of_reach h.reach) hn hp
end Gyre.Async.Coupling

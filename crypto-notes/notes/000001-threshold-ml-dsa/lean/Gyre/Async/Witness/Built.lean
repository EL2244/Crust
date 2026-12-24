import Gyre.Async.Proof.Lemmas.WitDrop
import Gyre.Async.Proof.Model.Top
import Gyre.Async.Witness.Model.Turns
/-! # True values of steps exist -/
namespace Gyre.Async.Built

theorem opens {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P} (good : c.Good)
    (s : Sid P A) (D : Stmts P A) (ms : List ℕ) (acks : Option (Acks A)) (st : Step) (h : st.needs ≠ some .msg) :
    ∃ xs, c.TrueOpen Faults.none s D ms acks st xs := by
  induction e : st.rank (c.circ.npre s (c.shape Faults.none s 1 D)) using Nat.strong_induction_on generalizing st with
  | _ n ih =>
    have low := good.reads_lower s (c.shape Faults.none s 1 D) st
    choose! val hval using fun u (hu : u ∈ c.circ.reads s (c.shape Faults.none s 1 D) st) =>
      ih _ (e ▸ (low u hu).2.1) u ((low u hu).2.2.elim (fun k => by simp [k]) fun k => k ▸ h) rfl
    have none' : st.attemptNo = none := by cases st <;> simp_all [Step.needs, Step.attemptNo]
    refine ⟨_, .mk (vals := (c.circ.reads s (c.shape Faults.none s 1 D) st).map fun u => (u, val u)) (j := 0) ?_ (Nat.zero_le _) ?_ rfl⟩
    · simp only [Ctx.needsOn, Ctx.needs, Ctx.needList, Ctx.servedBy, none', List.map_map, Option.map_some]
      rw [if_pos]
      · simp [Function.comp_def]
      · simp only [List.all_eq_true, List.lookup_isSome_iff]
        exact fun u hu => ⟨(u, val u), List.mem_map.2 ⟨u, hu, rfl⟩, by simp⟩
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
      exact hval u hu
/-- **Each step outside the attempts has true values** in both senses, under well-formed parameters, for each session, DEAL 1, list of messages
and FIX. -/
theorem outside {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P} (good : c.Good)
    (s : Sid P A) (D : Stmts P A) (ms : List ℕ) (acks : Option (Acks A)) (st : Step) (h : st.needs ≠ some .msg) :
    (∃ xs, c.TrueOpen Faults.none s D ms acks st xs) ∧ ∃ xs, c.TrueInTurn Faults.none s D ms st xs :=
  ⟨opens good s D ms acks st h, (opens good s D ms none st h).imp fun _ => Opening.trueInTurn_of⟩

open Wit
theorem run : playDrop ctxSigns Faults.none (toSignE ++ attemptSetTests ssE [0, 1] ++ showsEight 0) State.init
    (fun σ => noLuckIn ctxSigns σ && usedB σ fun _ st pub => decide (st = .lam 0) && decide (pub.acks = none)) = true := by
  rw [playDrop_each]; decide +kernel
/-- **The last step of an attempt has true values** in both senses, on the well-formed toy circuit of the controls. They come from a run with
all rules on. -/
theorem last : ctxSigns.Good ∧ ∃ s D ms xs, ctxSigns.TrueOpen Faults.none s D ms none (.lam 0) xs ∧
    ctxSigns.TrueInTurn Faults.none s D ms (.lam 0) xs := by
  obtain ⟨good, σ, reach, fair, h⟩ := fails_of_drop (Q := fun σ => ¬ ∃ s run pub, σ.Had (.used s (.lam 0) run pub) ∧ pub.acks = none)
    goodR preFreeR run (fun _ _ => rfl) fun _ h no => by
      obtain ⟨s, st, n, pub, used, h⟩ := usedB_sound h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact no ⟨s, n, pub, h.1 ▸ used, h.2⟩
  obtain ⟨s, n, pub, used, none'⟩ := not_not.1 h
  obtain ⟨pub', k, e⟩ : ∃ pub', ctxSigns.Prescribed Faults.none σ s (.lam 0) pub' ∧ pub'.acks = none :=
    (Top.usedPrescribed _ good σ reach fair s _ n pub used).elim (fun k => ⟨pub, k.2, none'⟩) fun k => ⟨_, k.2.1.1, none'⟩
  have t := Opening.trueOpen_of_presc k
  rw [e] at t
  exact ⟨good, s, _, _, _, t, Opening.trueInTurn_of t⟩
end Gyre.Async.Built

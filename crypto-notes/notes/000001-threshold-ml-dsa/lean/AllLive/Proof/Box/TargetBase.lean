import AllLive.Proof.Box.SetOk
import Common.Hops.Proof.Eval
import Common.Tools.Verify
/-! # A win of the simulator, under fixed answers of the hash, solves SelfTargetMSIS -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call look)
variable {r : Row}

theorem eval_look (g : Bytes → Out) (set : Inner.Cover) (y : Bytes) :
    eval g (look call set y) = (set y).elim (g y) id := by
  unfold look; cases set y <;> rfl
theorem length_points (mu : Dig) (X : Rime.Cells) (j : Fin 8) : (Inner.points mu X j).length = 832 := by
  rw [Inner.points, List.length_append, List.length_ofFn, length_w1Encode]
/-- A set point starts with the μ of a session with a plan. -/
theorem unset_of {s : Inner.State r} (hs : SetOk s) {y : Bytes} (h : s.set y ≠ none) :
    y.length = 832 ∧ ∃ c ∈ s.contents, c.plan.isSome ∧ y.take 64 = List.ofFn c.mu := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨c, hc, hp, X, j, rfl⟩ := hs y v hv
  refine ⟨length_points _ _ _, c, hc, hp, ?_⟩
  simp [Inner.points]
theorem ending_solves (g : Bytes → Out) (o : Bytes × Sig) (s : Inner.State r) (hs : SetOk s) (a : Rho × Mat) (t : Vec 6 Fq)
    (hpk : s.pk = .of a t) (h : eval g (Inner.ending call o s) = true) :
    let y := eval g (recompute (look call s.set) s.pk o.1 o.2)
    let c := (eval g (challengeOf call y.1 y.2.1)).2
    y.1.length = 64 ∧ size (centred o.2.z) ≤ 724481 ∧
      size (centred ((fun k => (523776 * (y.2.1 k).val : Fq)) - (a.2.app o.2.z - scale c t))) ≤ 724481 := by
  simp only [Inner.ending, accepts, verify, recompute, digest, challengeOf, eval_bind, eval_pure, eval_look, eval_call,
    decide_eq_true_eq] at h ⊢
  set e0 := (s.set s.pk.encode).elim (g s.pk.encode) id
  set e1 := (s.set (take 64 e0 ++ o.1)).elim (g (take 64 e0 ++ o.1)) id
  set mu := take 64 e1 with hmu_def
  set e2 := (s.set o.2.ct).elim (g o.2.ct) id with he2
  set w1 : Vec 6 (ZMod 16) := fun i => useHint (o.2.h i)
    ((s.pk.A.app o.2.z - scale (sampleInBall e2) fun i => ((s.pk.t1 i).val * 2 ^ 13 : Fq)) i) with hw1
  obtain ⟨-, ⟨⟨hz, hct⟩, -⟩, hmu⟩ := h
  have hX : s.set (mu ++ w1Encode w1) = none := by
    by_contra hne
    obtain ⟨-, c, hc, hp, e⟩ := unset_of hs hne
    rw [List.take_left' (length_take64 e1)] at e
    exact hmu c hc hp e.symm
  rw [hX] at hct
  have hct' : s.set o.2.ct = none := by
    by_contra hne
    have := (unset_of hs hne).1
    rw [hct, length_take48] at this
    exact absurd this (by norm_num)
  have e2g : e2 = g o.2.ct := by rw [he2, hct']; rfl
  refine ⟨length_take64 _, hz.le.trans (by norm_num), ?_⟩
  simp only [Option.elim] at hct
  rw [← hct, ← e2g, hpk]
  exact solves a.2 t o.2.z o.2.h e2
end AllLive.Proof.Steps

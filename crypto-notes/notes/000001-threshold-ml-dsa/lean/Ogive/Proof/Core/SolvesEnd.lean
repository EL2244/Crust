import Ogive.Proof.Plan.CoreParts
import AllLive.Proof.Box.Target
/-! # A win of the simulator, under fixed answers of the hash, solves SelfTargetMSIS -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop
open AllLive.Proof.Steps (stTail noDraw_challengeOf)
variable {ρ : Row} {M : Model ρ}

/-- Each written point is a challenge input of a placed μ. -/
def Written (σ : Sim.State M) : Prop := ∀ y, σ.written y ≠ none → y.length = 832 ∧ y.take 64 ∈ σ.placed
theorem written_answer (A : Mat) (h : Bytes → P Out) (img : M.Rest → Vec 6 Fq) (c : Call M) (σ : Sim.State M) (hs : Written σ) :
    Leaves (fun y => Written y.2) (Sim.answer A h img c σ) := by
  cases c with
  | hash y => exact leaves_map _ fun _ => hs
  | deal r => rw [Sim.answer]; split_ifs <;> exact hs
  | toss k =>
    rw [Sim.answer]; split_ifs
    · exact leaves_map _ fun _ => hs
    · exact hs
  | complete j off =>
    rw [Sim.answer]; split
    · exact leaves_map _ fun p => by cases p <;> exact hs
    · exact hs
  | place j mu =>
    rw [Sim.answer]; split
    · rename_i k x p _
      split_ifs with len
      · intro y hy
        have old (e : σ.written y ≠ none) : y.length = 832 ∧ y.take 64 ∈ mu :: σ.placed := (hs y e).imp id (List.mem_cons_of_mem _)
        cases e : p.u with
        | none => rw [e] at hy; exact old hy
        | some u =>
          rw [e] at hy
          by_cases n : ∃ j, inputs mu (Sim.cellsAt (ρ := ρ) A p.w u) j = y
          · obtain ⟨j, rfl⟩ := n
            exact ⟨by simp [inputs, length_w1Encode, len], by rw [inputs, List.take_left' len]; exact List.mem_cons_self⟩
          · exact old (by simpa only [Option.elim, Sim.write, dif_neg n] using hy)
      · exact hs
    · exact hs
  | release j => exact hs
theorem eval_read (G : Bytes → Out) (σ : Sim.State M) (y : Bytes) : eval G (Sim.read call σ y) = (σ.written y).elim (G y) id := by
  unfold Sim.read; cases σ.written y <;> rfl
theorem noDraw_read (σ : Sim.State M) (y : Bytes) : NoDraw (Sim.read call σ y) := by
  unfold Sim.read; cases σ.written y
  · exact noDraw_call y
  · exact noDraw_pure _
theorem noDraw_digest (σ : Sim.State M) (k : PK) (msg : Bytes) : NoDraw (digest (Sim.read call σ) k msg) :=
  noDraw_bind (noDraw_read _ _) fun _ => noDraw_bind (noDraw_read _ _) fun _ => noDraw_pure _
theorem noDraw_recompute (σ : Sim.State M) (k : PK) (msg : Bytes) (s : Sig) : NoDraw (recompute (Sim.read call σ) k msg s) :=
  noDraw_bind (noDraw_digest σ k msg) fun _ => noDraw_bind (noDraw_read _ _) fun _ => noDraw_pure _
theorem noDraw_forged (σ : Sim.State M) (k : PK) (o : Bytes × Sig) : NoDraw (forged (Sim.read call σ) k σ.placed o) := by
  refine noDraw_bind (noDraw_bind (noDraw_bind (noDraw_recompute _ _ _ _) fun y => ?_) fun _ => noDraw_pure _)
    fun _ => noDraw_bind (noDraw_digest _ _ _) fun _ => noDraw_pure _
  obtain ⟨mu, w1, c⟩ := y
  exact noDraw_bind (noDraw_read _ _) fun _ => noDraw_pure _
/-- The last steps of the two reductions, the second with the test of the problem. -/
def keyEnd (a : Rho × Mat) (y : (Bytes × Sig) × Sim.State M) : P Prop :=
  y.2.key.elim (pure False) fun k => (¬ y.2.lost ∧ · = true) <$> forged (Sim.read call y.2) (.of a (k.2 + image a.2 (M.rest k.1))) y.2.placed y.1
def targetEnd (a : Rho × Mat) (t : Vec 6 Fq) (y : (Bytes × Sig) × Sim.State M) : P Prop :=
  ((fun v => (v.1, v.2.1, y.1.2.z)) <$> recompute (Sim.read call y.2) (.of a t) y.1.1 y.1.2) >>= stTail a t
theorem forged_solves (G : Bytes → Out) (o : Bytes × Sig) (σ : Sim.State M) (hs : Written σ) (a : Rho × Mat) (t : Vec 6 Fq)
    (h : eval G (forged (Sim.read call σ) (.of a t) σ.placed o) = true) : eval G (targetEnd a t (o, σ)) := by
  simp only [forged, targetEnd, stTail, accepts, verify, recompute, digest, challengeOf, eval_bind, eval_map, eval_pure, eval_read, eval_call,
    decide_eq_true_eq] at h ⊢
  set e0 := (σ.written (PK.of a t).encode).elim (G (PK.of a t).encode) id
  set e1 := (σ.written (take 64 e0 ++ o.1)).elim (G (take 64 e0 ++ o.1)) id
  set e2 := (σ.written o.2.ct).elim (G o.2.ct) id with he2
  set w1 : Vec 6 (ZMod 16) := fun i => useHint (o.2.h i)
    (((PK.of a t).A.app o.2.z - scale (sampleInBall e2) fun i => (((PK.of a t).t1 i).val * 2 ^ 13 : Fq)) i)
  obtain ⟨⟨⟨hz, hct⟩, -⟩, hmu⟩ := h
  have hX : σ.written (take 64 e1 ++ w1Encode w1) = none := by
    by_contra hne
    have e := (hs _ hne).2
    rw [List.take_left' (length_take64 e1)] at e
    exact hmu e
  rw [hX] at hct
  have hct' : σ.written o.2.ct = none := by
    by_contra hne
    have := (hs _ hne).1
    rw [hct, length_take48] at this
    exact absurd this (by norm_num)
  have e2g : e2 = G o.2.ct := by rw [he2, hct']; rfl
  refine ⟨length_take64 _, hz.le.trans (by norm_num), ?_⟩
  simp only [Option.elim] at hct
  rw [← hct, ← e2g]
  exact Common.solves a.2 t o.2.z o.2.h e2
theorem end_le (G : Bytes → Out) (o : Bytes × Sig) (σ : Sim.State M) (hs : Written σ) (a : Rho × Mat) {r b t} (key : σ.key = some (r, b))
    (sum : b + image a.2 (M.rest r) = t) : fixed G (keyEnd a (o, σ)) True ≤ fixed G (targetEnd a t (o, σ)) True := by
  have nd : NoDraw (targetEnd a t (o, σ)) := noDraw_bind (noDraw_map _ (noDraw_recompute _ _ _ _)) fun m => by
    obtain ⟨mu, w1, z⟩ := m
    exact noDraw_bind (noDraw_challengeOf _ _) fun p => noDraw_pure _
  simp only [keyEnd, key, Option.elim, sum]
  rw [fixed_eval G (noDraw_map _ (noDraw_forged σ _ o)), fixed_eval G nd, eval_map, PMF.pure_apply, PMF.pure_apply]
  split_ifs with h h'
  · exact le_rfl
  · exact absurd (eq_true (forged_solves G o σ hs a t (of_eq_true h.symm).2)).symm h'
  · exact zero_le
  · exact le_rfl
end Ogive.Core

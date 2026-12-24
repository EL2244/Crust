import MoulinProg.PDealVal
/-! The packed batch: the lengths of the replies. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem plan_end {R : Par} {i : Place} {r rc : Nat} {pl pl_0 pl_1 : Vec} (hp : R.pk) (sz_pl : pl.size = 2320) (eS : (R.sumLen r).2 = 0)
    (hcut_0 : rd pl_0 0 = (R.sumLen r).1 ∧ rd pl_0 0 < 2 ^ 26 ∧ ∀ k, k ≠ 0 → rd pl_0 k = 0)
    (hcut_1 : (rd pl_1 3 = (wordPlan R r).1 ∧ rd pl_1 4 = (wordPlan R r).2) ∧ rd pl_1 3 < 2 ^ 26 ∧ rd pl_1 4 < 2 ^ 26 ∧
      ∀ k, k ≠ 3 → k ≠ 4 → rd pl_1 k = rd pl_0 k)
    (hcut : rd pl 5 = (R.gLen i (r + 2)).1 ∧ (rd pl 6, rd pl 7) = (R.gLen i (r + 2)).2 ∧ rd pl 5 < 2 ^ 26 ∧ rd pl 6 < 2 ^ 26 ∧ rd pl 7 < 2 ^ 26 ∧
      ∀ k, k ≠ 5 → k ≠ 6 → k ≠ 7 → rd pl k = rd pl_1 k) : PlanE (runPlan R i r rc) pl ∧ Bnd pl (2 ^ 26) ∧
      ∀ n, n = 2 ∨ (8 ≤ n ∧ n < 528) ∨ 1552 ≤ n → rd pl n = 0 := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcut; obtain ⟨d1, d2, d3, d4⟩ := hcut_1; obtain ⟨f1, f2, f3⟩ := hcut_0
  have zz : ∀ k, k ≠ 0 → k ≠ 3 → k ≠ 4 → k ≠ 5 → k ≠ 6 → k ≠ 7 → rd pl k = 0 := fun k _ _ _ _ _ _ => by rw [c6, d4, f3] <;> assumption
  have a0' : rd pl 0 = rd pl_0 0 := by rw [c6, d4] <;> decide
  have a3 := c6 3 (by decide) (by decide) (by decide); have a4 := c6 4 (by decide) (by decide) (by decide)
  refine ⟨⟨sz_pl, ?_, by rw [a3, a4, d1.1, d1.2]; rfl, by rw [c1]; exact (if_pos hp).symm, by rw [c2]; exact (if_pos hp).symm, fun j => ?_⟩,
    fun k => ?_, fun n hn => zz n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · rw [a0', f1, zz 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    show _ = R.sumLen r; rw [← eS]
  · show _ = piecePlan R i r false j ∧ _ = piecePlan R i r true j
    unfold piecePlan
    rw [if_neg fun c => c.2.1 hp, if_neg fun c => c.2.1 hp, zz, zz, zz, zz] <;> first | omega | exact ⟨rfl, rfl⟩
  · by_cases c : k = 0 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7
    · rcases c with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [zz k] <;> omega
theorem pplan_spec {R : Par} {i : Place} {r rc : Nat} {pl hd : Vec} (hp : R.pk) (hR : R.Ok) (hh : Params R i hd) (hr : r < R.stop i)
    (h9 : rd hd 9 = r + 2) (hl : pl = Lang.zeros 2320) : j_pplan.Does O [] [pl, hd] fun _ out => PlanE (runPlan R i r rc) (out 0) ∧
      Bnd (out 0) (2 ^ 26) ∧ ∀ n, n = 2 ∨ (8 ≤ n ∧ n < 528) ∨ 1552 ≤ n → rd (out 0) n = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, -, -, nd, -, -, -, -, kb⟩ := task_eq hp hR
  obtain ⟨p1, -, p3, -⟩ := pos_iff hp hR hh.me
  have s := hh.size; have b9 := hh.bnd 9
  have nS' : R.S.Nodup := hR.S_sorted.imp fun h => Fin.ne_of_lt h
  have mS : Unit → (i ∈ R.S ∧ R.places.idxOf i = R.S.idxOf i) ∨ (i ∉ R.S ∧ R.S.length ≤ R.places.idxOf i) := fun _ => by
    by_cases c : i ∈ R.S
    · exact .inl ⟨c, by unfold Par.places; rw [List.idxOf_append, if_pos c]⟩
    · exact .inr ⟨c, by have := mt p1.2 c; omega⟩
  have eS : R.sumLen r = (if r = 5 then 648 * R.task.K else if r = 11 then 12 * (2 * R.task.M1 - 2) else if r = 13 then 24 * R.task.M2 else 0, 0) := by
    unfold Par.sumLen; rw [if_neg (by rw [kb]; exact nofun), if_pos hp]
  have eW : wordPlan R r = (if r ≤ 1 then 1 else if r = 5 then 2 else if r = 9 then 3 else 0,
      if r ≤ 1 then 64 else if r = 5 then 2048 * R.task.K else if r = 9 then 248 * R.task.G * R.task.κ else 0) := by
    unfold wordPlan; rw [if_neg (by rw [kb]; simp), e3, e4]; (repeat' split) <;> rfl
  subst hl
  vc_start; vc
  vc_call (pdims_zero O e6 p3 hh.size hh.bnd (hh.par.2.2.1.trans e2.symm) (hh.par.2.2.2.2.2.1.trans e3.symm) (hh.par.2.2.2.2.1.trans e4.symm)
    (hh.par.2.2.2.2.2.2.1.trans e5.symm) hh.par.2.2.2.2.2.2.2.2
    (by rw [hh.par.2.2.2.2.2.2.1, hh.par.2.2.2.2.2.2.2.1, e1]; exact List.length_append.symm))
  have L : 0 < R.task.wd ∧ R.task.wd ≤ 128 ∧ R.task.fb < R.task.m ∧ R.task.f < R.task.w ∧ R.task.w ≤ R.task.m ∧ R.task.n0 ≤ 2 ^ 22 ∧ R.task.n1 ≤ 2 ^ 22 ∧
      R.task.n2 ≤ 2 ^ 22 ∧ R.task.K ≤ 32 ∧ R.task.G ≤ 80 ∧ R.task.κ ≤ 63 ∧ R.task.b ≤ 122880 ∧ 1 ≤ R.task.M1 ∧ R.task.M1 + R.task.M2 ≤ 7601 ∧
      R.task.κ * R.task.b ≤ 2 ^ 22 := by have := h_j_pdims.le; have := h_j_pdims.vals; omega
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, -, z8, z9, z10, -, -, -, -, -, -, z18, z19, z20, z22, z23, -, -, -, -, -, -, z32, z33, z34⟩ := h_j_pdims.get
  vc_step
  vc_cut rd pl 0 = (R.sumLen r).1 ∧ rd pl 0 < 2 ^ 26 ∧ ∀ k, k ≠ 0 → rd pl k = 0
  · rw [eS]; dsimp only
    iterate 3 all_goals first | vc_split | skip
    all_goals vc
    all_goals refine ⟨?_, ?_, fun k hk => by simp only [rd_wr, rd_zeros, hk, false_and, reduceIte]⟩ <;>
      (try simp only [rd_wr, rd_zeros, size_zeros, Nat.reduceEqDiff, Nat.reduceLT, and_true, false_and, true_and, reduceIte]) <;> (repeat' split) <;> omega
  vc_cut (rd pl 3 = (wordPlan R r).1 ∧ rd pl 4 = (wordPlan R r).2) ∧ rd pl 3 < 2 ^ 26 ∧ rd pl 4 < 2 ^ 26 ∧ ∀ k, k ≠ 3 → k ≠ 4 → rd pl k = rd pl₀ k
  · have a3 := hcut.2.2 3 (by decide); have a4 := hcut.2.2 4 (by decide)
    have a5 : 248 * rd z 8 * rd z 2 = 248 * R.task.G * R.task.κ := by rw [z8, z2]
    have a6 : 248 * R.task.G * R.task.κ ≤ 248 * 80 * 63 := Nat.mul_le_mul (by omega) (by omega)
    rw [eW]; dsimp only
    iterate 3 all_goals first | vc_split | skip
    all_goals vc
    all_goals refine ⟨⟨?_, ?_⟩, ?_, ?_, fun k h3 h4 => by first | rfl | simp only [rd_wr, h3, h4, false_and, reduceIte]⟩ <;>
      (try simp only [rd_wr, size_wr, sz_pl, Nat.reduceEqDiff, Nat.reduceLT, and_true, false_and, true_and, reduceIte]) <;> (repeat' split) <;> omega
  vc_cut rd pl 5 = (R.gLen i (r + 2)).1 ∧ (rd pl 6, rd pl 7) = (R.gLen i (r + 2)).2 ∧ rd pl 5 < 2 ^ 26 ∧ rd pl 6 < 2 ^ 26 ∧ rd pl 7 < 2 ^ 26 ∧
    ∀ k, k ≠ 5 → k ≠ 6 → k ≠ 7 → rd pl k = rd pl₀ k
  · have a6 := (hcut.2.2.2 6 (by decide) (by decide)).trans (hcut_0.2.2 6 (by decide))
    have a7 := (hcut.2.2.2 7 (by decide) (by decide)).trans (hcut_0.2.2 7 (by decide))
    unfold Par.gLen
    vc_split
    · rw [if_pos (by omega), summed_eq nd (.inl ⟨hh.me, rfl⟩), summed_eq nS' (mS ()), summed_eq nS' (mS ()), ← e1, ← e5, ← e2]
      vc_call args (j_pnsum.spec O R.task.m R.task.fb (R.places.idxOf i) R.task.wd (a0 R.task) R.task.n0 e6 (by omega) (by omega) (by omega) rfl (by omega))
        (by simp only [z0, z6, z5, z9, z32, z18])
      vc_step
      vc_call args (j_pnsum.spec O R.task.w R.task.f (R.places.idxOf i) R.task.wd (a1 R.task) R.task.n1 (by omega) (by omega) (by omega) (by omega) rfl (by omega))
        (by simp only [z4, z1, z5, z9, z33, z19])
      vc_step
      vc_call args (j_pnsum.spec O R.task.w R.task.f (R.places.idxOf i) R.task.wd (a2 R.task) R.task.n2 (by omega) (by omega) (by omega) (by omega) rfl (by omega))
        (by simp only [z4, z1, z5, z9, z34, z20])
      vc
      rw [← h_j_pnsum.1, ← h_j_pnsum_0.1, ← h_j_pnsum_1.1]
      refine ⟨?_, ?_, ?_, ?_, ?_, fun k h5 h6 h7 => by simp only [rd_wr, h5, h6, h7, false_and, reduceIte]⟩ <;>
        simp only [rd_wr, size_wr, sz_pl, a6, a7, Nat.reduceEqDiff, Nat.reduceLT, and_true, false_and, true_and, reduceIte] <;> omega
    · rw [if_neg (by omega)]
      unfold E2E.given Par.toW
      vc_call args (ptos_spec O h_j_pdims (n := r + 2) rfl (by omega)) (by simp only [hn, h9])
      vc_call args (j_pnret.spec O R.task.m R.task.f (R.places.idxOf i) (R.toS (r + 2)) e6 (by omega) p3 (by omega))
        (by simp only [z0, z1, z5, h_j_ptos.1])
      rw [← e1, ← e2, ← h_j_pnret.1]
      vc_step; vc_split
      · vc_call args (j_pnret.spec O R.task.w R.task.f (R.places.idxOf i) (R.task.κ * R.task.b) (by omega) (by omega) (by omega) (by omega))
          (by simp only [z4, z1, z5, z2, z10])
        vc
        rw [if_pos (p1.2 (by omega)), if_pos (by omega), ← e5, ← e3, ← ((mS ()).resolve_right fun c => c.1 (p1.2 (by omega))).2, ← h_j_pnret.1]
        refine ⟨?_, ?_, ?_, ?_, ?_, fun k h5 h6 h7 => by simp only [rd_wr, h5, h6, h7, false_and, reduceIte]⟩ <;>
          simp only [rd_wr, size_wr, sz_pl, a6, a7, Nat.reduceEqDiff, Nat.reduceLT, and_true, false_and, true_and, reduceIte] <;> omega
      · vc
        have g0 : (if i ∈ R.S then ((List.range (if r + 2 = 6 then R.kap * R.task.b else 0)).filter fun ι =>
            R.task.f ≤ rank R.S.length (R.S.idxOf i) ι).length else 0) = 0 := by
          split
          · next c => rw [if_neg (by have := p1.1 c; omega)]; rfl
          · rfl
        rw [g0]
        refine ⟨?_, ?_, ?_, ?_, ?_, fun k h5 h6 h7 => by simp only [rd_wr, h5, h6, h7, false_and, reduceIte]⟩ <;>
          simp only [rd_wr, size_wr, sz_pl, a6, a7, Nat.reduceEqDiff, Nat.reduceLT, and_true, false_and, true_and, reduceIte] <;> omega
  vc
  exact plan_end hp sz_pl (by rw [eS]) hcut_0 hcut_1 hcut
end Threshold.JPf.Pk

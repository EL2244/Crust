import MoulinProg.SEng
/-! Each task has stores that serve it. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical

theorem room_exists (U : Setup) (t : E2E.Head) (ok : (U.par t).Ok) : ∃ a b, a < 2 ^ 31 ∧ b < 2 ^ 31 ∧ room eng U t a b := by
  obtain ⟨h1, h2, h3, -⟩ := eng.small (U.par t) trivial ok
  have k : outEnd (U.par t) ≤ 3000000 := by
    have s : (U.par t).S.length ≤ 128 := by
      have := List.Nodup.length_le_of_subset (l₁ := (U.par t).S.map Fin.val) (l₂ := List.range 128)
        (List.Pairwise.map _ (fun _ _ h => Nat.ne_of_lt h) ok.S_sorted) fun x hx => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact List.mem_range.2 (ok.S_old i hi)
      simpa using this
    rcases e : (U.par t).kind with _ | _ | _
    · have a : outEnd (U.par t) = 56440 := by simp [outEnd, kitAt, outP, outQ, e]
      omega
    · have c := ok.K_ok e
      have a := nKit_le (K := (U.par t).K)
      have b : nExt (U.par t).K (U.par t).S.length = 240 := rfl
      have p : outP (U.par t) = 2816 + 3464 * (U.par t).K := by simp only [outP, e]
      have q : outQ (U.par t) = 2816 * (U.par t).K := by simp only [outQ, e]
      rw [outEnd, if_pos e, extAt, kitAt, p, q, Par.T]
      omega
    · have a : outEnd (U.par t) = 36864 := by simp [outEnd, kitAt, outP, outQ, e]
      omega
  generalize hz : outEnd (U.par t) = z at k
  exact ⟨104704 + 219168 + eng.ep (U.par t) + eng.mx (U.par t) + 320000,
    75048 + z + eng.es (U.par t) + eng.mx (U.par t) + 320000, by omega, by omega,
    Nat.le_refl _, by omega, by rw [hz], by omega⟩
end Threshold.JPf

import RimeCapped.Statement.Keygen.Claim
import Common.Ladder.Proof.Convolve
/-! # The search for a piece on uniform strings has the law of the ideal search -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Function Common
variable {ρ : Row} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ}

/-- The first n values of a uniform list are uniform. -/
theorem unif_first {β : Type} [Fintype β] [Nonempty β] {n N : ℕ} [NeZero N] [a : Fintype (Fin N → β)] (h : n ≤ N) :
    (unif (Fin N → β)).map (fun x (s : Fin n) => x (.ofNat N s)) = each n fun _ => unif β := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Ladder.each_unif, ← Ladder.unif_map_equiv (β := Fin (n + k) → β) (Fin.appendEquiv n k), Ladder.unif_prod, PMF.map_comp, PMF.map_bind]
  have e (u : Fin n → β) (v : Fin k → β) : (fun s : Fin n => Fin.appendEquiv n k (u, v) (.ofNat (n + k) s)) = u := by
    funext s
    rw [show Fin.ofNat (n + k) s = Fin.castAdd k s from Fin.ext (Nat.mod_eq_of_lt (by omega))]
    simp [Fin.appendEquiv]
  refine Eq.trans (congrArg _ (funext fun u => ?_)) (PMF.bind_pure _)
  rw [PMF.map_comp]
  exact (congrArg (PMF.map · _) (funext (e u))).trans (PMF.map_const ..)
theorem samples_eq (h : Premises S W D) : (unif Tape).map (setting S W).samples = D.samples := by
  rw [Draws.samples, ← h.pair]
  refine Eq.trans ?_ (Ladder.each_map ρ.nc (fun _ => unif (Fin 3 → Block)) fun _ => S.pair).symm
  rw [← unif_first h.samples, PMF.map_comp]; rfl
theorem tries_eq (h : Premises S W D) (l : List (Fin 64)) (seen : List ρ.Samples) (hl : ∀ j (a : j < l.length), (l[j]).val = seen.length + j) :
    pieceLaw (setting S W) l seen =
      (D.search l.length).map (Option.map fun y => ((.ofNat _ ((seen ++ y.2).length - 1), seen ++ y.2), y.1)) := by
  induction l generalizing seen with
  | nil => exact (PMF.pure_map (Option.map _) none).symm
  | cons r l ih =>
    have hr : r.val = seen.length := hl 0 (by simp)
    have p : (unif Strings).map (setting S W).draw = D.piece := h.piece
    rw [pieceLaw, p, samples_eq h]
    refine Eq.trans ?_ (PMF.map_bind ..).symm
    refine Eq.trans ?_ (congrArg _ (funext fun s => (PMF.map_bind ..).symm))
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => exact (PMF.bind_const _ (PMF.pure none)).symm.trans (congrArg _ (funext fun s => (PMF.pure_map (Option.map _) none).symm))
    | some x =>
      refine congrArg D.samples.bind (funext fun s => ?_)
      simp only [Option.elim_some]
      split_ifs
      · refine Eq.trans ?_ (PMF.pure_map _ (some (x, [s]))).symm
        have : Fin.ofNat 64 ((seen ++ [s]).length - 1) = r := Fin.ext (by simp [← hr])
        simp only [Option.map_some, this]; rfl
      · rw [ih (seen ++ [s]) fun j a => by have := hl (j + 1) (by simpa using a); simp at this ⊢; omega]
        refine Eq.trans ?_ (PMF.map_comp ..).symm
        congr 1; funext o; cases o <;> simp
theorem pieceLaw_eq (h : Premises S W D) : pieceLaw (setting S W) (List.finRange 64) [] =
    (D.search 64).map (Option.map fun y => ((.ofNat _ (y.2.length - 1), y.2), y.1)) := by
  simpa using tries_eq h (List.finRange 64) [] fun j a => by simp
end RimeCapped.Keygen

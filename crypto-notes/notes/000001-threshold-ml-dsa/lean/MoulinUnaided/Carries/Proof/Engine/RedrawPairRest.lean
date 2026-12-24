import Moulin.Proof.Engine.RedrawPairRest
import MoulinUnaided.Carries.Proof.Engine.RedrawDefs
open Common
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Task G → U.σ → Prop}
variable {y y' : World G × U.σ} {b b' : Bool} (C : Ctx ρ H U base coins takes) (hs : Sim ρ i u u' U base coins y y')
include C hs
theorem pair_baseC (x : F.Q) : Joint (stepC ρ s π i u H U b (.base x) y) (stepC ρ s π i u' H U b' (.base x) y')
    (Onward ρ i u u' U base coins) := by
  simp only [stepC, lawMoveC, answerC, answer]
  split_ifs with hx
  · simp only [lawU_map, PMF.map_comp]
    erw [lawU_base, lawU_base]
    refine Joint.map ((joint_blurred C (p := fun z => distM H (U.answer x z)) (fun w c => C.law.outer x w c hx) hs.2).mono ?_)
    intro r _ r' _ t
    exact onward_of (by simp only [t.1]) ⟨hs.1, t.2⟩
  · simp only [lawU_pure, PMF.pure_map]; exact .pure (onward_of rfl hs)
theorem pair_coinC (e : Echo) (d : Digest G) : Joint (stepC ρ s π i u H U b (.coin e d) y)
    (stepC ρ s π i u' H U b' (.coin e d) y') (Onward ρ i u u' U base coins) := by
  have hl := hs.1
  simp only [stepC, lawMoveC, answerC, answer, hl.tag, Option.isSome_map, hl.nearTagged, hl.coin]
  split_ifs with h1 h2
  · simp only [lawU_map, PMF.map_comp]
    refine Joint.map ((four_joint C hl hs.2 _ _ d).mono ?_)
    intro r _ r' _ t
    exact onward_of (by simp only [t.1]) ⟨t.2.1, t.2.2⟩
  · simp only [lawU_pure, PMF.pure_map]; exact .pure (onward_of rfl hs)
  · simp only [lawU_pure, PMF.pure_map]; exact .pure (onward_of rfl hs)
omit C in
theorem pair_auditC (c : ℕ) : Joint (stepC ρ s π i u H U b (.audit c) y) (stepC ρ s π i u' H U b' (.audit c) y')
    (Onward ρ i u u' U base coins) := by
  have hl := hs.1
  simp only [stepC, lawMoveC, answerC, answer, lawU_pure, PMF.pure_map]
  cases ha : y.1.runs[c]? with
  | none => simp only [hl.none ha, Option.filter_none, Option.elim_none]; exact .pure (onward_of rfl hs)
  | some a =>
    obtain ⟨a', ha', -⟩ := hl.runs c a ha
    have t := hl.rel ha ha'
    have hk := t.kept
    simp only [ha', Option.filter_some]
    cases hκ : a.kept with
    | some κ =>
      have hκ' : a'.kept.isSome = true := by rw [hk, hκ]; rfl
      rw [if_neg (by simp), if_neg (by simpa [Option.isNone_iff_eq_none, ← Option.isSome_iff_ne_none] using hκ')]
      exact .pure (onward_of rfl hs)
    | none =>
      have hκ' : a'.kept = none := by rw [hκ] at hk; simpa using hk
      rw [if_pos (by simp), if_pos (by simp [hκ'])]
      exact .pure (onward_of (by simp only [Option.elim_some]; rw [t.same]) ⟨hl.drop ha ha', hs.2⟩)
omit C in
theorem pair_lookC : Joint (stepC ρ s π i u H U b .look y) (stepC ρ s π i u' H U b' .look y')
    (Onward ρ i u u' U base coins) := by
  have hl := hs.1
  simp only [stepC, lawMoveC, answerC, answer, lawU_pure, PMF.pure_map]
  refine .pure (onward_of ?_ hs)
  refine (hl.map (fun a => (a.party, a.dg, a.wait.bind (·.1))) fun c a a' t => ?_).symm
  show (a'.party, a'.dg, a'.wait.bind (·.1)) = (a.party, a.dg, a.wait.bind (·.1))
  have e := t.echo
  rw [t.seat, t.dg]; congr 2
  cases h1 : a.wait <;> cases h2 : a'.wait <;> simp_all
end Moulin.Engine.Redraw

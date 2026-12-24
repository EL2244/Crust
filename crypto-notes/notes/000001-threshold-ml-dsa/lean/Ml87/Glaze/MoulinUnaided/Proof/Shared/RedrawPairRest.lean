import Ml87.Glaze.Moulin.Proof.Engine.RedrawPairRest
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawDefs
-- A copy of `MoulinUnaided.Proof.Shared.RedrawPairRest`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {B : U.σ → U.σ → Prop}
variable (ρ i u u') in
def Along {σ β : Type} (B : σ → σ → Prop) (r r' : β × World G × σ) : Prop :=
  r.1 = r'.1 ∧ (Linked ρ i u u' r.2.1 r'.2.1 ∧ B r.2.2 r'.2.2) ∨ Lost ρ i u u' r.2.1 ∧ Lost ρ i u' u r'.2.1
theorem along_of {σ β : Type} {B : σ → σ → Prop} {r r' : β} {z z' : World G × σ} (e : r = r')
    (h : Linked ρ i u u' z.1 z'.1 ∧ B z.2 z'.2) : Along ρ i u u' B (r, z) (r', z') := Or.inl ⟨e, h⟩
variable (ρ i u u' H U B) in
structure Calm : Prop where
  rules : ρ.Ok
  base : ∀ x, F.outer x → ∀ z z', B z z' →
    Joint (distM H (U.answer x z)) (distM H (U.answer x z')) fun r r' => r.1 = r'.1 ∧ B r.2 r'.2
  four : ∀ (w w' : World G) z z' (μ μ' : Mode F) d, Linked ρ i u u' w w' → B z z' →
    Joint (lawU H U (w.four μ d) z) (lawU H U (w'.four μ' d) z') fun r r' => r.1.1 = r'.1.1 ∧
      Linked ρ i u u' r.1.2 r'.1.2 ∧ B r.2 r'.2
theorem calm_blurred {base coins takes} (C : Ctx ρ H U base coins takes) : Calm ρ i u u' H U (Blurred U base coins) :=
  ⟨C.rules, fun x hx _ _ hz => joint_blurred C (p := fun z => distM H (U.answer x z)) (fun w c => C.law.outer x w c hx) hz,
    fun _ _ _ _ μ μ' d hl hz => four_joint C hl hz μ μ' d⟩
variable {y y' : World G × U.σ} {b b' : Bool} (C : Calm ρ i u u' H U B)
  (hs : Linked ρ i u u' y.1 y'.1 ∧ B y.2 y'.2)
include C hs
theorem pair_base (x : F.Q) : Joint (step ρ S π i u H U b (.base x) y) (step ρ S π i u' H U b' (.base x) y')
    (Along ρ i u u' B) := by
  unfold step lawMove
  rw [answer_late ρ S _ id, answer_late ρ S _ id]
  simp only [Moulin.Engine.answer]
  split_ifs with hx
  · simp only [lawU_map, PMF.map_comp]
    erw [lawU_base, lawU_base]
    refine Joint.map ((C.base x hx _ _ hs.2).mono ?_)
    intro r _ r' _ t
    exact along_of (by simp only [t.1]) ⟨hs.1, t.2⟩
  · simp only [lawU_pure, PMF.pure_map]; exact .pure (along_of rfl hs)
theorem pair_coin (e : Echo) (d : Digest G) : Joint (step ρ S π i u H U b (.coin e d) y)
    (step ρ S π i u' H U b' (.coin e d) y') (Along ρ i u u' B) := by
  have hl := hs.1
  have early : Early y'.1 e d ↔ Early y.1 e d := by
    unfold Early
    cases (honest d.1.old).head? <;> simp only [Option.bind_none, Option.bind_some, hl.tag, Option.isSome_map]
  unfold step lawMove
  by_cases he : Early y.1 e d
  · rw [answer_early ρ S _ he, answer_early ρ S _ (early.2 he), hl.coin]
    simp only [lawU_pure, PMF.pure_map]; exact .pure (along_of rfl hs)
  rw [answer_late (x := .coin e d) ρ S _ he, answer_late (x := .coin e d) ρ S _ (mt early.1 he)]
  simp only [Moulin.Engine.answer, hl.tag, Option.isSome_map, hl.nearTagged, hl.coin]
  split_ifs with h1 h2
  · simp only [lawU_map, PMF.map_comp]
    refine Joint.map ((C.four _ _ _ _ _ _ d hl hs.2).mono ?_)
    intro r _ r' _ t
    exact along_of (by simp only [t.1]) ⟨t.2.1, t.2.2⟩
  · simp only [lawU_pure, PMF.pure_map]; exact .pure (along_of rfl hs)
  · simp only [lawU_pure, PMF.pure_map]; exact .pure (along_of rfl hs)
omit C in
theorem pair_audit (c : ℕ) : Joint (step ρ S π i u H U b (.audit c) y) (step ρ S π i u' H U b' (.audit c) y')
    (Along ρ i u u' B) := by
  have hl := hs.1
  unfold step lawMove
  rw [answer_late ρ S _ id, answer_late ρ S _ id]
  simp only [Moulin.Engine.answer, lawU_pure, PMF.pure_map]
  cases ha : y.1.runs[c]? with
  | none => simp only [hl.none ha, Option.filter_none, Option.elim_none]; exact .pure (along_of rfl hs)
  | some a =>
    obtain ⟨a', ha', -⟩ := hl.runs c a ha
    have t := hl.rel ha ha'
    have hk := t.kept
    simp only [ha', Option.filter_some]
    cases hκ : a.kept with
    | some κ =>
      have hκ' : a'.kept.isSome = true := by rw [hk, hκ]; rfl
      rw [if_neg (by simp), if_neg (by simpa [Option.isNone_iff_eq_none, ← Option.isSome_iff_ne_none] using hκ')]
      exact .pure (along_of rfl hs)
    | none =>
      have hκ' : a'.kept = none := by rw [hκ] at hk; simpa using hk
      rw [if_pos (by simp), if_pos (by simp [hκ'])]
      exact .pure (along_of (by simp only [Option.elim_some]; rw [t.same]) ⟨hl.drop ha ha', hs.2⟩)
omit C in
theorem pair_look : Joint (step ρ S π i u H U b .look y) (step ρ S π i u' H U b' .look y')
    (Along ρ i u u' B) := by
  have hl := hs.1
  unfold step lawMove
  rw [answer_late ρ S _ id, answer_late ρ S _ id]
  simp only [Moulin.Engine.answer, lawU_pure, PMF.pure_map]
  refine .pure (along_of ?_ hs)
  refine (hl.map (fun a => (a.party, a.dg, a.wait.bind (·.1))) fun c a a' t => ?_).symm
  show (a'.party, a'.dg, a'.wait.bind (·.1)) = (a.party, a.dg, a.wait.bind (·.1))
  have e := t.echo
  rw [t.seat, t.dg]; congr 2
  cases h1 : a.wait <;> cases h2 : a'.wait <;> simp_all
end MoulinUnaided.Engine.Shared.Redraw

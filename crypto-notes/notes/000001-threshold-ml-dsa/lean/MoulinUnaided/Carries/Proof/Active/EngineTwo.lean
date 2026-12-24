import MoulinUnaided.Carries.Proof.Active.EnginePlan
import MoulinUnaided.Proof.Active.EngineTwo
/-! # One table as four tables -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart
open Common Common.Channels Moulin.Engine Classical Function
open Suite (lookup)
open scoped ENNReal

variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α) (E : Env K.Z K.V)
theorem couple_hostC (x : Padded F Γ) (u b u' b') (hx : astray x = false) (h : High K E u b u' b') :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ High K E r.1.2 r.2 r'.1.2 r'.2) 1 0
      (lawWith (lawOne K E) (hostOneC ρ L s K x u) b) (lawWith (lawTwo K E) (hostTwoC ρ L s K x u') b') := by
  obtain ⟨z, u⟩ := u; obtain ⟨D, _, u'⟩ := u'
  obtain ⟨rfl, h⟩ : z = _ ∧ Level K E D u b u' b' := h
  rcases x with (x | p) | ⟨o, x | x⟩
  · rw [hostOneC, hostTwoC, lawWith_map, lawWith_map]
    exact coupled_map (couple_serve (I := Level K E D) (fun y u b u' b' _ => couple_prim K E D y u b u' b') (.none _ 0) h)
      fun r r' q => ⟨congrArg Prod.fst q.1, congrArg Prod.snd q.1, q.2⟩
  · exact .pure ⟨rfl, rfl, h.1, congrArg (·.more p) h.2.1, h.2.2⟩
  · cases hx
  · obtain ⟨W, e⟩ := b
    obtain ⟨h1, h2, h3, f⟩ := h
    rw [hostOneC, hostTwoC, law_ask, lawOne, law_keeps, PMF.map_comp, lawWith_map, law_lookup, PMF.map_comp]
    refine coupled_map (value_pair id (fun _ => rfl) (Option.map_id'.trans (f.pads o x))) fun r r' ⟨a, w, w'⟩ => ⟨a, rfl, h1, h2, h3,
      fun z => ?_, fun j z m => ?_, fun j z m => ?_, fun j z => ?_⟩ <;> simp only [Function.comp, w, w']
    exacts [by rw [if_neg (by simp)]; exact f.common z, by rw [if_neg (by simp)]; exact f.tests j z m,
      by rw [if_neg (by simp)]; exact f.own j z m, by split_ifs; exacts [congrArg some a, f.pads j z]]
attribute [local irreducible] constants in
theorem toTwoC : ToTwoC := fun G α F Γ Φ ρ L K A => by
  beta_reduce
  generalize Env.random K.ν = E
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun e _ => ?_)
  rw [aside, aside, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve,
    gameOneC, gameTwoC, play, play, mean_lawWith_seq, mean_lawWith_seq, lawWith_constants, lawWith_constants, mean_map, mean_map]
  refine mean_mono _ fun s _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_seq, one_ora, two_ora, mean_map, mean_map]
  refine mean_mono _ fun y _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_seq]
  refine (couple_serve (I := High K E) (couple_hostC ρ L s K E) (Prog.Calls.map (Prog.Calls.serve (o := fun _ => false) (k := 0) (m := 0)
    (padded_astray Φ) (.none _ 0) _)) ?_ _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by rw [one_mul, add_zero])
  · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  rintro ⟨⟨a, z, k, T⟩, W, e⟩ ⟨⟨_, D, _, _, _, U⟩, P, C, _⟩ ⟨rfl, rfl, rfl, rfl, rfl, -⟩
  simp only [mean_lawWith_map, one_ora, two_ora, mean_map]
  exact le_rfl
end MoulinUnaided.EngineWire.Apart

import Moulin.Proof.Chain.TopRows
import MoulinMajority.Model.ReductionCalls
import MoulinMajority.Proof.Reduction.TopBuilt
open Common.Hop
noncomputable section
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Function Shared.Games Common
open Common.Hop (Tools Lasts Coded lower)
open Shared.Gauss.Top (added_of)
variable {j : ℕ} (hj : 2 ≤ j) (adds : Prop)
theorem leads_one (C κ) : ShapedAbove (oneKey C κ) Call.isOra Call.isOra (fun _ => ()) (fun _ => True) id 34 1 j adds := by
  obtain ⟨-, a, b⟩ := (profiles C).1 κ
  refine ⟨_, _, reads_one C κ, a, b, fun _ _ => trivial, fun _ => ⟨fun G _ code => ⟨fun z => z.elim, fun _ z => z.elim,
    fun t x hx => ?_⟩, fun y hy => ⟨y, hy, rfl⟩⟩⟩
  cases x with
  | ora z => exact .inl ⟨.ora z, id, rfl, rfl, fun _ => rfl⟩
  | _ => cases hx
include hj
theorem leads_core (C) : ShapedAbove (keyFree C) Call.isOra Ask.isOra (fun s => (s.1, s.2.1)) (fun _ => True) (max · 1) 0 1 j adds := by
  obtain ⟨-, -, a, b, -⟩ := profiles C
  refine ⟨_, _, reads_core C, a, b, fun _ _ => trivial, fun _ => ⟨fun G _ code => ⟨fun z => code z.Ans, fun _ _ h => h,
    fun t x hx => ?_⟩, fun y hy => ?_⟩⟩
  · rcases x with (y | rho | ⟨rid, ω⟩) | cls | x
    · exact .inl ⟨.hashCall y, id, rfl, rfl, fun _ => rfl⟩
    · refine .inr ?_
      by_cases e : rho = rhoOf t.2
      · simp only [ansCore, if_pos e]; trivial
      · simp only [ansCore, if_neg e]; exact ends_side hj ..
    · exact .inr (ends_side hj ..)
    all_goals cases hx
  · cases y with
    | hashCall y => exact ⟨.ora (.h y), rfl, rfl⟩
    | _ => cases hy
theorem made_key (ls : Lasts) (C) : Shaped (toMLWE C) Ask.isOra (fun _ => false) (·.set) (Written C) (fun _ => 1) 18 j adds := by
  obtain ⟨-, -, -, -, a, b, -⟩ := profiles C
  refine ⟨_, _, a, by convert b using 1; funext y; rcases y with y | y; exacts [y.elim, rfl], fun _ => written,
    fun _ => Shared.Gauss.Top.added_of ls (by omega) fun G _ code => ⟨fun _ => code Out, fun _ _ h => h, fun t x hx => .inr ?_⟩⟩
  cases x with
  | hashCall y => simp only [reading, Chain.read]; cases t y; exacts [ends_side hj .., trivial]
  | _ => cases hx
theorem made_sis (ls : Lasts) (C) : Shaped (toSelfTarget C) Ask.isOra (fun _ => true) (·.set) (Written C) id 18 j adds := by
  obtain ⟨-, -, -, -, -, -, a, b⟩ := profiles C
  refine ⟨_, _, a, by convert b using 1; funext y; rcases y with y | y; exacts [rfl, rfl], fun _ => written,
    fun _ => Shared.Gauss.Top.added_of ls (by omega) fun G _ code => ⟨fun z => z.elim, fun _ z => z.elim, fun t x hx => ?_⟩⟩
  cases x with
  | hashCall y => simp only [reading, Chain.read]; cases t y; exacts [.inl ⟨y, id, trivial, rfl, fun _ => rfl⟩, .inr trivial]
  | _ => cases hx
omit hj in
theorem rows (tl : Tools) (ls : Lasts) : SolverCalls := fun C κ => by
  refine ⟨?_, ?_⟩
  · refine (widen (c' := fun _ => 2) ((Shaped.comp'' tl ls (j := 2) (by omega) (leads_one True C κ) (.comp'' tl ls (by omega)
      (leads_core le_rfl True C) (made_key le_rfl True ls C))).mono (le_of_eq rfl) fun _ d => d.2.2) fun _ => by simp).solver'''
      tl ls (fun A => ?_) rfl (fun _ => le_rfl) fun _ y => y.elim
    simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
  · refine (widen (c' := (max · 2)) ((Shaped.comp'' tl ls (j := 2) (by omega) (leads_one True C κ) (.comp'' tl ls (by omega)
      (leads_core le_rfl True C) (made_sis le_rfl True ls C))).mono (le_of_eq rfl) fun _ d => d.2.2) fun _ => by simp only [id]; omega).solver'''
      tl ls (fun A => ?_) rfl (fun _ => le_rfl) fun _ _ => rfl
    simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
end MoulinMajority.Reduction

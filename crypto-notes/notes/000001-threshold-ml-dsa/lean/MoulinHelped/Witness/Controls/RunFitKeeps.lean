import Common.Hops.Proof.LawVia
import Moulin.Proof.Layer.Prim.Law
import MoulinHelped.Proof.EndHom
import MoulinHelped.Witness.Controls.RunFitDefs
open Common.Hop
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Moulin.Engine (nth)
open scoped ENNReal

def keepHom (σ : Type) : Hom PMF (StateT σ PMF) where
  f p := fun s => p.map (·, s)
  pure' a := by funext s; exact PMF.pure_map _ _
  bind' p k := by
    funext s
    show (p.bind k).map (·, s) = (p.map (·, s)).bind fun r => (k r.1).map (·, r.2)
    rw [PMF.map_bind, PMF.bind_map]; rfl
  map' k p := by
    funext s
    show (k <$> p).map (·, s) = (p.map (·, s)).map fun r => (k r.1, r.2)
    rw [PMF.map_comp]
    show (p.map k).map (·, s) = _
    rw [PMF.map_comp]; rfl

universe u v
theorem carries_answerC {G : Setup} {m : Type → Type u} {m' : Type → Type v} [Monad m] [Monad m'] {φ : Hom m m'}
    {μ : Mode G m} {μ' : Mode G m'} (h : φ.Carries μ μ') (mem : Member) (lock : Bool) (ρ : Task G → Plan) (x : Move G)
    (w : World G) : answerC mem lock ρ μ' x w = φ.f (answerC mem lock ρ μ x w) := by
  cases x with
  | online x => simp only [answerC, φ.map', h.after]
  | look => exact (φ.pure' _).symm
  | abort c =>
    simp only [answerC]
    split <;> exact (φ.pure' _).symm
  | start j t =>
    simp only [answerC, φ.bind', h.takes]
    congr 1
    funext b
    split_ifs
    · exact h.settle ..
    · exact (φ.pure' _).symm
  | reply c r p =>
    simp only [answerC]
    rcases w.runs[c]? with _ | a
    · exact (φ.pure' _).symm
    dsimp only
    rcases a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
    · exact (φ.pure' _).symm
    dsimp only
    split
    · rename_i k hk
      rcases hd : Transcript.sid (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G) with _ | I
      · simp only [φ.bind', φ.pure', apply_ite φ.f, h.dith, h.settle]
      · by_cases hl : (w.tables.lookup I).isSome
        · simp only [hl, if_true, φ.bind', φ.pure', apply_ite φ.f, h.dith, h.settle]
        · simp only [hl, if_false, Bool.false_eq_true, φ.bind', φ.map', h.table, apply_ite φ.f, h.dith, h.settle,
            φ.pure']
    · exact (φ.pure' _).symm

theorem lawWith_keeps {Q σ β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (Inv : σ → Prop)
    (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R β) (s : σ) (hs : Inv s) :
    ∀ r ∈ (lawWith h p s).support, Inv r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; simp only [lawWith, PMF.mem_support_pure_iff] at hr; exact hr ▸ hs
  | draw q k ih =>
    intro r hr; simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨c, -, hc⟩ := hr; exact ih c s hs r hc
  | ask x k ih =>
    intro r hr; simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨y, hy, hr'⟩ := hr; exact ih y.1 y.2 (keep x s hs y hy) r hr'

end MoulinHelped.Ablation.Game

namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Moulin.Engine (nth)
open scoped ENNReal

def μ3 (G : Setup) : Mode G PMF where
  table _ := unif _
  dither _ a := nth <$> each 64 fun _ => dither a.transcript.task.roundingRow
  takes _ _ := pure true
  firstCommit _ _ _ := pure 0
  enter _ := pure .quiet
  online x := match x with
    | .ora z => Ora.law z
    | .look => pure ([], [], [])
    | .next .. => pure .quiet
    | .sign .. => pure .quiet
    | .fastSign .. => pure .quiet
    | .fastNext .. => pure .quiet
    | .peek .. => pure .other

theorem carries3 {G : Setup} (ρ : Task G → Plan) (aim : Aim G) :
    (keepHom (U3 G).σ).Carries (μ3 G) (mode' ρ (U3 G) false aim 0) := by
  refine ⟨fun w => rfl, fun w a => rfl, fun t j => ?_, fun w a κ => ?_, fun e => ?_, fun x => ?_⟩
  · funext s; exact (PMF.pure_map (fun x => (x, s)) _).symm
  · have : ¬ ∃ n ∈ w.index a.transcript, n < 0 := fun ⟨n, _, hn⟩ => Nat.not_lt_zero n hn
    simp only [mode', Bool.false_eq_true, false_and, if_false, this]
    exact ((keepHom (U3 G).σ).pure' _).symm
  · funext s; exact (PMF.pure_map (fun x => (x, s)) _).symm
  · cases x with
    | ora z => rfl
    | look => funext s; exact (PMF.pure_map (fun x => (x, s)) _).symm
    | next _ _ _ => funext s; exact (PMF.pure_map (fun x => (x, s)) _).symm
    | sign _ _ _ => funext s; exact (PMF.pure_map (fun x => (x, s)) _).symm
    | fastSign _ _ _ _ => funext s; exact (PMF.pure_map (fun x => (x, s)) _).symm
    | fastNext _ _ _ => funext s; exact (PMF.pure_map (fun x => (x, s)) _).symm
    | peek _ _ => funext s; exact (PMF.pure_map (fun x => (x, s)) _).symm

theorem step3_keeps {G : Setup} (ρ : Task G → Plan) (aim : Aim G) (mem : Member) (lock : Bool) (x : Move G)
    (z : World G × (U3 G).σ) : ∀ r ∈ (stepC mem lock ρ (mode' ρ (U3 G) false aim 0) x z).support, r.2.2 = z.2 := by
  intro r hr
  simp only [stepC] at hr
  rw [carries_answerC (carries3 ρ aim) mem lock ρ x z.1] at hr
  obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hq
  rfl

theorem keeps : Keeps := by
  intro A
  have hk := lawWith_keeps (stepC noFit true ρ0 (mode' ρ0 (U3 G3) false aim0 0)) (fun z : World G3 × (U3 G3).σ => z.2 = false)
    (fun x z hz r hr => (step3_keeps ρ0 aim0 noFit true x z r hr).trans hz) A (World.empty, false) rfl
  show avg _ _ = 1
  calc _ = avg (lawWith (stepC noFit true ρ0 (mode' ρ0 (U3 G3) false aim0 0)) A (World.empty, false))
        (fun _ => 1) := le_antisymm (avg_le_avg fun b hb => by simp only [pay3, hk b hb]; exact le_of_eq (if_pos rfl))
          (avg_le_avg fun b hb => by simp only [pay3, hk b hb]; exact ge_of_eq (if_pos rfl))
    _ = 1 := Shared.Gauss.Tool.Hyb.avg_const _ _
end MoulinHelped.Ablation.Game.Fit

import Moulin.Proof.Majority.Roster.LoneStart
import MoulinUnaided.Proof.Whole.Crs.Key
import MoulinUnaided.Proof.Whole.Crs.Law
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical Function
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg ofCoins Two Tab lazy lazyT)
open Common.Hop (val)
open _root_.Common (odds)
open Shared.Gauss.Tool.Hyb (tab avg_comm avg_const avg_map avg_bind' val_ret val_pure val_draw val_ask val_bind val_map val_sample)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Reply comKeys)
open Moulin.Engine.Maj.Com (val_right val_below avg_under val_under)
open MoulinUnaided.Whole.SeedLayer (lower Taking start cellsOf)
open MoulinUnaided.Whole.KeyStore (Store numbers store val_rel putCell val_early tab_apart mean_store)
variable {G : Setup} {F : Face G} {α : Type}

def Supply.block0 {D : Finset (Fin 256)} (s : Supply D G) : Block :=
  (fun x => cellsOf (s.1.fixed.1 x), fun x => widesOf s.2 (Fintype.equivFin (Name G) (.inl x)), bareOf s.2)
variable (D : Finset (Fin 256)) (name : Digest G → Piece) (gate : ℕ → ℕ) (K : Taking F α) (ρ : Rules G)
  (A : F.I → Prog (Act (upper F)) Reply α)
def laid (s : Supply D G) (T : Tab (Cell2 G)) : Tab (Cell2 G) := putCell T (.inr none) s.block0
def Drawn (s : Supply D G) (z z' : Under D K × Tab (Cell2 G) × Tab K.V) : Prop := ∃ w k, ∃ (T : Tab (Cell2 G)) (T' : Tab K.V),
  z = ((w, k, none, opening0 (G := G) D none), laid D s T, T') ∧
  z' = ((w, k, some s, opening0 D (some s)), T, T')
theorem read_drawn (s : Supply D G) (x : Option Piece) (T : Tab (Cell2 G)) (T') (φ φ' : Block → Tab (Cell2 G) × Tab K.V → ℝ≥0∞)
    (h : ∀ b T T', φ b (laid D s T, T') = φ' b (T, T')) :
    val (ground K) φ (readG K x (opening0 (G := G) D none)) (laid D s T, T') =
      val (ground K) φ' (readG K x (opening0 D (some s))) (T, T') := by
  cases x with
  | none =>
    refine (val_below (tabO G) K.ν _ _ (.inr none) _).trans (Eq.trans ?_ (val_pure _ _ _ _).symm)
    simp only [tab, laid, putCell, update_self, Option.elim_some, avg_pure]
    exact h _ _ _
  | some x =>
    refine (val_below (tabO G) K.ν _ _ (.inr (some x)) _).trans (Eq.trans ?_ (val_below (tabO G) K.ν _ _ (.inr (some x)) _).symm)
    exact tab_apart (cellLaw G) (z := .inr (some x)) (z₀ := .inr none) (by simp) T s.block0 (fun r => φ r.1 (r.2, T')) (fun r => φ' r.1 (r.2, T'))
      fun v T₁ => h v T₁ T'
theorem drawn_eq (s : Supply D G) (B : Prog (Tell F (ComKeys G) Unit) Tell.Reply (α × Book G (ComKeys G))) (z z')
    (h : Drawn D K s z z') : val (Maj.Com.under (ground K) (textT D K ρ 0)) (fun r => endT D K r.1) B z =
      val (Maj.Com.under (ground K) (textT D K ρ 0)) (fun r => endT D K r.1) B z' := by
  refine val_rel (Drawn D K s) ?_ ?_ B z z' h
  · rintro a _ _ ⟨w, k, T, T', rfl, rfl⟩
    simp only [endT, val_map, After.beside]
    rw [val_right, val_right]
    rfl
  · rintro x _ _ φ φ' ⟨w, k, T, T', rfl, rfl⟩ hφ
    rw [avg_under, avg_under]
    have e (r w k T T') := hφ r _ _ ⟨w, k, T, T', rfl, rfl⟩
    have step (a) (y : Move (lower F (ComKeys G) Unit)) (T T') (ψ ψ' : y.Reply × Under D K × Tab (Cell2 G) × Tab K.V → ℝ≥0∞)
        (e : ∀ r w k T T', ψ (r, (w, k, none, opening0 (G := G) D none), laid D s T, T') = ψ' (r, (w, k, some s, opening0 D (some s)), T, T')) :
        val (ground K) (fun r t => ψ (r.1, r.2, t)) (stepT D K ρ a y (w, k, none, opening0 (G := G) D none)) (laid D s T, T') =
        val (ground K) (fun r t => ψ' (r.1, r.2, t)) (stepT D K ρ a y (w, k, some s, opening0 D (some s))) (T, T') :=
      (val_map ..).trans ((val_right ..).trans (Eq.symm ((val_map ..).trans ((val_right ..).trans
        (congrArg _ (funext fun r => (e ..).symm))))))
    rcases x with y | ⟨j, t, _ | x⟩ | p | _ | _ | x | (b | x) | m
    · exact step Engine.Shared.noStr y T T' φ φ' e
    · exact (val_bind ..).trans ((read_drawn D K s none T T' _ _ fun _ T T' => step _ (.start j t) T T' φ φ' e).trans (val_bind ..).symm)
    · exact (val_bind ..).trans ((read_drawn D K s none T T' _ _ fun _ T T' => (val_bind ..).trans ((read_drawn D K s (some x) T T' _ _
        fun _ T T' => step _ (.start j t) T T' φ φ' e).trans (val_bind ..).symm)).trans (val_bind ..).symm)
    · refine (val_map ..).trans ((val_below (tabO G) K.ν _ _ (.inl p) _).trans
        (Eq.symm ((val_map ..).trans ((val_below (tabO G) K.ν _ _ (.inl p) _).trans (Eq.symm ?_)))))
      exact tab_apart (cellLaw G) (z := .inl p) (z₀ := .inr none) (by simp) T s.block0 (fun r => φ (r.1, (w, k, none, opening0 (G := G) D none), r.2, T'))
        (fun r => φ' (r.1, (w, k, some s, opening0 D (some s)), r.2, T')) fun v T₁ => e v w k T₁ T'
    · exact (val_pure ..).trans (Eq.symm ((val_pure ..).trans (e ..).symm))
    · exact (val_pure ..).trans (Eq.symm ((val_pure ..).trans (e ..).symm))
    · exact (val_map ..).trans ((read_drawn D K s x T T' _ _ fun _ _ _ => e ..).trans (val_map ..).symm)
    · exact (val_map ..).trans ((read_drawn D K s none T T' _ _ fun _ _ _ => e ..).trans (val_map ..).symm)
    · exact (val_map ..).trans ((read_drawn D K s (some x) T T' _ _ fun _ _ _ => e ..).trans (val_map ..).symm)
    · simp only [textT, Nat.not_lt_zero, and_false, if_false]
      exact (val_pure ..).trans (Eq.symm ((val_pure ..).trans (e ..).symm))
theorem cell_early (n : ℕ) (B : Prog (Tell F (ComKeys G) Unit) Tell.Reply (α × Book G (ComKeys G))) (w : Under D K) (T') :
    val (Maj.Com.under (ground K) (textT D K ρ n)) (fun r => endT D K r.1) B (w, fun _ => none, T') = avg (unif Block) fun b =>
      val (Maj.Com.under (ground K) (textT D K ρ n)) (fun r => endT D K r.1) B (w, putCell (V := Cell2 G) (fun _ => none) (.inr none) b, T') := by
  refine (val_under _ _ (fun r => endT D K r.1) B w _).symm.trans ((val_early (cellLaw G) K.ν (.inr none) (fun a T T' e => ?_) _ (fun _ => none) T' rfl).trans
    (congrArg _ (funext fun b => val_under _ _ (fun r => endT D K r.1) B w _)))
  exact val_early (cellLaw G) K.ν (.inr none) (fun _ _ _ _ => (avg_const ..).symm) _ _ _ e
def atBlock (b : Block) : ℝ≥0∞ := start K fun i w T =>
  val (Maj.Com.under (ground K) (textT D K ρ 0)) (fun z => endT D K z.1) ((A i).serve (layer (X := Unit) D name gate ρ.nb pledges) .empty)
    ((⟨[], [], [], []⟩, w, none, opening0 (G := G) D none), putCell (V := Cell2 G) (fun _ => none) (.inr none) b, T)
theorem at_some (s : Supply D G) : atStore D name gate K ρ 0 A pledges (some s) =
    atBlock D name gate K ρ A s.block0 :=
  congrArg _ (funext fun i => funext fun w => funext fun T => (drawn_eq D K ρ s _ _ _ ⟨_, _, _, _, rfl, rfl⟩).symm)
theorem at_none : atStore D name gate K ρ 0 A pledges none = avg (unif Block) (atBlock D name gate K ρ A) :=
  (congrArg _ (funext fun _ => cell_early D K ρ 0 _ _ _)).trans (avg_comm _ _ _)
attribute [local irreducible] atBlock atStore
def atKeys (y : ComKeys (numbers D)) : ℝ≥0∞ := avg (PMF.uniformOfFintype (Fin 128 → Wide)) fun b => avg (unif Bare) fun z =>
  atBlock D name gate K ρ A (fun x => cellsOf (y x), b, z)
theorem at_fixed (a : M (ComKeys (numbers D) × LatticeCommit.Trap (numbers D))) (b) :
    avg (distM 0 (supply D (store D a b))) (fun s => atStore D name gate K ρ 0 A pledges (some s)) =
      avg (distM 0 a) fun y => atKeys D name gate K ρ A y.1 := by
  have e (x : Store D G) : avg (distM 0 crs) (fun s => atStore D name gate K ρ 0 A pledges (some (x, s))) =
      atKeys D name gate K ρ A x.fixed.1 := (congrArg _ (funext fun s => at_some D name gate K ρ A (x, s))).trans
    (first_law fun b z => atBlock D name gate K ρ A (fun y => cellsOf (x.fixed.1 y), b, z))
  rw [mean_supply]
  simp only [e]
  refine (mean_store ..).trans ?_
  simp only [Moulin.Base.mean_const]
  rfl
theorem starts : Starts := fun G F α D name gate K ρ o A v M _ _ _ _ _ _ _ => by
  beta_reduce
  rw [entire_eq, stage_eq, at_none, at_fixed, avg_block, ← KeyStore.block_law D, avg_map]
  rfl
end MoulinUnaided.Whole.CrsLayer

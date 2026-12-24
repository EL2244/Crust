import Common.Hops.Proof.ToolsHold
import Moulin.Proof.Majority.Link.ComCoinLaw
import Moulin.Proof.Majority.String.Law
import MoulinUnaided.Proof.Whole.Crs.Plan
open _root_.Common Common.Hop Shared.Gauss Moulin.Engine MoulinUnaided.Engine.Shared
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg ofCoins Two Tab lazy lazyT lazyT_bind lazyT_map lazy_bind)
open Common.Hop (val)
open _root_.Common (odds Layer Nothing)
open Shared.Gauss.Tool.Hyb (tab nil avg_comm avg_const avg_map avg_bind' val_ret val_pure val_draw val_ask val_bind val_bind' val_map val_sample val_project val_aside)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Pledge Reply)
open Moulin.Engine.Maj.Com (val_table val_right val_stack)
open MoulinUnaided.Whole.SeedLayer (lower Taking start avg_start)
open MoulinUnaided.Whole.KeyStore (Source Store)
variable {G : Setup} {F : Face G} {α β κ : Type}

abbrev cellLaw (G : Setup) : (z : Point G ⊕ Option Piece) → PMF (Cell2 G z) := laws (fun _ => unif _) fun _ => unif _
abbrev tabO (G : Setup) := tab (V := Cell2 G) (cellLaw G)
theorem oracles_eq (B : κ → Prog (Point G ⊕ Option Piece) (Cell2 G) Bool) (i : κ) :
    ENNReal.ofReal (odds ((oracles G κ).run B i)) = val (tabO G) (fun b _ => indB b) (B i) fun _ => none := by
  rw [Tool.Hyb.odds_val, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    (Tool.Hyb.val_le_one _ _ (fun _ _ => Tool.Hyb.ind_le _) _ _))]
  refine (val_aside ..).trans ((val_bind _ _ ((B i).serve (oracles G κ).host ()) _ _).trans ?_)
  simp only [oracles, val_pure]
  exact val_project (fun _ (z : Unit × Tab (Cell2 G)) => z.2)
    (fun p u z g => (val_map ..).trans (val_table _ _ z.1 z.2 p _)) (fun b _ => indB b) _ _ _
variable (D : Finset (Fin 256)) (name : Digest G → Piece) (gate : ℕ → ℕ) (K : Taking F α) (ρ : Rules G) (n : ℕ)
  (A : F.I → Prog (Act (upper F)) LatticeCommit.Reply α)
abbrev Low := Prog ((Point G ⊕ Option Piece) ⊕ K.Z) (Two (Cell2 G) K.V)
abbrev Under := Moulin.Engine.World G × K.σ × Option (Supply D G) × Written
def readG (s : Option Piece) (T : Written) : Low K Block :=
  (T.1 s).elim (call (R := Two (Cell2 G) K.V) (Sum.inl (Sum.inr s))) pure
def stepT (s : Crs G) (y : Move (SeedLayer.lower F (ComKeys G) Unit)) (w : Under D K) : Low K (y.Reply × Under D K) :=
  (fun r : (y.Reply × Moulin.Engine.World G) × K.σ => (r.1.1, r.1.2, r.2, w.2.2)) <$>
    K.beside ((ofCoins (Engine.Shared.answer ρ (fun _ => s) (Engine.Shared.real ρ) y w.1)).serve K.around w.2.1)
def textT : (x : Tell F (ComKeys G) Unit) → Under D K → Low K (x.Reply × Under D K)
  | .move y, w => stepT D K ρ noStr y w
  | .start j t (.fixed _), w => readG K none w.2.2.2 >>= fun c => stepT D K ρ (c.str c) (.start j t) w
  | .start j t (.string s _), w => readG K none w.2.2.2 >>= fun c => readG K (some s) w.2.2.2 >>= fun b =>
    stepT D K ρ (c.str b) (.start j t) w
  | .ask p, w => (·, w) <$> call (R := Two (Cell2 G) K.V) (Sum.inl (Sum.inl p))
  | .fix e d v, w => pure ((), w.1.fix e d v, w.2)
  | .last .., w => pure ((), w)
  | .block s, w => (·, w) <$> readG K s w.2.2.2
  | .ring (.fixed b), w => (fun y => ((y.keys b, y.keys b), w)) <$> readG K none w.2.2.2
  | .ring (.string s _), w => (fun y => ((y.keys false, y.keys false), w)) <$> readG K (some s) w.2.2.2
  | .lead m, w => match w.2.2.1 with
    | some s => if m.Keys ∧ m.n < n then (fun T => (m.y, w.1, w.2.1, w.2.2.1, T)) <$> sample (s.write m w.2.2.2) else pure (m.y, w)
    | none => pure (m.y, w)
abbrev ground := Maj.Com.beside (tabO G) K.ν
def endT (a : α) (z : Under D K × Tab (Cell2 G) × Tab K.V) : ℝ≥0∞ :=
  val (ground K) (fun b _ => indB b) ((· && !z.1.2.2.2.2) <$> K.beside (K.last a z.1.2.1)) z.2
def opening0 (s : Option (Supply D G)) : Written := s.elim (fun _ => none, false) (·.first)
abbrev Drawing := Prop → Prop → Source → ℕ → ComKey → ComKey → PMF (Fin 4 → Pledge)
def atStore (μ : Drawing) (s : Option (Supply D G)) : ℝ≥0∞ :=
  start K fun i w T => val (Maj.Com.under (ground K) (textT D K ρ n)) (fun z => endT D K z.1)
    ((A i).serve (layer (X := Unit) D name gate ρ.nb μ) .empty) ((⟨[], [], [], []⟩, w, s, opening0 D s), fun _ => none, T)
theorem host_eq (k : κ → M (Option (Supply D G))) (x u w) : (layered D name gate K ρ n k).host x (u, w) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (layer (X := Unit) D name gate ρ.nb pledges x u).serve (textT D K ρ n) w := by
  refine congrArg (fun h => _ <$> Prog.serve h _ w) (funext fun y => funext fun z => ?_)
  rcases y with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | _ | (_ | _) | _ <;> rfl
attribute [local irreducible] Engine.Shared.answer layer
theorem text_eq (k : κ → M (Option (Supply D G))) (i : κ) : ENNReal.ofReal (odds ((text D name gate K ρ n k).run A i)) =
    avg (distM 0 (k i)) (atStore D name gate K ρ n A pledges) := by
  rw [text, tools.composes, oracles_eq]
  refine (val_aside ..).trans ((val_bind ..).trans ((val_right ..).trans ((avg_start K (k i)
    (fun s j w => pure (j, (Book.empty : Book G (ComKeys G)), (⟨[], [], [], []⟩ : Moulin.Engine.World G), w, s, opening0 D s)) _).trans ?_)))
  refine congrArg _ (funext fun s => congrArg _ (funext fun j => funext fun w => funext fun T => ?_))
  refine (avg_pure _ _).trans ((val_bind ..).trans ?_)
  exact val_stack (ground K) _ (textT D K ρ n) (layered D name gate K ρ n k).host Prod.mk (host_eq D name gate K ρ n k)
    (fun a u t => endT D K a (u.2, t)) (endT D K) (fun _ _ _ _ => rfl) _ _ _ _
theorem stage_eq (k : M (Store D G)) : stage D name gate K ρ A n k =
    (avg (distM 0 (supply D k)) fun s => atStore D name gate K ρ n A pledges (some s)).toReal := by
  have h := text_eq D name gate K ρ n A (fun _ : Unit => some <$> supply D k) ()
  rw [lawM_map, Tool.Hyb.avg_map] at h
  rw [stage, Game.chance, ← h, odds, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
theorem entire_eq : (entire D name gate K ρ).chance A = (atStore D name gate K ρ 0 A pledges none).toReal := by
  have h := text_eq D name gate K ρ 0 A (fun _ : Unit => pure none) ()
  rw [lawM_pure, avg_pure] at h
  rw [entire, Game.chance, ← h, odds, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
theorem mean_supply (k : M (Store D G)) (g : Supply D G → ℝ≥0∞) : avg (distM 0 (supply D k)) g =
    avg (distM 0 k) fun x => avg (distM 0 (crs : M (Crs (naming D G).N))) fun s => g (x, s) := by
  simp only [supply, lawM_bind, lawM_pure, avg_bind', avg_pure]
end MoulinUnaided.Whole.CrsLayer

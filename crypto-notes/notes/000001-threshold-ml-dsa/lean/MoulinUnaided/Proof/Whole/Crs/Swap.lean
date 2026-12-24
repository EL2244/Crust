import Moulin.Proof.Majority.String.Swap
import MoulinUnaided.Proof.Whole.Crs.Law
open _root_.Common Common.Hop Shared.Gauss Moulin.Engine MoulinUnaided.Engine.Shared
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
namespace Swap
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg ofCoins Two Tab lazy lazyT lazy_bind)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (avg_map avg_bind' val_ret val_pure val_map val_bind val_project val_aside)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Reply)
open Moulin.Engine.Maj.Com (val_table val_right val_left val_below avg_under)
open MoulinUnaided.Whole.SeedLayer (Taking start)
open MoulinUnaided.Whole.SeedLayer.Swap (Side hostK val_hostK)
variable {G : Setup} {F : Face G} {α β κ : Type} (D : Finset (Fin 256)) (name : Digest G → Piece) (gate : ℕ → ℕ)
  (K : Taking F α) (ρ : Rules G) (A : F.I → Prog (Act (upper F)) LatticeCommit.Reply α)
attribute [local irreducible] Engine.Shared.answer layer

abbrev front (i : F.I) := (A i).serve (layer (X := Unit) (ι := ComKeys G) D name gate ρ.nb pledges) .empty
abbrev Atop (F : Face G) := Prog (Moulin.Engine.Top (SeedLayer.Swap.Side F) ⊕ (Point G ⊕ Option Piece)) (Two (Top.Reply (SeedLayer.Swap.Side F)) (Cell2 G))
abbrev Rest := Moulin.Engine.World G × Option (Supply D G) × Written
def readA (s : Option Piece) (T : Written) : Atop F Block :=
  (T.1 s).elim (call (R := Two (Top.Reply (SeedLayer.Swap.Side F)) (Cell2 G)) (Sum.inr (Sum.inr s))) pure
def stepA (s : Crs G) (y : Move (SeedLayer.Swap.Side F)) (w : Rest (G := G) D) : Atop F (y.Reply × Rest (G := G) D) :=
  (fun r : y.Reply × Moulin.Engine.World G => (r.1, r.2, w.2)) <$>
    (ofCoins (Engine.Shared.answer ρ (fun _ => s) (Engine.Shared.real ρ) y w.1)).via fun z => call (Sum.inl z)
def topT : (x : Tell F (ComKeys G) Unit) → Rest (G := G) D → Atop F (x.Reply × Rest (G := G) D)
  | .move y, w => stepA D ρ noStr y w
  | .start j t (.fixed _), w => readA none w.2.2 >>= fun c => stepA D ρ (c.str c) (.start j t) w
  | .start j t (.string s _), w => readA none w.2.2 >>= fun c => readA (some s) w.2.2 >>= fun b => stepA D ρ (c.str b) (.start j t) w
  | .ask p, w => (·, w) <$> call (R := Two (Top.Reply (SeedLayer.Swap.Side F)) (Cell2 G)) (Sum.inr (Sum.inl p))
  | .fix e d v, w => pure ((), w.1.fix e d v, w.2)
  | .last .., w => pure ((), w)
  | .block s, w => (·, w) <$> readA s w.2.2
  | .ring (.fixed b), w => (fun y => ((y.keys b, y.keys b), w)) <$> readA none w.2.2
  | .ring (.string s _), w => (fun y => ((y.keys false, y.keys false), w)) <$> readA (some s) w.2.2
  | .lead m, w => pure (m.y, w)
def topping (i : (SeedLayer.Swap.Side F).I) : Prog (Moulin.Engine.Top (SeedLayer.Swap.Side F)) (Top.Reply (SeedLayer.Swap.Side F)) α :=
  aside (cellLaw G) ((·.1.1) <$> (front D name gate ρ A i.2).serve (topT D ρ) (⟨[], [], [], []⟩, none, fun _ => none, false))
theorem val_readT (s : Option Piece) (W : Written) (T' : Tab (Cell2 G)) (T : Tab K.V) (g : Block → Tab (Cell2 G) × Tab K.V → ℝ≥0∞) :
    val (ground K) g (readG K s W) (T', T) =
      (W.1 s).elim (avg (tabO G (.inr s) T') fun r => g r.1 (r.2, T)) fun b => g b (T', T) := by
  unfold readG
  cases W.1 s
  exacts [val_below (tabO G) K.ν T' T (.inr s) _, val_pure ..]
theorem val_readA (s : Option Piece) (W : Written) (t) (T' : Tab (Cell2 G)) (g : Block → (K.σ × Tab K.V) × Tab (Cell2 G) → ℝ≥0∞) :
    val (Maj.Com.beside (hostK K) (cellLaw G)) g (readA s W) (t, T') =
      (W.1 s).elim (avg (tabO G (.inr s) T') fun r => g r.1 (t, r.2)) fun b => g b (t, T') := by
  unfold readA
  cases W.1 s
  exacts [val_table _ _ t T' (.inr s) _, val_pure ..]
theorem flag_kept (p : Telling F (ComKeys G) Unit β)
    (h : (x : Moulin.Engine.Top (SeedLayer.Swap.Side F) ⊕ (Point G ⊕ Option Piece)) → κ → PMF (Two _ (Cell2 G) x × κ))
    (g : β → Moulin.Engine.World G → Option (Supply D G) → Written → Bool → κ → ℝ≥0∞) (w : Rest (G := G) D) (t : κ) :
    val h (fun r t => g r.1 r.2.1 r.2.2.1 r.2.2.2 r.2.2.2.2 t) (p.serve (topT D ρ) w) t =
      val h (fun r t => g r.1 r.2.1 r.2.2.1 r.2.2.2 w.2.2.2 t) (p.serve (topT D ρ) w) t := by
  induction p generalizing w t with
  | ret a => exact (Tool.Hyb.val_ret ..).trans (Tool.Hyb.val_ret h (fun (r : β × Rest D) t => g r.1 r.2.1 r.2.2.1 r.2.2.2 w.2.2.2 t) (a, w) t).symm
  | draw q k ih =>
    exact (Tool.Hyb.val_draw ..).trans ((congrArg _ (funext fun b => ih b w t)).trans (Tool.Hyb.val_draw ..).symm)
  | ask x k ih =>
    refine (Tool.Hyb.val_bind' h _ (topT D ρ x w) _ t).trans
      (Eq.trans ?_ (Tool.Hyb.val_bind' h _ (topT D ρ x w) _ t).symm)
    simp only [ih]
    rcases x with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | _ | (_ | _) | _ <;> simp only [topT, stepA, val_map, val_pure, val_bind]
theorem step_eq (s : Crs G) (y : Move (SeedLayer.Swap.Side F)) (w : Rest (G := G) D) (u T T') (g : y.Reply × Under D K × Tab (Cell2 G) × Tab K.V → ℝ≥0∞) :
    val (Maj.Com.beside (hostK K) (cellLaw G)) (fun r t => g (r.1, (r.2.1, t.1.1, r.2.2), t.2, t.1.2)) (stepA D ρ s y w) ((u, T), T') =
      val (ground K) (fun r t => g (r.1, r.2, t)) (stepT D K ρ s y (w.1, u, w.2)) (T', T) :=
  (val_map ..).trans ((val_left ..).trans ((val_hostK ..).trans (Eq.symm ((val_map ..).trans (val_right (tabO G) K.ν T' T ..)))))
theorem read_eq {γ γ' : Type} (s : Option Piece) (W : Written) (u T T') {p : Block → Atop F γ} {q : Block → Low K γ'} {f f'}
    (e : ∀ b T', val (Maj.Com.beside (hostK K) (cellLaw G)) f (p b) ((u, T), T') = val (ground K) f' (q b) (T', T)) :
    val (Maj.Com.beside (hostK K) (cellLaw G)) f (readA s W >>= p) ((u, T), T') = val (ground K) f' (readG K s W >>= q) (T', T) := by
  rw [val_bind, val_bind, val_readA, val_readT]
  simp only [e]
theorem tops_eq : ENNReal.ofReal ((Game.on K.ν K.init K.around K.last).chance (topping D name gate ρ A)) =
    atStore D name gate K ρ 0 A pledges none := by
  rw [chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), play, lazy_bind, bind_true, atStore, start]
  refine congrArg _ (funext fun y => ?_)
  refine (lazy_run K.ν K.around K.last _ _ _).trans ?_
  refine (val_aside (h := hostK K) ..).trans ((val_map ..).trans ?_)
  refine Eq.trans (Eq.trans (congrArg (val _ · _ _) (funext fun r => funext fun t => ?_))
    (flag_kept D ρ _ _ (fun r w s W b (t : (K.σ × Tab K.V) × Tab (Cell2 G)) =>
      endT D K r.1 ((w, t.1.1, s, W.1, b), t.2, t.1.2)) _ _).symm) (val_project
    (h' := Maj.Com.under (ground K) (textT D K ρ 0))
    (fun (w : Rest D) (t : (K.σ × Tab K.V) × Tab (Cell2 G)) => ((w.1, t.1.1, w.2), t.2, t.1.2))
    (fun x w t g => ?_) (fun z : α × Book G (ComKeys G) => endT D K z.1) _ _ _)
  · simp only [endT, val_map, Bool.not_false, Bool.and_true]
    rw [After.beside, val_right, lazy_eq_map, ← Tool.Hyb.avg_ind, Tool.Hyb.avg_map]
  obtain ⟨⟨u, T⟩, T'⟩ := t
  rw [avg_under]
  rcases x with x | ⟨j, t, b | ⟨s, _⟩⟩ | p | ⟨e, d, v⟩ | ⟨d, l⟩ | s | (b | ⟨s, _⟩) | m
  · exact step_eq D K ρ _ x w u T T' g
  · exact read_eq K _ _ u T T' fun c T' => step_eq D K ρ _ (.start j t) w u T T' g
  · exact read_eq K _ _ u T T' fun c T' => read_eq K _ _ u T T' fun b T' => step_eq D K ρ _ (.start j t) w u T T' g
  · refine (val_map ..).trans ((val_table _ _ _ _ (Sum.inl p) _).trans (Eq.symm ?_))
    exact (val_map ..).trans (val_below (tabO G) K.ν T' T (Sum.inl p) _)
  · exact (val_pure ..).trans (val_pure _ (fun r t => g (r.1, r.2, t)) ((), w.1.fix e d v, u, w.2) (T', T)).symm
  · exact (val_pure ..).trans (val_pure _ (fun r t => g (r.1, r.2, t)) ((), w.1, u, w.2) (T', T)).symm
  iterate 3
    refine (val_map ..).trans ((val_readA ..).trans (Eq.symm ?_))
    exact (val_map ..).trans (val_readT ..)
  · refine (val_pure ..).trans (Eq.symm ?_)
    obtain ⟨w, _ | s, W⟩ := w
    · exact val_pure _ (fun r t => g (r.1, r.2, t)) (m.y, w, u, none, W) (T', T)
    · simp only [textT, Nat.not_lt_zero, and_false, if_false]
      exact val_pure _ (fun r t => g (r.1, r.2, t)) (m.y, w, u, some s, W) (T', T)
end Swap
theorem swaps : Swaps := fun _ _ _ D name gate K K' ρ A h => by
  rw [entire_eq, entire_eq, ← Swap.tops_eq, h, Swap.tops_eq]
end MoulinUnaided.Whole.CrsLayer

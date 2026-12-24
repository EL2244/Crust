import MoulinUnaided.Carries.Proof.Active.EnginePlan
import MoulinUnaided.Carries.Proof.EngineWire.Whole
import MoulinUnaided.Proof.Active.EngineThree
/-! # The third game is the game by parts for the guarded adversary -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart
open Common Common.Channels Moulin.Engine Classical Function
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)

theorem bottom_threeC (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) (b : Base K Γ) (k : Named Γ) : (bottomC ρ s K x b).serve (primThree K) k =
    (fun r => ((r.1.1, r.1.2.1, r.1.2.2.2, r.2), r.1.2.2.1)) <$>
      (belowPartsC ρ s K x (b.1, k, b.2.1)).serve (keeping Parts.byParts) b.2.2 := by
  have prim (x : Prim Γ) (e : primitives x (k, b.2.1) = (fun r => (r.1, r.2, b.2.1)) <$> keyed x k) :
      (Prog.ask (.inr x) fun r => .ret (r, b) : Prims K Γ (x.Ans × Base K Γ)).serve (primThree K) k =
      (fun r => ((r.1.1, r.1.2.1, r.1.2.2.2, r.2), r.1.2.2.1)) <$>
        (toBase (Γ := Γ) (belowC ρ s K (.inr x) (b.1, k, b.2.1))).serve (keeping Parts.byParts) b.2.2 := by
    rw [keeping_base, belowC, e]
    simp only [via_map, Functor.map_map]; rfl
  rcases x with (x | x) | y
  · show (_ <$> _ : Prims K Γ _).serve _ _ = _ <$> (toBase (Γ := Γ) (belowC ρ s K (.inl x) (b.1, k, b.2.1))).serve _ _
    rw [serve_map, three_inl, keeping_base, belowC]
    simp only [Functor.map_map]
  · cases x with
    | toss x =>
      show (_ <$> _ : Prims K Γ _).serve _ _ = _ <$> (_ <$> toTables (Tosses.steps _ _ true x b.2.1)).serve _ _
      rw [serve_map, closed_serve, serve_map, keeping_tables]
      simp only [Functor.map_map]
    | key => exact prim _ rfl
    | _ => exact prim _ (by simp only [keyed, primitives, Functor.map_map])
  · rfl
theorem serve_threeC (q : Prog _ (Asked F Γ) β) (b : Base K Γ) (k : Named Γ) : (q.serve (bottomC ρ s K) b).serve (primThree K) k =
    (fun r => ((r.1.1, r.1.2.1, r.1.2.2.2, r.2), r.1.2.2.1)) <$>
      (q.serve (belowPartsC ρ s K) (b.1, k, b.2.1)).serve (keeping Parts.byParts) b.2.2 := by
  induction q using Prog.induction_do generalizing b k with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, bottom_threeC, bind_map_left, _root_.map_bind, ih]
theorem plain_movedC (x : Move F Γ ⊕ Small Γ) (u : Floor K Γ × Named Γ) :
    (fun r => (r.1, regroup K r.2)) <$> plainMoveC ρ L s K x u = movedC ρ L s K x (regroup K u) := by
  rw [plainMoveC, coreC, serve_map, serve_threeC, movedC]
  simp only [Functor.map_map]; rfl
theorem flat_guardC (p : Prog (Padded F Γ) Padded.Ans β) (T : Pads Γ) (w : Guard G) (u : Floor K Γ × Named Γ) :
    ((p.serve (keeps fun _ => unif _) T).serve guard w).serve (plainMoveC ρ L s K) u =
      (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$> p.serve (hostThreeC ρ L s K) (T, w, u) := by
  induction p using Prog.induction_do generalizing T w u with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    rcases x with x | y
    · simp only [serve_seq, serve_call, keeps, hostThreeC, serve_map, bind_map_left, _root_.map_bind, ih]
    · simp only [serve_seq, serve_call, keeps, hostThreeC, Suite.lookup]
      cases T y <;> simp only [serve_map, serve_sample, serve_pure, bind_map_left, pure_bind, map_pure, _root_.map_bind, ih]
attribute [local irreducible] constants in
theorem fromThreeC : FromThreeC := fun G α F Γ Φ ρ L K A => by
  beta_reduce
  rw [openParts_eqC, gameThreeC, play]
  refine .right _ fun s => .right _ fun y => ?_
  rw [show ((opened, y.2) : (Desk G × Held Γ) × K.σ) = regroup K (.init K y.2, fun _ _ _ => default) from rfl,
    ← serve_abs (regroup K) (plain_movedC ρ L s K), guarded, aside]
  generalize Prod.fst <$> (A (y.1, s)).serve (padded Φ) (.init, ⊥) = p
  rw [serve_map, serve_map, serve_map, flat_guardC]
  simp only [Functor.map_map, bind_map_left]
  exact .right _ fun r => .map _ fun _ => And.left
end MoulinUnaided.EngineWire.Apart

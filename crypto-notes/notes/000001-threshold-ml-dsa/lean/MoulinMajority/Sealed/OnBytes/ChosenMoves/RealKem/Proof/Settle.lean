import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SettleBooks
/-! # Private tables that are read once are the game's own draws -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Settle.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open MoulinMajority.Sealed.OnBytes.Settle (Shows shows_party modeX tabling Draws owned rest Exit reply_cases Settled settled)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {D : Wire G} {s : St G}

def origin (G : Setup) : St G := ⟨.init, {}, ⟨fun _ => none, fun _ => none, ∅, ∅, [], fun _ => .keygen 0⟩, {}⟩
theorem idle_sample (q : PMF α) : Idle (G := G) (sample q) := fun _ => .draw q fun _ => .ret .refl
theorem all_origin : All ⟨[], [], [], []⟩ (origin G) :=
  ⟨⟨fun _ m => (by cases m), fun _ _ => rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩, nofun, nofun, nofun, nofun⟩
/-- The books and the dictionary of a state of the reduction. -/
def Holds (b : Books D × Dict G) (s : St G) : Prop := All (kern b.1) { s with d := b.2 }
theorem tc_first : Tc (RealKem.first D) (origin G) fun r s => Holds r.2 s := .map _ <|
  show Tr (RealKem.atFirst D) (origin G) fun r s => All (kern r.2) s from .map _ <| show Tr (atFirst D) (origin G) fun r s => All (kern r.2) s from
    (Idle.mapM (fun _ => .map _ (idle_sample _)) _ _).bind fun _ s₁ u₁ => (idle_sample _ s₁).bind fun _ _ u₂ => .ret (all_origin.still (u₁.trans u₂))
theorem tc_play (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) (b : Books D × Dict G) (h : Holds b s) :
    Tc (p.serve (front · ·) b) s fun r s' => Holds r.2 s' := by
  induction p generalizing b s with
  | ret a => exact .ret h
  | draw q k ih => exact .draw q fun y => ih y b h
  | ask x k ih =>
    have : Tc (front x b) s fun r s' => Holds r.2 s' := .map _ (tr_front (s := { s with d := b.2 }) x h)
    exact this.bind fun r _ _ u => ih r.1 r.2 u
variable {pick : Pick G α}
theorem tc_all (A) : Tc (Hop.play (RealKem.first D) (front · ·) (fun f s => lastBy pick f s.2) A) (origin G) fun _ _ => True :=
  tc_first.bind fun y _ _ h => (tc_play (A y.1) y.2 h).bind fun _ _ _ _ => .map _ (tc_stores.mono fun _ _ _ _ => trivial)

theorem books_run (A) : (RealKem.booksBy D pick).run A () = Hop.play (RealKem.first D) (front · ·) (fun f s => lastBy pick f s.2) A := by
  have (p : Calls G Win) (t) : Prod.fst <$> (alone p).serve (Common.keeps (RealKem.booksBy D pick).ν) t = p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  rw [← this (Hop.play ..) fun _ => none, alone, via_play]; rfl
abbrev Both (G : Setup) : Cell G ⊕ Extra G → Type := Two Cell.Ans Extra.Ans
/-- The shelf over the game is the host right. -/
theorem routed (p : Calls G α) (u : Shelf G) (z : GameState G) : (p.serve route u).serve (Hop.under (Both G) coreL) z =
    (fun r => ((r.1, r.2.2), r.2.1)) <$> p.serve right (z, u) := by
  have cells {β : Type} (q : Cells G β) (z : GameState G) :
      (q.via fun c => (.ask (.inr (.inl c)) .ret : Prog (Move G ⊕ Cell G ⊕ Extra G) (Two Move.Reply (Both G)) _)).serve
      (Hop.under (Both G) coreL) z = (·, z) <$> up q := by
    induction q with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask (cl x)) (funext ih)
  induction p generalizing u z with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b u z)
  | ask x k ih =>
    show Prog.serve _ (route x u >>= _) z = _ <$> (right x (z, u) >>= _)
    rw [serve_then, _root_.map_bind]
    rcases x with x | x | x
    · show (second (coreL x.1 z) >>= _) >>= _ = (_ <$> down _) >>= _
      rw [LawfulMonad.bind_assoc, bind_map_left]
      exact congrArg _ (funext fun r => ih ..)
    · show Prog.serve _ (Prog.via _ _) z >>= _ = (_ <$> up _) >>= _
      rw [cells, bind_map_left, bind_map_left]
      exact congrArg _ (funext fun r => ih ..)
    · exact congrArg (Prog.ask (ex x)) (funext fun r => ih ..)
theorem routed' (p : Calls G (α × β)) (u : Shelf G) (z : GameState G) : (fun r => (r.1.1, r.1.2, r.2)) <$>
      Prog.serve (Hop.under (Both G) coreL) ((fun r => (r.1.1, r.1.2, r.2)) <$> p.serve route u) z =
    (fun r => (r.1.1, (r.1.2, r.2.2), r.2.1)) <$> p.serve right (z, u) := by
  rw [Common.serve_map, routed]; simp only [Functor.map_map]
def hosted (x : Threshold.Move (layered D)) (s : (Books D × Dict G) × Shelf G) := (fun r => (r.1.1, r.1.2, r.2)) <$> (front x s.1).serve route s.2
theorem nested (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) (b : Books D × Dict G) (u z) :
    p.serve (Law.nest hosted (Hop.under (Both G) coreL)) ((b, u), z) =
      (fun r => (r.1.1, (r.1.2, r.2.2), r.2.1)) <$> (p.serve (front · ·) b).serve right (z, u) := by
  induction p generalizing b u z with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun y => ih y b u z)
  | ask x k ih =>
    refine (congrArg (· >>= _) (routed' (front x b) u z)).trans ?_
    show _ = _ <$> Prog.serve right (front x b >>= _) (z, u)
    simp only [serve_then, _root_.map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih ..)
theorem ended (p : Calls G β) (u : Shelf G) (z : GameState G) (W : β × GameState G → Low G Bool) :
    Prog.serve (Hop.under (Both G) coreL) (Prod.fst <$> p.serve route u) z >>= W = p.serve right (z, u) >>= fun r => W (r.1, r.2.1) := by
  rw [Common.serve_map, routed, bind_map_left, bind_map_left]
theorem played (A) (W : Win × GameState G → Low G Bool) : Hop.play ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve (Hop.under (Both G) coreL)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (RealKem.first D).serve route {}) GameState.init) (Law.nest hosted (Hop.under (Both G) coreL))
      (fun a s => Prog.serve (Hop.under (Both G) coreL) (Prod.fst <$> (lastBy pick a s.1.1.2).serve route s.1.2) s.2 >>= W) A =
    (Hop.play (RealKem.first D) (front · ·) (fun f s => lastBy pick f s.2) A).serve right (.init, {}) >>= fun r => W (r.1, r.2.1) := by
  simp only [Hop.play, routed', nested, ended, serve_then, LawfulMonad.bind_assoc, bind_map_left]
theorem tie_origin : Tie (origin G).γ (origin G).u ⟨RealKem.belowLaw G, fun _ => none⟩ fun _ => none :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, nofun, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, nofun, fun _ _ _ _ _ _ => rfl, nofun, nofun, nofun, nofun, nofun, nofun⟩
theorem game_by {G : Setup} {α : Type} {D : Wire G} (ver : Win → State G → Moulin.Proof.Box.X Bool) (pick : Pick G α) (A) :
    (RealKem.lazilyBy G ver true).chance ((RealKem.booksBy D pick).run A) ≤ (gameLate ver).chance ((RealKem.unlayerBy D pick).run A) := by
  rw [gameLate, comp_on, chance_on]
  refine le_of_eq_of_le (chance_on _ _ _ _ _) (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
  have := tc_all (pick := pick) A ⟨RealKem.belowLaw G, fun _ => none⟩ (fun _ => none) (fun r => down (ver r.1 r.2.1.2))
    (fun r => down (ver r.1 r.2.1.2)) tie_origin fun a b T T' ⟨γ, e, t, _⟩ => by
      subst e
      have := Sim.down (γ := γ) (u := b.2.2) (OnBytes.Settle.Ends.any (ver b.1 b.2.1.2)) T T' pure pure t fun x y _ _ q => by rw [q.1]; exact le_rfl
      simpa only [bind_pure] using this
  refine le_of_eq_of_le ?_ (this.trans (le_of_eq (congrArg (fun p => lazy (RealKem.belowLaw G) p (fun _ => none) true) ?_)))
  · rw [← books_run]; rfl
  exact (played A fun r => down (ver r.1 r.2.2)).symm
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Settle.Wider

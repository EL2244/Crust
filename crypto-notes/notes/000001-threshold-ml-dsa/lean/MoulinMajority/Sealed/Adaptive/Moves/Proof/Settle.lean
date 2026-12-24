import MoulinMajority.Sealed.Adaptive.Moves.Proof.SettleFall
/-! # Private tables that are read once are the game's own draws -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac fill_all puts_off puts_at)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {D : Gear G} {s : St G}

def origin (G : Setup) : St G := ⟨.init, {}, ⟨fun _ => none, fun _ => none, ∅, ∅, [], fun _ => .keygen 0, fun _ => none⟩, {}⟩
theorem idle_sample (q : PMF α) (s : St G) : Tr (sample q) s fun _ => Still' s := .draw q fun _ => .ret .refl
theorem all_origin : @All G (Bad.of (G := G) [].toFinset) ⟨[], [], [], [], []⟩ (origin G) :=
  ⟨@Inv.mk G (Bad.of _) _ _ (fun _ m => by cases m) (fun _ _ => rfl) nofun nofun nofun nofun nofun nofun nofun nofun nofun rfl fun _ => mem_bad.trans List.mem_toFinset,
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩, rfl, rfl, nofun, fun _ => ⟨nofun, nofun⟩, fun _ => ⟨fun _ => rfl, nofun⟩, nofun⟩
/-- The books and the dictionary of a state of the reduction. -/
def Holds (b : Books D × Dict G) (s : St G) : Prop := Now b.1 { s with d := b.2 }
theorem tc_first : Tc (first D) (origin G) fun r s => Holds r.2 s := .map _ <|
  show Tr (atFirst D) (origin G) fun r s => Now r.2 s from
    (idle_sample _ _).bind fun _ s₁ u₁ => (idle_sample _ s₁).bind fun _ _ u₂ => .ret (@All.still G _ _ _ (Bad.of _) all_origin (u₁.trans u₂))
theorem tc_play (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) (b : Books D × Dict G) (h : Holds b s) :
    Tc (p.serve (front · ·) b) s fun r s' => Holds r.2 s' := by
  induction p generalizing b s with
  | ret a => exact .ret h
  | draw q k ih => exact .draw q fun y => ih y b h
  | ask x k ih =>
    have : Tc (front x b) s fun r s' => Holds r.2 s' := .map _ (tr_front (s := { s with d := b.2 }) x h)
    exact this.bind fun r _ _ u => ih r.1 r.2 u
variable {pick : Pick G α}
theorem tc_all (A) : Tc (Hop.play (first D) (front · ·) (fun f s => last pick f s) A) (origin G) fun _ _ => True :=
  tc_first.bind fun y _ _ h => (tc_play (A y.1) y.2 h).bind fun _ _ _ _ => .map _ (tc_stores.mono fun _ _ _ _ => trivial)

theorem books_run (A) : (booksBy D pick).run A () = Hop.play (first D) (front · ·) (fun f s => last pick f s) A := by
  have (p : Calls G Win) (t) : Prod.fst <$> (alone p).serve (Common.keeps (booksBy D pick).ν) t = p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  rw [← this (Hop.play ..) fun _ => none, alone, via_play]; rfl
abbrev Twain (G : Setup) : Cell G ⊕ Extra G → Type := Two Cell.Ans Extra.Ans
/-- The shelf over the game is the host right. -/
theorem routed (p : Calls G α) (u : Shelf G) (z : Stand G) : (p.serve route u).serve (Hop.under (Twain G) Stand.answerLate) z =
    (fun r => ((r.1, r.2.2), r.2.1)) <$> p.serve right (z, u) := by
  have cells {β : Type} (q : Cells G β) (z : Stand G) :
      (q.via fun c => (.ask (.inr (.inl c)) .ret : Prog (Act G ⊕ Cell G ⊕ Extra G) (Two Act.Reply (Twain G)) _)).serve
      (Hop.under (Twain G) Stand.answerLate) z = (·, z) <$> up q := by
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
    · show (second (Stand.answerLate x.1 z) >>= _) >>= _ = (_ <$> down _) >>= _
      rw [LawfulMonad.bind_assoc, bind_map_left]
      exact congrArg _ (funext fun r => ih ..)
    · show Prog.serve _ (Prog.via _ _) z >>= _ = (_ <$> up _) >>= _
      rw [cells, bind_map_left, bind_map_left]
      exact congrArg _ (funext fun r => ih ..)
    · exact congrArg (Prog.ask (ex x)) (funext fun r => ih ..)
theorem routed' (p : Calls G (α × β)) (u : Shelf G) (z : Stand G) : (fun r => (r.1.1, r.1.2, r.2)) <$>
      Prog.serve (Hop.under (Twain G) Stand.answerLate) ((fun r => (r.1.1, r.1.2, r.2)) <$> p.serve route u) z =
    (fun r => (r.1.1, (r.1.2, r.2.2), r.2.1)) <$> p.serve right (z, u) := by
  rw [Common.serve_map, routed]; simp only [Functor.map_map]
def hosted (x : Threshold.Move (layered D)) (s : (Books D × Dict G) × Shelf G) := (fun r => (r.1.1, r.1.2, r.2)) <$> (front x s.1).serve route s.2
theorem nested (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) (b : Books D × Dict G) (u z) :
    p.serve (Law.nest hosted (Hop.under (Twain G) Stand.answerLate)) ((b, u), z) =
      (fun r => (r.1.1, (r.1.2, r.2.2), r.2.1)) <$> (p.serve (front · ·) b).serve right (z, u) := by
  induction p generalizing b u z with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun y => ih y b u z)
  | ask x k ih =>
    refine (congrArg (· >>= _) (routed' (front x b) u z)).trans ?_
    show _ = _ <$> Prog.serve right (front x b >>= _) (z, u)
    simp only [serve_then, _root_.map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih ..)
theorem ended (p : Calls G β) (u : Shelf G) (z : Stand G) (W : β × Stand G → Low G Bool) :
    Prog.serve (Hop.under (Twain G) Stand.answerLate) (Prod.fst <$> p.serve route u) z >>= W = p.serve right (z, u) >>= fun r => W (r.1, r.2.1) := by
  rw [Common.serve_map, routed, bind_map_left, bind_map_left]
theorem played (A) (W : Win × Stand G → Low G Bool) : Hop.play ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve (Hop.under (Twain G) Stand.answerLate)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (first D).serve route {}) Stand.init) (Law.nest hosted (Hop.under (Twain G) Stand.answerLate))
      (fun a s => Prog.serve (Hop.under (Twain G) Stand.answerLate) (Prod.fst <$> (last pick a s.1.1).serve route s.1.2) s.2 >>= W) A =
    (Hop.play (first D) (front · ·) (fun f s => last pick f s) A).serve right (.init, {}) >>= fun r => W (r.1, r.2.1) := by
  simp only [Hop.play, routed', nested, ended, serve_then, LawfulMonad.bind_assoc, bind_map_left]
theorem tie_origin : Tie (origin G).γ (origin G).u ⟨belowLaw G, fun _ => none⟩ fun _ => none :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, nofun, fun _ _ _ _ => ⟨fun _ => rfl, rfl⟩, fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, nofun, fun _ _ => rfl, nofun,
    fun _ _ _ _ _ _ => rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Common Common.Hop Moves.Settle
theorem game_on {G : Setup} {α : Type} {D : Gear G} (ver : Win → Stand G → Moulin.Proof.Box.X Bool) (pick : Pick G α) (A) :
    (lazily G ver true).chance ((booksBy D pick).run A) ≤ (gameFallsLate ver).chance ((direct D pick).run A) := by
  rw [gameFallsLate, comp_on, chance_on]
  refine le_of_eq_of_le (chance_on _ _ _ _ _) (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
  have := tc_all (pick := pick) A ⟨belowLaw G, fun _ => none⟩ (fun _ => none) (fun r => down (ver r.1 r.2.1))
    (fun r => down (ver r.1 r.2.1)) tie_origin fun a b T T' ⟨γ, e, t, _⟩ => by
      subst e
      have := Sim.down (γ := γ) (u := b.2.2) (Ends.any (ver b.1 b.2.1)) T T' pure pure t fun x y _ _ q => by rw [q.1]; exact le_rfl
      simpa only [bind_pure] using this
  refine le_of_eq_of_le ?_ (this.trans (le_of_eq (congrArg (fun p => lazy (belowLaw G) p (fun _ => none) true) ?_)))
  · rw [← books_run]; rfl
  exact (played A fun r => down (ver r.1 r.2)).symm
theorem toGame : ToGame := fun _ _ _ ver pick A _ => game_on ver pick A
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves

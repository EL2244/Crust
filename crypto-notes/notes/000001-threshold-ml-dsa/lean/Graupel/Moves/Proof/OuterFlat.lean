import Common.Hops.Main
import Graupel.Moves.Proof.OuterBase
/-! # Across resharing under adaptive corruption: the players over the real stores as one run -/
noncomputable section
namespace Graupel.Reshare.Moves.Outside
open Classical Finset Function Common Common.Threshold Common.Hop
open Common (Game Layer Nothing avg avg_pure)
open Graupel.Proof.Text (map_twice map_then then_map then_assoc serve_kept via_twice)
open Graupel.Tamper.Release (Test)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT α β : Type} (F : Prims E L kem.CT) (S : Source)
attribute [local irreducible] Tamper.Short rings

/-- The table of the PRF, and the means of the real stores on it. -/
abbrev Cells (CT : Type) : Key × PrfIn CT → Type := fun z => z.2.Ans
def plain : Means L kem (Two Nothing (Cells kem.CT)) :=
  means (fun k x => call (Sum.inr (k, x))) fun _ _ k x => call (Sum.inr (k, x))
/-- The calls of the players, answered by the real stores and the oracles. -/
def direct : (y : Door L kem ⊕ Oracles) → Vault L kem → Prog (Query kem.CT) Query.Ans (Two Door.Reply Oracles.Ans y × Vault L kem) :=
  under Oracles.Ans fun x v => raise (stores F plain x v)
abbrev Stage := Bool × Waiting F ⊕ Bool × Players F
abbrev Flat := Stage F × Vault L kem
def waits (k : (Seat L → kem.EK) × (Seat L → Ring kem)) (d : Keys × (Party → RQ)) : Flat F :=
  (.inl (false, ⟨d.1, d.2, ⟨(d.1.table, k.1), []⟩, k.1, ∅⟩), .first k.1 k.2)
def starting : Prog (Query kem.CT) Query.Ans ((Table × (Seat L → kem.EK)) × Flat F) :=
  closed (rings L kem) >>= fun k => (fun d => ((fill 0 d.1.table, k.1), waits F k d)) <$> dealer' L
variable (test : Test E) (pass : Keys → Bool)
def moving (y : Call F S) (s : Flat F) : Prog (Query kem.CT) Query.Ans (Replies F S y × Flat F) :=
  Law.nest (players F S test pass (fun _ _ => pure ()) ()).host (direct F) y s
/-- The game of the players over the real stores, with the last step l. -/
def flat (l : Bytes × Sig → Flat F → Prog (Query kem.CT) Query.Ans Bool) : Game (Table × (Seat L → kem.EK)) (Replies F S) (Bytes × Sig) :=
  .on Query.law (starting F) (moving F S test pass) l
/-- The last step of the players. -/
def ending (fin : Bytes × Sig → Players F → Prog Oracles Oracles.Ans β) (lost : β) (f : Bytes × Sig) :
    Stage F → Prog (Query kem.CT) Query.Ans β
  | .inr (true, g) => (fin f g).via up
  | _ => pure lost
theorem oracles_kept (p : Prog Oracles Oracles.Ans α) (v) :
    (p.via fun z => (call (Sum.inr z) : Over L kem _)).serve (direct F) v = (·, v) <$> p.via up := by
  rw [Proof.Text.serve_via]; exact serve_kept (r := up) (fun _ => rfl) p
theorem second_closed (p : Closed α) : (second (raise (closed p : Prog _ (Two Nothing (Cells CT)) α)) : Prog _ Query.Ans α) = closed p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask e k ih => exact e.elim
variable {S} in
theorem real_eq (ψ : β → Vault L kem → Bool) (fin lost) (A : Adversary F S) :
    Game.chance (real F ψ) ((players F S test pass fin lost).run A) =
      (flat F S test pass fun f s => (ψ · s.2) <$> ending F fin lost f s.1).chance A := by
  have e : (real F ψ : Game _ _ β) = Game.on (fun z => z.2.dist) (raise ((fun k => (k.1, Vault.first k.1 k.2)) <$> closed (rings L kem)))
      (fun x v => raise (stores F plain x v)) fun b v => pure (ψ b v) := by
    simp only [Game.on, lower_raise]; rfl
  rw [e, comp_on, flat]
  congr 2
  · simp only [starting, raise_map, second, Hop.via_map, map_then]
    refine congrArg₂ (fun (p : Prog _ Query.Ans _) f => p >>= f) (second_closed _) (funext fun k => ?_)
    have := oracles_kept F ((AfterKeygen.dealing L).via fun z => call (Sum.inl z)) (.first k.1 k.2)
    rw [via_twice, via_twice] at this
    simp only [players, Adaptive.After.staged, serve_map, map_twice]
    erw [this, map_twice]
  · funext f ⟨s, v⟩
    rcases s with _ | ⟨_ | _, g⟩
    any_goals rfl
    erw [oracles_kept F (fin f g) v, map_then]
    rfl

/-! ## The moves of the players -/
variable (G : (z : Query kem.CT) → z.Ans)
theorem moving_early (x a w v) : fixed G (moving F S test pass (.inl (.inl x)) (.inl (a, w), v)) =
    (fixed G ((waiting F x w).serve (direct F) v)).map fun r => (r.1.1, .inl (a, r.1.2), r.2) :=
  (congrArg _ ((congrArg _ (serve_map ..)).trans (map_twice ..))).trans (fixed_map ..)
theorem moving_late (x b g v) : moving F S test pass (.inl (.inl x)) (.inr (b, g), v) =
    (fun r => (r.1.1, .inr (b, r.1.2), r.2)) <$> (playing F test x g).serve (direct F) v :=
  (congrArg _ (serve_map ..)).trans (map_twice ..)
section
variable (g : Players F) (i : Seat L) (r : ℕ) (x : Input' L kem) (u : Seed)
/-- The list of keys and the trace at the start of a step, the code of the step on the string u, and the state after it. -/
def rolled : Roll L kem := g.roll.after g.log.Corrupt (.inr (told x))
def traced : Trace E L := { g.trace with hashed := (told x).toList.map (fun r => .inr (roster (rolled F g x).1 r)) ++ g.trace.hashed }
def coded : Over L kem (((Output ⊕ Reply kem.CT) × Core E L) × Trace E L) := (fed u ((knowing F (rolled F g x).1 (g.core i)).step r x)).serve
  (serving F g.handle i (rolled F g x).1 (g.marks.holds i)) (traced F g x)
def stepped (y : ((Output ⊕ Reply kem.CT) × Core E L) × Trace E L) : Players F := let n := notes g.log.pub.1.pk y.1.1
  { g with
    log := g.log.add (.step i r x y.1.1 n), roll := rolled F g x, core := update g.core i y.1.2
    past := update g.past i ((r, x, u, (rolled F g x).1) :: g.past i), marks := g.marks.after (g.core i) r y.1.1
    record := entries F test g.κ g.core (.step i r x) (some (y.1.1, n)) ++ g.record, trace := y.2 }
theorem playing_step : playing F test (.step i r x) g = if Steps F g.log i r x then .draw (unif Seed) fun u =>
    (fun y => (some (y.1.1, notes g.log.pub.1.pk y.1.1), stepped F test g i r x u y)) <$> coded F g i r x u else pure (none, g) := rfl
theorem moving_step (b v) : moving F S test pass (.inl (.inl (.step i r x))) (.inr (b, g), v) = if Steps F g.log i r x then
    .draw (unif Seed) fun u => (fun y => (some (y.1.1.1, notes g.log.pub.1.pk y.1.1.1), .inr (b, stepped F test g i r x u y.1), y.2)) <$>
      (coded F g i r x u).serve (direct F) v else pure (none, .inr (b, g), v) := by
  rw [moving_late, playing_step]
  split_ifs; swap; · rfl
  exact congrArg (Prog.draw _) (funext fun u => (congrArg _ (serve_map ..)).trans (map_twice ..))
end

/-! ## Values at a fixed table -/
def inner : (y : Empty ⊕ Key × PrfIn kem.CT) → Two Nothing (Cells kem.CT) y | .inl e => e.elim | .inr z => G (.inr z)
theorem eval_direct (x : Door L kem) (v) : Hop.eval G (direct F (.inl x) v) = Hop.eval (inner G) (stores F plain x v) := by
  show Hop.eval G (second (raise _)) = _
  induction stores F plain x v with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask y k ih => rcases y with e | z; exacts [e.elim, ih _]
/-- The parts of the stores' state that only a corruption or the change moves. -/
structure Kept (v v' : Vault L kem) : Prop where (keys : v'.keys = v.keys) (start : v'.start = v.start) (fallen : v'.fallen = v.fallen)
theorem Kept.trans {v v' v'' : Vault L kem} (h : Kept v v') (h' : Kept v' v'') : Kept v v'' :=
  ⟨h'.keys.trans h.keys, h'.start.trans h.start, h'.fallen.trans h.fallen⟩
theorem eval_ask (v : Vault L kem) (k x) : Hop.eval (inner G) (v.ask plain k x) = (G (.inr (k, x)), v.note (.asked k x)) := by
  unfold Vault.ask; cases v.shown k x <;> rfl
variable {s : Seat L} {ek : Seat L → kem.EK}
theorem eval_supply (x) (v : Vault L kem) (h : ∀ d ∉ v.fallen, ek d = v.keys d) : let r := Hop.eval (inner G) (supply plain s ek x v)
    r.1 = Hop.eval G (meets ek (v.ring s).dk x) ∧ Kept v r.2 ∧ r.2.ring = v.ring := by
  rcases x with ⟨u, k, x⟩ | ⟨d, u⟩ | c
  · simp only [supply, Vault.read]
    split
    · split_ifs
      · exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
      · exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
      · rw [eval_map, eval_ask]; exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
    · rw [eval_map, eval_ask]; exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  · refine ⟨congrArg (kem.encaps · u) ?_, ⟨rfl, rfl, rfl⟩, rfl⟩
    split_ifs with m; exacts [rfl, (h d m).symm]
  · exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
theorem eval_needs (p : Prog (Need L kem.CT) Need.Ans α) : ∀ v : Vault L kem, (∀ d ∉ v.fallen, ek d = v.keys d) →
    let r := Hop.eval (inner G) (p.serve (supply plain s ek) v)
    r.1 = Hop.eval G (p.via (meets ek (v.ring s).dk)) ∧ Kept v r.2 ∧ r.2.ring = v.ring := by
  induction p with
  | ret a => exact fun _ _ => ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  | draw q k ih => exact ih _
  | ask x k ih =>
    intro v h
    obtain ⟨a, b, c⟩ := eval_supply G (s := s) x v h
    obtain ⟨a', b', c'⟩ := ih (Hop.eval (inner G) (supply plain s ek x v)).1 _ (by rw [b.fallen, b.keys]; exact h)
    refine (eval_bind (inner G) (supply plain s ek x v) _).symm ▸ ⟨a'.trans ?_, b.trans b', c'.trans c⟩
    rw [c, a]; exact (eval_bind G (meets ek (v.ring s).dk x) fun y => (k y).via (meets ek (v.ring s).dk)).symm
theorem eval_key (x) (v : Vault L kem) (h : ∀ d ∉ v.fallen, ek d = v.keys d) : let r := Hop.eval G (direct F (.inl (.key s ek x)) v)
    let a := Hop.eval G (answers F ek s.2 (.key x) (v.ring s))
    r.1 = a.1 ∧ Kept v r.2 ∧ r.2.ring = update v.ring s a.2 := by
  obtain ⟨a, b, c⟩ := eval_needs G (s := s) (store F s.2 x (v.ring s)) v h
  have after (v' g) : Kept v' (v.after v' s g x) ∧ (v.after v' s g x).ring = update v'.ring s g := by
    unfold Vault.after; dsimp only
    repeat' first | exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩ | split
  rw [eval_direct, stores, eval_map]
  exact ⟨congrArg Prod.fst a, b.trans (after ..).1, (after ..).2.trans (by rw [c, a]; rfl)⟩
theorem eval_asks (p : Prog (Query kem.CT) Query.Ans α) : ∀ v, let r := Hop.eval G ((p.via oracles).serve (direct F) v)
    r.1 = Hop.eval G p ∧ Kept v r.2 ∧ r.2.ring = v.ring := by
  induction p with
  | ret a => exact fun _ => ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  | draw q k ih => exact ih _
  | ask y k ih =>
    intro v
    rcases y with z | z
    · exact ih _ v
    · have e : Hop.eval G (direct F (.inl (.ask z.1 z.2)) v) = _ := (eval_direct ..).trans (eval_ask G v z.1 z.2)
      obtain ⟨a, b, c⟩ := ih (G (.inr z)) (v.note (.asked z.1 z.2))
      refine (eval_bind G (direct F (.inl (.ask z.1 z.2)) v) _).symm ▸ ?_
      rw [e]; exact ⟨a, ⟨b.keys, b.start, b.fallen⟩, c⟩
end Graupel.Reshare.Moves.Outside

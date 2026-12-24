import RobustTables.Proof.Ends.Plan

/-! # The steps on the low game, from their parts -/
noncomputable section
namespace RobustTables.Ends
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open Firm Boards
namespace Join
variable {p : Profile} {X : Firm p}

/-- A bound under each fixed function holds under a random oracle. -/
theorem pr_le {x y : P Prop} (h : ∀ g, under' g x ≤ under' g y) : Pr x ≤ Pr y := by
  simpa using MoulinCores.Profiles.lift_sum (ι := Unit) x (fun _ => y) fun g => by simpa using h g
theorem fixed_pr (g : Bytes → Out) (x : P Prop) : (Env.fixed (R := fun _ => Out) g).Pr x = (under' g x).toReal := by
  rw [Env.Pr, Env.law_fixed]

/-- Tests on the values in a list, in the whole game and in the middle game. -/
def tests (l : List (Named' X)) : X.Player (List (Named' X × Prop)) := l.mapM fun y => (fun t : Prop => (y, t)) <$>
  call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (.inr (.late (.probe y.1 y.2.1 y.2.2.1 y.2.2.2)))
def testsMid (l : List (Named' X)) : X.MidPlayer (List (Named' X × Prop)) := l.mapM fun y => (fun t : Prop => (y, t)) <$>
  call (R := Two (fun _ => Out) (Mid.Reply (X := X))) (.inr (.late (.probe y.1 y.2.1 y.2.2.1 y.2.2.2)))
/-- A host that passes the calls of each step on and keeps its state passes the whole list on. -/
theorem serve_mapM {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {f : α → Prog Q R β} {f' : α → Prog Q' R' β}
    (e : ∀ a s, (f a).serve h s = (·, s) <$> f' a) (l : List α) (s : σ) : (l.mapM f).serve h s = (·, s) <$> l.mapM f' := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, serve_seq, e, bind_map_left, ih, serve_pure, _root_.map_bind, map_pure]
variable (C C' : Finset p.Party)
theorem ahead_tests (ν) (A : X.Player (List (Named' X))) : ahead C C' ν (A >>= tests) = ahead C C' ν A >>= testsMid := by
  simp only [ahead, aside, serve_seq, _root_.map_bind, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [tests, serve_mapM (f' := fun y => (fun t : Prop => (y, t)) <$> mid (.late (.probe y.1 y.2.1 y.2.2.1 y.2.2.2))) fun _ _ => rfl, serve_map,
    serve_mapM (f' := fun y => (fun t : Prop => (y, t)) <$>
      call (R := Two (fun _ => Out) (Mid.Reply (X := X))) (.inr (.late (.probe y.1 y.2.1 y.2.2.1 y.2.2.2)))) fun _ _ => rfl]
  simp only [Functor.map_map, id_map', testsMid]
theorem after_tests (A : X.MidPlayer (List (Named' X))) : after C C' (A >>= testsMid) = probing (after C C' A) := by
  simp only [after, probing, aside, serve_seq, serve_map, _root_.map_bind, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [testsMid, serve_mapM (f' := fun y => (fun t : Prop => (y, t)) <$> low (.probe y.1 y.2.1 y.2.2.1 y.2.2.2)) fun _ _ => rfl, serve_map,
    serve_mapM (f' := fun y => (fun t : Prop => (y, t)) <$>
      lift (V := After.Val) (call (R := Two (fun _ => Out) (Low.Reply (X := X))) (.inr (.probe y.1 y.2.1 y.2.2.1 y.2.2.2)))) fun _ _ => rfl]
  simp only [Functor.map_map, serve_map]
  rw [serve_mapM (f' := fun y => (fun t : Prop => (y, t)) <$>
      call (R := Two (fun _ => Out) (Low.Reply (X := X))) (.inr (.probe y.1 y.2.1 y.2.2.1 y.2.2.2))) fun _ _ => rfl]
  simp only [Functor.map_map, id_map', probes]
theorem calls_tests {A : X.Player (List (Named' X))} {h h' m n : ℕ} (c : A.Calls h h' m) (l : Leaves (·.length ≤ n) A) :
    Player.Calls (A >>= tests) h (h' + n) m := by
  have one {o : Bytes ⊕ X.Move → Bool} {a b k : ℕ} (c : Law.Calls o A a) (e : ∀ v i j y, (o (.inr (.late (.probe v i j y)))).toNat ≤ b) (hk : a + n * b ≤ k) :
      Law.Calls o (A >>= tests) k := by
    refine MoulinCores.costs_iff.1 (Wire.Ends.Tally.bind (b := n * b) (MoulinCores.costs_iff.2 c) l (fun x hx => ?_) hk)
    refine MoulinCores.Costs.le (Wire.Ends.Tally.mapM (a := b) (fun y => MoulinCores.Costs.map ?_) x) (Nat.mul_le_mul_right b hx)
    exact MoulinCores.Costs.call (e ..)
  exact ⟨one c.1 (b := 0) (fun _ _ _ _ => le_rfl) le_rfl, one c.2.1 (b := 1) (fun _ _ _ _ => le_rfl) (by omega), one c.2.2 (b := 0) (fun _ _ _ _ => le_rfl) le_rfl⟩
theorem guessed_eq (key : Key) (Q ν) (A : X.Player (List (Named' X))) : guessed C key C' Q ν A =
    (do let r ← closed ν (played C C' Q key (A >>= tests)); (fun l W V => pure (∃ y ∈ l, Hit C key y W V) : X.Test _) r.1 r.2.2.1.toCore r.2.2.2) := rfl
end Join
open Join

theorem lowerStep_of (a : PartReal) (b : PartExact) (c : PartRelay) (d : PartCounts) (e : StepPads') (f : StepLocks') : LowerStep := by
  intro p X C C' Q ε key A h h' m F calls
  obtain ⟨n, l, r⟩ := d p X C C' Q _ A h h' m calls
  refine ⟨?_, l, r⟩
  have ok := F.ok.profile; have rings := F.ok.rings
  let test : X.Test (Bytes × Sig) := fun y W _ => forged key W.desk.book y
  have s₁ : Pr (lowGame C' key (Wire.move C C' Q key) A test) ≤ Pr (run' (truthful C' (realBoard C C')) (outer (exact C') C C' Q key A test)) :=
    pr_le fun g => (b p X C C' Q ε key g _ A test rings).le.trans (a p X _ C C' Q key g _ A test)
  have s₂ := e p X C C' ε (outer (exact C') C C' Q key A test) ok rings F.sub F.card
  have s₃ := f p X C C' ε (outer (exact C') C C' Q key A test) h' ok rings F.sub F.card (n _ key test)
  have s₄ := pr_le fun g => c p X C C' Q key g A ok F.sub F.card
  exact s₁.trans (s₂.trans (s₃.trans (add_le_add s₄ le_rfl)))

theorem lowShut_of (a : PartReal) (b : PartShut) (d : PartCounts) (e : StepShutFixed) : LowShut := by
  intro p X C C' Q ε ν key A g h h' m F calls
  have s := e p X C C' ε g _ h' F.ok.profile F.ok.rings F.sub F.card
    ((d p X C C' Q _ _ h h' m calls).1 (sampled C' ν) key fun l W V => pure (∃ y ∈ l, Hit C key y W V))
  rw [fixed_pr, fixed_pr, b, ENNReal.toReal_zero, zero_add] at s
  rw [fixed_pr, ← moveBy_sampled]
  exact (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (a p X _ C C' Q key g _ _ _)).trans s

theorem keysShut_of (a : AheadStep) (b : AfterStep) (c : LowShut) : KeysShut := by
  intro p X C C' Q ε ν key A H h h' m n F calls few
  obtain ⟨a₁, a₂⟩ := a p X C C' Q ε ν key _ (A >>= tests) (fun l W V => pure (∃ y ∈ l, Hit C key y W V)) (Env.fixed H) h (h' + n) m F
    (calls_tests calls few)
  obtain ⟨b₁, b₂⟩ := b p X C C' Q ε ν key _ _ (fun l W V => pure (∃ y ∈ l, Hit C key y W V)) (Env.fixed H) h (h' + n) m F a₂
  rw [ahead_tests, after_tests] at b₁ b₂
  rw [ahead_tests] at a₁
  have c₁ := c p X C C' Q ε ν key _ H _ _ _ F b₂
  rw [guessed_eq]
  refine a₁.trans ((add_le_add (b₁.trans c₁) le_rfl).trans (le_of_eq ?_))
  push_cast; ring

end RobustTables.Ends

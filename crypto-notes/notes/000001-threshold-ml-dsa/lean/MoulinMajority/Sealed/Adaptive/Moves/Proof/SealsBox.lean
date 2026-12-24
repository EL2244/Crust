import MoulinMajority.Sealed.Adaptive.Moves.Proof.SealsHosts
/-! # The layer that draws tags, under the box that sets values anew, as one run on tables -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β : Type} {W : Gear G}

/-- The cells of the layer and the points of the box. -/
abbrev Joint (G : Setup) : Spots G ⊕ Pt G → Type := Two (Below G) fun _ => Stream
def jointLaw (G : Setup) : (z : Spots G ⊕ Pt G) → PMF (Joint G z) := laws (belowLaw G) fun _ => unif Stream
abbrev High (G : Setup) := Prog (Spots G ⊕ Pt G) (Joint G)
/-- The number of sets so far, and the values written. -/
abbrev Written (G : Setup) := ℕ × (Pt G → Option Stream)
variable (new : Bool) (m : ℕ) (ε : ℝ)
def boxHost : (x : Boxed G) → Written G → Prog (Pt G) (fun _ => Stream) (x.Reply Stream × Written G)
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw p fun z => .draw (unif (Fin z.1.length → Stream)) fun y => .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
abbrev underBox := Hop.under (Below G) (boxHost (G := G) new m ε)
/-- The host of the joint run. -/
abbrev jointHost (W : Gear G) := Law.nest (redrawing W) (underBox new m ε)
theorem redraw_eq (B : Caller (Svc.Ans (G := G))) : (Redraw.game Stream new m ε).chance ((toRedraw W).run B) =
    (lazy (jointLaw G) (.draw (unif (Keys G)) fun K => (Prog.draw (unif (Party G → Dig)) fun x =>
      (B ()).serve (jointHost new m ε W) ((start K x, fun _ => none), 0, fun _ => none)) >>= fun r => pure (won r.1 r.2.1.1)) (fun _ => none) true).toReal := by
  have e : Redraw.game (X := Pt G) (S := Party G → Mark) Stream new m ε =
      box (V := fun _ : Pt G => Stream) (fun _ => unif Stream) ((0, fun _ => none) : Written G) (boxHost new m ε) fun _ => True := by
    unfold Redraw.game; congr 1; funext x s; cases x <;> rfl
  rw [e, Hop.box, comp_on, chance_on]; simp only [decide_true, Bool.and_true]; rfl
variable {new m ε} (t : Written G)
/-- A point gives its written value, or else that of the table. -/
def spotUp (w : Pt G → Option Stream) (x : Pt G) : High G Stream := (w x).elim (.ask (.inr x) .ret) pure
theorem serve_spot (x : Pt G) : (atPt x).serve (underBox new m ε) t = (·, t) <$> spotUp t.2 x := by
  show second (boxHost new m ε (.ask x) t) >>= _ = _
  simp only [boxHost, spotUp]; cases t.2 x <;> rfl
theorem serve_set (p : PMF (List (Pt G) × (Party G → Mark))) :
    (Prog.ask (Sum.inl (Redraw.Call.set p)) .ret : Code G _).serve (underBox new m ε) t =
    if t.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw p fun z => .draw (unif (Fin z.1.length → Stream)) fun y => .ret (some z, t.1 + 1, if new then Redraw.write t.2 z.1 y else t.2)
    else .ret (none, t) := by
  show second (boxHost new m ε (.set p) t) >>= _ = _
  simp only [boxHost]; split_ifs <;> rfl
def pickUp (d : Picks G) (w : Pt G → Option Stream) : (z : Spots G) → High G (Below G z)
  | .inl (.inr (.mark o l a b n v)) => (d ((o, n), l, a, b, v)).elim (.ask (.inl (tagCell o l a b n v)) .ret) pure
  | .inl (.inl (.base (.cover l y v i))) => spotUp w (.cover l y v i)
  | .inl (.inl (.base (.markHash v j i y))) => head <$> spotUp w (.hash v j i y)
  | z => .ask (.inl z) .ret
def lifted (d : Picks G) (w : Pt G → Option Stream) (p : Low G α) : High G α := p.via (pickUp d w)
theorem pickUp_plain (d : Picks G) (w) {z : Spots G} (h : Plain z) : pickUp d w z = .ask (.inl z) .ret := by
  rcases z with (c | c) | z
  · cases c with
    | base x => cases x <;> first | rfl | cases h
    | _ => rfl
  · cases c <;> first | rfl | cases h
  · rfl
theorem serve_pick (d : Picks G) (z : Spots G) : (pick d z).serve (underBox new m ε) t = (·, t) <$> pickUp d t.2 z := by
  rcases spots_cases z with h | ⟨o, l, a, b, n, v, rfl⟩ | ⟨l, y, v, i, rfl⟩ | ⟨v, j, i, y, rfl⟩ | ⟨l, v, i, rfl⟩ | ⟨v, j, i, rfl⟩
  · rw [pick_plain d h, pickUp_plain d _ h]; rfl
  · simp only [pick, pickUp]; cases d ((o, n), l, a, b, v) <;> rfl
  · exact serve_spot ..
  · simp only [pick, pickUp, serve_map', serve_spot, Functor.map_map]
  all_goals rfl
theorem serve_low (d : Picks G) (p : Low G α) : (low d p).serve (underBox new m ε) t = (·, t) <$> lifted d t.2 p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih =>
    show (pick d z >>= fun y => low d (k y)).serve _ t = _ <$> (pickUp d t.2 z >>= fun y => lifted d t.2 (k y))
    rw [serve_bind', serve_pick, bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
/-- The expected tags at a close, with the state of the box after it. -/
def dueUp (new : Bool) (m : ℕ) (ε : ℝ) (W : Gear G) (s : Mid G) (d : Picks G) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G))
    (t : Written G) : High G ((List Mark × Picks G) × Written G) :=
  let ns := news s l v S i κ
  if s.Gave l v i ∨ ns = [] then (fun y => ((y, d), t)) <$> (others S i).mapM fun j => lifted d t.2 (tagOf W s.toChest i κ l j false v) else do
    let olds ← (others S i).mapM fun j => if j ∈ ns then pure 0 else lifted d t.2 (tagOf W s.toChest i κ l j false v)
    if t.1 < m ∧ ∀ x, (((unif (Party G → Mark)).map fun a => (points κ.new l v i (others S i) ns olds a, a)).map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw ((unif (Party G → Mark)).map fun a => (points κ.new l v i (others S i) ns olds a, a)) fun z => .draw (unif (Fin z.1.length → Stream)) fun y =>
        .ret ((dueOf (others S i) ns olds z.2, drawnBy d l v i κ ns z.2), t.1 + 1, if new then Redraw.write t.2 z.1 y else t.2)
    else .draw (unif (Party G → Mark)) fun a => .ret ((dueOf (others S i) ns olds a, drawnBy d l v i κ ns a), t)
theorem serve_due (s : Mid G) (d : Picks G) (i κ l v S) : (dueAt W s d i κ l v S).serve (underBox new m ε) t = dueUp new m ε W s d i κ l v S t := by
  unfold dueAt dueUp; dsimp only
  by_cases c : s.Gave l v i ∨ news s l v S i κ = []
  · rw [if_pos c, if_pos c, serve_map', serve_mapM _ t (fun j => serve_low t d _), Functor.map_map]
  · rw [if_neg c, if_neg c, serve_bind', serve_mapM _ t (g := fun j => if j ∈ news s l v S i κ then pure 0 else lifted d t.2 (tagOf W s.toChest i κ l j false v))
      (fun j => by split_ifs; exacts [rfl, serve_low ..]), bind_map_left]
    refine congrArg _ (funext fun olds => ?_)
    rw [serve_bind', serve_set]; split_ifs <;> rfl
def closeUp (new : Bool) (m : ℕ) (ε : ℝ) (W : Gear G) (s : Mid G) (d : Picks G) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G))
    (last : Bool) (msg : Bytes) (t : Written G) : High G (Closed × (Mid G × Picks G) × Written G) :=
  ((others S i).mapM fun j => lifted d t.2 (tagOf W s.toChest i κ l j true v)) >>= fun give => dueUp new m ε W s d i κ l v S t >>= fun due =>
  (if last then ((others S i).zip due.1.1).mapM fun y => head <$> spotUp due.2.2 (.hash v (number κ.new y.1) (number κ.new i) y.2) else pure []) >>= fun hashes =>
  spotUp due.2.2 (.cover l (total due.1.1) v (number κ.new i)) >>= fun pad =>
  pure ((give, hashes, under pad (List.replicate 48 0 ++ msg)), (if s.Gave l v i then s else formedBy s l v S i κ [], due.1.2), due.2)
theorem joint_other {x : Svc G} (h : isClose x = false) (s : Mid G) (d : Picks G) :
    jointHost new m ε W x ((s, d), t) = (fun r => (r.1, (r.2, d), t)) <$> lifted d t.2 (mid W true true false x s) := by
  simp only [Law.nest, redrawing_other h, serve_map', serve_low, Functor.map_map]
theorem joint_close (i κ l v S last msg) (s : Mid G) (d : Picks G) : jointHost new m ε W (.wish i (.old κ (.close l v S last msg))) ((s, d), t) =
    if i ∈ gone s ∨ ¬ Fine s l v S i κ then pure (([], [], []), (s, d), t) else closeUp new m ε W s d i κ l v S last msg t := by
  simp only [Law.nest, redrawing]
  split_ifs
  · rfl
  unfold closeAt closeUp
  rw [serve_bind', serve_mapM _ t (fun j => serve_low t d _), bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun give => ?_)
  rw [serve_bind', serve_due, _root_.map_bind]
  refine congrArg _ (funext fun due => ?_)
  have e (y : Party G × Mark) : (head <$> atPt (.hash v (number κ.new y.1) (number κ.new i) y.2)).serve (underBox new m ε) due.2 = (·, due.2) <$> (head <$> spotUp due.2.2 (.hash v (number κ.new y.1) (number κ.new i) y.2)) := by
    simp only [serve_map', serve_spot, Functor.map_map]
  cases last
  · simp only [Bool.false_eq_true, if_false, pure_bind, serve_bind', serve_spot, bind_map_left, _root_.map_bind]; rfl
  · simp only [if_true, serve_bind', serve_mapM _ due.2 e, serve_spot, bind_map_left, _root_.map_bind]; rfl
theorem lifted_map (d : Picks G) (w) (f : α → β) (p : Low G α) : lifted d w (f <$> p) = f <$> lifted d w p := Hop.via_map ..
theorem lifted_mapM {A : Type} (d : Picks G) (w) (f : A → Low G α) (q : List A) : lifted d w (q.mapM f) = q.mapM fun a => lifted d w (f a) := by
  induction q with
  | nil => rfl
  | cons a q ih => rw [List.mapM_cons, List.mapM_cons, ← ih]; simp only [lifted, Hop.via_bind]; rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seal

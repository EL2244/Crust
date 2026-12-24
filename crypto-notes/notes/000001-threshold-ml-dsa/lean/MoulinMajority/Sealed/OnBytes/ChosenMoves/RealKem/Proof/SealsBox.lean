import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SealsHosts
/-! # The layer that draws tags, under the box that sets values anew, as one run on tables -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Seal.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Sealed.OnBytes.Seal
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β : Type}

abbrev Joint (G : Setup) : Spots G ⊕ Pt G → Type := Two (Below G) fun _ => Stream
def jointLaw (G : Setup) : (z : Spots G ⊕ Pt G) → PMF (Joint G z) := laws (RealKem.belowLaw G) fun _ => unif Stream
abbrev High (G : Setup) := Prog (Spots G ⊕ Pt G) (Joint G)
def lifted (p : Low G α) : High G α := p.via fun z => .ask (.inl z) .ret
abbrev Written (G : Setup) := ℕ × (Pt G → Option Stream)
variable (new : Bool) (m : ℕ) (ε : ℝ)
def boxHost : (x : Boxed G) → Written G → Prog (Pt G) (fun _ => Stream) (x.Reply Stream × Written G)
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw p fun z => .draw (unif (Fin z.1.length → Stream)) fun y => .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
abbrev underBox := Hop.under (Below G) (boxHost (G := G) new m ε)
abbrev jointHost := Law.nest (redrawing (G := G)) (underBox new m ε)
theorem redraw_eq (B : Caller (Svc.Ans (G := G))) : (Redraw.game Stream new m ε).chance ((toRedraw G).run B) =
    (lazy (jointLaw G) (.draw (unif (Keys G)) fun K => (B ()).serve (jointHost new m ε) (({ keys := K, learnt := RealKem.known G }, fun _ => none), 0, fun _ => none) >>=
      fun r => pure (r.1 && decide r.2.1.1.Apart)) (fun _ => none) true).toReal := by
  have e : Redraw.game (X := Pt G) (S := Party G → Mark) Stream new m ε =
      box (V := fun _ : Pt G => Stream) (fun _ => unif Stream) ((0, fun _ => none) : Written G) (boxHost new m ε) fun _ => True := by
    unfold Redraw.game; congr 1; funext x s; cases x <;> rfl
  rw [e, Hop.box, comp_on, chance_on]; simp only [decide_true, Bool.and_true]; rfl
theorem on_eq {σ : Type} (h : (x : Svc G) → σ → Low G (x.Ans × σ)) (f : Keys G → σ) (l : Bool → σ → Bool) (B : Caller (Svc.Ans (G := G))) :
    (Game.on (RealKem.belowLaw G) (.draw (unif (Keys G)) fun K => .ret ((), f K)) h fun b s => pure (l b s)).chance B =
    (lazy (RealKem.belowLaw G) (.draw (unif (Keys G)) fun K => (B ()).serve h (f K) >>= fun r => pure (l r.1 r.2)) (fun _ => none) true).toReal := by
  rw [chance_on]; rfl
variable {new m ε} (t : Written G)
theorem serve_low (p : Low G α) : (low p).serve (underBox new m ε) t = (·, t) <$> lifted p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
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
def markUp (s : Mid G) (d : Drawn G) (i : Party G) (κ : Ring G) (l : Label) (j : Party G) (out : Bool) (v : Dig) : High G Mark :=
  (if j ∈ G.corrupt then none else d ((κ j, nums (κ j) κ.new (ends i j out).1 (ends i j out).2), l, (ends i j out).1, (ends i j out).2, v)).elim (lifted (s.mark i κ l j out v)) pure
theorem serve_mark (s : Mid G) (d : Drawn G) (i κ l j out v) :
    (markAt s d i κ l j out v).serve (underBox new m ε) t = (·, t) <$> markUp s d i κ l j out v := by
  unfold markAt markUp
  generalize (if j ∈ G.corrupt then none else d ((κ j, nums (κ j) κ.new (ends i j out).1 (ends i j out).2), l, (ends i j out).1, (ends i j out).2, v)) = o
  cases o
  exacts [serve_low t _, rfl]
def askUp (w : Pt G → Option Stream) : (x : Spot G) → High G x.Ans
  | .cover l y v i => spotUp w (.cover l y v i)
  | .markHash v j i y => Seal.head <$> spotUp w (.hash v j i y)
  | x => lifted (look (.base x))
theorem serve_ask (x : Spot G) : (askAt x).serve (underBox new m ε) t = (·, t) <$> askUp t.2 x := by
  cases x with
  | cover => exact serve_spot ..
  | markHash => simp only [askAt, askUp, serve_map', serve_spot, Functor.map_map]
  | _ => exact serve_low ..
def dueUp (new : Bool) (m : ℕ) (ε : ℝ) (s : Mid G) (d : Drawn G) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) (t : Written G) :
    High G ((List Mark × Drawn G) × Written G) :=
  let ns := news s l v S i κ
  if s.Gave l v i ∨ ns = [] then (fun y => ((y, d), t)) <$> (others S i).mapM fun j => markUp s d i κ l j false v else do
    let olds ← (others S i).mapM fun j => if j ∈ ns then pure 0 else markUp s d i κ l j false v
    if t.1 < m ∧ ∀ x, (((unif (Party G → Mark)).map fun a => (points κ.new l v i (others S i) ns olds a, a)).map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw ((unif (Party G → Mark)).map fun a => (points κ.new l v i (others S i) ns olds a, a)) fun z => .draw (unif (Fin z.1.length → Stream)) fun y =>
        .ret ((dueOf (others S i) ns olds z.2, drawnBy d l v i κ ns z.2), t.1 + 1, if new then Redraw.write t.2 z.1 y else t.2)
    else .draw (unif (Party G → Mark)) fun a => .ret ((dueOf (others S i) ns olds a, drawnBy d l v i κ ns a), t)
theorem serve_due (s : Mid G) (d : Drawn G) (i κ l v S) : (dueAt s d i κ l v S).serve (underBox new m ε) t = dueUp new m ε s d i κ l v S t := by
  unfold dueAt dueUp; dsimp only
  by_cases c : s.Gave l v i ∨ news s l v S i κ = []
  · rw [if_pos c, if_pos c, serve_map', serve_mapM _ t (fun j => serve_mark t s d i κ l j false v), Functor.map_map]
  · rw [if_neg c, if_neg c, serve_bind', serve_mapM _ t (g := fun j => if j ∈ news s l v S i κ then pure 0 else markUp s d i κ l j false v)
      (fun j => by split_ifs; exacts [rfl, serve_mark ..]), bind_map_left]
    refine congrArg _ (funext fun olds => ?_)
    rw [serve_bind', serve_set]; split_ifs <;> rfl
def closeUp (new : Bool) (m : ℕ) (ε : ℝ) (s : Mid G) (d : Drawn G) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool)
    (msg : Bytes) (t : Written G) : High G (Closed × (Mid G × Drawn G) × Written G) :=
  ((others S i).mapM fun j => markUp s d i κ l j true v) >>= fun give => dueUp new m ε s d i κ l v S t >>= fun due =>
  (if last then ((others S i).zip due.1.1).mapM fun y => Seal.head <$> spotUp due.2.2 (.hash v (number κ.new y.1) (number κ.new i) y.2) else pure []) >>= fun hashes =>
  spotUp due.2.2 (.cover l (total due.1.1) v (number κ.new i)) >>= fun pad =>
  pure ((give, hashes, under pad (List.replicate 48 0 ++ msg)), (if s.Gave l v i then s else formedBy s l v S i κ [], due.1.2), due.2)
theorem joint_flat {x : Svc G} (h : flat x) (s : Mid G) (d : Drawn G) :
    jointHost new m ε x ((s, d), t) = (fun r => (r.1, (r.2, d), t)) <$> lifted (mid true true false x s) := by
  simp only [Law.nest, flat_redrawing h, serve_map', serve_low, Functor.map_map]
theorem joint_ask (x : Spot G) (s : Mid G × Drawn G) : jointHost new m ε (.ask x) (s, t) = (·, s, t) <$> askUp t.2 x := by
  simp only [Law.nest, redrawing, serve_map', serve_ask, Functor.map_map]
theorem joint_pub (i : Party G) (κ) (x : Point G) (s : Mid G × Drawn G) :
    jointHost new m ε (.wish i (.old κ (.pub x))) (s, t) = (unspot i κ x ·, s, t) <$> askUp t.2 (spot i κ x) := by
  simp only [Law.nest, redrawing, serve_map', serve_ask, Functor.map_map]
theorem joint_close (i κ l v S last msg) (s : Mid G) (d : Drawn G) : jointHost new m ε (.wish i (.old κ (.close l v S last msg))) ((s, d), t) =
    if ¬ s.Agrees l v S i κ then pure (([], [], []), (s, d), t) else closeUp new m ε s d i κ l v S last msg t := by
  simp only [Law.nest, redrawing]
  split_ifs
  swap; · rfl
  unfold closeAt closeUp
  rw [serve_bind', serve_mapM _ t (fun j => serve_mark t s d i κ l j true v), bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun give => ?_)
  rw [serve_bind', serve_due, _root_.map_bind]
  refine congrArg _ (funext fun due => ?_)
  have e (y : Party G × Mark) : (Seal.head <$> atPt (.hash v (number κ.new y.1) (number κ.new i) y.2)).serve (underBox new m ε) due.2 = (·, due.2) <$> (Seal.head <$> spotUp due.2.2 (.hash v (number κ.new y.1) (number κ.new i) y.2)) := by
    simp only [serve_map', serve_spot, Functor.map_map]
  cases last
  · simp only [Bool.false_eq_true, if_false, pure_bind, serve_bind', serve_spot, bind_map_left, _root_.map_bind]; rfl
  · simp only [if_true, serve_bind', serve_mapM _ due.2 e, serve_spot, bind_map_left, _root_.map_bind]; rfl
theorem joint_due (i κ v S y) (s : Mid G) (d : Drawn G) : jointHost new m ε (.wish i (.old κ (.due v S y))) ((s, d), t) =
    if s.formed.lookup (.view, v, i) ≠ some (S, κ) then pure (false, (s, d), t) else
      (fun l => (decide (y = total l), (s, d), t)) <$> (others S i).mapM fun j => markUp s d i κ .view j false v := by
  simp only [Law.nest, redrawing]
  split_ifs
  · rfl
  · rw [serve_map', serve_mapM _ t (fun j => serve_mark t s d i κ .view j false v)]; simp only [Functor.map_map]
theorem joint_expects (i κ v j y) (s : Mid G) (d : Drawn G) : jointHost new m ε (.wish i (.old κ (.expects v j y))) ((s, d), t) =
    if ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.1.erase i ∧ S.2 = κ) then pure (false, (s, d), t) else
      (fun w => (decide (y = w), (s, d), t)) <$> markUp s d i κ .view j false v := by
  simp only [Law.nest, redrawing]
  split_ifs
  · simp only [serve_map', serve_mark, Functor.map_map]
  · rfl
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Seal.Wider

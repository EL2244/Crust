import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SealsHosts
import Common.Hops.Proof.On
/-! # The layer that draws tags, under the box that sets values anew, as one run on tables -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β : Type}

/-- The cells of the layer and the points of the box. -/
abbrev Joint (G : Setup) : (Cell G ⊕ Ora) ⊕ Pt G → Type := Two (Below G) fun _ => Stream
def jointLaw (G : Setup) : (z : (Cell G ⊕ Ora) ⊕ Pt G) → PMF (Joint G z) := laws (belowLaw G) fun _ => unif Stream
abbrev High (G : Setup) := Prog ((Cell G ⊕ Ora) ⊕ Pt G) (Joint G)
/-- The number of sets so far, and the values written. -/
abbrev Written (G : Setup) := ℕ × (Pt G → Option Stream)
def lifted (p : Low G α) : High G α := p.via fun z => .ask (.inl z) .ret
variable (new : Bool) (m : ℕ) (ε : ℝ)
def boxHost : (x : Boxed G) → Written G → Prog (Pt G) (fun _ => Stream) (x.Reply Stream × Written G)
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw p fun z => .draw (unif (Fin z.1.length → Stream)) fun y => .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
abbrev underBox := Hop.under (Below G) (boxHost (G := G) new m ε)
/-- The host of the joint run. -/
abbrev jointHost := Law.nest (redrawing (G := G)) (underBox new m ε)
theorem redraw_eq (B : Caller (Svc.Ans (G := G))) : (Redraw.game Stream new m ε).chance ((toRedraw G).run B) =
    (lazy (jointLaw G) (.draw (unif (Keys G)) fun K => (B ()).serve (jointHost new m ε) (({ vault := { keys := K } }, fun _ => none), 0, fun _ => none) >>=
      fun r => pure (r.1 && decide r.2.1.1.Apart)) (fun _ => none) true).toReal := by
  have e : Redraw.game (X := Pt G) (S := Party G → Mark) Stream new m ε =
      box (V := fun _ : Pt G => Stream) (fun _ => unif Stream) ((0, fun _ => none) : Written G) (boxHost new m ε) fun _ => True := by
    unfold Redraw.game; congr 1; funext x s; cases x <;> rfl
  rw [e, Hop.box, comp_on, chance_on]; simp only [decide_true, Bool.and_true]; rfl
/-- A game over the service as such a run. -/
theorem on_eq {σ : Type} (h : (x : Svc G) → σ → Low G (x.Ans × σ)) (f : Keys G → σ) (l : Bool → σ → Bool) (B : Caller (Svc.Ans (G := G))) :
    (Game.on (belowLaw G) (.draw (unif (Keys G)) fun K => .ret ((), f K)) h fun b s => pure (l b s)).chance B =
    (lazy (belowLaw G) (.draw (unif (Keys G)) fun K => (B ()).serve h (f K) >>= fun r => pure (l r.1 r.2)) (fun _ => none) true).toReal := by
  rw [chance_on]; rfl
variable {new m ε} (t : Written G)
theorem serve_low (p : Low G α) : (low p).serve (underBox new m ε) t = (·, t) <$> lifted p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
/-- A point gives its written value, or else that of the table. -/
def spotUp (w : Pt G → Option Stream) (x : Pt G) : High G Stream := (w x).elim (.ask (.inr x) .ret) pure
theorem serve_spot (x : Pt G) : (spot x).serve (underBox new m ε) t = (·, t) <$> spotUp t.2 x := by
  show second (boxHost new m ε (.ask x) t) >>= _ = _
  simp only [boxHost, spotUp]; cases t.2 x <;> rfl
theorem serve_set (p : PMF (List (Pt G) × (Party G → Mark))) :
    (Prog.ask (Sum.inl (Redraw.Call.set p)) .ret : Code G _).serve (underBox new m ε) t =
    if t.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw p fun z => .draw (unif (Fin z.1.length → Stream)) fun y => .ret (some z, t.1 + 1, if new then Redraw.write t.2 z.1 y else t.2)
    else .ret (none, t) := by
  show second (boxHost new m ε (.set p) t) >>= _ = _
  simp only [boxHost]; split_ifs <;> rfl
def markUp (s : Mid G) (d : Picks G) (l : Label) (j i : Party G) (v : Dig) : High G Mark := (d (l, j, i, v)).elim (lifted (s.mark l j i v)) pure
theorem serve_mark (s : Mid G) (d : Picks G) (l j i v) : (markAt s d l j i v).serve (underBox new m ε) t = (·, t) <$> markUp s d l j i v := by
  unfold markAt markUp
  cases d (l, j, i, v)
  exacts [serve_low t _, rfl]
theorem serve_map' {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := serve_bind' ..
def cellUp (s : Mid G) (d : Picks G) : (c : Cell G) → High G c.Ans
  | .mark l j i v => markUp s d l j i v
  | c => lifted (look c)
theorem cellUp_plain {s : Mid G} {d c} (h : Plain (.inl c)) : cellUp s d c = lifted (look c) := by cases c <;> first | rfl | cases h
def restUp (w : Pt G → Option Stream) : (x : Point G) → High G x.Ans
  | .cover l y v i => spotUp w (.cover l y v i)
  | .markHash v j i y => head <$> spotUp w (.hash v j i y)
  | x => lifted (look (.base x))
def askUp (s : Mid G) (d : Picks G) (w : Pt G → Option Stream) : (x : Point G) → High G x.Ans := s.vault.ask (cellUp s d) (restUp w)
theorem serve_ask (s : Mid G) (d : Picks G) (x : Point G) : (askAt s d x).serve (underBox new m ε) t = (·, t) <$> askUp s d t.2 x := by
  unfold askAt askUp
  refine ask_rel (Code G) (High G) s (fun _ p p' => p.serve (underBox new m ε) t = (·, t) <$> p') x (fun c h => ?_) (fun l a b v _ => ?_) ?_
  · rw [cellAt_plain h, cellUp_plain h]; exact serve_low ..
  · exact serve_mark t s d l a b v
  cases x with
  | cover => exact serve_spot ..
  | markHash => simp only [restAt, restUp, serve_map', serve_spot, Functor.map_map]
  | _ => exact serve_low ..
/-- The expected tags at a close, with the state of the box after it. -/
def dueUp (new : Bool) (m : ℕ) (ε : ℝ) (s : Mid G) (d : Picks G) (i : Party G) (l : Label) (v : Dig) (S : Finset (Party G)) (t : Written G) :
    High G ((List Mark × Picks G) × Written G) :=
  let ns := news s l v S i
  if s.Gave l v i ∨ ns = [] then (fun y => ((y, d), t)) <$> (others S i).mapM fun j => markUp s d l j i v else do
    let olds ← (others S i).mapM fun j => if j ∈ ns then pure 0 else markUp s d l j i v
    if t.1 < m ∧ ∀ x, (((unif (Party G → Mark)).map fun a => (points l v i (others S i) ns olds a, a)).map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw ((unif (Party G → Mark)).map fun a => (points l v i (others S i) ns olds a, a)) fun z => .draw (unif (Fin z.1.length → Stream)) fun y =>
        .ret ((dueOf (others S i) ns olds z.2, drawnBy d l v i ns z.2), t.1 + 1, if new then Redraw.write t.2 z.1 y else t.2)
    else .draw (unif (Party G → Mark)) fun a => .ret ((dueOf (others S i) ns olds a, drawnBy d l v i ns a), t)
theorem serve_due (s : Mid G) (d : Picks G) (i l v S) : (dueAt s d i l v S).serve (underBox new m ε) t = dueUp new m ε s d i l v S t := by
  unfold dueAt dueUp; dsimp only
  by_cases c : s.Gave l v i ∨ news s l v S i = []
  · rw [if_pos c, if_pos c, serve_map', serve_mapM _ t (fun j => serve_mark t s d l j i v), Functor.map_map]
  · rw [if_neg c, if_neg c, serve_bind', serve_mapM _ t (g := fun j => if j ∈ news s l v S i then pure 0 else markUp s d l j i v)
      (fun j => by split_ifs; exacts [rfl, serve_mark ..]), bind_map_left]
    refine congrArg _ (funext fun olds => ?_)
    rw [serve_bind', serve_set]; split_ifs <;> rfl
def closeUp (new : Bool) (m : ℕ) (ε : ℝ) (s : Mid G) (d : Picks G) (i : Party G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (msg : Bytes)
    (t : Written G) : High G (Closed × (Mid G × Picks G) × Written G) :=
  ((others S i).mapM fun j => markUp s d l i j v) >>= fun give => dueUp new m ε s d i l v S t >>= fun due =>
  (if last then ((others S i).zip due.1.1).mapM fun y => head <$> spotUp due.2.2 (.hash v y.1 i y.2) else pure []) >>= fun hashes =>
  spotUp due.2.2 (.cover l (total due.1.1) v i) >>= fun pad =>
  pure ((give, hashes, under pad (List.replicate 48 0 ++ msg)), (if s.Gave l v i then s else formedBy s l v S i [], due.1.2), due.2)
/-- The joint host, call by call. -/
theorem joint_flat {x : Svc G} (h : flat x) (s : Mid G) (d : Picks G) :
    jointHost new m ε x ((s, d), t) = (fun r => (r.1, (r.2, d), t)) <$> lifted (mid true false x s) := by
  simp only [Law.nest, flat_redrawing h, serve_map', serve_low, Functor.map_map]
theorem joint_ask (x : Point G) (s : Mid G) (d : Picks G) : jointHost new m ε (.ask x) ((s, d), t) = (·, (s, d), t) <$> askUp s d t.2 x := by
  simp only [Law.nest, redrawing, serve_map', serve_ask, Functor.map_map]
theorem joint_pub (i : Party G) (x : Point G) (s : Mid G) (d : Picks G) : jointHost new m ε (.want i (.pub x)) ((s, d), t) =
    if i ∈ gone s then pure ((Want.pub x).junk, (s, d), t) else (·, (s, d), t) <$> askUp s d t.2 x := by
  simp only [Law.nest, redrawing]
  split_ifs
  · rfl
  · simp only [serve_map', serve_ask, Functor.map_map]
theorem joint_close (i l v S last msg) (s : Mid G) (d : Picks G) : jointHost new m ε (.want i (.close l v S last msg)) ((s, d), t) =
    if i ∈ gone s ∨ ¬ s.Agrees l v S then pure (([], [], []), (s, d), t) else closeUp new m ε s d i l v S last msg t := by
  simp only [Law.nest, redrawing]
  split_ifs
  · rfl
  unfold closeAt closeUp
  rw [serve_bind', serve_mapM _ t (fun j => serve_mark t s d l i j v), bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun give => ?_)
  rw [serve_bind', serve_due, _root_.map_bind]
  refine congrArg _ (funext fun due => ?_)
  have e (y : Party G × Mark) : (head <$> spot (.hash v y.1 i y.2)).serve (underBox new m ε) due.2 = (·, due.2) <$> (head <$> spotUp due.2.2 (.hash v y.1 i y.2)) := by
    simp only [serve_map', serve_spot, Functor.map_map]
  cases last
  · simp only [Bool.false_eq_true, if_false, pure_bind, serve_bind', serve_spot, bind_map_left, _root_.map_bind]; rfl
  · simp only [if_true, serve_bind', serve_mapM _ due.2 e, serve_spot, bind_map_left, _root_.map_bind]; rfl
theorem joint_due (i v S y) (s : Mid G) (d : Picks G) : jointHost new m ε (.want i (.due v S y)) ((s, d), t) =
    if i ∈ gone s ∨ s.formed.lookup (.view, v, i) ≠ some S then pure (false, (s, d), t) else
      (fun l => (decide (y = total l), (s, d), t)) <$> (others S i).mapM fun j => markUp s d .view j i v := by
  simp only [Law.nest, redrawing]
  split_ifs
  · rfl
  · rw [serve_map', serve_mapM _ t (fun j => serve_mark t s d .view j i v)]; simp only [Functor.map_map]
theorem joint_expects (i v j y) (s : Mid G) (d : Picks G) : jointHost new m ε (.want i (.expects v j y)) ((s, d), t) =
    if i ∈ gone s ∨ ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.erase i) then pure (false, (s, d), t) else
      (fun w => (decide (y = w), (s, d), t)) <$> markUp s d .view j i v := by
  simp only [Law.nest, redrawing]
  split_ifs
  · rfl
  · simp only [serve_map', serve_mark, Functor.map_map]

/-! ## Programs on plain cells -/
theorem Sim.draw {Z Z' α' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {T T' P} (q : PMF β)
    {k : β → Prog Z V α} {k' : β → Prog Z' V' α'} (h : ∀ b ∈ q.support, Sim ν ν' (k b) T (k' b) T' P) : Sim ν ν' (.draw q k) T (.draw q k') T' P :=
  fun W W' w => (lazy_drawn q (fun b => k b >>= W) T).trans_le
    (le_of_le_of_eq (avg_le_avg fun b m => h b m W W' w) (lazy_drawn q (fun b => k' b >>= W') T').symm)
theorem plain_up {I : Tab (Below G) → Tab (Joint G) → Prop} (same : ∀ T T' z, I T T' → Plain z → T z = T' (.inl z))
    (keep : ∀ T T' z v, I T T' → Plain z → I (put T z v) (put T' (.inl z) v)) {p : Low G α} (h : Only Plain p) :
    ∀ T T', I T T' → Sim (belowLaw G) (jointLaw G) p T (lifted p) T' fun a T a' T' => a = a' ∧ I T T' := by
  induction p with
  | ret a => exact fun T T' i => .pure ⟨rfl, i⟩
  | draw q k ih => exact fun T T' i => .draw q fun b _ => ih b (h b) T T' i
  | ask z k ih =>
    exact fun T T' i => Sim.ask (ν := belowLaw G) (ν' := jointLaw G) (z := z) (z' := Sum.inl z) (fun y => y) (PMF.map_id _) (Option.map_id'.trans (same T T' z i h.1))
      fun y => ih y (h.2 y) _ _ (keep T T' z y i h.1)
theorem plain_down {I : Tab (Joint G) → Tab (Below G) → Prop} (same : ∀ T T' z, I T T' → Plain z → T (.inl z) = T' z)
    (keep : ∀ T T' z v, I T T' → Plain z → I (put T (.inl z) v) (put T' z v)) {p : Low G α} (h : Only Plain p) :
    ∀ T T', I T T' → Sim (jointLaw G) (belowLaw G) (lifted p) T p T' fun a T a' T' => a = a' ∧ I T T' := by
  induction p with
  | ret a => exact fun T T' i => .pure ⟨rfl, i⟩
  | draw q k ih => exact fun T T' i => .draw q fun b _ => ih b (h b) T T' i
  | ask z k ih =>
    exact fun T T' i => Sim.ask (ν := jointLaw G) (ν' := belowLaw G) (z := Sum.inl z) (z' := z) (fun y => y) (PMF.map_id _) (Option.map_id'.trans (same T T' z i h.1))
      fun y => ih y (h.2 y) _ _ (keep T T' z y i h.1)
/-- From a simulation of the runs at each draw of keys to the chances. -/
theorem lazy_of_sim {Z Z' σ τ : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (q : PMF β)
    {p : β → Prog Z V σ} {p' : β → Prog Z' V' τ} {l : σ → Bool} {l' : τ → Bool}
    (h : ∀ b, Sim ν ν' (p b) (fun _ => none) (p' b) (fun _ => none) fun r _ r' _ => l r = l' r') :
    (lazy ν (.draw q fun b => p b >>= fun r => pure (l r)) (fun _ => none) true).toReal ≤
      (lazy ν' (.draw q fun b => p' b >>= fun r => pure (l' r)) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [lazy_drawn, lazy_drawn]
  exact avg_le_avg fun b _ => h b _ _ fun r _ r' _ e => le_of_eq (by rw [e]; rfl)
end MoulinMajority.Adaptive.Sealed.OnBytes.Seal

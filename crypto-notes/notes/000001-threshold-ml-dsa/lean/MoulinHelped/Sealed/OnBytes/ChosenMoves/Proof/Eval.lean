import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Plan
import MoulinHelped.Sealed.OnBytes.Proof.Eval
/-! # The service at a fixed table -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type}

abbrev Tbl (G : Setup) := (z : (Cell G ⊕ Extra G) ⊕ Ora) → Below G z
variable (g : Tbl G) (guard hid ideal loose : Bool) (i : Party G) (κ : Ring G) (s : Mid G)
/-- The value of a cell. -/
abbrev Tbl.cell (c : Cell G) : c.Ans := g (.inl (.inl c))
abbrev Tbl.extra (c : Extra G) : c.Ans := g (.inl (.inr c))
@[simp] theorem eval_look (c : Cell G) : eval g (look c) = g.cell c := rfl
@[simp] theorem eval_peek (c : Extra G) : eval g (peek c) = g.extra c := rfl
theorem noDraw_look (c : Cell G) : NoDraw (look c) := fun _ => trivial
theorem noDraw_peek (c : Extra G) : NoDraw (peek c) := fun _ => trivial
/-- The value of a key, a tag, an echo tag, a run key, and a call of the oracle. -/
def Mid.keyAt (i j : Party G) (h : Option (Handle G)) : Dig := eval g (s.key i j h)
def Mid.markAt (l : Label) (j : Party G) (out : Bool) (v : Dig) : Mark := eval g (s.mark i κ l j out v)
def Mid.echoAt (j : Party G) (out : Bool) (v : Dig) (e : Tagged) : Mac := eval g (s.echo i κ j out v e)
def Mid.runAt (j : Party G) (h : Option (Handle G)) (rid : Dig) (R : Finset (Party G)) : Dig := eval g (s.runKey i j h rid R)
def Mid.lateAt (j : Party G) (h : Option (Handle G)) (rid : Dig) (x : Party G × Party G) (R : Finset (Party G)) : Lane := eval g (s.pad i j h rid x R)
def Mid.askAt (x : Spot G) : x.Ans := eval g (s.ask ideal x)
theorem noDraw_key (i j h) : NoDraw (s.key i j h) := by
  cases h
  exacts [trivial, fun _ _ => trivial]
theorem noDraw_mark (l j out v) : NoDraw (s.mark i κ l j out v) := noDraw_ite (Hop.noDraw_bind (noDraw_key ..) fun _ => noDraw_look _) (noDraw_peek _)
theorem noDraw_echo (j out v e) : NoDraw (s.echo i κ j out v e) := noDraw_ite (Hop.noDraw_bind (noDraw_key ..) fun _ => noDraw_look _) (noDraw_peek _)
theorem noDraw_runKey (j h rid R) : NoDraw (s.runKey i j h rid R) := noDraw_ite (Hop.noDraw_bind (noDraw_key ..) fun _ => noDraw_look _) (noDraw_peek _)
theorem noDraw_pad (j h rid x R) : NoDraw (s.pad i j h rid x R) := noDraw_ite (Hop.noDraw_bind (noDraw_key ..) fun _ => noDraw_look _) (noDraw_peek _)
theorem noDraw_ask (x) : NoDraw (s.ask ideal x) := by
  unfold Mid.ask
  split
  · split
    exacts [noDraw_ite trivial (noDraw_look _), noDraw_look _]
  · split
    exacts [noDraw_ite (Hop.noDraw_bind (noDraw_mark ..) fun _ => noDraw_ite (noDraw_look _) (noDraw_look _)) (noDraw_look _), noDraw_look _]
  · exact noDraw_look _
theorem noDraw_close (l v S last m) : NoDraw (s.close ideal i κ l v S last m) := by
  unfold Mid.close
  refine Hop.noDraw_bind (noDraw_mapM (fun _ => noDraw_mark ..) _) fun _ => Hop.noDraw_bind (noDraw_mapM (fun _ => noDraw_mark ..) _) fun due => ?_
  have hs (s : Mid G) : Still (((others S i).zip due).mapM fun y =>
      if ideal ∧ (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else look (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2))) :=
    ⟨noDraw_mapM (fun y => by split <;> exact noDraw_look _) _⟩
  have pd (s : Mid G) : Still ((s.held.lookup (l, v, i)).elim (look (G := G) (.base (.cover l (total due) v (number κ.new i)))) (pure ·.2)) :=
    ⟨by cases s.held.lookup (l, v, i); exacts [noDraw_look _, trivial]⟩
  have lk (c : Cell G) : Still (look c) := ⟨noDraw_look c⟩
  refine Still.out ?_
  dsimp only
  split_ifs
  all_goals repeat' first | exact .ret _ | exact hs _ | exact pd _ | exact (lk _).map _ | refine Still.bind ?_ fun _ => ?_
theorem noDraw_lane (rid v j) : NoDraw (s.lane hid loose rid i κ v j) := by
  unfold Mid.lane
  refine noDraw_ite (Hop.noDraw_bind (noDraw_key ..) fun _ => noDraw_look _) (noDraw_ite (noDraw_peek _) ?_)
  have e (y : Lane) : NoDraw (if s.lanes.lookup (v, pairOf i j) = some (κ j) then pure y else (y + ·) <$> peek (.slip (κ j) v (pairOf i j)) : Low G Lane) :=
    noDraw_ite trivial (Hop.noDraw_map _ (noDraw_peek _))
  cases rid
  · dsimp only; split
    exacts [e _, fun _ => e _]
  · dsimp only; split
    exacts [fun _ => e _, fun _ => e _]
theorem noDraw_padded (v S n own m) : NoDraw (s.padded hid loose i κ v S n own m) := by
  unfold Mid.padded
  refine Hop.noDraw_bind (noDraw_padOf i (noDraw_lane hid loose i κ s _ _) _) fun _ => ?_
  dsimp only; split
  · trivial
  · exact Hop.noDraw_bind (noDraw_ite (Hop.noDraw_map _ (noDraw_look _)) trivial) fun _ => trivial
theorem noDraw_want (x : Want G) : NoDraw (s.want guard hid ideal loose i κ x) := by
  cases x with
  | ora z => exact fun _ => trivial
  | hash | nonce => exact Hop.noDraw_map _ (noDraw_look _)
  | seeds => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_look _))
  | pub => exact Hop.noDraw_map _ (noDraw_ask ..)
  | runKey => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_ite (noDraw_look _) (noDraw_runKey ..)))
  | tag => exact Hop.noDraw_map _ (noDraw_echo ..)
  | check => exact noDraw_ite (Hop.noDraw_map _ (noDraw_echo ..)) trivial
  | close => exact noDraw_ite trivial (noDraw_close ..)
  | due => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_mapM (fun _ => noDraw_mark ..) _))
  | expects => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_mark ..))
  | deposit => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_padOf i (noDraw_lane hid loose i κ _ _ _) _))
  | padded => exact noDraw_ite trivial (noDraw_padded ..)
  | verdict => exact noDraw_ite trivial (noDraw_ite trivial (Hop.noDraw_map _ (noDraw_padOf i (noDraw_lane hid loose i κ _ _ _) _)))
theorem noDraw_wish (x : Wish G) : NoDraw (s.wish guard hid ideal loose i x) := by
  cases x with
  | old κ x => exact noDraw_want ..
  | cts => exact Hop.noDraw_map _ (noDraw_look _)
  | send => exact Hop.noDraw_map _ (noDraw_peek _)
  | flow =>
    exact noDraw_ite trivial (noDraw_ite (noDraw_ite (Hop.noDraw_map _ (noDraw_peek _)) fun _ _ => trivial)
      (Hop.noDraw_bind (noDraw_runKey ..) fun _ => Hop.noDraw_bind (noDraw_look _) fun _ => Hop.noDraw_bind (noDraw_pad ..) fun _ => trivial))
  | wide => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_ite (noDraw_peek _) fun _ _ _ => trivial))
  | context | cohort => exact Hop.noDraw_map _ (noDraw_peek _)
theorem noDraw_kem (c x) : NoDraw (s.kem c x) := by
  cases x
  exacts [Hop.noDraw_map _ (noDraw_peek _), noDraw_ite (Hop.noDraw_map _ (noDraw_peek _)) trivial]
theorem noDraw_more (x) : NoDraw (s.more x) := by
  unfold Mid.more; split
  exacts [noDraw_ite (noDraw_peek _) (noDraw_peek _), noDraw_peek _]

/-- The answer to one call, and the run of steps of party i. -/
def does (x : Wish G) (s : Mid G) : x.Ans × Mid G := eval g (s.wish guard hid ideal loose i x)
def runs (p : Acts G α) (s : Mid G) : α × Mid G := eval g (p.serve (fun x s => s.wish guard hid ideal loose i x) s)
@[simp] theorem runs_pure (a : α) : runs g guard hid ideal loose i (pure a) s = (a, s) := rfl
@[simp] theorem runs_ask (x : Wish G) (k : x.Ans → Acts G α) :
    runs g guard hid ideal loose i (.ask x k) s = runs g guard hid ideal loose i (k (does g guard hid ideal loose i x s).1) (does g guard hid ideal loose i x s).2 := eval_bind ..
@[simp] theorem runs_wish (x : Wish G) : runs g guard hid ideal loose i (wish x) s = does g guard hid ideal loose i x s := runs_ask ..
@[simp] theorem runs_bind (p : Acts G α) (f : α → Acts G β) :
    runs g guard hid ideal loose i (p >>= f) s = runs g guard hid ideal loose i (f (runs g guard hid ideal loose i p s).1) (runs g guard hid ideal loose i p s).2 := by
  unfold runs; rw [show (p >>= f).serve _ s = _ from Law.serve_bind ..]; exact eval_bind ..
@[simp] theorem runs_map (f : α → β) (p : Acts G α) :
    runs g guard hid ideal loose i (f <$> p) s = (f (runs g guard hid ideal loose i p s).1, (runs g guard hid ideal loose i p s).2) := runs_bind ..
@[simp] theorem old_pure (a : α) : old κ (pure a) = pure a := rfl
@[simp] theorem old_want (x : Want G) : old κ (want x) = (wish (.old κ x) : Acts G x.Ans) := rfl
@[simp] theorem old_bind (p : Steps G α) (f : α → Steps G β) : old κ (p >>= f) = old κ p >>= fun a => old κ (f a) := Hop.via_bind ..
@[simp] theorem old_map (f : α → β) (p : Steps G α) : old κ (f <$> p) = f <$> old κ p := Hop.via_map ..
theorem old_mapM (f : α → Steps G β) (l : List α) : old κ (l.mapM f) = l.mapM fun a => old κ (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, old_bind, ih, old_pure]
theorem old_each {n : ℕ} (f : Fin n → Steps G β) : old κ (each n f) = each n fun a => old κ (f a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, old_bind, ih, old_pure]
variable {g guard hid ideal loose i s}
theorem runs_fixed {p : Acts G α} (h : NoDraw p) : fixed g (p.serve (fun x s => s.wish guard hid ideal loose i x) s) = .pure (runs g guard hid ideal loose i p s) :=
  fixed_eval g (noDraw_serve h (fun x s => noDraw_wish guard hid ideal loose i s x) s)
/-- Calls that keep the state. -/
theorem runs_mapM {f : α → Acts G β} {v : α → β} (l : List α) (h : ∀ a ∈ l, runs g guard hid ideal loose i (f a) s = (v a, s)) :
    runs g guard hid ideal loose i (l.mapM f) s = (l.map v, s) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, runs_bind, h a (.head _), ih fun b m => h b (.tail _ m), runs_pure, List.map_cons]
theorem runs_each {n : ℕ} {f : Fin n → Acts G β} {v : Fin n → β} (h : ∀ a, runs g guard hid ideal loose i (f a) s = (v a, s)) :
    runs g guard hid ideal loose i (each n f) s = (v, s) := by
  induction n with
  | zero => exact Prod.ext (funext fun j => j.elim0) rfl
  | succ n ih =>
    simp only [each, runs_bind, h 0, ih fun j => h j.succ, runs_pure]
    exact Prod.ext (funext fun j => by cases j using Fin.cases <;> rfl) rfl
/-- Tags for k parties enter the list of tags made, the last one first. -/
theorem runs_tags {k : ℕ} (j : Fin k → Party G) (v : Dig) (e : Fin k → Tagged) :
    runs g guard hid ideal loose i (each k fun n => (wish (.old κ (.tag (j n) v (e n))) : Acts G Mac)) s =
    (fun n => s.echoAt g i κ (j n) true v (e n), { s with made := ((List.finRange k).map fun n => (κ (j n), i, j n, v, e n)).reverse ++ s.made }) := by
  induction k generalizing s with
  | zero => exact Prod.ext (funext fun j => j.elim0) rfl
  | succ n ih =>
    have : runs (α := Mac) g guard hid ideal loose i (wish (.old κ (.tag (j 0) v (e 0)))) s =
        (s.echoAt g i κ (j 0) true v (e 0), { s with made := (κ (j 0), i, j 0, v, e 0) :: s.made }) := (runs_wish ..).trans (eval_map ..)
    simp only [each, runs_bind, this, ih, runs_pure]
    exact Prod.ext (funext fun j => by cases j using Fin.cases <;> rfl) (by simp [List.finRange_succ])
variable (g guard hid ideal loose i s)
@[simp] theorem does_ora (z) : does g guard hid ideal loose i (.old κ (.ora z)) s = (g (.inr z), s) := rfl
@[simp] theorem does_hash (x) : does g guard hid ideal loose i (.old κ (.hash x)) s =
    (g.cell (.base (.hash x.raw)), { s with seen := (.inl x, g.cell (.base (.hash x.raw))) :: s.seen }) := rfl
@[simp] theorem does_pub (x) : does g guard hid ideal loose i (.old κ (.pub x)) s = (unspot i κ x (s.askAt g ideal (spot i κ x)), s) := eval_map ..
@[simp] theorem does_nonce (u) : does g guard hid ideal loose i (.old κ (.nonce u)) s =
    (g.cell (.nonce i u), { s with seen := (.inr (.inl (i, u)), g.cell (.nonce i u)) :: s.seen }) := rfl
theorem does_seeds (u th) : does g guard hid ideal loose i (.old κ (.seeds u th)) s =
    if guard ∧ s.Crossed th false then (0, s) else (g.cell (.seeds i u th), s.note th false) := by
  simp only [does, Mid.wish, Mid.want]; split_ifs <;> rfl
/-- The state after a run key of a batch is read. -/
def Mid.naming (j : Party G) (rid : Dig) : Mid G := { s.note rid false with names := s.names ++ [((rid, pairOf i j), κ j)] }
theorem does_runKey (j rid) : does g guard hid ideal loose i (.old κ (.runKey j rid)) s = if guard ∧ (s.Crossed rid false ∨ κ.new ≠ ∅) then (0, s) else
    (if hid ∧ j ∉ G.corrupt ∧ (s.naming i κ j rid).names.lookup (rid, pairOf i j) = some (κ j) then g.cell (.key rid (pairOf i j)) else s.runAt g i j (κ j) rid κ.new,
      s.naming i κ j rid) := by
  simp only [does, Mid.wish, Mid.want]
  by_cases c : guard ∧ (s.Crossed rid false ∨ κ.new ≠ ∅)
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]; refine (eval_map ..).trans (Prod.ext ?_ rfl)
    by_cases c' : hid ∧ j ∉ G.corrupt ∧ (s.naming i κ j rid).names.lookup (rid, pairOf i j) = some (κ j)
    · rw [if_pos c', if_pos (by exact c')]; rfl
    · rw [if_neg c', if_neg (by exact c')]; rfl
@[simp] theorem does_tag (j v e) : does g guard hid ideal loose i (.old κ (.tag j v e)) s =
    (s.echoAt g i κ j true v e, { s with made := (κ j, i, j, v, e) :: s.made }) := eval_map ..
theorem does_check (j v e y) : does g guard hid ideal loose i (.old κ (.check j v e y)) s =
    (decide ((j ∈ G.corrupt ∨ (κ j, j, i, v, e) ∈ s.made) ∧ y = s.echoAt g i κ j false v e), s) := by
  simp only [does, Mid.wish, Mid.want]; split_ifs with c
  · exact (eval_map ..).trans (by simp [c, Mid.echoAt])
  · simp [c]
theorem does_due (v S y) : does g guard hid ideal loose i (.old κ (.due v S y)) s =
    (decide (¬ (guard ∧ s.formed.lookup (.view, v, i) ≠ some (S, κ) ∨ ideal ∧ ¬ s.Out .view v S i κ) ∧
      y = total ((others S i).map fun j => s.markAt g i κ .view j false v)), s) := by
  simp only [does, Mid.wish, Mid.want]; split_ifs with c
  · rw [decide_eq_false fun u => u.1 c]; rfl
  · exact (eval_map ..).trans (by rw [eval_mapM]; exact Prod.ext (decide_eq_decide.2 ⟨fun u => ⟨c, u⟩, fun u => u.2⟩) rfl)
theorem does_expects (v j y) : does g guard hid ideal loose i (.old κ (.expects v j y)) s =
    (decide (¬ (guard ∧ ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.1.erase i ∧ S.2 = κ) ∨ ideal ∧ j ∉ G.corrupt ∧ ¬ s.Met .view v j i (κ j)) ∧
      y = s.markAt g i κ .view j false v), s) := by
  simp only [does, Mid.wish, Mid.want]; split_ifs with c
  · exact Prod.ext (@decide_eq_false _ (_) fun u => u.1 c).symm rfl
  · exact (eval_map ..).trans (Prod.ext (decide_eq_decide.2 ⟨fun u => ⟨c, u⟩, fun u => u.2⟩) rfl)
@[simp] theorem does_cts (c) : does g guard hid ideal loose i (.cts c) s =
    (g.cell (.base (.hash (.part c.bytes))), { s with seen := (.inr (.inr (.inl c)), g.cell (.base (.hash (.part c.bytes)))) :: s.seen, took := List.ofFn c.of ++ s.took }) := rfl
@[simp] theorem does_cohort (y ρ) : does g guard hid ideal loose i (.cohort y ρ) s =
    (g.extra (.base (.cohort y ρ)), { s with seen := (.inr (.inr (.inr (y, ρ))), widened (g.extra (.base (.cohort y ρ)))) :: s.seen }) := rfl
/-- The state after a ciphertext is sent. -/
def Mid.sentBy (u : Source) (t : Deal G) (j : Party G) : Mid G := let c := g.extra (.sent i u t j)
  { s with sends := ((i, u, t, j), c) :: s.sends, early := s.early || decide (j ∉ G.corrupt ∧ (s.sends.lookup (i, u, t, j)).isNone ∧ c ∈ s.took) }
@[simp] theorem does_send (u t j) : does g guard hid ideal loose i (.send u t j) s = (g.extra (.sent i u t j), s.sentBy g i u t j) := rfl
/-- The name h counts as the true one. -/
def Mid.True (j : Party G) (h : Option (Handle G)) (rid : Dig) : Prop :=
  s.truth.lookup (rid, pairOf i j) = some h ∨ s.truth.lookup (rid, pairOf i j) = none ∧ (rid, pairOf i j, h) ∉ s.offs ∧ s.Hint i j h rid
/-- The identifier has served a batch, or a key run with other new parties. -/
def Mid.Barred (rid : Dig) (R : Finset (Party G)) : Prop := s.Crossed rid true ∨ ∃ y ∈ s.roles, y.1 = rid ∧ y.2 ≠ R
/-- The state after a stream of a key run is read. -/
def Mid.cast (rid : Dig) (R : Finset (Party G)) : Mid G := { s.note rid true with roles := (rid, R) :: s.roles }
theorem does_flow (j h rid out R) : does g guard hid ideal loose i (.flow j h rid out R) s = let x := if out then (i, j) else (j, i)
    if guard ∧ s.Barred rid R then (0, s) else if hid ∧ j ∉ G.corrupt then
      if s.True i j h rid then (g.extra (.flow rid x.1 x.2), { s.cast rid R with truth := s.truth ++ [((rid, pairOf i j), h)] })
      else (g.extra (.flow rid x.1 x.2) + g.extra (.off h rid x.1 x.2), { s.cast rid R with offs := (rid, pairOf i j, h) :: s.offs })
    else (update (g.cell (.base (.streams (s.runAt g i j h rid R) (nums h R x.1 x.2)))) .online (s.lateAt g i j h rid x R), s.cast rid R) := by
  simp only [does, Mid.wish]
  by_cases c : guard ∧ s.Barred rid R
  · rw [if_pos c, if_pos (by exact c)]; rfl
  rw [if_neg c, if_neg (by exact c)]
  by_cases c' : hid ∧ j ∉ G.corrupt
  · rw [if_pos c', if_pos c']
    by_cases c'' : s.True i j h rid
    · rw [if_pos c'', if_pos (by exact c'')]; rfl
    · rw [if_neg c'', if_neg (by exact c'')]; rfl
  · rw [if_neg c', if_neg c']; exact (eval_bind ..).trans ((eval_bind ..).trans (eval_bind ..))
theorem does_wide (u th) : does g guard hid ideal loose i (.wide u th) s = if guard ∧ s.Crossed th true then (0, s) else
    (wideOf (if hid then g.extra (.wide i u th) else g.extra (.base (.wide (g.extra (.base (.source (g.cell (.seeds i u th) 0))))))), s.note th true) := by
  simp only [does, Mid.wish]; split_ifs <;> rfl
@[simp] theorem does_context (parts ρ ρ') : does g guard hid ideal loose i (.context parts ρ ρ') s = (g.extra (.base (.context parts ρ ρ')), s) := rfl
/-- The state after party i seals on the hash v. -/
def Mid.closed (l : Label) (v : Dig) (S : Finset (Party G)) (m : Bytes) : Mid G := if s.Gave l v i then s else
  let new := ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Met l v j i (κ j)).map (v, ·, i)
  { s with formed := ((l, v, i), S, κ) :: s.formed, fresh := new ++ s.fresh, held := (if ideal ∧ new ≠ [] then
    [((l, v, i), total ((others S i).map fun j => s.markAt g i κ l j false v), shifted (g.cell (.cover l v i)) (List.replicate 48 0 ++ m))] else []) ++ s.held }
/-- The sealed message, on the state after the step. -/
def Mid.sealedAt (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) : OnBytes.Closed :=
  ((others S i).map fun j => s.markAt g i κ l j true v,
    if last then (others S i).map fun j => if ideal ∧ (v, j, i) ∈ s.fresh then g.cell (.markHash v j i) else g.cell (.base (.markHash v (number κ.new j) (number κ.new i) (s.markAt g i κ l j false v))) else [],
    under ((s.held.lookup (l, v, i)).elim (g.cell (.base (.cover l (total ((others S i).map fun j => s.markAt g i κ l j false v)) v (number κ.new i)))) (·.2)) (List.replicate 48 0 ++ m))
theorem eval_close (l v S last m) : eval g (s.close ideal i κ l v S last m) =
    ((s.closed g ideal i κ l v S m).sealedAt g ideal i κ l v S last m, s.closed g ideal i κ l v S m) := by
  have pad (s : Mid G) (y) : eval g ((s.held.lookup (l, v, i)).elim (look (G := G) (.base (.cover l y v (number κ.new i)))) (pure ·.2)) =
      (s.held.lookup (l, v, i)).elim (g.cell (.base (.cover l y v (number κ.new i)))) (·.2) := by cases s.held.lookup (l, v, i) <;> rfl
  have zip {γ} (f : Party G → Mark) (k : Party G × Mark → γ) : ((others S i).zip ((others S i).map f)).map k = (others S i).map fun j => k (j, f j) := by
    generalize others S i = o; induction o <;> simp_all
  have hash (s : Mid G) (y : Party G × Mark) : eval g (if ideal ∧ (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else look (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2))) =
      if ideal ∧ (v, y.1, i) ∈ s.fresh then g.cell (.markHash v y.1 i) else g.cell (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)) := by split <;> rfl
  have tail (u : Mid G) (give : List Mark) : eval g (do
      let hashes ← if last then ((others S i).zip ((others S i).map fun j => u.markAt g i κ l j false v)).mapM fun y =>
        if ideal ∧ (v, y.1, i) ∈ u.fresh then look (.markHash v y.1 i) else look (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)) else pure []
      let pad ← (u.held.lookup (l, v, i)).elim (look (G := G) (.base (.cover l (total ((others S i).map fun j => u.markAt g i κ l j false v)) v (number κ.new i)))) (pure ·.2)
      pure ((give, hashes, under pad (List.replicate 48 0 ++ m)), u) : Low G (Closed × Mid G)) = ((give, (u.sealedAt g ideal i κ l v S last m).2), u) := by
    cases last
    · exact (eval_bind ..).trans <| (eval_bind ..).trans (congrArg (fun p => ((give, [], under p (List.replicate 48 0 ++ m)), u)) (pad u _))
    · refine (eval_bind ..).trans ((eval_bind ..).trans ?_)
      rw [pad, eval_mapM, zip]
      exact congrArg (fun p => ((give, p, _), u)) (List.map_congr_left fun j _ => hash u (j, _))
  unfold Mid.close
  rw [eval_bind, eval_mapM, eval_bind, eval_mapM]
  dsimp only
  by_cases c : s.Gave l v i
  · rw [if_pos c, show s.closed g ideal i κ l v S m = s from if_pos c]; exact tail s _
  · rw [if_neg c, show s.closed g ideal i κ l v S m = _ from if_neg c]
    dsimp only
    by_cases c' : ideal ∧ ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Met l v j i (κ j)).map (v, ·, i) ≠ []
    · rw [if_pos c', if_pos c', eval_bind, eval_map]; exact Eq.trans rfl (tail _ _)
    · rw [if_neg c', if_neg c']; exact Eq.trans rfl (tail _ _)
theorem does_close (l v S last m) : does g guard hid ideal loose i (.old κ (.close l v S last m)) s = if guard ∧ ¬ s.Agrees l v S i κ then (([], [], []), s) else
    ((s.closed g ideal i κ l v S m).sealedAt g ideal i κ l v S last m, s.closed g ideal i κ l v S m) := by
  simp only [does, Mid.wish, Mid.want]; split_ifs
  exacts [rfl, eval_close ..]
/-- The stream toward j, and the pad, that the service gives on the context v, for a deposit under rid or for a round of four. -/
def Mid.laneAt (rid : Option Dig) (v : Dig) (j : Party G) : Lane := eval g (s.lane hid loose rid i κ v j)
def Mid.padAt (rid : Option Dig) (v : Dig) (S : Finset (Party G)) : Vals := padFrom i S (s.laneAt g hid loose i κ rid v)
theorem laneAt_eq (rid v j) : s.laneAt g hid loose i κ rid v j = let p := pairOf i j
    if j ∈ G.corrupt then g.cell (.base (.keyed (s.keyAt g i j (κ j)) (.pad v (marks (κ j) κ.new p.1 p.2)))) else if ¬ hid then g.extra (.pad (κ j) v p (marks (κ j) κ.new p.1 p.2)) else
      (match rid with
        | some rid => if loose ∧ s.named.lookup rid = some v then g.cell (.lane rid p) else g.cell (.pad v p)
        | none => if loose then 0 else g.cell (.pad v p) : Lane) +
      if s.lanes.lookup (v, p) = some (κ j) then 0 else g.extra (.slip (κ j) v p) := by
  unfold Mid.laneAt Mid.lane
  dsimp only
  by_cases c : j ∈ G.corrupt
  · rw [if_pos c, if_pos c]; exact eval_bind ..
  rw [if_neg c, if_neg c]
  by_cases c' : ¬ hid
  · rw [if_pos c', if_pos c']; rfl
  rw [if_neg c', if_neg c']
  have e (y : Lane) : eval g (if s.lanes.lookup (v, pairOf i j) = some (κ j) then pure y else (y + ·) <$> peek (.slip (κ j) v (pairOf i j)) : Low G Lane) =
      y + if s.lanes.lookup (v, pairOf i j) = some (κ j) then 0 else g.extra (.slip (κ j) v (pairOf i j)) := by
    split
    exacts [(add_zero y).symm, rfl]
  cases rid <;> dsimp only <;> split <;> exact e _
/-- The state after a deposit on the context v. -/
def Mid.deposited (rid v : Dig) (S : Finset (Party G)) : Mid G :=
  { s.lay i κ v S with uses := (v, .inl rid) :: s.uses, named := if (s.named.lookup rid).isSome then s.named else (rid, v) :: s.named }
theorem does_deposit (rid v S) : does g guard hid ideal loose i (.old κ (.deposit rid v S)) s = if guard ∧ (¬ s.Serves v (.inl rid) ∨ κ.new ≠ ∅) then (0, s) else
    ((s.deposited i κ rid v S).padAt g hid loose i κ (some rid) v S, s.deposited i κ rid v S) := by
  simp only [does, Mid.wish, Mid.want]; split
  · rfl
  · rw [eval_map, eval_padOf]; rfl
/-- The whole padded message that a first sender y forms on the context v. -/
def Mid.stringAt (v : Dig) (S : Finset (Party G)) (n : ℕ × ℕ) (own : Bool) (y : Vals) : Vals := if loose then fun c =>
    if s.Closed v (S.erase i) then (((y + s.owed v S i) c).1, if own ∧ ∃ j ∈ (S \ G.corrupt).erase i, Owns S n j c then (nth (g.cell (.string v i)) c).2
      else ((y + s.owed v S i) c).2) else nth (g.cell (.string v i)) c
  else y
/-- The answer to a message of four rounds, and the state after it, from the state in which the names are laid. -/
def Mid.paddedAt (v : Dig) (S : Finset (Party G)) (n : ℕ × ℕ) (own : Bool) (m : Vals) : Vals × Mid G := let y := m + s.padAt g hid loose i κ none v S
  match s.spoke.lookup (v, i) with
  | some z => (leaves S n own i (if loose then z.2 + (y - z.1) else y), { s with uses := (v, .inr (S, n, own)) :: s.uses })
  | none => (leaves S n own i (s.stringAt g loose i v S n own y),
      { s with uses := (v, .inr (S, n, own)) :: s.uses, spoke := ((v, i), y, s.stringAt g loose i v S n own y) :: s.spoke })
theorem eval_padded (v S n own m) : eval g (s.padded hid loose i κ v S n own m) = s.paddedAt g hid loose i κ v S n own m := by
  unfold Mid.padded Mid.paddedAt
  rw [eval_bind, eval_padOf]
  dsimp only
  split
  · rename_i e; rw [e]; rfl
  · rename_i e; rw [e, eval_bind]
    cases loose
    · rfl
    · rw [if_pos rfl, eval_map]; rfl
theorem does_padded (v S n own m) : does g guard hid ideal loose i (.old κ (.padded v S n own m)) s =
    if guard ∧ (¬ s.Serves v (.inr (S, n, own)) ∨ κ.new ≠ ∅) then (0, s) else (s.lay i κ v S).paddedAt g hid loose i κ v S n own m := by
  simp only [does, Mid.wish, Mid.want]; split
  exacts [rfl, eval_padded ..]
theorem does_verdict (v S n m y) : does g guard hid ideal loose i (.old κ (.verdict v S n m y)) s =
    if guard ∧ (¬ (s.Serves v (.inr (S, n, true)) ∧ (s.spoke.lookup (v, i)).isSome) ∨ κ.new ≠ ∅) then (false, s) else
      (decide (¬ (loose ∧ ¬ s.Closed v S) ∧
        ∀ k, Owns S n i k → (y k).2 + ((m + (s.lay i κ v S).padAt g hid loose i κ none v S + if loose then s.owed v S i else 0 : Vals) k).2 = 0),
        s.lay i κ v S) := by
  simp only [does, Mid.wish, Mid.want]; split
  · rfl
  split
  · rename_i c; exact Prod.ext (@decide_eq_false _ (_) fun u => u.1 c).symm rfl
  · rename_i c; rw [eval_map, eval_padOf]; exact Prod.ext (decide_eq_decide.2 ⟨fun u => ⟨c, u⟩, fun u => u.2⟩) rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves

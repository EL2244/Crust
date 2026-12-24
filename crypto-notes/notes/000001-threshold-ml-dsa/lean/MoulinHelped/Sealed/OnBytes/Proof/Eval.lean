import MoulinHelped.Sealed.OnBytes.Proof.Plan
import MoulinHelped.Sealed.Proof.Inner.NoDraws
import Common.Hops.Proof.Eval
/-! # The service at a fixed table

No step draws, so at a fixed table the answers of the service and the runs of steps are functions. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type}

abbrev Tbl (G : Setup) := (z : Cell G ⊕ Ora) → Below G z
theorem eval_mapM {Z : Type} {W : Z → Type} (g : (z : Z) → W z) (f : α → Prog Z W β) (l : List α) : eval g (l.mapM f) = l.map fun a => eval g (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, eval_bind, ih, eval_pure, List.map_cons]
theorem noDraw_mapM {Z : Type} {W : Z → Type} {f : α → Prog Z W β} (h : ∀ a, NoDraw (f a)) (l : List α) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact Hop.noDraw_bind (h a) fun _ => Hop.noDraw_bind ih fun _ => trivial
theorem noDraw_ite {Z : Type} {W : Z → Type} {c : Prop} {_ : Decidable c} {p q : Prog Z W α} (h : NoDraw p) (h' : NoDraw q) : NoDraw (if c then p else q) := by
  split <;> assumption
variable (g : Tbl G) (guard ideal loose : Bool) (i : Party G) (s : Mid G)
@[simp] theorem eval_look (c : Cell G) : eval g (look c) = g (.inl c) := rfl
theorem noDraw_look (c : Cell G) : NoDraw (look c) := fun _ => trivial
/-- The value of a tag, of an echo tag, of a run key, and of a call of the oracle. -/
def Mid.markAt (l : Label) (a b : Party G) (v : Dig) : Mark := eval g (s.mark l a b v)
def Mid.echoAt (a b : Party G) (v : Dig) (e : Tagged) : Mac := eval g (s.echo a b v e)
def Mid.keyAt (j : Party G) (rid : Dig) : Dig := if i ∈ G.corrupt ∨ j ∈ G.corrupt then g (.inl (.base (.keyed (s.keys.1 (pairOf i j)) (.run rid (pairOf i j)))))
  else g (.inl (.key rid (pairOf i j)))
def Mid.askAt (x : Point G) : x.Ans := eval g (s.ask ideal x)
theorem noDraw_mark (l a b v) : NoDraw (s.mark l a b v) := noDraw_ite (noDraw_look _) (noDraw_look _)
theorem noDraw_echo (a b v e) : NoDraw (s.echo a b v e) := noDraw_ite (noDraw_look _) (noDraw_look _)
theorem noDraw_ask (x) : NoDraw (s.ask ideal x) := by
  unfold Mid.ask
  split
  · split
    exacts [noDraw_ite trivial (noDraw_look _), noDraw_look _]
  · split
    exacts [noDraw_ite (Hop.noDraw_bind (noDraw_mark ..) fun _ => noDraw_ite (noDraw_look _) (noDraw_look _)) (noDraw_look _), noDraw_look _]
  · exact noDraw_look _
theorem noDraw_close (l v S last m) : NoDraw (s.close ideal i l v S last m) := by
  unfold Mid.close
  refine Hop.noDraw_bind (noDraw_mapM (fun _ => noDraw_mark ..) _) fun _ => Hop.noDraw_bind (noDraw_mapM (fun _ => noDraw_mark ..) _) fun due => ?_
  have hs (s : Mid G) : Still (((others S i).zip due).mapM fun y =>
      if ideal ∧ (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else look (.base (.markHash v y.1 i y.2))) :=
    ⟨noDraw_mapM (fun y => by split <;> exact noDraw_look _) _⟩
  have pd (s : Mid G) : Still ((s.held.lookup (l, v, i)).elim (look (.base (.cover l (total due) v i))) (pure ·.2)) :=
    ⟨by cases s.held.lookup (l, v, i); exacts [noDraw_look _, trivial]⟩
  have lk (c : Cell G) : Still (look c) := ⟨noDraw_look c⟩
  refine Still.out ?_
  dsimp only
  split_ifs
  all_goals repeat' first | exact .ret _ | exact hs _ | exact pd _ | exact (lk _).map _ | refine Still.bind ?_ fun _ => ?_
theorem noDraw_lane (rid v j) : NoDraw (s.lane loose rid i v j) := by
  unfold Mid.lane
  refine noDraw_ite (noDraw_look _) ?_
  cases rid
  exacts [noDraw_ite trivial (noDraw_look _), noDraw_ite (noDraw_look _) (noDraw_look _)]
theorem noDraw_padOf {Z : Type} {W : Z → Type} {f : Party G → Prog Z W Lane} (h : ∀ j, NoDraw (f j)) (S) : NoDraw (padOf i S f) :=
  Hop.noDraw_map _ (noDraw_mapM (fun j => Hop.noDraw_map _ (h j)) _)
theorem noDraw_padded (v S n own m) : NoDraw (s.padded loose i v S n own m) := by
  unfold Mid.padded
  refine Hop.noDraw_bind (noDraw_padOf i (noDraw_lane loose i s _ _) _) fun _ => ?_
  dsimp only; split
  · trivial
  · exact Hop.noDraw_bind (noDraw_ite (Hop.noDraw_map _ (noDraw_look _)) trivial) fun _ => trivial
theorem noDraw_want (x : Want G) : NoDraw (s.want guard ideal loose i x) := by
  cases x with
  | ora z => exact fun _ => trivial
  | hash | nonce | seeds => exact Hop.noDraw_map _ (noDraw_look _)
  | pub => exact Hop.noDraw_map _ (noDraw_ask ..)
  | runKey => exact Hop.noDraw_map _ (noDraw_ite (noDraw_look _) (noDraw_look _))
  | tag => exact Hop.noDraw_map _ (noDraw_echo ..)
  | check => exact noDraw_ite (Hop.noDraw_map _ (noDraw_echo ..)) trivial
  | close => exact noDraw_ite trivial (noDraw_close ..)
  | due => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_mapM (fun _ => noDraw_mark ..) _))
  | expects => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_mark ..))
  | deposit => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_padOf i (noDraw_lane loose i _ _ _) _))
  | padded => exact noDraw_ite trivial (noDraw_padded ..)
  | verdict => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_padOf i (noDraw_lane loose i _ _ _) _))

/-- The answer to one call, and the run of steps of party i. -/
def does (x : Want G) (s : Mid G) : x.Ans × Mid G := eval g (s.want guard ideal loose i x)
def runs (p : Steps G α) (s : Mid G) : α × Mid G := eval g (p.serve (fun x s => s.want guard ideal loose i x) s)
@[simp] theorem runs_pure (a : α) : runs g guard ideal loose i (pure a) s = (a, s) := rfl
@[simp] theorem runs_ask (x : Want G) (k : x.Ans → Steps G α) :
    runs g guard ideal loose i (.ask x k) s = runs g guard ideal loose i (k (does g guard ideal loose i x s).1) (does g guard ideal loose i x s).2 := eval_bind ..
@[simp] theorem runs_want (x : Want G) : runs g guard ideal loose i (want x) s = does g guard ideal loose i x s := runs_ask ..
@[simp] theorem runs_bind (p : Steps G α) (f : α → Steps G β) :
    runs g guard ideal loose i (p >>= f) s = runs g guard ideal loose i (f (runs g guard ideal loose i p s).1) (runs g guard ideal loose i p s).2 := by
  unfold runs; rw [show (p >>= f).serve _ s = _ from Law.serve_bind ..]; exact eval_bind ..
@[simp] theorem runs_map (f : α → β) (p : Steps G α) : runs g guard ideal loose i (f <$> p) s = (f (runs g guard ideal loose i p s).1, (runs g guard ideal loose i p s).2) :=
  runs_bind ..
variable {g guard ideal loose i s}
theorem runs_fixed {p : Steps G α} (h : NoDraw p) : fixed g (p.serve (fun x s => s.want guard ideal loose i x) s) = .pure (runs g guard ideal loose i p s) :=
  fixed_eval g (noDraw_serve h (fun x s => noDraw_want guard ideal loose i s x) s)
/-- Calls that keep the state. -/
theorem runs_mapM {f : α → Steps G β} {v : α → β} (l : List α) (h : ∀ a ∈ l, runs g guard ideal loose i (f a) s = (v a, s)) :
    runs g guard ideal loose i (l.mapM f) s = (l.map v, s) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, runs_bind, h a (.head _), ih fun b m => h b (.tail _ m), runs_pure, List.map_cons]
theorem runs_each {n : ℕ} {f : Fin n → Steps G β} {v : Fin n → β} (h : ∀ a, runs g guard ideal loose i (f a) s = (v a, s)) :
    runs g guard ideal loose i (each n f) s = (v, s) := by
  induction n with
  | zero => exact Prod.ext (funext fun j => j.elim0) rfl
  | succ n ih =>
    simp only [each, runs_bind, h 0, ih fun j => h j.succ, runs_pure]
    exact Prod.ext (funext fun j => by cases j using Fin.cases <;> rfl) rfl
/-- Tags for k parties enter the list of tags made, the last one first. -/
theorem runs_tags {k : ℕ} (j : Fin k → Party G) (v : Dig) (e : Fin k → Tagged) : runs g guard ideal loose i (each k fun n => want (.tag (j n) v (e n))) s =
    (fun n => s.echoAt g i (j n) v (e n), { s with made := ((List.finRange k).map fun n => (i, j n, v, e n)).reverse ++ s.made }) := by
  induction k generalizing s with
  | zero => exact Prod.ext (funext fun j => j.elim0) rfl
  | succ n ih =>
    have : runs (α := Mac) g guard ideal loose i (want (.tag (j 0) v (e 0))) s = (s.echoAt g i (j 0) v (e 0), { s with made := (i, j 0, v, e 0) :: s.made }) :=
      (runs_want ..).trans (eval_map ..)
    simp only [each, runs_bind, this, ih, runs_pure]
    exact Prod.ext (funext fun j => by cases j using Fin.cases <;> rfl) (by simp [List.finRange_succ])
variable (g guard ideal loose i s)
@[simp] theorem does_ora (z) : does g guard ideal loose i (.ora z) s = (g (.inr z), s) := rfl
@[simp] theorem does_hash (x) : does g guard ideal loose i (.hash x) s =
    (g (.inl (.base (.hash x.raw))), { s with seen := (.inl x, g (.inl (.base (.hash x.raw)))) :: s.seen }) := rfl
@[simp] theorem does_pub (x) : does g guard ideal loose i (.pub x) s = (s.askAt g ideal x, s) := eval_map ..
@[simp] theorem does_nonce (u) : does g guard ideal loose i (.nonce u) s =
    (g (.inl (.nonce i u)), { s with seen := (.inr (i, u), g (.inl (.nonce i u))) :: s.seen }) := rfl
@[simp] theorem does_seeds (u th) : does g guard ideal loose i (.seeds u th) s = (g (.inl (.seeds i u th)), s) := rfl
@[simp] theorem does_runKey (j rid) : does g guard ideal loose i (.runKey j rid) s = (s.keyAt g i j rid, s) := by
  refine (eval_map ..).trans ?_; unfold Mid.keyAt; split_ifs <;> rfl
@[simp] theorem does_tag (j v e) : does g guard ideal loose i (.tag j v e) s = (s.echoAt g i j v e, { s with made := (i, j, v, e) :: s.made }) := eval_map ..
theorem does_check (j v e y) : does g guard ideal loose i (.check j v e y) s =
    (decide ((j ∈ G.corrupt ∨ (j, i, v, e) ∈ s.made) ∧ y = s.echoAt g j i v e), s) := by
  simp only [does, Mid.want]; split_ifs with c
  · exact (eval_map ..).trans (by simp [c, Mid.echoAt])
  · simp [c]
theorem does_due (v S y) : does g guard ideal loose i (.due v S y) s =
    (decide (¬ (guard ∧ s.formed.lookup (.view, v, i) ≠ some S ∨ ideal ∧ ¬ s.Whole .view v (S.erase i)) ∧
      y = total ((others S i).map fun j => s.markAt g .view j i v)), s) := by
  simp only [does, Mid.want]; split_ifs with c
  · rw [decide_eq_false fun u => u.1 c]; rfl
  · exact (eval_map ..).trans (by rw [eval_mapM]; exact Prod.ext (decide_eq_decide.2 ⟨fun u => ⟨c, u⟩, fun u => u.2⟩) rfl)
theorem does_expects (v j y) : does g guard ideal loose i (.expects v j y) s =
    (decide (¬ (guard ∧ ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.erase i) ∨ ideal ∧ j ∉ G.corrupt ∧ ¬ s.Gave .view v j) ∧
      y = s.markAt g .view j i v), s) := by
  simp only [does, Mid.want]; split_ifs with c
  · exact Prod.ext (@decide_eq_false _ (_) fun u => u.1 c).symm rfl
  · exact (eval_map ..).trans (Prod.ext (decide_eq_decide.2 ⟨fun u => ⟨c, u⟩, fun u => u.2⟩) rfl)
/-- The state after party i seals on the hash v. -/
def Mid.closed (l : Label) (v : Dig) (S : Finset (Party G)) (m : Bytes) : Mid G := if s.Gave l v i then s else
  let new := ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Gave l v j).map (v, ·, i)
  { s with formed := ((l, v, i), S) :: s.formed, fresh := new ++ s.fresh, held := (if ideal ∧ new ≠ [] then
    [((l, v, i), total ((others S i).map fun j => s.markAt g l j i v), shifted (g (.inl (.cover l v i))) (List.replicate 48 0 ++ m))] else []) ++ s.held }
/-- The sealed message, on the state after the step. -/
def Mid.sealedAt (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) : OnBytes.Closed :=
  ((others S i).map fun j => s.markAt g l i j v,
    if last then (others S i).map fun j => if ideal ∧ (v, j, i) ∈ s.fresh then g (.inl (.markHash v j i)) else g (.inl (.base (.markHash v j i (s.markAt g l j i v)))) else [],
    under ((s.held.lookup (l, v, i)).elim (g (.inl (.base (.cover l (total ((others S i).map fun j => s.markAt g l j i v)) v i)))) (·.2)) (List.replicate 48 0 ++ m))
theorem eval_close (l v S last m) : eval g (s.close ideal i l v S last m) =
    ((s.closed g ideal i l v S m).sealedAt g ideal i l v S last m, s.closed g ideal i l v S m) := by
  have pad (s : Mid G) (y) : eval g ((s.held.lookup (l, v, i)).elim (look (.base (.cover l y v i))) (pure ·.2)) =
      (s.held.lookup (l, v, i)).elim (g (.inl (.base (.cover l y v i)))) (·.2) := by cases s.held.lookup (l, v, i) <;> rfl
  have zip {γ} (f : Party G → Mark) (k : Party G × Mark → γ) : ((others S i).zip ((others S i).map f)).map k = (others S i).map fun j => k (j, f j) := by
    generalize others S i = o; induction o <;> simp_all
  have hash (s : Mid G) (y : Party G × Mark) : eval g (if ideal ∧ (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else look (.base (.markHash v y.1 i y.2))) =
      if ideal ∧ (v, y.1, i) ∈ s.fresh then g (.inl (.markHash v y.1 i)) else g (.inl (.base (.markHash v y.1 i y.2))) := by split <;> rfl
  have tail (u : Mid G) (give : List Mark) : eval g (do
      let hashes ← if last then ((others S i).zip ((others S i).map fun j => u.markAt g l j i v)).mapM fun y =>
        if ideal ∧ (v, y.1, i) ∈ u.fresh then look (.markHash v y.1 i) else look (.base (.markHash v y.1 i y.2)) else pure []
      let pad ← (u.held.lookup (l, v, i)).elim (look (.base (.cover l (total ((others S i).map fun j => u.markAt g l j i v)) v i))) (pure ·.2)
      pure ((give, hashes, under pad (List.replicate 48 0 ++ m)), u) : Low G (Closed × Mid G)) = ((give, (u.sealedAt g ideal i l v S last m).2), u) := by
    cases last
    · exact (eval_bind ..).trans <| (eval_bind ..).trans (congrArg (fun p => ((give, [], under p (List.replicate 48 0 ++ m)), u)) (pad u _))
    · refine (eval_bind ..).trans ((eval_bind ..).trans ?_)
      rw [pad, eval_mapM, zip]
      exact congrArg (fun p => ((give, p, _), u)) (List.map_congr_left fun j _ => hash u (j, _))
  unfold Mid.close
  rw [eval_bind, eval_mapM, eval_bind, eval_mapM]
  dsimp only
  by_cases c : s.Gave l v i
  · rw [if_pos c, show s.closed g ideal i l v S m = s from if_pos c]; exact tail s _
  · rw [if_neg c, show s.closed g ideal i l v S m = _ from if_neg c]
    dsimp only
    by_cases c' : ideal ∧ ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Gave l v j).map (v, ·, i) ≠ []
    · rw [if_pos c', if_pos c', eval_bind, eval_map]; exact Eq.trans rfl (tail _ _)
    · rw [if_neg c', if_neg c']; exact Eq.trans rfl (tail _ _)
theorem does_close (l v S last m) : does g guard ideal loose i (.close l v S last m) s = if guard ∧ ¬ s.Agrees l v S then (([], [], []), s) else
    ((s.closed g ideal i l v S m).sealedAt g ideal i l v S last m, s.closed g ideal i l v S m) := by
  simp only [does, Mid.want]; split_ifs
  exacts [rfl, eval_close ..]
/-- The pad of party i over S from the streams y. -/
def padFrom (i : Party G) (S : Finset (Party G)) (y : Party G → Lane) : Vals := ((others S i).map fun j => if i < j then nth (y j) else -nth (y j)).sum
theorem eval_padOf {Z : Type} {W : Z → Type} (g : (z : Z) → W z) (S) (f : Party G → Prog Z W Lane) : eval g (padOf i S f) = padFrom i S fun j => eval g (f j) := by
  simp only [padOf, padFrom, eval_map, eval_mapM]
/-- The pad that the service gives on the context v, for a deposit under rid or for a round of four. -/
def Mid.padAt (rid : Option Dig) (v : Dig) (S : Finset (Party G)) : Vals := padFrom i S fun j => eval g (s.lane loose rid i v j)
/-- The state after a deposit on the context v. -/
def Mid.deposited (rid v : Dig) : Mid G :=
  { s with uses := (v, .inl rid) :: s.uses, named := if (s.named.lookup rid).isSome then s.named else (rid, v) :: s.named }
theorem does_deposit (rid v S) : does g guard ideal loose i (.deposit rid v S) s = if guard ∧ ¬ s.Serves v (.inl rid) then (0, s) else
    ((s.deposited rid v).padAt g loose i (some rid) v S, s.deposited rid v) := by
  simp only [does, Mid.want]; split
  · rfl
  · rw [eval_map, eval_padOf]; rfl
/-- The whole padded message that a first sender y forms on the context v. -/
def Mid.stringAt (v : Dig) (S : Finset (Party G)) (n : ℕ × ℕ) (own : Bool) (y : Vals) : Vals := if loose then fun c =>
    if s.Closed v (S.erase i) then (((y + s.owed v S i) c).1, if own ∧ ∃ j ∈ (S \ G.corrupt).erase i, Owns S n j c then (nth (g (.inl (.string v i))) c).2
      else ((y + s.owed v S i) c).2) else nth (g (.inl (.string v i))) c
  else y
/-- The answer to a message of four rounds, and the state after it. -/
def Mid.paddedAt (v : Dig) (S : Finset (Party G)) (n : ℕ × ℕ) (own : Bool) (m : Vals) : Vals × Mid G := let y := m + s.padAt g loose i none v S
  match s.spoke.lookup (v, i) with
  | some z => (leaves S n own i (if loose then z.2 + (y - z.1) else y), { s with uses := (v, .inr (S, n, own)) :: s.uses })
  | none => (leaves S n own i (s.stringAt g loose i v S n own y),
      { s with uses := (v, .inr (S, n, own)) :: s.uses, spoke := ((v, i), y, s.stringAt g loose i v S n own y) :: s.spoke })
theorem does_padded (v S n own m) : does g guard ideal loose i (.padded v S n own m) s =
    if guard ∧ ¬ s.Serves v (.inr (S, n, own)) then (0, s) else s.paddedAt g loose i v S n own m := by
  simp only [does, Mid.want]; split
  · rfl
  unfold Mid.padded Mid.paddedAt
  rw [eval_bind, eval_padOf]
  dsimp only
  split
  · rename_i e; rw [e]; rfl
  · rename_i e; rw [e, eval_bind]
    cases loose
    · rfl
    · rw [if_pos rfl, eval_map]; rfl
theorem does_verdict (v S n m y) : does g guard ideal loose i (.verdict v S n m y) s =
    (decide (¬ (guard ∧ ¬ (s.Serves v (.inr (S, n, true)) ∧ (s.spoke.lookup (v, i)).isSome) ∨ loose ∧ ¬ s.Closed v S) ∧
      ∀ k, Owns S n i k → (y k).2 + ((m + s.padAt g loose i none v S + if loose then s.owed v S i else 0 : Vals) k).2 = 0), s) := by
  simp only [does, Mid.want]; split
  · rename_i c; exact Prod.ext (@decide_eq_false _ (_) fun u => u.1 c).symm rfl
  · rename_i c; rw [eval_map, eval_padOf]; exact Prod.ext (decide_eq_decide.2 ⟨fun u => ⟨c, u⟩, fun u => u.2⟩) rfl
end MoulinHelped.Sealed.OnBytes

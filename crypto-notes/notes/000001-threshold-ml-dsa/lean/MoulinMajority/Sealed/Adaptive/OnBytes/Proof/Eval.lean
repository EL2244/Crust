import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Plan
import Common.Hops.Proof.Eval
/-! # The service at a fixed table

No step draws, so at a fixed table the answers of the service and the runs of steps are functions. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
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
variable (g : Tbl G) (guard ideal : Bool) (i : Party G) (s : Mid G)
@[simp] theorem eval_look (c : Cell G) : eval g (look c) = g (.inl c) := rfl
theorem noDraw_look (c : Cell G) : NoDraw (look c) := fun _ => trivial
/-- The value of a tag and of an echo tag. -/
def Mid.markAt (l : Label) (a b : Party G) (v : Dig) : Mark := eval g (s.mark l a b v)
def Mid.echoAt (a b : Party G) (v : Dig) (e : Tagged) : Mac := eval g (s.echo a b v e)
theorem Mid.markAt_eq (l a b v) : s.markAt g l a b v = g (.inl (.mark l a b v)) := rfl
theorem Mid.echoAt_eq (a b v e) : s.echoAt g a b v e = g (.inl (.echo a b v e)) := rfl
theorem noDraw_mark (l a b v) : NoDraw (s.mark l a b v) := noDraw_look _
theorem noDraw_echo (a b v e) : NoDraw (s.echo a b v e) := noDraw_look _
/-- The vault answers a call by one read of a private oracle, or passes it on. -/
theorem Vault.ask_ind {m : Type → Type 1} [Monad m] (k : Vault G) {rd : (c : Cell G) → m c.Ans} {rest : (x : Point G) → m x.Ans}
    (P : (γ : Type) → m γ → Prop) (h : ∀ c, P _ (rd c)) (x) (h' : P _ (rest x)) : P _ (k.ask rd rest x) := by
  unfold Vault.ask
  split
  · split
    · split
      exacts [h (.key ..), h (.echo ..), h (.mark ..)]
    · exact h'
  · cases k.fallen.find? _
    exacts [h', h (.drawn ..)]
  · cases k.draws.find? _
    exacts [h', by dsimp only [Option.elim]; split; exacts [h (.nonce ..), h (.beside _ _ (.nonce ..))]]
  · cases k.draws.find? _
    exacts [h', by dsimp only [Option.elim]; split; exacts [h (.secret ..), h (.beside _ _ (.secret ..))]]
  · cases k.draws.find? _
    exacts [h', by dsimp only [Option.elim]; split; exacts [h (.seeds ..), h (.beside _ _ (.seeds ..))]]
  · exact h'
/-- The vault after the fall of party j. -/
def Vault.fellAt (k : Vault G) (j : Party G) : Vault G := { k with
  fallen := k.fallen ++ [j]
  draws := k.draws ++ (k.sources.filter (·.1 = j)).map fun x => ⟨j, x.2, g (.inl (.drawn j x.2)), g (.inl (.secret j x.2))⟩ }
theorem eval_fell (k : Vault G) (j) : eval g (k.fell look j) = k.fellAt g j := by
  unfold Vault.fell; rw [eval_bind, eval_mapM]; rfl
theorem noDraw_fell (k : Vault G) (j) : NoDraw (k.fell look j) :=
  Hop.noDraw_bind (noDraw_mapM (fun _ => by exact fun _ _ => trivial) _) fun _ => trivial
section
variable [Bad]
/-- The value of a call of the oracle. -/
def Mid.askAt (x : Point G) : x.Ans := eval g (s.ask ideal x)
theorem noDraw_ask (x) : NoDraw (s.ask ideal x) := by
  refine s.vault.ask_ind (m := Low G) (fun _ p => NoDraw p) noDraw_look x ?_
  split
  · split
    exacts [noDraw_ite trivial (noDraw_look _), noDraw_look _]
  · split
    exacts [noDraw_ite (Hop.noDraw_bind (noDraw_mark _ _ _ _ _) fun _ => noDraw_ite (noDraw_look _) (noDraw_look _)) (noDraw_look _), noDraw_look _]
  · exact noDraw_look _
theorem noDraw_close (l v S last m) : NoDraw (s.close ideal i l v S last m) := by
  unfold Mid.close
  refine Hop.noDraw_bind (noDraw_mapM (fun _ => noDraw_mark _ _ _ _ _) _) fun _ => Hop.noDraw_bind (noDraw_mapM (fun _ => noDraw_mark _ _ _ _ _) _) fun due => ?_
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
theorem noDraw_want (x : Want G) : NoDraw (s.want guard ideal i x) := by
  cases x with
  | ora z => exact fun _ => trivial
  | hash | nonce | seeds | runKey => exact Hop.noDraw_map _ (noDraw_look _)
  | pub => exact Hop.noDraw_map _ (noDraw_ask ..)
  | tag => exact Hop.noDraw_map _ (noDraw_echo _ _ _ _ _)
  | check => exact noDraw_ite (Hop.noDraw_map _ (noDraw_echo _ _ _ _ _)) trivial
  | close => exact noDraw_ite trivial (noDraw_close ..)
  | due => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_mapM (fun _ => noDraw_mark _ _ _ _ _) _))
  | expects => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_mark _ _ _ _ _))

/-- The answer to one call, and the run of steps of party i. -/
def does (x : Want G) (s : Mid G) : x.Ans × Mid G := eval g (s.want guard ideal i x)
def runs (p : Steps G α) (s : Mid G) : α × Mid G := eval g (p.serve (fun x s => s.want guard ideal i x) s)
@[simp] theorem runs_pure (a : α) : runs g guard ideal i (pure a) s = (a, s) := rfl
@[simp] theorem runs_ask (x : Want G) (k : x.Ans → Steps G α) :
    runs g guard ideal i (.ask x k) s = runs g guard ideal i (k (does g guard ideal i x s).1) (does g guard ideal i x s).2 := eval_bind ..
@[simp] theorem runs_want (x : Want G) : runs g guard ideal i (want x) s = does g guard ideal i x s := runs_ask ..
@[simp] theorem runs_bind (p : Steps G α) (f : α → Steps G β) :
    runs g guard ideal i (p >>= f) s = runs g guard ideal i (f (runs g guard ideal i p s).1) (runs g guard ideal i p s).2 := by
  unfold runs; rw [show (p >>= f).serve _ s = _ from Law.serve_bind ..]; exact eval_bind ..
@[simp] theorem runs_map (f : α → β) (p : Steps G α) : runs g guard ideal i (f <$> p) s = (f (runs g guard ideal i p s).1, (runs g guard ideal i p s).2) :=
  runs_bind ..
variable {g guard ideal i s}
theorem runs_fixed {p : Steps G α} (h : NoDraw p) : fixed g (p.serve (fun x s => s.want guard ideal i x) s) = .pure (runs g guard ideal i p s) :=
  fixed_eval g (noDraw_serve h (fun x s => noDraw_want guard ideal i s x) s)
/-- Calls that keep the state. -/
theorem runs_mapM {f : α → Steps G β} {v : α → β} (l : List α) (h : ∀ a ∈ l, runs g guard ideal i (f a) s = (v a, s)) :
    runs g guard ideal i (l.mapM f) s = (l.map v, s) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, runs_bind, h a (.head _), ih fun b m => h b (.tail _ m), runs_pure, List.map_cons]
theorem runs_each {n : ℕ} {f : Fin n → Steps G β} {v : Fin n → β} (h : ∀ a, runs g guard ideal i (f a) s = (v a, s)) :
    runs g guard ideal i (each n f) s = (v, s) := by
  induction n with
  | zero => exact Prod.ext (funext fun j => j.elim0) rfl
  | succ n ih =>
    simp only [each, runs_bind, h 0, ih fun j => h j.succ, runs_pure]
    exact Prod.ext (funext fun j => by cases j using Fin.cases <;> rfl) rfl
/-- Tags for k parties enter the list of tags made, the last one first. -/
theorem runs_tags {k : ℕ} (j : Fin k → Party G) (v : Dig) (e : Fin k → Tagged) : runs g guard ideal i (each k fun n => want (.tag (j n) v (e n))) s =
    (fun n => s.echoAt g i (j n) v (e n), { s with made := ((List.finRange k).map fun n => (i, j n, v, e n)).reverse ++ s.made }) := by
  induction k generalizing s with
  | zero => exact Prod.ext (funext fun j => j.elim0) rfl
  | succ n ih =>
    have : runs (α := Mac) g guard ideal i (want (.tag (j 0) v (e 0))) s = (s.echoAt g i (j 0) v (e 0), { s with made := (i, j 0, v, e 0) :: s.made }) :=
      (runs_want ..).trans (eval_map ..)
    simp only [each, runs_bind, this, ih, runs_pure]
    exact Prod.ext (funext fun j => by cases j using Fin.cases <;> rfl) (by simp [List.finRange_succ])
variable (g guard ideal i s)
@[simp] theorem does_ora (z) : does g guard ideal i (.ora z) s = (g (.inr z), s) := rfl
@[simp] theorem does_hash (x) : does g guard ideal i (.hash x) s =
    (g (.inl (.base (.hash x.raw))), { s with seen := (.inl x, g (.inl (.base (.hash x.raw)))) :: s.seen }) := rfl
@[simp] theorem does_pub (x) : does g guard ideal i (.pub x) s = (s.askAt g ideal x, s) := eval_map ..
@[simp] theorem does_nonce (u) : does g guard ideal i (.nonce u) s =
    (g (.inl (.nonce i u)), { s with seen := (.inr (i, u), g (.inl (.nonce i u))) :: s.seen, vault := s.vault.noted i (.nonce u) }) := rfl
@[simp] theorem does_seeds (u th) : does g guard ideal i (.seeds u th) s = (g (.inl (.seeds i u th)), s) := rfl
@[simp] theorem does_runKey (j rid) : does g guard ideal i (.runKey j rid) s = (g (.inl (.key rid (pairOf i j))), s) := rfl
@[simp] theorem does_tag (j v e) : does g guard ideal i (.tag j v e) s = (s.echoAt g i j v e, { s with made := (i, j, v, e) :: s.made }) := eval_map ..
theorem does_check (j v e y) : does g guard ideal i (.check j v e y) s =
    (decide ((j ∈ G.corrupt ∨ (j, i, v, e) ∈ s.made) ∧ y = s.echoAt g j i v e), s) := by
  simp only [does, Mid.want]; split_ifs with c
  · exact (eval_map ..).trans (by simp [c, Mid.echoAt])
  · simp [c]
theorem does_due (v S y) : does g guard ideal i (.due v S y) s =
    (decide (¬ (guard ∧ s.formed.lookup (.view, v, i) ≠ some S ∨ ideal ∧ ¬ s.Whole .view v (S.erase i)) ∧
      y = total ((others S i).map fun j => s.markAt g .view j i v)), s) := by
  simp only [does, Mid.want]; split_ifs with c
  · rw [decide_eq_false fun u => u.1 c]; rfl
  · exact (eval_map ..).trans (by rw [eval_mapM]; exact Prod.ext (decide_eq_decide.2 ⟨fun u => ⟨c, u⟩, fun u => u.2⟩) rfl)
theorem does_expects (v j y) : does g guard ideal i (.expects v j y) s =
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
def Mid.sealedAt (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) : Closed :=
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
theorem does_close (l v S last m) : does g guard ideal i (.close l v S last m) s = if guard ∧ ¬ s.Agrees l v S then (([], [], []), s) else
    ((s.closed g ideal i l v S m).sealedAt g ideal i l v S last m, s.closed g ideal i l v S m) := by
  simp only [does, Mid.want]; split_ifs
  exacts [rfl, eval_close ..]
/-- A call changes the vault by the note of a draw alone. -/
theorem does_vault (x : Want G) : (does g guard ideal i x s).2.vault = s.vault.noted i x := by
  cases x with
  | close => rw [does_close]; split; exacts [rfl, by unfold Mid.closed; split <;> rfl]
  | check => rw [does_check]; rfl
  | due => rw [does_due]; rfl
  | expects => rw [does_expects]; rfl
  | pub => rw [does_pub]; rfl
  | tag => rw [does_tag]; rfl
  | _ => rfl
end
theorem noDraw_mid (x : Svc G) : NoDraw (mid guard ideal x s) := by
  cases x with
  | ora | side => exact fun _ => trivial
  | ask x => exact Hop.noDraw_map _ (@noDraw_ask G ideal s (Bad.of s.vault.fallen.toFinset) x)
  | fall j => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_fell ..))
  | want j x => exact noDraw_ite trivial (@noDraw_want G guard ideal j s (Bad.of s.vault.fallen.toFinset) x)
/-- The answer to a fall. -/
theorem eval_fall (j) : eval g (mid guard ideal (.fall j) s) =
    (s.vault.ring j, if j ∈ s.vault.fallen then s else { s with vault := s.vault.fellAt g j }) := by
  rw [mid]; split
  · rfl
  · exact (eval_map ..).trans (by rw [eval_fell]; rfl)
end MoulinMajority.Adaptive.Sealed.OnBytes

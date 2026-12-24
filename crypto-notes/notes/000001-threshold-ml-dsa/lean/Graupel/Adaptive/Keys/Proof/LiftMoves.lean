import Graupel.Adaptive.Keys.Proof.MirrorPlan
import Graupel.Adaptive.Whole.Proof.MirrorCells
import Graupel.Adaptive.Whole.Proof.MirrorOuter
/-! # After influenced keys: no step hashes a sharing, so the handle of the hash may be named -/
noncomputable section
namespace Graupel.Adaptive.After.Mirror
open Classical Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Falls.Mirror (Real World)
open scoped ENNReal
variable {E : Evaluator} {Q α β γ σ : Type} {R : Q → Type} {n : ℕ}

/-! ## Code that hashes no sharing -/
def Shares : HashInput E → Prop | .sharing .. => True | _ => False
def Free : Graupel.Call E → Prop | .hash y => ¬ Shares y | _ => True
/-- Each call of the code meets Free. -/
def Unshared : Code E α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Unshared (k b)
  | .ask x k => Free x ∧ ∀ v, Unshared (k v)
namespace Unshared
theorem bind {p : Code E α} {f : α → Code E β} (h : Unshared p) (h' : ∀ a, Unshared (f a)) : Unshared (p >>= f) := by
  show Unshared (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem map {p : Code E α} (f : α → β) (h : Unshared p) : Unshared (f <$> p) := h.bind fun _ => trivial
theorem one {x : Graupel.Call E} (h : Free x := by first | trivial | exact id) : Unshared (call x) := ⟨h, fun _ => trivial⟩
theorem each {f : Fin n → Code E α} (h : ∀ i, Unshared (f i)) : Unshared (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem via {p : Code E α} (h : Unshared p) {r r' : (x : Graupel.Call E) → Prog Q R x.Ans} (e : ∀ x, Free x → r x = r' x) :
    p.via r = p.via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg₂ Prog.bind (e x h.1) (funext fun v => ih v (h.2 v))
theorem serve {p : Code E α} (h : Unshared p) {r r' : (x : Graupel.Call E) → σ → Prog Q R (x.Ans × σ)} (e : ∀ x, Free x → r x = r' x) (s) :
    p.serve r s = p.serve r' s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b) s)
  | ask x k ih => exact congrArg₂ Prog.bind (congrFun (e x h.1) s) (funext fun v => ih v.1 (h.2 _) v.2)
theorem listed {p : Code E α} (h : Unshared p) (F : Primitives E) (keys) :
    ∀ l, (∀ y ∈ l, ¬ Shares y) → Leaves (fun r => ∀ y ∈ r.2, ¬ Shares y) (p.serve (Falls.listing F keys) l) := by
  induction p with
  | ret a => exact fun _ u => u
  | draw q k ih => exact fun l u b => ih b (h b) l u
  | ask x k ih =>
    refine fun l u => leaves_bind (P := fun r => ∀ y ∈ r.2, ¬ Shares y) (leaves_map _ fun _ => ?_) fun r v => ih r.1 (h.2 _) r.2 v
    cases x; exacts [u, List.forall_mem_cons.2 ⟨h.1, u⟩, u]
variable (q : Secrets) (S : Finset Party)
theorem pad (m x) : Unshared (pad (E := E) q S m x) := map _ (each fun _ => by split_ifs; exacts [one, trivial])
theorem forEach {L : Fin n → Option β} {f : Fin n → β → Code E γ} (h : ∀ a v, Unshared (f a v)) : Unshared (forEach L f) :=
  each fun a => by cases L a; exacts [trivial, map _ (h a _)]
theorem mapM {f : β → Code E γ} (h : ∀ b, Unshared (f b)) (l : List β) : Unshared (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact bind (h b) fun _ => bind ih fun _ => trivial
theorem openAll {commit : Party → Opener → Code E (Digest × β)} (h : ∀ j o, Unshared (commit j o)) (L o) :
    Unshared (openAll S commit L o) := map _ (each fun _ => by split_ifs; exacts [map _ (h _ _), trivial])
theorem pick (A μ x) : Unshared (pickChallenge (E := E) A μ x) := by
  have sh (y) : Unshared (shake (E := E) y) := one
  delta pickChallenge
  with_reducible refine bind (each fun _ => sh _) fun _ => ?_
  with_reducible refine bind (each fun _ => map _ (sh _)) fun _ => ?_
  exact trivial
theorem commitW (s rid a b) : Unshared (commitW (E := E) q S s rid a b) :=
  bind one fun _ => bind one fun _ => bind (pad ..) fun _ => bind one fun _ => bind one fun _ => trivial
theorem shareValue (view a k) : Unshared (shareValue (E := E) q S view a k) := bind one fun _ => bind one fun _ => map _ (pad ..)
theorem shareResponse (rid view a k) : Unshared (shareResponse (E := E) q S rid view a k) := by
  unfold Graupel.shareResponse
  repeat first
    | exact trivial
    | refine bind (by first | exact one | exact pad .. | exact each fun _ => one) fun _ => ?_
theorem gated (view r) : Unshared (Graupel.gated (E := E) q S view r) :=
  bind (forEach fun _ _ => one) fun _ => bind (forEach fun _ _ => one) fun _ => map _ (forEach fun _ _ => map _ one)
theorem digest (pk m) : Unshared (digest (shake (E := E)) pk m) := bind one fun _ => bind one fun _ => trivial
theorem step (s : State E) (r x) : Unshared (step s r x) := by
  have cond {α : Type} {c : Prop} {_ : Decidable c} {a b : Code E α} (h : Unshared a) (h' : Unshared b) : Unshared (ite c a b) := by
    split_ifs <;> assumption
  have hash (y) (h : ¬ Shares y) : Unshared (Graupel.hash (E := E) y) := one h
  have ask (y) : Unshared (oracle (E := E) y) := one
  have coin (p a b c) : Unshared (coins (E := E) p a b c) := one
  have draw : Unshared (E := E) (sample (unif Seed)) := fun _ => trivial
  unfold Graupel.step
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible exact digest ..
    | with_reducible exact gated ..
    | with_reducible refine bind ?_ fun _ => ?_
    | with_reducible refine map _ ?_
    | with_reducible refine forEach fun _ _ => ?_
    | with_reducible refine each fun _ => ?_
    | with_reducible refine mapM (fun _ => ?_) _
    | with_reducible refine openAll _ (fun _ _ => ?_) ..
    | ((with_reducible apply hash); exact id)
    | with_reducible exact ask _
    | with_reducible exact coin ..
    | with_reducible exact draw
    | with_reducible exact commitW ..
    | with_reducible exact shareValue ..
    | with_reducible exact shareResponse ..
    | with_reducible exact pick ..
    | split
    | exact trivial
theorem history (p : Secrets) : ∀ l, Unshared (history (E := E) p l)
  | [] => trivial
  | _ :: l => bind (history p l) fun _ => map _ (by
      unfold redo; dsimp only; split
      · split_ifs; exacts [bind one fun _ => bind one fun _ => bind one fun _ => trivial, trivial]
      · exact map _ (step ..))
end Unshared

/-! ## Logs under two hashes -/
attribute [local irreducible] deal
variable (F F' : Primitives E) (T N : ℕ)
def renamed : Event (scheme F T N) → Event (scheme F' T N) | .step i r x o n => .step i r x o n | .corrupt i => .corrupt i
def log (w : Log (scheme F T N)) : Log (scheme F' T N) := ⟨w.pub, w.events.map (renamed F F' T N)⟩
def move : Move (scheme F T N) → Move (scheme F' T N)
  | .oracle z => .oracle z | .step i r x => .step i r x | .corrupt i => .corrupt i | .ideal c x => .ideal c x
def forth : (x : Move (scheme F T N)) → x.Reply → (move F F' T N x).Reply | .oracle _, r | .step .., r | .corrupt _, r | .ideal .., r => r
def back : (x : Move (scheme F T N)) → (move F F' T N x).Reply → x.Reply | .oracle _, r | .step .., r | .corrupt _, r | .ideal .., r => r
def conf (g : Config (scheme F T N)) : Config (scheme F' T N) := ⟨log F F' T N g.log, g.state, ()⟩
def carried (s : Real F T N) : Real F' T N := ⟨conf F F' T N s.g, s.hashed, s.entries, s.strings⟩
def hold (s : Holding F T N) : Holding F' T N := ⟨log F F' T N s.log, s.state, s.notes⟩
/-- The same moves, in the game under the other hash. -/
def moved (p : Prog (Move (scheme F T N)) (Moves F T N) α) : Prog (Move (scheme F' T N)) (Moves F' T N) α :=
  p.via fun x => back F F' T N x <$> call (move F F' T N x)
variable {F F' T N} (w : Log (scheme F T N))
theorem back_forth (x r) : back F F' T N x (forth F F' T N x r) = r := by cases x <;> rfl
theorem mem_log {e} : renamed F F' T N e ∈ (log F F' T N w).events ↔ e ∈ w.events :=
  List.mem_map_of_injective (by rintro (_ | _) (_ | _) h <;> cases h <;> rfl)
theorem step_mem {i r x o n} : .step i r x o n ∈ (log F F' T N w).events ↔ .step i r x o n ∈ w.events := mem_log w (e := .step i r x o n)
theorem corrupt_eq : (log F F' T N w).Corrupt = w.Corrupt := funext fun i => propext (mem_log w (e := .corrupt i))
theorem started_eq : (log F F' T N w).Started = w.Started := by
  funext i r t; exact propext (exists₂_congr fun _ _ => step_mem w)
theorem noted_eq : (log F F' T N w).Noted = w.Noted := by
  funext i r t; exact propext (exists₃_congr fun _ _ _ => and_congr_left' (step_mem w))
theorem party_eq : (log F F' T N w).Party = w.Party := rfl
theorem attempts_eq : attempts F' T N (log F F' T N w) = attempts F T N w := by simp only [attempts, started_eq]
theorem blocks_eq : blocks F' T N (log F F' T N w) = blocks F T N w := by
  simp only [blocks, log, List.map_map]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  rcases e with ⟨_, _, (_ | _ | _ | _ | (_ | _)) | _, _, _⟩ | _ <;> rfl
attribute [local irreducible] Adaptive.blocks Adaptive.attempts in
theorem steps_eq (i r) (x : Command types ⊕ Input) : Steps F' T N (log F F' T N w) i r x = Steps F T N w i r x := by
  have e : (model F' T N).allows (log F F' T N w) i r x ↔ (model F T N).allows w i r x :=
    and_congr (iff_of_eq (congrArg (· ≤ 2 ^ 64) (blocks_eq (w.add (.step i r x Output.refused [])))))
      (iff_of_eq (congrArg (·.ncard ≤ 2 ^ 60) (attempts_eq (w.add (.step i r x Output.refused [])))))
  unfold Steps
  rw [corrupt_eq, started_eq]
  exact propext (and_congr_right' (and_congr_left' e))
theorem may_eq (i) : (model F' T N).corruptible (log F F' T N w) i = (model F T N).corruptible w i := by simp only [model, corrupt_eq]
theorem honest_eq : (model F' T N).Honest (log F F' T N w) = (model F T N).Honest w := by
  funext h c; simp only [Model.Honest, party_eq, corrupt_eq, noted_eq]; rfl
theorem enough_eq : (model F' T N).Enough (log F F' T N w) = (model F T N).Enough w := by
  funext h c; simp only [Model.Enough, honest_eq]
theorem agreed_eq : (model F' T N).Agreed (log F F' T N w) = (model F T N).Agreed w := by
  funext a h c; simp only [Model.Agreed, party_eq, started_eq, enough_eq]
theorem released_eq : (log F F' T N w).Released = w.Released := by
  funext a h c; simp only [Log.Released, party_eq, started_eq, noted_eq]
theorem trivial_eq : (model F' T N).Trivial (log F F' T N w) = (model F T N).Trivial w := by
  funext a b c d; simp only [Model.Trivial, Log.Answered, Log.Echoed, party_eq, noted_eq, released_eq, enough_eq, honest_eq]; rfl
theorem new_of {did f} (h : (model F T N).New w did true 4 f) : (model F' T N).New (log F F' T N w) did true 4 f := fun k l => by
  rw [trivial_eq]
  refine h k ?_
  induction l with
  | first => exact .first
  | next _ a b c ih => exact .next ih (agreed_eq (F' := F') w ▸ a) b (by simpa only [party_eq, started_eq, noted_eq] using c)
theorem protects_of {b h} (u : (model F T N).Protects w b h) : (model F' T N).Protects (log F F' T N w) b h := by
  refine ⟨u.1.imp id (by simp only [party_eq, started_eq, noted_eq]; exact id), fun k l => ?_⟩
  have : (model F T N).Reach w b h k := by
    induction l with
    | first => exact .first
    | next _ a ih => exact .next ih (agreed_eq (F' := F') w ▸ a)
  unfold Model.Fit; rw [honest_eq]; exact u.2 k this
theorem finished_eq : Finished F' T N (log F F' T N w) = Finished F T N w := by
  funext y c r; unfold Finished; rw [started_eq, noted_eq]
  exact propext (and_congr_right' (exists₃_congr fun _ _ _ => and_congr_right' (and_congr_right' (and_congr (step_mem w) (step_mem w)))))
theorem others_eq (m) : Falls.Mirror.others F' T N (log F F' T N w) m = Falls.Mirror.others F T N w m := by
  simp only [Falls.Mirror.others, log, List.filterMap_map]
  refine List.filterMap_congr fun e _ => ?_
  rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ | _ <;> rfl
theorem log_add (e) : log F F' T N (w.add e) = (log F F' T N w).add (renamed F F' T N e) := rfl

/-! ## The real game under the hash with a named handle -/
theorem val_moved {τ : Type} (H : (x : Move (scheme F' T N)) → τ → PMF (x.Reply × τ)) (fin : α → τ → ℝ≥0∞) (p t) :
    val H fin (moved F F' T N p) t = val (fun x t => (H (move F F' T N x) t).map fun r => (back F F' T N x r.1, r.2)) fin p t := by
  unfold val moved
  rw [lawWith_via]
  refine congrArg (avg · _) (congrArg (lawWith · p t) ?_)
  funext x t; rw [lawWith_map, lawWith_call]
variable {h : Digest}
theorem free_answers (keys) (x : Graupel.Call E) (u : Free x) : answers (named F h) keys x = answers F keys x := by
  rcases x with _ | y | _
  exacts [rfl, by cases y <;> first | rfl | exact (u trivial).elim, rfl]
theorem free_listing (keys) (x : Graupel.Call E) (u : Free x) : Falls.listing (named F h) keys x = Falls.listing F keys x :=
  funext fun _ => congrArg (_ <$> ·) (free_answers keys x u)
theorem hosting_moved (x) (g : Config (scheme F T N)) (l) : Falls.hosting (named F h) T N (move F (named F h) T N x) (conf F _ T N g, l) =
    (fun r => (forth F _ T N x r.1, conf F _ T N r.2.1, r.2.2)) <$> Falls.hosting F T N x (g, l) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · rfl
  · simp only [move, Falls.hosting]
    by_cases c : Steps F T N g.log i run x
    swap; · erw [if_neg c, if_neg ((steps_eq g.log i run x).symm ▸ c)]; rfl
    erw [if_pos c, if_pos ((steps_eq g.log i run x).symm ▸ c)]
    refine Eq.trans ?_ (Eq.symm (Functor.map_map ..))
    refine congrArg₂ _ rfl ?_
    show Option.elim (input (g.state i : State E × List (State E)).1.secrets x) _ _ = _
    cases input (g.state i : State E × List (State E)).1.secrets x
    exacts [rfl, congrArg (_ <$> ·) ((Unshared.step ..).serve (free_listing _) _)]
  · simp only [move, Falls.hosting, Model.answer]
    by_cases c : (model F T N).corruptible g.log i ∧ ¬ g.log.Corrupt i
    · erw [if_pos c, if_pos (by rw [conf, may_eq, corrupt_eq]; exact c)]; rfl
    · erw [if_neg c, if_neg (by rw [conf, may_eq, corrupt_eq]; exact c)]; rfl
  · exact x.elim
theorem entries_moved (test κ) (g : Config (scheme F T N)) (x r) :
    entries (named F h) T N test κ (conf F _ T N g) (move F _ T N x) (forth F _ T N x r) = entries F T N test κ g x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  all_goals rfl
theorem host_moved (κ x) (s : Real F T N) : host (named F h) T N κ (move F (named F h) T N x) (carried F _ T N s) =
    (fun r => (forth F _ T N x r.1, carried F _ T N r.2)) <$> host F T N κ x s := by
  refine (congrArg (_ <$> ·) (hosting_moved x s.g s.hashed)).trans ((Functor.map_map ..).trans (Eq.symm ((Functor.map_map ..).trans ?_)))
  refine congrArg (· <$> _) (funext fun r => congrArg (Prod.mk _) ?_)
  refine congrArg₂ (Falls.Mirror.Real.mk _ _) (congrArg (· ++ _) (entries_moved ..).symm) ?_
  cases x <;> rfl
theorem host_free (κ x) (s : Real F T N) (u : ∀ y ∈ s.hashed, ¬ Shares y) : Leaves (fun r => ∀ y ∈ r.2.hashed, ¬ Shares y) (host F T N κ x s) := by
  refine Falls.Mirror.leaves_fmap (P := fun r => ∀ y ∈ r.2.2, ¬ Shares y) ?_ fun _ => id
  cases x with
  | step i run x =>
    simp only [Falls.hosting]; split_ifs
    · refine Falls.Mirror.leaves_fmap (P := fun r => ∀ y ∈ r.2, ¬ Shares y) ?_ fun _ => id
      cases input (s.g.state i).1.secrets x
      exacts [u, Falls.Mirror.leaves_fmap ((Unshared.step ..).listed F _ _ u) fun _ => id]
    · exact u
  | _ => exact leaves_map _ fun _ => u
theorem last_moved (g) (rel f) (s : Real F T N) (u : ∀ y ∈ s.hashed, ¬ Shares y) : fixed g (Falls.Mirror.last F T N rel f s) true ≤
    fixed g (Falls.Mirror.last (named F h) T N rel f (carried F _ T N s)) true := by
  have same (y) (n : ¬ Shares y) : (named F h).hash y = F.hash y := by cases y <;> first | rfl | exact (n trivial).elim
  simp only [Falls.Mirror.last, Model.valid, fixed_bind, bind_true, carried, conf, others_eq]
  rw [avg_bind, avg_bind]
  refine avg_le_avg fun ok _ => (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
  refine avg_le_avg fun own _ => avg_le_avg fun os _ => Falls.Mirror.pure_le ?_
  rintro ⟨⟨⟨v, p⟩, new⟩, apart, rest⟩
  refine ⟨⟨⟨v, protects_of _ p⟩, ?_⟩, fun x a y b e => apart x a y b (by rwa [same x (u x a), same y (u y b)] at e), rest⟩
  unfold Falls.Mirror.New at new ⊢
  split_ifs at new ⊢
  · refine fun y z => new_of _ (cast ?_ (new y z))
    unfold Released; rw [finished_eq, started_eq]
  · exact fun y => new_of _ (released_eq (F' := named F h) s.g.log ▸ new y)
/-- The real run lies below the same run under the hash with the named handle. -/
theorem real_moved (g) (rel κ p) (s : Real F T N) (u : ∀ y ∈ s.hashed, ¬ Shares y) :
    val (fun x s => fixed g (host F T N κ x s)) (fun f s => fixed g (Falls.Mirror.last F T N rel f s) true) p s ≤
      val (fun x s => fixed g (host (named F h) T N κ x s)) (fun f s => fixed g (Falls.Mirror.last (named F h) T N rel f s) true)
        (moved F _ T N p) (carried F _ T N s) := by
  rw [val_moved]
  refine val_le_rel (fun s t => t = carried F _ T N s ∧ ∀ y ∈ s.hashed, ¬ Shares y) ?_ ?_ p _ _ ⟨rfl, u⟩
  · rintro f s _ ⟨rfl, u⟩; exact last_moved g rel f s u
  · rintro x s _ G G' ⟨rfl, u⟩ l
    rw [host_moved, fixed_map, avg_map, avg_map]
    exact avg_le_avg fun r m => (l _ _ _ ⟨rfl, Falls.Mirror.leaves_fixed g (host_free κ x s u) r m⟩).trans_eq
      (congrArg (fun v => G' (v, _)) (back_forth x r.1).symm)
end Graupel.Adaptive.After.Mirror

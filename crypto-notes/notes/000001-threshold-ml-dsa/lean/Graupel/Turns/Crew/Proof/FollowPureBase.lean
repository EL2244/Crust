import Graupel.Turns.Crew.Proof.FollowPlan
import Graupel.Turns.Crew.Proof.Hosting
/-! # Graupel by turns: values of the routines of a step at a table -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Finset Function Common Common.Hop
variable {E : Evaluator} {F : Primitives E} {C : Finset Party} {ora : (z : Graupel.Oracle) → z.Ans}
  {cell hid hid' : (c : PrfCall) → c.Ans} {α β γ : Type} {n : ℕ}

/-! ## Values -/
theorem eval_same {Q : Type} {R : Q → Type} {P : Q → Prop} {p : Prog Q R α} (h : Only P p) {g g' : (x : Q) → R x}
    (e : ∀ x, P x → g x = g' x) : eval g p = eval g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ (h _)
  | ask x k ih => rw [eval_ask, eval_ask, ← e x h.1]; exact ih _ (h.2 _)
theorem eval_forEach (g : (x : Call E) → x.Ans) (L : Fin n → Option β) (f : Fin n → β → Graupel.Code E γ) :
    eval g (forEach L f) = fun k => (L k).map fun v => eval g (f k v) := by
  rw [forEach, eval_each]; funext k; cases L k
  exacts [rfl, eval_map ..]
theorem eval_mapM {Q : Type} {R : Q → Type} (g : (x : Q) → R x) (f : β → Prog Q R γ) (l : List β) :
    eval g (l.mapM f) = l.map fun b => eval g (f b) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.mapM_cons, eval_bind, eval_bind, ih]; rfl
theorem eval_hash (p : Secrets) (y) : eval (told F C ora hid p) (Graupel.hash y) = F.hash y := rfl
theorem eval_oracle (p : Secrets) (z) : eval (told F C ora hid p) (oracle (E := E) z) = ora z := rfl
variable (ora) in
def commitAt (rid : Digest) (a : Attempt) (i : Party) (r : Opener) : Digest × Rounded := ora (.wCommit rid a i r)
variable (ora) in
def matrixAt (rid : Digest) (a : Attempt) (c : Seed) (tag : LockTag) : LockMatrix := ora (.lockMatrix rid a c tag)
variable (ora) in
def maskAt (rid : Digest) (a : Attempt) (i : Party) (uk : Key) : ResponseShare := ora (.zMask rid a i uk)
theorem eval_commit (p : Secrets) (rid a i r) : eval (α := Digest × Rounded) (told F C ora hid p)
    (oracle (E := E) (.wCommit rid a i r)) = commitAt ora rid a i r := rfl
theorem eval_matrix (p : Secrets) (rid a c tag) : eval (α := LockMatrix) (told F C ora hid p)
    (oracle (E := E) (.lockMatrix rid a c tag)) = matrixAt ora rid a c tag := rfl
theorem eval_mask (p : Secrets) (rid a i uk) : eval (α := ResponseShare) (told F C ora hid p)
    (oracle (E := E) (.zMask rid a i uk)) = maskAt ora rid a i uk := rfl
/-- A call that reads no key. -/
def Public : Call E → Prop | .prf .. => False | _ => True
theorem public_same {p : Graupel.Code E α} (h : Only Public p) (q q' : Secrets) :
    eval (told F C ora hid q) p = eval (told F C ora hid' q') p := eval_same h fun x u => by
  cases x; exacts [rfl, rfl, u.elim]

/-! ## The inputs of views that a routine hashes -/
/-- A call that hashes no input of a view. -/
def Viewless : Call E → Prop | .hash (.bodies ..) | .hash (.openers ..) | .hash (.values ..) => False | _ => True
def listed (g : (x : Call E) → x.Ans) (v : Digest) (p : Graupel.Code E α) : List (HashInput E) :=
  (hashesOf (Hop.asked g p)).flatMap (twins v)
variable {g : (x : Call E) → x.Ans} {v w : Digest}
theorem listed_pure (a : α) : listed g v (pure a : Graupel.Code E α) = [] := rfl
theorem listed_bind (p : Graupel.Code E α) (f : α → Graupel.Code E β) :
    listed g v (p >>= f) = listed g v (f (eval g p)) ++ listed g v p := by
  simp only [listed, hashesOf, asked_bind, List.filterMap_append, List.flatMap_append]
theorem listed_map (f : α → β) (p : Graupel.Code E α) : listed g v (f <$> p) = listed g v p := by rw [listed, asked_map]; rfl
theorem listed_hash (y : HashInput E) : listed g v (Graupel.hash y) = twins v y := List.append_nil _
theorem unlisted {p : Graupel.Code E α} (h : Only Viewless p) : listed g v p = [] := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ (h _)
  | ask x k ih =>
    have e : listed g v (.ask x k) = listed g v (k (g x)) ++ listed g v (call x) := listed_bind (call x) k
    rw [e, ih _ (h.2 _), List.nil_append]
    rcases x with _ | y | _
    exacts [rfl, by cases y <;> first | rfl | exact h.1.elim, rfl]
theorem hashed_first (y : HashInput E) (f : Digest → Graupel.Code E α) : y ∈ hashesOf (Hop.asked g (Graupel.hash y >>= f)) := by
  rw [asked_bind]; exact List.mem_filterMap.2 ⟨.hash y, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
theorem hashed_later {y : HashInput E} (p : Graupel.Code E α) {f : α → Graupel.Code E β}
    (h : y ∈ hashesOf (Hop.asked g (f (eval g p)))) : y ∈ hashesOf (Hop.asked g (p >>= f)) := by
  rw [asked_bind, hashesOf, List.filterMap_append]; exact List.mem_append_left _ h
section
variable (q : Secrets) (D : Finset Party)
theorem viewless_pad (m x) : Only Viewless (pad (E := E) q D m x) := only_pad fun _ _ => trivial
theorem viewless_coins (s u x) : Only Viewless (coins (E := E) q s u x) := only_call trivial
theorem viewless_commitW (s rid a b) : Only Viewless (commitW (E := E) q D s rid a b) :=
  (viewless_coins ..).bind fun _ => (viewless_coins ..).bind fun _ => (viewless_pad ..).bind fun _ => (viewless_coins ..).bind fun _ =>
    Only.bind (only_call trivial) fun _ => trivial
theorem viewless_shareValue (view a k) : Only Viewless (shareValue (E := E) q D view a k) :=
  Only.bind (only_call trivial) fun _ => (viewless_coins ..).bind fun _ => (viewless_pad ..).map
theorem viewless_shareResponse (rid view a k) : Only Viewless (shareResponse (E := E) q D rid view a k) := by
  unfold shareResponse
  repeat first
    | exact trivial
    | refine Only.bind (by first | exact only_call trivial | exact viewless_pad .. | exact viewless_coins .. | exact only_each fun _ => only_call trivial) fun _ => ?_

/-! ## No draw -/
theorem noDraw_pad (m x) : NoDraw (pad (E := E) q D m x) :=
  noDraw_map _ (noDraw_each fun _ => by split_ifs; exacts [noDraw_call _, trivial])
theorem noDraw_forEach {L : Fin n → Option β} {f : Fin n → β → Graupel.Code E γ} (h : ∀ a v, NoDraw (f a v)) : NoDraw (forEach L f) :=
  noDraw_each fun a => by cases L a; exacts [trivial, noDraw_map _ (h a _)]
theorem noDraw_mapM {f : β → Graupel.Code E γ} (h : ∀ b, NoDraw (f b)) (l : List β) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact noDraw_bind (h b) fun _ => noDraw_bind ih fun _ => trivial
theorem noDraw_openAll {commit : Party → Opener → Graupel.Code E (Digest × β)} (h : ∀ j o, NoDraw (commit j o)) (L o) :
    NoDraw (openAll D commit L o) := noDraw_map _ (noDraw_each fun _ => by split_ifs; exacts [noDraw_map _ (h _ _), trivial])
theorem noDraw_pick (A μ x) : NoDraw (pickChallenge (E := E) A μ x) := by
  have sh (y) : NoDraw (shake (E := E) y) := noDraw_call _
  delta pickChallenge
  with_reducible refine noDraw_bind (noDraw_each fun _ => sh _) fun _ => ?_
  with_reducible exact noDraw_bind (noDraw_each fun _ => noDraw_map _ (sh _)) fun _ => noDraw_pure _
theorem noDraw_commitW (s rid a b) : NoDraw (commitW (E := E) q D s rid a b) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_pad ..) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
theorem noDraw_shareValue (view a k) : NoDraw (shareValue (E := E) q D view a k) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_map _ (noDraw_pad ..)
theorem noDraw_shareResponse (rid view a k) : NoDraw (shareResponse (E := E) q D rid view a k) := by
  unfold shareResponse
  repeat first
    | exact trivial
    | refine noDraw_bind (by first | exact noDraw_call _ | exact noDraw_pad .. | exact noDraw_each fun _ => noDraw_call _) fun _ => ?_
end
theorem noDraw_step (s : State E) (r) {x} (h : ∀ t, x ≠ .start t) (h' : ∀ S rid I m, x ≠ .sign S rid I m) :
    NoDraw (Graupel.step s r x) := by
  have cond {α : Type} {c : Prop} {_ : Decidable c} {a b : Graupel.Code E α} (h : NoDraw a) (h' : NoDraw b) : NoDraw (ite c a b) := by
    split_ifs <;> assumption
  have hash (y) : NoDraw (Graupel.hash (E := E) y) := noDraw_call _
  have ask (y) : NoDraw (oracle (E := E) y) := noDraw_call _
  unfold Graupel.step
  dsimp only
  split
  · exact (h _ rfl).elim
  all_goals try exact (h' _ _ _ _ rfl).elim
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible refine noDraw_bind ?_ fun _ => ?_
    | with_reducible refine noDraw_map _ ?_
    | with_reducible refine noDraw_forEach fun _ _ => ?_
    | with_reducible refine noDraw_each fun _ => ?_
    | with_reducible refine noDraw_mapM (fun _ => ?_) _
    | with_reducible refine noDraw_openAll _ (fun _ _ => ?_) ..
    | with_reducible exact hash _
    | with_reducible exact ask _
    | with_reducible exact noDraw_commitW ..
    | with_reducible exact noDraw_shareValue ..
    | with_reducible exact noDraw_shareResponse ..
    | with_reducible exact noDraw_pick ..
    | split
    | exact trivial

/-! ## Coins and pads on the two views -/
variable {p : Secrets} {low : Digest → Digest}
/-- The answers by turns, where cells are read at the views that low gives. -/
abbrev high (F : Primitives E) (C ora cell) (low : Digest → Digest) (p : Secrets) :=
  told F C ora (fun c => cellAt cell c (low (viewIn c.2))) p
abbrev bared (F : Primitives E) (C ora) (p : Secrets) := told F C ora (fun c => zero c.2) (bareSecrets C p)
theorem coins_high (own : p.id ∉ C) (s u a h) : eval (high F C ora cell low p) (coins p s u ⟨w, a, h⟩) =
    eval (told F C ora cell p) (coins p s u ⟨low w, a, h⟩) := (if_neg own).trans (if_neg own).symm
theorem coins_bared (own : p.id ∉ C) (s u a h) : eval (bared F C ora p) (coins (bareSecrets C p) s u ⟨w, a, h⟩) =
    eval (bared F C ora p) (coins (bareSecrets C p) s u ⟨v, a, h⟩) :=
  (if_neg own).trans (Eq.trans (by cases u <;> rfl) (if_neg own).symm)
theorem eval_pad (g : (x : Call E) → x.Ans) (q : Secrets) (D m x) : eval g (pad q D m x) = ∑ j,
    let y : m.Pad := if j ∈ D.erase q.id then g (.prf j (.pad (min q.id j) (max q.id j) m x)) else 0
    if q.id < j then y else -y := by
  unfold pad
  rw [eval_map, eval_each]
  refine sum_congr rfl fun j _ => ?_
  by_cases u : j ∈ D.erase q.id
  · simp only [if_pos u]; rfl
  · simp only [if_neg u]; rfl
theorem pad_high (D m a h) : eval (high F C ora cell low p) (pad p D m ⟨w, a, h⟩) =
    eval (told F C ora cell p) (pad p D m ⟨low w, a, h⟩) + eval (bared F C ora p) (pad (bareSecrets C p) D m ⟨w, a, h⟩) -
      eval (bared F C ora p) (pad (bareSecrets C p) D m ⟨low w, a, h⟩) := by
  simp only [eval_pad, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have id : (bareSecrets C p).id = p.id := rfl
  simp only [id]
  by_cases u : j ∈ D.erase p.id
  · by_cases c : j ∈ C
    · have key : (bareSecrets C p).keys j = p.keys j := if_pos c
      have alg (y y' : m.Pad) : (if p.id < j then y else -y) =
          (if p.id < j then y' else -y') + (if p.id < j then y else -y) - if p.id < j then y' else -y' := by abel
      simp only [if_pos u, told, if_pos c, key]
      exact alg _ _
    · simp only [if_pos u, told, if_neg c, zero, cellAt, viewIn]
      split_ifs <;> abel
  · simp only [if_neg u]
    split_ifs <;> abel
/-- Where the view is kept, the pads by turns are those of Graupel. -/
theorem pad_same (e : low w = w) (D m a h) : eval (high F C ora cell low p) (pad p D m ⟨w, a, h⟩) =
    eval (told F C ora cell p) (pad p D m ⟨w, a, h⟩) := by rw [pad_high, e, add_sub_cancel_right]
theorem commitW_same (own : p.id ∉ C) (e : low w = w) (D s a b) : eval (high F C ora cell low p) (commitW p D s w a b) =
    eval (told F C ora cell p) (commitW p D s w a b) := by
  simp only [commitW, eval_bind, eval_pure, eval_commit, coins_high own, pad_same e _ .w, e]
theorem commitW_block (g : (x : Call E) → x.Ans) (D s rid a b) : (eval g (commitW p D s rid a b)).1.block = b := by
  simp only [commitW, eval_bind, eval_pure]
theorem value_high (own : p.id ∉ C) (D a) (k k' : Kept E) (c : Pick) (e : k'.block = k.block) :
    eval (high F C ora cell low p) (shareValue p D w a (k, c)) = eval (told F C ora cell p) (shareValue p D (low w) a (k, c)) +
      eval (bared F C ora p) (shareValue (bareSecrets C p) D w a (k', c)) -
      eval (bared F C ora p) (shareValue (bareSecrets C p) D (low w) a (k', c)) := by
  have table : (bareSecrets C p).table = p.table := rfl
  simp only [shareValue, eval_bind, eval_map, eval_hash, coins_high own _ .valueNoise, pad_high _ .value, table, e,
    coins_bared (w := low w) (v := w) own _ .valueNoise]
  abel
theorem response_high (own : p.id ∉ C) (D rid a) (k k' : Kept E) (c : Pick) (v' : Fin P4) (e : k'.block = k.block) :
    eval (high F C ora cell low p) (shareResponse p D rid w a ((k, c), v')) =
      eval (told F C ora cell p) (shareResponse p D rid (low w) a ((k, c), v')) +
      eval (bared F C ora p) (shareResponse (bareSecrets C p) D rid w a ((k', c), v')) -
      eval (bared F C ora p) (shareResponse (bareSecrets C p) D rid (low w) a ((k', c), v')) := by
  have table : (bareSecrets C p).table = p.table := rfl
  have id : (bareSecrets C p).id = p.id := rfl
  obtain ⟨ct, c⟩ := c
  simp only [shareResponse, eval_bind, eval_pure, eval_each, eval_hash, eval_matrix, eval_mask, coins_high own _ .unlock,
    coins_high own _ .lockNoise, coins_high own _ .responseNoise, pad_high _ .lock, pad_high _ .response, table, id, e,
    coins_bared (w := low w) (v := w) own _ .unlock, coins_bared (w := low w) (v := w) own _ .lockNoise,
    coins_bared (w := low w) (v := w) own _ .responseNoise]
  refine Prod.ext (funext fun π => ?_) (funext fun i => ?_)
  · simp only [Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply]
    split_ifs <;> abel
  · simp only [Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply]
    abel
end Graupel.Turns.Crew.Follow

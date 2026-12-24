import Sylvanite.Spec.Final.Server
import Sylvanite.Proof.Math.Oracle.Basic
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
/-!
The one-more game of Spec/Final/Server.lean can be won, in every model, once the scheme is weakened: an honest client
wins at least as often as honest sessions give outputs that the key holder accepts (`correct`). A solver that computes
the function of the public key wins against the unchanged scheme as often as that value is defined and accepted
(`defined`).
-/
open ENNReal
set_option linter.unusedSimpArgs false
namespace Sylvanite.Witness.Omu
open Final Final.Model Final.Scheme
open Sylvanite.Comp hiding pure

section tools
variable {Q : Type} {R : Q → Type} {α β σ : Type}

/-- Every result of the program satisfies `P`. -/
def All (P : α → Prop) : Comp Q R α → Prop
  | .pure a => P a
  | .query _ k => ∀ r, All P (k r)
  | .sample _ k => ∀ b, All P (k b)

theorem All.bind {P : β → Prop} (c : Comp Q R α) {k : α → Comp Q R β} (h : ∀ a, All P (k a)) :
    All P (c >>= k) := by
  induction c with
  | pure a => exact h a
  | query q c ih => exact ih
  | sample p c ih => exact ih

theorem All.map {P : α → Prop} {P' : β → Prop} {c : Comp Q R α} {f : α → β} (hc : All P c)
    (h : ∀ a, P a → P' (f a)) : All P' (f <$> c) := by
  induction c with
  | pure a => exact h a hc
  | query q c ih => exact fun r => ih r (hc r)
  | sample p c ih => exact fun r => ih r (hc r)

theorem All.bind' {P : α → Prop} {P' : β → Prop} {c : Comp Q R α} {k : α → Comp Q R β}
    (hc : All P c) (h : ∀ a, P a → All P' (k a)) : All P' (c >>= k) := by
  induction c with
  | pure a => exact h a hc
  | query q c ih => exact fun r => ih r (hc r)
  | sample p c ih => exact fun r => ih r (hc r)

theorem All.sim {Q' : Type} {R' : Q' → Type} {P : α → Prop} {c : Comp Q R α} (hc : All P c)
    (g : ∀ q, σ → Comp Q' R' (R q × σ)) (s : σ) : All (fun o => P o.1) (c.sim g s) := by
  induction c generalizing s with
  | pure a => exact hc
  | query q c ih => exact .bind _ fun o => ih _ (hc _) _
  | sample p c ih => exact fun b => ih b (hc b) s

variable (h : ∀ q, σ → PMF (R q × σ))

theorem All.run {P : α → Prop} {c : Comp Q R α} (hc : All P c) (s : σ) :
    ∀ o ∈ (c.run h s).support, P o.1 := by
  induction c generalizing s with
  | pure a => intro o ho; simp at ho; subst ho; exact hc
  | query q c ih =>
    simp only [run_query, PMF.mem_support_bind_iff]
    rintro o ⟨a, -, ho⟩; exact ih _ (hc _) _ o ho
  | sample p c ih =>
    simp only [run_sample, PMF.mem_support_bind_iff]
    rintro o ⟨a, -, ho⟩; exact ih _ (hc _) _ o ho

/-- The probability of `true` from state `s`. -/
noncomputable def val (c : Comp Q R Bool) (s : σ) : ℝ≥0∞ := Pr (c.run h s) (·.1 = true)

theorem val_le_one (c : Comp Q R Bool) (s : σ) : val h c s ≤ 1 := by
  classical
  rw [val, pr_eq_ex]; exact ex_le_of_le _ fun _ _ => by split_ifs <;> simp

theorem val_false (s : σ) : val h (.pure false) s = 0 := pr_eq_zero (by simp)

theorem val_true (s : σ) : val h (.pure true) s = 1 := by
  classical
  rw [val, pr_eq_ex, run_pure, ex_pure]; simp

theorem val_mono {P : α → Prop} {c : Comp Q R α} (hc : All P c) {k k' : α → Comp Q R Bool}
    (e : ∀ a, P a → ∀ s, val h (k a) s ≤ val h (k' a) s) (s : σ) :
    val h (c >>= k) s ≤ val h (c >>= k') s := by
  induction c generalizing s with
  | pure a => exact e a hc s
  | query q c ih =>
    simp only [val, query_bind, run_query, pr_bind_ex]
    exact ex_mono _ fun o _ => ih _ (hc _) _
  | sample p c ih =>
    simp only [val, sample_bind, run_sample, pr_bind_ex]
    exact ex_mono _ fun o _ => ih _ (hc _) _

theorem val_mono' (c : Comp Q R α) {k k' : α → Comp Q R Bool}
    (e : ∀ a s, val h (k a) s ≤ val h (k' a) s) (s : σ) : val h (c >>= k) s ≤ val h (c >>= k') s :=
  val_mono h (P := fun _ => True) (by simpa using All.bind c (k := .pure) fun _ => trivial)
    (fun a _ => e a) s

theorem val_and (c : Comp Q R Bool) (b : Bool) (s : σ) :
    val h (c >>= fun r => .pure (b && r)) s = if b then val h c s else 0 := by
  cases b
  · refine pr_eq_zero fun o ho => ?_
    simp only [run_bind, PMF.mem_support_bind_iff, run_pure, PMF.support_pure,
      Set.mem_singleton_iff] at ho
    obtain ⟨_, -, rfl⟩ := ho; simp
  · simp

theorem val_take (l : List (Comp Q R Bool)) (k : ℕ) (s : σ) :
    val h (every l) s ≤ val h (every (l.take k)) s := by
  induction l generalizing k s with
  | nil => simp
  | cons c l ih =>
    cases k with
    | zero => exact (val_le_one ..).trans (val_true h s).ge
    | succ k =>
      refine val_mono' h c (fun b s => ?_) s
      simp only [pure_def, val_and]
      split_ifs; exacts [ih k s, le_rfl]

variable {M : Model Q R}

theorem run_hon_mono {c c' : Comp Q R Bool}
    (e : ∀ s, val (fun q => M.step (.inr q)) c s ≤ val (fun q => M.step (.inr q)) c' s) :
    M.run (hon c) true ≤ M.run (hon c') true := by
  have : ∀ c : Comp Q R Bool, M.run (hon c) true =
      Ex M.init (val (fun q => M.step (.inr q)) c) := fun c => by
    rw [← pr_true_eq, Model.run, pr_bind_ex]
    congr 1; funext s
    simp only [hon, run_subst, run_ask, val, Pr, PMF.toOuterMeasure_map_apply]; rfl
  rw [this, this]; exact ex_mono _ fun s _ => e s

variable {G G' τ : Type} {RG : G → Type} {RG' : G' → Type}

@[simp] theorem hon_pure (a : α) : hon (M := M) (.pure a) = .pure a := rfl
@[simp] theorem hon_bind (c : Comp Q R α) (k : α → Comp Q R β) :
    hon (M := M) (c >>= k) = hon c >>= fun a => hon (k a) := subst_bind ..
@[simp] theorem hon_map (f : α → β) (c : Comp Q R α) : hon (M := M) (f <$> c) = f <$> hon c :=
  subst_map ..
@[simp] theorem serve_pure (g : ∀ q, τ → Comp Q R (RG q × τ)) (a : α) (t) :
    serve (M := M) g (.pure a) t = .pure (a, t) := rfl
@[simp] theorem serve_bind (g : ∀ q, τ → Comp Q R (RG q × τ)) (A : M.Adv G RG α)
    (k : α → M.Adv G RG β) (t) : serve g (A >>= k) t = serve g A t >>= fun o => serve g (k o.1) o.2 :=
  sim_bind ..
@[simp] theorem serve_map (g : ∀ q, τ → Comp Q R (RG q × τ)) (f : α → β) (A : M.Adv G RG α) (t) :
    serve g (f <$> A) t = (fun o => (f o.1, o.2)) <$> serve g A t := sim_map ..
@[simp] theorem serve_call (g : ∀ q, τ → Comp Q R (RG q × τ)) (q : G) (t) :
    serve (M := M) g (call q) t = hon (g q t) := sim_ask ..
@[simp] theorem serve_alone (g : ∀ q, τ → Comp Q R (RG q × τ)) (c : M.Prog α) (t) :
    serve g (alone c) t = (·, t) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
@[simp] theorem wrap_pure (g : ∀ q, τ → M.Adv G' RG' (RG q × τ)) (a : α) (t) :
    wrap g (.pure a) t = .pure (a, t) := rfl
@[simp] theorem wrap_bind (g : ∀ q, τ → M.Adv G' RG' (RG q × τ)) (A : M.Adv G RG α)
    (k : α → M.Adv G RG β) (t) : wrap g (A >>= k) t = wrap g A t >>= fun o => wrap g (k o.1) o.2 :=
  sim_bind ..
@[simp] theorem wrap_map (g : ∀ q, τ → M.Adv G' RG' (RG q × τ)) (f : α → β) (A : M.Adv G RG α) (t) :
    wrap g (f <$> A) t = (fun o => (f o.1, o.2)) <$> wrap g A t := sim_map ..
@[simp] theorem wrap_call (g : ∀ q, τ → M.Adv G' RG' (RG q × τ)) (q : G) (t) :
    wrap g (call q) t = g q t := sim_ask ..
@[simp] theorem wrap_alone (g : ∀ q, τ → M.Adv G' RG' (RG q × τ)) (c : M.Prog α) (t) :
    wrap g (alone c) t = (·, t) <$> alone c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query _) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
end tools

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) (M : Model Q R)

abbrev Pairs := List (Bytes × Bytes)

/-! ### The reference experiments -/

/-- Honest sessions, one per list of inputs: the pairs of input and output, if all succeed. -/
def sessions (sk : S.SK) (ck : S.CK) (t : Bytes) : List (List Bytes) → Comp Q R (Option Pairs)
  | [] => pure (some [])
  | xs :: xss => do
    let some (req, st) := (← S.blind ck t xs).2 | pure none
    let some resp := (← S.blindEval sk t req).2 | pure none
    let some ys := (← S.finalize st resp).1.2 | pure none
    if ys.length = xs.length then Option.map (xs.zip ys ++ ·) <$> sessions sk ck t xss
    else pure none

/-- The key holder accepts these pairs. -/
def agree (sk : S.SK) (t : Bytes) (ps : Pairs) : List (Comp Q R Bool) :=
  ps.map fun io => Prod.snd <$> S.verify sk t io.1 io.2

/-- KeyGen, validation and the sessions succeed, and the key holder accepts their outputs. -/
noncomputable def correct (t : Bytes) (xss : List (List Bytes)) : Comp Q R Bool := do
  let some (sk, pk) := (← S.keyGen (← Comp.coin S.seed)).2 | pure false
  let some ck := (← S.validate pk (some (S.ref sk))).2 | pure false
  let some ps ← sessions S sk ck t xss | pure false
  every (agree S sk t ps)

/-- KeyGen succeeds, and the key holder accepts the value at `x` of the function of the public key. -/
noncomputable def defined (t x : Bytes) : Comp Q R Bool := do
  let some (sk, pk) := (← S.keyGen (← Comp.coin S.seed)).2 | pure false
  let some y ← S.fn pk (S.ref sk) t x | pure false
  every (agree S sk t [(x, y)])

/-! ### The forgers -/

/-- The client's side of `sessions`, against key 0. -/
def requests (ck : S.CK) (t : Bytes) : List (List Bytes) → M.Adv Srv (Srv.Ans Leak) (Option Pairs)
  | [] => pure (some [])
  | xs :: xss => do
    let some (req, st) := (← alone (hon (S.blind ck t xs))).2 | pure none
    let some resp := (← call (RG := Srv.Ans Leak) (.eval 0 t req)).2 | pure none
    let some ys := (← alone (hon (S.finalize st resp))).1.2 | pure none
    if ys.length = xs.length then Option.map (xs.zip ys ++ ·) <$> requests ck t xss
    else pure none

/-- Runs sessions under tag `t` and claims the first `k` pairs under tag `t'`. -/
def client (t t' : Bytes) (xss : List (List Bytes)) (k : ℕ) : M.Adv Srv (Srv.Ans Leak) Forgery := do
  let some (pk, ref) := (← call (RG := Srv.Ans Leak) (.key none)).2 | pure (0, t', [])
  let some ck := (← alone (hon (S.validate pk (some ref)))).2 | pure (0, t', [])
  let ps ← requests S M ck t xss
  pure (0, t', (ps.getD []).take k)

/-- Sends no request: it computes the function of the public key. -/
def solver (t x : Bytes) : M.Adv Srv (Srv.Ans Leak) Forgery := do
  let some (pk, ref) := (← call (RG := Srv.Ans Leak) (.key none)).2 | pure (0, t, [])
  let y ← alone (hon (S.fn pk ref t x))
  pure (0, t, y.toList.map (x, ·))

/-! ### Proofs -/

/-- `sessions` with the book. -/
def booked (sk : S.SK) (ck : S.CK) (t : Bytes) :
    List (List Bytes) → Book → Comp Q R (Option Pairs × Book)
  | [], b => pure (some [], b)
  | xs :: xss, b => do
    let some (req, st) := (← S.blind ck t xs).2 | pure (none, b)
    let some resp := (← S.blindEval sk t req).2 | pure (none, b)
    let b := b.answer (0, t, S.reqId req)
    let some ys := (← S.finalize st resp).1.2 | pure (none, b)
    if ys.length = xs.length then
      (fun o => (o.1.map (xs.zip ys ++ ·), o.2)) <$> booked sk ck t xss b
    else pure (none, b)

/-- The book after the requests `l` were answered. -/
def after (t : Bytes) (b : Book) (l : List Bytes) : Book :=
  l.foldl (fun b r => b.answer (0, t, S.reqId r)) b

variable {S M}

theorem fst_booked (sk ck t xss b) : Prod.fst <$> booked S sk ck t xss b = sessions S sk ck t xss := by
  induction xss generalizing b with
  | nil => rfl
  | cons xs xss ih =>
    simp only [booked, sessions, map_bind]
    congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨req, st⟩; · rfl
    simp only [map_bind]
    congr 1; funext ⟨_, o⟩; rcases o with _ | resp; · rfl
    simp only [map_bind]
    congr 1; funext ⟨⟨_, o⟩, _⟩; rcases o with _ | ys; · rfl
    simp only
    split_ifs
    · rw [← ih (b.answer (0, t, S.reqId req))]; simp only [Functor.map_map]
    · rfl

theorem all_booked (sk ck t xss b) : All (fun o => ∀ ps, o.1 = some ps →
    ps.map Prod.fst = xss.flatten ∧ ∃ l, l.length = xss.length ∧ o.2 = after S t b l)
    (booked S sk ck t xss b) := by
  induction xss generalizing b with
  | nil => rintro _ ⟨⟩; exact ⟨rfl, [], rfl, rfl⟩
  | cons xs xss ih =>
    refine .bind _ fun ⟨_, o⟩ => ?_
    rcases o with _ | ⟨req, st⟩; · exact nofun
    refine .bind _ fun ⟨_, o⟩ => ?_
    rcases o with _ | resp; · exact nofun
    refine .bind _ fun ⟨⟨_, o⟩, _⟩ => ?_
    rcases o with _ | ys; · exact nofun
    simp only
    split_ifs with e
    swap; · exact nofun
    refine (ih _).map fun o h ps hp => ?_
    obtain ⟨ps', e', rfl⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨h1, l, h2, h3⟩ := h ps' e'
    exact ⟨by simp [h1, List.map_fst_zip e.ge], req :: l, by simp [h2], h3⟩

theorem serve_requests {s : S.Servers} {sk pk} (hs : s.keys[0]? = some (some (sk, pk))) (ck t xss b) :
    serve S.servers (wrap S.noted (requests S M ck t xss) b) s =
      (·, s) <$> hon (booked S sk ck t xss b) := by
  induction xss generalizing b with
  | nil => rfl
  | cons xs xss ih =>
    simp only [requests, booked, wrap_bind, wrap_alone, serve_bind, serve_map, serve_alone, hon_bind,
      map_bind, bind_map_left, Functor.map_map]
    congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨req, st⟩; · rfl
    simp only [wrap_bind, wrap_call, noted, serve_bind, serve_map, serve_call, servers, onKey, hs,
      hon_bind, hon_map, map_bind, bind_map_left, Functor.map_map]
    congr 1; funext ⟨_, o⟩; rcases o with _ | resp; · rfl
    simp only [note, wrap_bind, wrap_alone, serve_bind, serve_map, serve_alone, hon_bind,
      map_bind, bind_map_left, Functor.map_map, Option.isSome_some, if_true]
    congr 1; funext ⟨⟨_, o⟩, _⟩; rcases o with _ | ys; · rfl
    simp only
    split_ifs
    · simp only [wrap_map, serve_map, ih, hon_map, Functor.map_map]
    · rfl

theorem serve_every {s : S.Servers} {sk pk} (hs : s.keys[0]? = some (some (sk, pk))) (t) (ps : Pairs) :
    serve (M := M) S.servers (every (ps.map fun io =>
      Prod.snd <$> call (RG := Srv.Ans Leak) (.check 0 t io.1 io.2))) s =
      (·, s) <$> hon (every (agree S sk t ps)) := by
  induction ps with
  | nil => rfl
  | cons io ps ih =>
    simp only [agree] at ih
    simp only [List.map_cons, every, agree, serve_bind, serve_map, serve_call, servers, onKey, hs,
      hon_bind, hon_map, map_bind, bind_map_left, Functor.map_map, ih]
    rfl

theorem after_clean (t b l) : (after S t b l).corrupt = b.corrupt ∧ (after S t b l).given = b.given := by
  induction l generalizing b with
  | nil => exact ⟨rfl, rfl⟩
  | cons r l ih =>
    have := ih (b.answer (0, t, S.reqId r))
    unfold Book.answer at this
    split_ifs at this with h <;> simpa [after, Book.answer, h] using this

/-- The honest client wins when `k` distinct pairs are one more than the game allows under `t'`, and
the key holder verifies alike under both tags. -/
theorem client_wins {t t' xss k} (hn : xss.flatten.Nodup) (hk : k ≤ xss.flatten.length)
    (hc : ∀ l, l.length = xss.length → (after S t { keys := 1 } l).cnt 0 t' * S.nOut + 1 = k)
    (ht : ∀ sk, S.verify sk t' = S.verify sk t) :
    M.run (hon (correct S t xss)) true ≤ S.omuAdv (client S M t t' xss k) := by
  classical
  let G : Comp Q R Bool := do
    let some (sk, pk) := (← S.keyGen (← Comp.coin S.seed)).2 | pure false
    let some ck := (← S.validate pk (some (S.ref sk))).2 | pure false
    let o ← booked S sk ck t xss { keys := 1 }
    if S.OneMore o.2 (0, t', (o.1.getD []).take k) then every (agree S sk t' ((o.1.getD []).take k))
    else pure false
  have e : Prod.fst <$> serve S.servers (S.omu (client S M t t' xss k)) {} = hon G := by
    simp only [G, omu, client, wrap_bind, wrap_call, noted, serve_bind, serve_map, serve_call,
      servers, newSeed, hon_bind, hon_map, map_bind, bind_map_left, bind_assoc, pure_def, hon_pure,
      pure_bind']
    congr 1; funext seed; congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨sk, pk⟩
    · simp [OneMore]; rfl
    simp only [note, Option.map_some, wrap_bind, wrap_alone, serve_bind, serve_map, serve_alone,
      hon_bind, map_bind, bind_map_left, bind_assoc, Functor.map_map]
    congr 1; funext ⟨_, o⟩; rcases o with _ | ck
    · simp [OneMore]; rfl
    simp only [wrap_bind, serve_bind]
    rw [serve_requests (sk := sk) (pk := pk) rfl]
    simp only [hon_bind, bind_map_left, bind_assoc, pure_def, wrap_pure, serve_pure, pure_bind']
    congr 1; funext o
    split_ifs
    · rw [serve_every (sk := sk) (pk := pk) rfl]; simp
    · rfl
  rw [omuAdv, real, e]
  refine run_hon_mono (val_mono' _ _ fun _ => val_mono' _ _ fun ⟨_, o⟩ => ?_)
  rcases o with _ | ⟨sk, pk⟩; · exact fun _ => le_rfl
  refine val_mono' _ _ fun ⟨_, o⟩ => ?_
  rcases o with _ | ck; · exact fun _ => le_rfl
  simp only [← fst_booked sk ck t xss { keys := 1 }, bind_map_left]
  refine val_mono _ (all_booked ..) fun ⟨o, b⟩ h s => ?_
  rcases o with _ | ps; · exact (val_false ..).trans_le zero_le
  obtain ⟨h1, l, h2, rfl⟩ := h ps rfl
  have hl : ps.length = xss.flatten.length := by rw [← h1, List.length_map]
  rw [if_pos ⟨by simp [(after_clean ..).1], by simpa [hc l h2, hl] using hk,
    by simpa [List.map_take, h1] using hn.sublist (List.take_sublist ..),
    by simp [(after_clean ..).2]⟩]
  simpa [agree, ht, List.map_take] using val_take _ (agree S sk t ps) k s

/-! ### Witnesses -/

variable (S) in
/-- A request is credited with one output less than it gives. -/
def lessOne : Scheme Q R Leak := { S with nOut := S.nOut - 1 }
variable (S) in
/-- All requests under one key and tag count once. -/
def countOnce : Scheme Q R Leak := { S with reqId := fun _ => [] }
variable (S) in
/-- Every party uses the tag `t₀`, whatever tag it is given. -/
def noTag (t₀ : Bytes) : Scheme Q R Leak :=
  { S with
    blind := fun ck _ => S.blind ck t₀
    blindEval := fun sk _ => S.blindEval sk t₀
    evaluate := fun sk _ => S.evaluate sk t₀
    verify := fun sk _ => S.verify sk t₀ }

theorem correct_lessOne (t xss) : correct (lessOne S) t xss = correct S t xss := by
  have : ∀ sk ck, sessions (lessOne S) sk ck t xss = sessions S sk ck t xss := fun sk ck => by
    induction xss with
    | nil => rfl
    | cons xs xss ih => simp only [sessions, ih]; exact congrArg (Comp.bind _) (by funext ⟨_, o⟩; cases o <;> rfl)
  simp only [correct, this]
  exact congrArg (Comp.bind _) (funext fun _ => congrArg (Comp.bind _) (by
    funext ⟨_, o⟩; rcases o with _ | _; · rfl
    exact congrArg (Comp.bind _) (by funext ⟨_, o⟩; cases o <;> rfl)))

theorem correct_countOnce (t xss) : correct (countOnce S) t xss = correct S t xss := by
  have : ∀ sk ck, sessions (countOnce S) sk ck t xss = sessions S sk ck t xss := fun sk ck => by
    induction xss with
    | nil => rfl
    | cons xs xss ih => simp only [sessions, ih]; exact congrArg (Comp.bind _) (by funext ⟨_, o⟩; cases o <;> rfl)
  simp only [correct, this]
  exact congrArg (Comp.bind _) (funext fun _ => congrArg (Comp.bind _) (by
    funext ⟨_, o⟩; rcases o with _ | _; · rfl
    exact congrArg (Comp.bind _) (by funext ⟨_, o⟩; cases o <;> rfl)))

theorem correct_noTag (t xss) : correct (noTag S t) t xss = correct S t xss := by
  have : ∀ sk ck, sessions (noTag S t) sk ck t xss = sessions S sk ck t xss := fun sk ck => by
    induction xss with
    | nil => rfl
    | cons xs xss ih => simp only [sessions, ih]; exact congrArg (Comp.bind _) (by funext ⟨_, o⟩; cases o <;> rfl)
  simp only [correct, this]
  exact congrArg (Comp.bind _) (funext fun _ => congrArg (Comp.bind _) (by
    funext ⟨_, o⟩; rcases o with _ | _; · rfl
    exact congrArg (Comp.bind _) (by funext ⟨_, o⟩; cases o <;> rfl)))

/-- The count is tight: one honest request gives `nOut` valid pairs. -/
theorem lessOne_broken {t xs} (hn : xs.Nodup) (hl : xs.length = S.nOut) (h0 : 0 < S.nOut) :
    M.run (hon (correct S t [xs])) true ≤
      (lessOne S).omuAdv (client (lessOne S) M t t [xs] S.nOut) :=
  correct_lessOne (S := S) t _ ▸ client_wins (S := lessOne S) (by simpa using hn) (by simp [hl]) (fun l h => by
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 h
    simp [after, Book.answer, lessOne]; omega) fun _ => rfl

/-- Two honest requests win if only the first counts. -/
theorem countOnce_broken {t xs xs'} (hn : (xs ++ xs').Nodup) (hl : xs.length = S.nOut)
    (hl' : 0 < xs'.length) :
    M.run (hon (correct S t [xs, xs'])) true ≤
      (countOnce S).omuAdv (client (countOnce S) M t t [xs, xs'] (S.nOut + 1)) :=
  correct_countOnce (S := S) t _ ▸ client_wins (S := countOnce S) (by simpa using hn) (by simp; omega) (fun l h => by
    obtain ⟨r, r', rfl⟩ := List.length_eq_two.1 h
    simp [after, Book.answer, countOnce]) fun _ => rfl

/-- One honest request under `t₀` wins under any other tag if the tag is not bound. -/
theorem noTag_broken {t₀ t xs} (ht : t ≠ t₀) (hn : xs.Nodup) (hl : 0 < xs.length) :
    M.run (hon (correct S t₀ [xs])) true ≤
      (noTag S t₀).omuAdv (client (noTag S t₀) M t₀ t [xs] 1) :=
  correct_noTag (S := S) t₀ _ ▸ client_wins (S := noTag S t₀) (by simpa using hn) (by simp; omega) (fun l h => by
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 h
    simp [after, Book.answer, ht]) fun _ => rfl

/-- The unchanged scheme falls to a forger that can compute the function of the public key, so a
bound must carry a hardness assumption. -/
theorem solver_wins (t x) : M.run (hon (defined S t x)) true = S.omuAdv (solver S M t x) := by
  classical
  rw [omuAdv, real]
  congr 2
  simp only [defined, omu, solver, wrap_bind, wrap_call, noted, serve_bind, serve_map, serve_call,
    servers, newSeed, hon_bind, hon_map, map_bind, bind_map_left, bind_assoc, pure_def, hon_pure,
    pure_bind']
  congr 1; funext seed; congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨sk, pk⟩
  · simp [OneMore]; rfl
  simp only [note, Option.map_some, wrap_bind, wrap_alone, serve_bind, serve_map, serve_alone,
    hon_bind, map_bind, bind_map_left, bind_assoc, Functor.map_map, pure_def, wrap_pure, serve_pure,
    pure_bind']
  congr 1; funext o; rcases o with _ | y
  · simp [OneMore]; rfl
  · rw [if_pos (by simp [OneMore]), serve_every (sk := sk) (pk := pk) rfl]; simp

theorem corrupt_stays {α} (B : M.Adv Srv (Srv.Ans Leak) α) {i} {b : Book} (hb : i ∈ b.corrupt) :
    All (fun o => i ∈ o.2.corrupt) (wrap S.noted B b) := by
  induction B generalizing b with
  | pure a => exact hb
  | sample p k ih => exact fun x => ih x hb
  | query q k ih =>
    rcases q with q | q
    · exact fun r => ih r hb
    · refine fun r => ih r (b := S.note b q r) ?_
      cases q <;> simp only [note, Book.answer] <;> (try split_ifs) <;> simp [hb]

/-- A forgery under a key that was corrupted never counts. -/
theorem corrupt_loses (src) (B : Option Bytes → M.Adv Srv (Srv.Ans Leak) (Bytes × Pairs)) :
    S.omuAdv (call (RG := Srv.Ans Leak) (.key src) >>= fun _ =>
      call (RG := Srv.Ans Leak) (.corrupt 0) >>= fun sk => (0, ·) <$> B sk) = 0 := by
  have : All (· = false) (S.omu (call (RG := Srv.Ans Leak) (.key src) >>= fun _ =>
      call (RG := Srv.Ans Leak) (.corrupt 0) >>= fun sk => (0, ·) <$> B sk)) := by
    simp only [omu, wrap_bind, wrap_call, noted, wrap_map, bind_map_left, bind_assoc]
    refine .bind _ fun _ => .bind _ fun sk =>
      (corrupt_stays (i := 0) _ (by simp [note])).bind' fun o ho => ?_
    rw [if_neg fun h => h.1 ho]; rfl
  rw [omuAdv, real, ← pr_true_eq]
  refine pr_eq_zero fun o ho => ?_
  simp only [Model.run, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
  obtain ⟨s, -, x, hx, rfl⟩ := ho
  simp [((this.sim _ _).map (P' := (· = false)) fun _ h => h).run _ s x hx]

/-! ### What the forgers cost -/

theorem cost_alone {G : Type} {RG : G → Type} {α} {c : Comp Q R α} {a n : ℕ} {e : M.E → ℕ} {w : G → ℕ}
    (h : c.Cost (fun _ => a) n) :
    (alone (RG := RG) (hon (M := M) c)).Cost (Sum.elim (Sum.elim e fun _ => a) w) n :=
  Cost.subst (w := Sum.elim e fun _ => a) (fun q => Cost.ask (Sum.inl q))
    (Cost.subst (w := fun _ => a) (fun q => Cost.ask (Sum.inr q)) h)

theorem calls_alone {G : Type} {RG : G → Type} {α} (c : M.Prog α) (w : G → ℕ) :
    Calls (alone (RG := RG) c) w 0 := Cost.subst (fun _ => Cost.ask _) (Cost.zero c)

theorem requests_cost {v : (M.E ⊕ Q) ⊕ Srv → ℕ} {b f e : ℕ}
    (hb : ∀ ck t xs, (alone (RG := Srv.Ans Leak) (hon (M := M) (S.blind ck t xs))).Cost v b)
    (hf : ∀ st r, (alone (RG := Srv.Ans Leak) (hon (M := M) (S.finalize st r))).Cost v f)
    (he : ∀ t r, v (.inr (.eval 0 t r)) ≤ e) (ck t xss) :
    (requests S M ck t xss).Cost v (xss.length * (b + e + f)) := by
  induction xss with
  | nil => exact .pure _ _
  | cons xs xss ih =>
    refine (hb ..).bind' (m := e + (f + xss.length * (b + e + f))) (fun ⟨_, o⟩ => ?_)
      (by simp [Nat.succ_mul]; omega)
    rcases o with _ | ⟨req, st⟩; · exact .pure _ _
    refine ((Cost.ask _).mono (he t req)).bind fun ⟨_, o⟩ => ?_
    rcases o with _ | resp; · exact .pure _ _
    refine (hf ..).bind fun ⟨⟨_, o⟩, _⟩ => ?_
    rcases o with _ | ys; · exact .pure _ _
    simp only
    split_ifs; exacts [ih.map _, .pure _ _]

theorem client_cost {v : (M.E ⊕ Q) ⊕ Srv → ℕ} {a b f e : ℕ}
    (ha : ∀ pk r, (alone (RG := Srv.Ans Leak) (hon (M := M) (S.validate pk r))).Cost v a)
    (hb : ∀ ck t xs, (alone (RG := Srv.Ans Leak) (hon (M := M) (S.blind ck t xs))).Cost v b)
    (hf : ∀ st r, (alone (RG := Srv.Ans Leak) (hon (M := M) (S.finalize st r))).Cost v f)
    (he : ∀ t r, v (.inr (.eval 0 t r)) ≤ e) (t t' xss k) :
    (client S M t t' xss k).Cost v (v (.inr (.key none)) + (a + xss.length * (b + e + f))) := by
  refine (Cost.ask _).bind fun ⟨_, o⟩ => ?_
  rcases o with _ | ⟨pk, ref⟩; · exact .pure _ _
  refine (ha ..).bind fun ⟨_, o⟩ => ?_
  rcases o with _ | ck; · exact .pure _ _
  exact (requests_cost hb hf he ..).bind' (m := 0) (fun _ => .pure _ _) le_rfl

/-- The client makes one key call and one `eval` call per session, and no other call. -/
theorem client_calls (w : Srv → ℕ) {e : ℕ} (he : ∀ t r, w (.eval 0 t r) ≤ e) (t t' xss k) :
    Calls (client S M t t' xss k) w (w (.key none) + xss.length * e) := by
  simpa [Calls] using client_cost (v := Sum.elim (fun _ => 0) w) (fun _ _ => calls_alone ..)
    (fun _ _ _ => calls_alone ..) (fun _ _ => calls_alone ..) he t t' xss k

/-- The client makes the hash calls of one validation and of its sessions. -/
theorem client_hashes {a b f : ℕ} (ha : ∀ pk r, (S.validate pk r).QBound a)
    (hb : ∀ ck t xs, (S.blind ck t xs).QBound b) (hf : ∀ st r, (S.finalize st r).QBound f)
    (t t' xss k) : Hashes (client S M t t' xss k) (a + xss.length * (b + f)) := by
  simpa [Hashes] using client_cost (e := 0)
    (v := Sum.elim (Sum.elim M.cost fun _ => 1) fun _ => 0) (fun _ _ => cost_alone (ha ..))
    (fun _ _ _ => cost_alone (hb ..)) (fun _ _ => cost_alone (hf ..)) (fun _ _ => le_rfl) t t' xss k

/-- The solver calls `key` only. -/
theorem solver_calls (w : Srv → ℕ) (t x) : Calls (solver S M t x) w (w (.key none)) := by
  refine (Cost.ask _).bind' (m := 0) (fun ⟨_, o⟩ => ?_) le_rfl
  rcases o with _ | ⟨pk, ref⟩; · exact .pure _ _
  exact (calls_alone ..).bind' (m := 0) (fun _ => .pure _ _) le_rfl

end Sylvanite.Witness.Omu

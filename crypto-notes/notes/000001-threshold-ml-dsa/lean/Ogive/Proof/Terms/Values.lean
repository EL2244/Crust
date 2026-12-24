import Ogive.Proof.Terms.Basic
import Common.Tools.Prog
import Common.Tools.Law
/-! # Terms at fixed tables: the values of handles and the answers of the hosts -/
noncomputable section
namespace Ogive.Terms
open Classical Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {𝒯 : Terms} {late : Bool} {a a' : 𝒯.Vals} {s : 𝒯.State} {α : Type}

/-! ## Values -/
theorem cast_point (g : (z : 𝒯.Z) → 𝒯.W z) {h : 𝒯.H} (e : ∀ d ∈ 𝒯.needs h, a d = a' d) :
    cast (𝒯.same h a) (g (𝒯.point h a)) = cast (𝒯.same h a') (g (𝒯.point h a')) := by
  have key (z : 𝒯.Z) (p : 𝒯.W z = 𝒯.V h) (z' : 𝒯.Z) (p' : 𝒯.W z' = 𝒯.V h) (e : z = z') : cast p (g z) = cast p' (g z') := by subst e; rfl
  exact key _ _ _ _ (𝒯.point_local h a a' e)
/-- Each handle has its own value o where it has one, and else the value of the oracle g at its point. -/
def Solves (g : (z : 𝒯.Z) → 𝒯.W z) (o : Tab 𝒯.V) (v : 𝒯.Vals) : Prop := ∀ h, v h = (o h).getD (cast (𝒯.same h v) (g (𝒯.point h v)))
theorem Solves.unique {g : (z : 𝒯.Z) → 𝒯.W z} {o : Tab 𝒯.V} (h : Solves g o a) (h' : Solves g o a') : a = a' := by
  have key (n : ℕ) : ∀ x, 𝒯.rank x < n → a x = a' x := by
    induction n with
    | zero => exact fun _ m => (Nat.not_lt_zero _ m).elim
    | succ n ih => exact fun x m => by rw [h x, h' x, cast_point g fun d hd => ih d (lt_of_lt_of_le (𝒯.rank_lt x d hd) (Nat.lt_succ_iff.1 m))]
  exact funext fun x => key _ x (Nat.lt_succ_self _)
section
variable {Q : Type} {R : Q → Type} (G : (c : Q) → R c) {r : (h : 𝒯.H) → Prog Q R (𝒯.V h)}
  {pub : (z : 𝒯.Z) → Prog Q R (𝒯.W z)} {mine : (h : 𝒯.H) → Option (Prog Q R (𝒯.V h))}
theorem eval_values {l : List 𝒯.H} {d : 𝒯.H} (m : d ∈ l) : eval G (values r l) d = eval G (r d) := by
  induction l with
  | nil => cases m
  | cons x l ih =>
    simp only [values, eval_bind, eval_map]
    by_cases e : d = x
    · subst e; exact update_self ..
    · rw [update_of_ne e]; exact ih ((List.mem_cons.1 m).resolve_left e)
theorem noDraw_values (hr : ∀ h, NoDraw (r h)) (l : List 𝒯.H) : NoDraw (values r l) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact noDraw_bind (hr x) fun _ => noDraw_map _ ih
theorem noDraw_worth (hp : ∀ z, NoDraw (pub z)) (hm : ∀ h, ∀ p ∈ mine h, NoDraw p) (n : ℕ) (h : 𝒯.H) : NoDraw (worth pub mine n h) := by
  induction n generalizing h with
  | zero => trivial
  | succ n ih =>
    unfold worth
    cases e : mine h with
    | none => exact noDraw_bind (noDraw_values ih _) fun _ => noDraw_map _ (hp _)
    | some p => exact hm h p e
theorem eval_worth_succ (n : ℕ) (h : 𝒯.H) : eval G (worth pub mine (n + 1) h) = ((mine h).map (eval G)).getD
    (cast (𝒯.same h fun d => eval G (worth pub mine n d)) (eval G (pub (𝒯.point h fun d => eval G (worth pub mine n d))))) := by
  rw [worth]
  cases mine h with
  | some p => rfl
  | none =>
    simp only [Option.getD_none, Option.map_none, eval_bind, eval_map]
    exact cast_point (fun z => eval G (pub z)) fun d hd => eval_values G hd
theorem eval_worth {n m : ℕ} {h : 𝒯.H} (hn : 𝒯.rank h < n) (hm : 𝒯.rank h < m) : eval G (worth pub mine n h) = eval G (worth pub mine m h) := by
  induction n generalizing m h with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hm)
    rw [eval_worth_succ, eval_worth_succ, cast_point (fun z => eval G (pub z)) fun d hd =>
      ih (lt_of_lt_of_le (𝒯.rank_lt h d hd) (Nat.lt_succ_iff.1 hn)) (lt_of_lt_of_le (𝒯.rank_lt h d hd) (Nat.lt_succ_iff.1 hm))]
theorem solves_worth : Solves (fun z => eval G (pub z)) (fun h => (mine h).map (eval G)) fun h => eval G (worth pub mine (𝒯.rank h + 1) h) := fun h => by
  beta_reduce
  rw [eval_worth_succ, cast_point (fun z => eval G (pub z)) fun d hd => eval_worth G (𝒯.rank_lt h d hd) (Nat.lt_succ_self _)]
end
variable (𝒯) in
/-- Tables for the public oracles and the cells of handles. -/
abbrev Table := (c : 𝒯.Z ⊕ 𝒯.H) → Two 𝒯.W 𝒯.V c
def Table.pub (G : 𝒯.Table) (z : 𝒯.Z) : 𝒯.W z := G (.inl z)
def Table.cell (G : 𝒯.Table) (h : 𝒯.H) : 𝒯.V h := G (.inr h)
variable (late) in
/-- The values of handles at fixed tables. -/
def val (G : 𝒯.Table) : 𝒯.Vals := fun h => eval G (worth pub (fun h => if late ∧ 𝒯.own h then some (cell h) else none) (𝒯.rank h + 1) h)
/-- The values in the plain world. -/
def val₀ (g : (z : 𝒯.Z) → 𝒯.W z) : 𝒯.Vals := fun h => eval g (worth call (fun _ => none) (𝒯.rank h + 1) h)
variable (G : 𝒯.Table) (g : (z : 𝒯.Z) → 𝒯.W z)
@[simp] theorem eval_pub (z : 𝒯.Z) : eval G (pub z) = G.pub z := rfl
@[simp] theorem eval_cell (h : 𝒯.H) : eval G (cell h) = G.cell h := rfl
theorem val_eq (h : 𝒯.H) :
    val late G h = if late ∧ 𝒯.own h then G.cell h else cast (𝒯.same h (val late G)) (G.pub (𝒯.point h (val late G))) := by
  refine (solves_worth G h).trans ?_
  split_ifs with m
  · simp only [if_pos m]; rfl
  · simp only [if_neg m]; rfl
theorem val_own {h : 𝒯.H} (m : 𝒯.own h) : val true G h = G.cell h := (val_eq G h).trans (if_pos ⟨rfl, m⟩)
theorem val_kept {h : 𝒯.H} (m : ¬ 𝒯.own h) : val late G h = cast (𝒯.same h (val late G)) (G.pub (𝒯.point h (val late G))) :=
  (val_eq G h).trans (if_neg fun k => m k.2)
theorem val_unique {v : 𝒯.Vals} (hv : ∀ h, v h = if late ∧ 𝒯.own h then G.cell h else cast (𝒯.same h v) (G.pub (𝒯.point h v))) : val late G = v := by
  have key {v : 𝒯.Vals} (hv : ∀ h, v h = if late ∧ 𝒯.own h then G.cell h else cast (𝒯.same h v) (G.pub (𝒯.point h v))) :
      Solves G.pub (fun h => if late ∧ 𝒯.own h then some (G.cell h) else none) v := fun h => by
    rw [hv h]; beta_reduce; split_ifs <;> rfl
  exact (key (val_eq G)).unique (key hv)
theorem val₀_eq (h : 𝒯.H) : val₀ g h = cast (𝒯.same h (val₀ g)) (g (𝒯.point h (val₀ g))) := solves_worth g h
theorem val₀_unique {v : 𝒯.Vals} (hv : ∀ h, v h = cast (𝒯.same h v) (g (𝒯.point h v))) : val₀ g = v :=
  Solves.unique (g := g) (o := fun _ => none) (val₀_eq g) hv
theorem val_false : val false G = val₀ G.pub := (val₀_unique _ fun h => (val_eq G h).trans (if_neg (by simp))).symm

/-! ## Answers -/
/-- The answer to a call, from the oracle g, the values a and the written values T. -/
def answer (a : 𝒯.Vals) (T : Tab 𝒯.W) : (x : 𝒯.Call) → x.Reply
  | .ask z => (T z).getD (g z)
  | .make _ | .bind _ | .unlock _ | .note _ => ()
  | .get h => a h | .look b => 𝒯.view b a | .test t => decide (𝒯.holds t a)
theorem eval_reply (T : Tab 𝒯.W) (x : 𝒯.Call) : eval g (reply a T x) = answer g a T x := by
  cases x with
  | ask z => simp only [reply, answer]; cases T z <;> rfl
  | _ => rfl
theorem noDraw_reply (T : Tab 𝒯.W) (x : 𝒯.Call) : NoDraw (reply a T x) := by
  cases x with
  | ask z => simp only [reply]; cases T z; exacts [noDraw_call _, trivial]
  | _ => trivial
theorem answer_congr {T : Tab 𝒯.W} {x : 𝒯.Call} (n : ∀ d ∈ x.names, a d = a' d) : answer g a T x = answer g a' T x := by
  rw [← eval_reply, ← eval_reply, reply_congr n]
variable (late) in
/-- The written values that public calls read. -/
def State.shown (s : 𝒯.State) : Tab 𝒯.W := if late then s.written else fun _ => none
@[simp] theorem State.shown_true : s.shown true = s.written := rfl
@[simp] theorem State.shown_false : s.shown false = fun _ => none := rfl
variable (late) in
/-- A call at fixed tables. -/
def step (x : 𝒯.Call) (s : 𝒯.State) : x.Reply × 𝒯.State :=
  (answer G.pub (val late G) (s.shown late) x, s.next (val late G) x (answer G.pub (val late G) (s.shown late) x))
theorem noDraw_pub (z : 𝒯.Z) : NoDraw (pub z) := fun _ => trivial
theorem noDraw_cell (h : 𝒯.H) : NoDraw (cell h) := fun _ => trivial
theorem noDraw_host (x : 𝒯.Call) (s : 𝒯.State) : NoDraw (host late x s) := by
  refine noDraw_bind (noDraw_values (fun _ => noDraw_worth noDraw_pub (fun h p m => ?_) _ _) _)
    fun _ => noDraw_map _ (noDraw_via (noDraw_reply _ _) noDraw_pub)
  split_ifs at m
  · cases m; exact noDraw_cell _
  · cases m
theorem eval_host (x : 𝒯.Call) (s : 𝒯.State) : eval G (host late x s) = step late G x s := by
  simp only [host, eval_bind, eval_map, eval_via, eval_reply, step]
  rw [answer_congr _ fun d m => eval_values G (List.mem_append_left _ m), State.next_congr (fun d m => eval_values G m)]
  rfl
theorem fixed_host (x : 𝒯.Call) (s : 𝒯.State) : fixed G (host late x s) = .pure (step late G x s) := by
  rw [fixed_eval G (noDraw_host x s), eval_host]
/-- The answers of the plain world, as code. -/
def simple (x : 𝒯.Call) : Prog 𝒯.Z 𝒯.W x.Reply := do
  reply (← values (fun h => worth call (fun _ => none) (𝒯.rank h + 1) h) x.names) (fun _ => none) x
theorem noDraw_simple (x : 𝒯.Call) : NoDraw (simple x) :=
  noDraw_bind (noDraw_values (fun _ => noDraw_worth (fun _ => noDraw_call _) (fun _ _ m => by cases m) _ _) _) fun _ => noDraw_reply _ _
theorem eval_simple (x : 𝒯.Call) : eval g (simple x) = answer g (val₀ g) (fun _ => none) x := by
  simp only [simple, eval_bind, eval_reply]
  exact answer_congr _ fun d m => eval_values g m
theorem plain_eq : 𝒯.plain = box 𝒯.ν () (fun x u => (·, u) <$> simple x) fun _ => True := by
  unfold plain simple
  congr 1; funext x u; exact (_root_.map_bind ..).symm

/-! ## Callers at fixed tables -/
theorem fixed_serve (p : Prog 𝒯.Call Call.Reply α) (s : 𝒯.State) :
    fixed G (p.serve (host late) s) = lawWith (fun x s => .pure (step late G x s)) p s := by
  induction p generalizing s with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    refine (fixed_bind G (host late x s) _).trans ?_
    rw [fixed_host]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem fixed_via (p : Prog 𝒯.Call Call.Reply α) : fixed g (p.via simple) = fixed (answer g (val₀ g) fun _ => none) p := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    refine (fixed_bind g (simple x) _).trans ?_
    rw [fixed_eval g (noDraw_simple x), PMF.pure_bind, eval_simple]
    exact ih _
theorem eval_via_simple (p : Prog 𝒯.Call Call.Reply α) : eval g (p.via simple) = eval (answer g (val₀ g) fun _ => none) p := by
  simp only [eval_via, eval_simple]
variable (late) in
/-- The result and the last state of code with no draw. -/
def runs (p : Prog 𝒯.Call Call.Reply α) (s : 𝒯.State) : α × 𝒯.State := eval G (p.serve (host late) s)
theorem fixed_runs {p : Prog 𝒯.Call Call.Reply α} (h : NoDraw p) (s : 𝒯.State) : fixed G (p.serve (host late) s) = .pure (runs late G p s) :=
  fixed_eval G (noDraw_serve h noDraw_host s)
@[simp] theorem runs_pure (b : α) : runs late G (pure b) s = (b, s) := rfl
@[simp] theorem runs_call (x : 𝒯.Call) : runs late G (call x) s = step late G x s := by rw [runs, serve_call, eval_host]
@[simp] theorem runs_bind {β : Type} (p : Prog 𝒯.Call Call.Reply α) (f : α → Prog 𝒯.Call Call.Reply β) :
    runs late G (p >>= f) s = runs late G (f (runs late G p s).1) (runs late G p s).2 := by simp only [runs, serve_seq, eval_bind]
@[simp] theorem runs_map {β : Type} (f : α → β) (p : Prog 𝒯.Call Call.Reply α) :
    runs late G (f <$> p) s = (f (runs late G p s).1, (runs late G p s).2) := by simp only [runs, serve_map, eval_map]
end Ogive.Terms

import Graupel.Keygen.Links.Statement.Committees
import Graupel.Keygen.Links.Proof.Tidy
import Common.OracleGames.Proof.Law
/-! # One system counts, and the calls of the reductions -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Function Common
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_via costs_serve)
open Counts (Weighs)

section
variable {Z α β γ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem lazy_right (p : Prog Z V α) {f f' : α → Prog Z V β} (e : ∀ a T, lazy ν (f a) T = lazy ν (f' a) T) (T) :
    lazy ν (p >>= f) T = lazy ν (p >>= f') T := by simp only [lazy_bind, e]
theorem lazy_known {z : Z} {v : V z} (p : Prog Z V α) (f : V z → α → Prog Z V β) {T : Tab V} (h : T z = some v) :
    lazy ν (p >>= fun a => .ask z fun w => f w a) T = lazy ν (p >>= f v) T := by
  induction p generalizing T with
  | ret a => exact lazy_ask_some _ h
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b h)
  | ask y k ih =>
    rw [Prog.ask_seq, Prog.ask_seq]
    cases e : T y with
    | some w => rw [lazy_ask_some _ e, lazy_ask_some _ e, ih w h]
    | none => rw [lazy_ask_none _ e, lazy_ask_none _ e]; exact congrArg _ (funext fun w => ih w (ext_update e w z v h))
/-- Under random oracles, two programs that do not read each other may run in either order. -/
theorem lazy_comm (q : Prog Z V α) (p : Prog Z V β) (f : α → β → Prog Z V γ) (T) :
    lazy ν (q >>= fun a => p >>= f a) T = lazy ν (p >>= fun b => q >>= fun a => f a b) T := by
  induction q generalizing T with
  | ret a => rfl
  | draw l k ih =>
    exact (congrArg l.bind (funext fun c => ih c T)).trans
      ((Prog.Same.sample_comm l p fun c b => k c >>= fun a => f a b).lazy_eq ν T)
  | ask z k ih =>
    simp only [Prog.ask_seq]
    cases e : T z with
    | some v => rw [lazy_ask_some _ e, ih, lazy_known p (fun w b => k w >>= fun a => f a b) e]
    | none =>
      rw [lazy_ask_none _ e, ← fill _ e]
      exact congrArg _ (funext fun v => by rw [ih, lazy_known p (fun w b => k w >>= fun a => f a b) (update_self ..)])
theorem lazy_after (p : Prog Z V β) (q : Prog Z V α) (T) : lazy ν (p >>= fun b => q >>= fun _ => pure b) T = lazy ν p T := by
  refine (lazy_right p (f' := pure) (fun b T => ?_) T).trans (by rw [bind_pure])
  exact (lazy_map (fun _ => b) q T).trans (PMF.map_const ..)
theorem lazy_before (q : Prog Z V α) (p : Prog Z V β) (T) : lazy ν (q >>= fun _ => p >>= pure) T = lazy ν p T :=
  (lazy_comm q p (fun _ => pure) T).trans (lazy_after p q T)
theorem pr_lazy {p p' : Prog Z V Prop} (e : ∀ T, lazy ν p T = lazy ν p' T) : (Env.random ν).Pr p = (Env.random ν).Pr p' := by
  rw [Env.Pr, Env.Pr, Env.law_random, Env.law_random, e]
end
theorem serve_twice {Q Q' Q'' α σ τ ρ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (abs : σ → τ → ρ)
    {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {h : (x : Q') → τ → Prog Q'' R'' (R' x × τ)} {k : (x : Q) → ρ → Prog Q'' R'' (R x × ρ)}
    (e : ∀ x s t, (fun r => (r.1.1, abs r.1.2 r.2)) <$> (g x s).serve h t = k x (abs s t)) (p : Prog Q R α) (s t) :
    (fun r => (r.1.1, abs r.1.2 r.2)) <$> (p.serve g s).serve h t = p.serve k (abs s t) := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, ← e, bind_map_left, _root_.map_bind, ih]

attribute [local irreducible] Strings.draw
namespace System
variable {α β : Type} (S S' : System α)
def host (x : Strings) : (y : Public ⊕ S.Q) → S.S → Open (Two Public.Ans S.R y × S.S)
  | .inl z, s => .ask z fun r => .ret (r, s) | .inr y, s => S.answer x y s
def run (A : S.Adversary) : Open (α × S.S) := Strings.draw >>= fun x => S.init x >>= fun s => (A x).serve (S.host x) s
theorem chance_eq (A : S.Adversary) : S.chance A = (Env.random Public.dist).Pr (S.run A >>= fun r => S.last r.1 r.2) := by
  simp only [run, LawfulMonad.bind_assoc]; rfl
theorem host_open (x) (p : Open β) (s) : (p.via fun z => .ask (.inl z) .ret).serve (S.host x) s = (·, s) <$> p := by
  rw [serve_via, ← via_self p, ← serve_still, via_self]; rfl
variable {S S'} (A : (S.both S').Adversary)
theorem run_left : S.run (left A) = (fun r => (r.1, r.2.1)) <$> (S.both S').run A := by
  simp only [run, left, both, serve_seq, host_open, _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_map]
  refine bind_congr fun x => bind_congr fun s => bind_congr fun s' => ?_
  rw [← serve_twice (fun s' s => (s, s')) (h := S.host x), Functor.map_map]
  rintro (z | y | y) s' s
  · rfl
  · exact (_root_.map_bind _ (S.answer x y s) _).trans rfl
  · exact (congrArg _ (host_open ..)).trans (Functor.map_map ..)
theorem run_right (f : α × S'.S → Open β) (T) : lazy Public.dist (S'.run (right A) >>= f) T =
    lazy Public.dist ((S.both S').run A >>= fun r => f (r.1, r.2.2)) T := by
  simp only [run, right, both, serve_seq, host_open, bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_map]
  refine lazy_right _ (fun x T => (lazy_comm ..).trans (congrArg (lazy _ · T) (bind_congr fun s => bind_congr fun s' => ?_))) T
  rw [← serve_twice (fun s s' => (s, s')) (h := S'.host x), bind_map_left]
  rintro (z | y | y) s s'
  · rfl
  · exact (congrArg _ (host_open ..)).trans (Functor.map_map ..)
  · exact (_root_.map_bind _ (S'.answer x y s') _).trans rfl
theorem both_le : (S.both S').chance A ≤ S.chance (left A) + S'.chance (right A) := by
  let P : Open (Prop × Prop) := (S.both S').run A >>= fun r => S.last r.1 r.2.1 >>= fun p => S'.last r.1 r.2.2 >>= fun p' => pure (p, p')
  have e : (S.both S').chance A = (Env.random Public.dist).Pr ((fun t => t.1 ∨ t.2) <$> P) := by
    simp only [chance_eq, P, _root_.map_bind, map_pure]
  refine e.trans_le ((Env.pr_le_add_of_imp _ P (B := Prod.fst) (C := Prod.snd) fun _ _ => id).trans_eq ?_)
  simp only [chance_eq, P, run_left, _root_.map_bind, map_pure, bind_map_left]
  exact congrArg₂ _ (pr_lazy (lazy_right _ fun _ => lazy_after _ _))
    (pr_lazy fun T => (lazy_right _ (fun _ => lazy_before _ _) T).trans (run_right A (fun r => S'.last r.1 r.2) T).symm)
theorem all_le (l : List (System α)) : ∀ A, (all l).chance A ≤ total l A := by
  induction l with
  | nil =>
    refine fun A => (chance_eq _ A).trans_le (le_of_eq ?_)
    refine (pr_lazy (p' := pure False) fun T => (lazy_map (fun _ => False) _ T).trans (PMF.map_const ..)).trans ?_
    simp [Env.Pr, Env.law_pure, total]
  | cons S l ih => exact fun A => (both_le A).trans (add_le_add le_rfl (ih _))

/-! ## Calls -/
variable (S) in
/-- The start makes no call that has a weight, and the calls in the answer to a move y weigh w y at most. -/
def Light (o : Public → ℕ) (w : S.Q → ℕ) : Prop := ∀ x, Weighs o (S.init x) 0 ∧ ∀ y s, Weighs o (S.answer x y s) (w y)
variable {A} {o : Public → ℕ} {w : S.Q → ℕ} {w' : S'.Q → ℕ} {c : S.Q → Bool} {c' : S'.Q → Bool} {n : ℕ} {x : Strings}
theorem Light.both (h : S.Light o w) (h' : S'.Light o w') : (S.both S').Light o (Sum.elim w w') := fun x =>
  ⟨costs_add (m := 0) (h x).1 fun _ => costs_add (m := 0) (h' x).1 fun _ => trivial,
    fun | .inl _, _ => costs_map ((h x).2 ..) | .inr _, _ => costs_map ((h' x).2 ..)⟩
theorem weighs_open {Q : Type} {R : Q → Type} (w : Q → ℕ) {p : Open β} (h : Weighs o p n) :
    Weighs (Sum.elim o w) (p.via fun z => (.ask (.inl z) .ret : Prog _ (Two Public.Ans R) _)) n :=
  costs_via (fun _ => ⟨le_rfl, fun _ => trivial⟩) h
/-- The reductions do not raise the weight. -/
theorem weighs_left (h : S'.Light o w') (u : Weighs (Sum.elim o (Sum.elim w w')) (A x) n) : Weighs (Sum.elim o w) (left A x) n := by
  refine costs_le (weighs_open w (h x).1) (fun _ => costs_map (costs_serve ?_ u _)) (zero_add n).le
  rintro (z | y | y) s
  exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, weighs_open w ((h x).2 ..)]
theorem weighs_right (h : S.Light o w) (u : Weighs (Sum.elim o (Sum.elim w w')) (A x) n) : Weighs (Sum.elim o w') (right A x) n := by
  refine costs_le (weighs_open w' (h x).1) (fun _ => costs_map (costs_serve ?_ u _)) (zero_add n).le
  rintro (z | y | y) s
  exacts [⟨le_rfl, fun _ => trivial⟩, weighs_open w' ((h x).2 ..), ⟨le_rfl, fun _ => trivial⟩]
theorem calls_open {Q : Type} {R : Q → Type} (c : Q → Bool) (p : Open β) :
    (p.via fun z => (.ask (.inl z) .ret : Prog _ (Two Public.Ans R) _)).Calls (Sum.elim (fun _ => false) c) 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
/-- The reductions add no move, on any path. -/
theorem calls_left (u : (A x).Calls (Sum.elim (fun _ => false) (Sum.elim c c')) n) : (left A x).Calls (Sum.elim (fun _ => false) c) n := by
  refine (calls_open c _).bind_le (fun _ => (Prog.Calls.serve (k := 1) ?_ u _).map) (by omega)
  rintro (z | y | y) s
  exacts [⟨le_rfl, fun _ => trivial⟩, ⟨(one_mul _).ge, fun _ => trivial⟩, (calls_open c _).mono (Nat.zero_le _)]
theorem calls_right (u : (A x).Calls (Sum.elim (fun _ => false) (Sum.elim c c')) n) : (right A x).Calls (Sum.elim (fun _ => false) c') n := by
  refine (calls_open c' _).bind_le (fun _ => (Prog.Calls.serve (k := 1) ?_ u _).map) (by omega)
  rintro (z | y | y) s
  exacts [⟨le_rfl, fun _ => trivial⟩, (calls_open c' _).mono (Nat.zero_le _), ⟨(one_mul _).ge, fun _ => trivial⟩]
end System
end Graupel.Keygen.Links

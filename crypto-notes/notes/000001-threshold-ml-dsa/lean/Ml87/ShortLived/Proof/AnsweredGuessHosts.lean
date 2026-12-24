import Ml87.ShortLived.Proof.AnsweredPlan
import Ml87.ShortLived.Proof.Ends
import Ml87.ShortLived.Proof.EnvClears
import Ml87.Common.Tools.Prog
-- A copy of `ShortLived.Proof.AnsweredGuessHosts` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The guess of the session that was left: the hosts at a fixed function

At a fixed function in place of `H`, one host plays the game and keeps the slots that count and each session's high part.
While slot `i` does not count, the signer below `skip i` is that host's signer with slot `i` blank. -/
noncomputable section
namespace ShortLived.Answered.Guessing
open Common Common.KeyOnly ShortLived Classical Finset Function
open scoped ENNReal
variable {S : Signer} {α : Type} (g : Bytes → Out) (a : Rho × Mat)

abbrev fx (g : Bytes → Out) (p : Prg α) : PMF α := fixed (V := fun _ => Out) g p
/-- What a session shows of its nonce. -/
def shown (r : ZMod 512) (y : Pair) : S.X := S.form (image a.2 (rotP r y))
def session (t : Vec 8 Fq) (msg : Bytes) (r : ZMod 512) (o : S.Off) (y : Pair) : Session :=
  ⟨muOf g (PK.of a t) msg, sampleInBall (g (take 64 (g (muOf g (PK.of a t) msg ++ w1Encode (S.point o (shown a r y)))))), y.1, r⟩
/-- The signer's steps at the function `g`. -/
def stepP : (x : Move S.X S.Off) → State S → PMF (x.Reply × State S)
  | .hash x, st => .pure (g x, st)
  | .key r o, st => .pure (match st.t with
    | none => (some (image a.2 (rotP r st.s) + o), { st with t := some (image a.2 (rotP r st.s) + o), r := r })
    | some _ => (none, st))
  | .open k msg r o, st => match st.t, st.sessions k with
    | some t, none => if k < S.cap then S.nonce.map fun y =>
        (some (shown a r y), { st with sessions := update st.sessions k (some (session g a t msg r o y)) })
      else .pure (none, st)
    | _, _ => .pure (none, st)
  | .answer k, st => .pure (match st.sessions k with
    | some e => if ∀ j, load st.sessions k j ≤ S.B * 2 ^ 32 then (some (rot e.g e.y + scale e.c (rot st.r st.s.1)), st)
      else (none, st)
    | none => (none, st))
theorem fx_stepWith {hash : Bytes → Prg Out} (e : ∀ x, fx g (hash x) = .pure (g x)) (x : Move S.X S.Off) (st : State S) :
    fx g (Many.stepWith S hash a x st) = stepP g a x st := by
  cases x with
  | hash x => exact (fixed_map g _ _).trans ((congrArg (PMF.map _) (e x)).trans (PMF.pure_map ..))
  | key r o => rfl
  | answer k => rfl
  | «open» k msg r o =>
    rcases ht : st.t with _ | t
    · simp only [Many.stepWith, stepP, ht]; rfl
    · rcases hs : st.sessions k with _ | e'
      · by_cases hk : k < S.cap
        · simp only [Many.stepWith, stepP, ht, hs, hk, if_true, fx, Ladder.challengeOf_eq, fixed_bind, fixed_sample,
            fixed_digest e, e, PMF.pure_bind, fixed_pure]
          rfl
        · simp only [Many.stepWith, stepP, ht, hs, hk, if_false]; rfl
      · simp only [Many.stepWith, stepP, ht, hs]; rfl
theorem fx_step (x : Move S.X S.Off) (st : State S) : fx g (ShortLived.step S a x st) = stepP g a x st := by
  rw [← fx_stepWith g a (hash := call) fun _ => rfl]
  cases x <;> rfl

/-- The notes after a move with its reply. -/
def noteOf : (x : Move S.X S.Off) → x.Reply → Notes → Notes
  | .open k _ _ o, y, N => y.elim N fun x => update N k (some (S.point o x))
  | _, _, N => N
/-- The signer's state, the slots that count and the notes. -/
structure Ghost (S : Signer) where (st : State S) (D : Finset ℕ) (N : Notes)
def hostL (x : Move S.X S.Off) (u : Ghost S) : PMF (x.Reply × Ghost S) :=
  (stepP g a x u.st).map fun r => (r.1, ⟨r.2, counted S x u.st.sessions u.D, noteOf x r.1 u.N⟩)
theorem left_eq (A : Prog (Move S.X S.Off) Move.Reply α) (u : Ghost S) :
    fx g (A.serve (step S a) (u.st, u.D)) = (lawWith (hostL g a) A u).map fun r => (r.1, r.2.st, r.2.D) := by
  induction A generalizing u with
  | ret x => exact (PMF.pure_map (fun r : α × Ghost S => (r.1, r.2.st, r.2.D)) (x, u)).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b u)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rw [Prog.serve, ← bind_eq, fx, fixed_bind, step, fixed_map, lawWith, hostL, PMF.map_bind, PMF.bind_map, PMF.bind_map]
    rw [show fixed (V := fun _ => Out) g (ShortLived.step S a x (u.st, u.D).1) = stepP g a x u.st from fx_step g a x u.st]
    exact congrArg _ (funext fun r => ih r.1 ⟨r.2, counted S x u.st.sessions u.D, noteOf x r.1 u.N⟩)

/-- The signer of `ShortLived.Env` with no write, under the wrapper that notes. -/
def below (x : Move S.X S.Off) (v : Notes × State S) : PMF (x.Reply × Notes × State S) :=
  (stepP g a x v.2).map fun r => (r.1, noteOf x r.1 v.1, r.2)
theorem noting_eq (x : Move S.X S.Off) (N : Notes) :
    notingStep x N = (fun y => (y, noteOf x y N)) <$> call (R := Env.Move.Reply) (Env.Move.core x) := by
  cases x <;> rfl
theorem right_eq (A : Prog (Move S.X S.Off) Move.Reply α) (v : Notes × State S) :
    fx g ((A.serve notingStep v.1).serve (Env.step S a) (v.2, fun _ => none)) =
      (lawWith (below g a) A v).map fun r => ((r.1, r.2.1), r.2.2, fun _ => none) := by
  induction A generalizing v with
  | ret x =>
    exact (PMF.pure_map (fun r : α × Notes × State S => ((r.1, r.2.1), r.2.2, fun _ : Bytes => (none : Option Out))) (x, v)).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b v)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    have e : fx g ((notingStep x v.1).serve (Env.step S a) (v.2, fun _ => none)) =
        (stepP g a x v.2).map fun r => ((r.1, noteOf x r.1 v.1), r.2, fun _ => none) := by
      rw [noting_eq, serve_map, serve_call, Env.step, fx, fixed_map, fixed_map, PMF.map_comp]
      exact congrArg (PMF.map _) (fx_stepWith g a (hash := look fun _ => none) (fun _ => rfl) x v.2)
    rw [Prog.serve, ← bind_eq, serve_seq, fx, fixed_bind, lawWith, below, PMF.map_bind, PMF.bind_map]
    rw [show fixed (V := fun _ => Out) g ((notingStep x v.1).serve (Env.step S a) (v.2, fun _ => none)) = _ from e, PMF.bind_map]
    exact congrArg _ (funext fun r => ih r.1 (noteOf x r.1 v.1, r.2))

/-! ## Slot `i` blank -/
variable (i : ℕ)
def sk (u : Ghost S) : Bool × Bool := (u.st.t.isSome, (u.st.sessions i).isSome)
def vw (u : Ghost S) : Notes × State S := (update u.N i none, { u.st with sessions := update u.st.sessions i none })
theorem load_above {ss : ℕ → Option Session} {k : ℕ} (h : k < i) (j) : load (update ss i none) k j = load ss k j :=
  sum_congr rfl fun m hm => by rw [update_of_ne (by have := mem_range.1 hm; omega)]
theorem lawWith_pass (x : Move S.X S.Off) {β : Type} (f : x.Reply → β) (v : Notes × State S) :
    lawWith (below g a) (f <$> call (R := Move.Reply) x) v = (below g a x v).map fun r => (f r.1, r.2) := rfl
theorem skip_step (x : Move S.X S.Off) (u : Ghost S) (h : i ∉ counted S x u.st.sessions u.D) :
    lawWith (below g a) (skipStep i a x (sk i u)) (vw i u) = (hostL g a x u).map fun r => ((r.1, sk i r.2), vw i r.2) := by
  obtain ⟨⟨s, t, ρ, ss⟩, D, N⟩ := u
  cases x with
  | hash x =>
    rw [skipStep, lawWith_pass]
    simp only [below, hostL, stepP, PMF.pure_map]; rfl
  | key r o =>
    rw [skipStep, lawWith_pass]
    cases t <;> simp only [below, hostL, stepP, PMF.pure_map, vw, sk] <;> rfl
  | «open» k msg r o =>
    rw [skipStep]
    by_cases c : k = i
    · subst c
      rw [if_neg (not_not.2 rfl)]
      rcases t with _ | t
      · rw [if_neg (by simp [sk])]
        simp only [hostL, stepP, PMF.pure_map]; rfl
      rcases hs : ss k with _ | e
      · by_cases hk : k < S.cap
        · rw [if_pos (by simp [sk, hs, hk])]
          simp only [hostL, stepP, hs, hk, if_true, PMF.map_comp]
          refine congrArg S.nonce.bind (funext fun y => ?_)
          simp only [comp_def, sk, vw, noteOf, Option.elim_some, update_idem, update_self]
          rfl
        · rw [if_neg (by simp [hk])]
          simp only [hostL, stepP, hs, hk, if_false, PMF.pure_map]; rfl
      · rw [if_neg (by simp [sk, hs])]
        simp only [hostL, stepP, hs, PMF.pure_map]; rfl
    · rw [if_pos c, lawWith_pass]
      rcases t with _ | t
      · simp only [below, hostL, stepP, vw, PMF.pure_map]; rfl
      rcases hs : ss k with _ | e
      · by_cases hk : k < S.cap
        · simp only [below, hostL, stepP, vw, update_of_ne c, hs, hk, if_true, PMF.map_comp]
          refine congrArg (fun f => PMF.map f S.nonce) (funext fun y => ?_)
          simp only [comp_def, sk, noteOf, Option.elim_some, update_of_ne (Ne.symm c), update_comm c]
        · simp only [below, hostL, stepP, vw, update_of_ne c, hs, hk, if_false, PMF.pure_map]; rfl
      · simp only [below, hostL, stepP, vw, update_of_ne c, hs, PMF.pure_map]; rfl
  | answer k =>
    rw [skipStep]
    rcases hs : ss k with _ | e
    · by_cases c : k = i
      · rw [if_neg (not_not.2 c)]
        simp only [hostL, stepP, hs, PMF.pure_map]; rfl
      · rw [if_pos c, lawWith_pass]
        simp only [below, hostL, stepP, vw, update_of_ne c, hs, PMF.pure_map]; rfl
    · simp only [counted, hs, reduceCtorEq, if_false, mem_insert, mem_union, mem_filter, mem_range, not_or, not_and,
        not_not] at h
      have c : k ≠ i := Ne.symm h.1
      have same : (∀ j, load (update ss i none) k j ≤ S.B * 2 ^ 32) ↔ ∀ j, load ss k j ≤ S.B * 2 ^ 32 := by
        rcases lt_or_gt_of_ne c with l | l
        · simp only [load_above i l]
        · exact (h.2.2 l).symm
      rw [if_pos c, lawWith_pass]
      simp only [below, hostL, stepP, vw, update_of_ne c, hs, PMF.pure_map, same]
      split_ifs <;> rfl
theorem counted_grows (x : Move S.X S.Off) (ss : ℕ → Option Session) {D : Finset ℕ} (h : i ∈ D) : i ∈ counted S x ss D := by
  cases x <;> try exact h
  rw [counted]; split_ifs
  · exact h
  · exact mem_insert_of_mem (mem_union_left _ h)
theorem hostL_D {x : Move S.X S.Off} {u : Ghost S} {r} (h : r ∈ (hostL g a x u).support) :
    r.2.D = counted S x u.st.sessions u.D := by
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  rfl
/-- While slot `i` does not count, the game below `skip i` follows the game. -/
theorem follows (F : α → Notes × State S → ℝ≥0∞) (A : Prog (Move S.X S.Off) Move.Reply α) (u : Ghost S) :
    mean (lawWith (hostL g a) A u) (fun r => ind (i ∉ r.2.D) * F r.1 (vw i r.2)) ≤
      mean (lawWith (below g a) (A.serve (skipStep i a) (sk i u)) (vw i u)) fun r => F r.1.1 r.2 := by
  induction A generalizing u with
  | ret x =>
    refine (mean_pure ..).trans_le (le_trans ?_ (mean_pure ((x, sk i u), vw i u) fun r => F r.1.1 r.2).ge)
    exact mul_le_of_le_one_left' (ind_le_one _)
  | draw p k ih =>
    refine (mean_bind ..).trans_le (le_trans ?_ (mean_bind p _ _).ge)
    exact mean_mono _ fun b _ => ih b u
  | ask x k ih =>
    rw [lawWith, mean_bind]
    by_cases h : i ∈ counted S x u.st.sessions u.D
    · refine (mean_le _ fun r hr => mean_le _ fun w hw => ?_).trans zero_le
      have : i ∈ w.2.D := lawWith_inv (Inv := fun u : Ghost S => i ∈ u.D)
        (fun x s hs r hr => hostL_D g a hr ▸ counted_grows i x _ hs) (k r.1) (hostL_D g a hr ▸ h) w hw
      rw [ind_neg (not_not.2 this), zero_mul]
    · rw [Prog.serve, ← bind_eq, lawWith_seq, skip_step g a i x u h, mean_bind, mean_map]
      exact mean_mono _ fun r _ => ih r.1 r.2
end ShortLived.Answered.Guessing

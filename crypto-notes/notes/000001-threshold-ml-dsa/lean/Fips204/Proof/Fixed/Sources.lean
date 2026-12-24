import Fips204.Statement.DerivedFixed
import Common.Tools.Same
import Common.Tools.Calls
/-! # Changing the source of nonces

The game reads its source once for each request, at the number of that request. So sources that agree on the numbers that
a run reaches give one game, and a draw made at one request may be made before the run. -/
noncomputable section
namespace Fips204.Fixed
open Common Common.Prog
variable {X : Xof} {b : Bound} {strong full : Bool} {Q Q' α : Type} {V : Q → Type} {V' : Q' → Type}
  {A : Vector (Vector Rq 5) 6} {s1 : Vector R 5} {s2 t0 : Vector R 6} {tr : Bytes} {B : Forger}

abbrev Nonces := List (Vector R 5)
abbrev State := List (Bytes × Option Bytes) × List Bytes
abbrev Asks := Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Option Bytes)
/-- The answer and the next state of the signer, from the nonces. -/
def reply (X : Xof) (b : Bound) (A : Vector (Vector Rq 5) 6) (s1 : Vector R 5) (s2 t0 : Vector R 6) (tr M : Bytes) (st : State)
    (ys : Nonces) : Option Bytes × State :=
  (passes X b A s1 s2 t0 (X.h (tr ++ M) 64) ys, (M, passes X b A s1 s2 t0 (X.h (tr ++ M) 64) ys) :: st.1,
    ys.map (commitment X A (X.h (tr ++ M) 64)) ++ st.2)
theorem signer_eq (src : Source V) (M : Bytes) (st : State) : signer X b src A s1 s2 t0 tr (.inr M) st =
    sample (unif Rho) >>= fun rnd => src st.1.length (List.ofFn rnd ++ X.h (tr ++ M) 64) >>= fun ys =>
      pure (reply X b A s1 s2 t0 tr M st ys) := rfl
theorem serve_ask (src : Source V) (M : Bytes) (k : Option Bytes → Asks α) (st : State) :
    (call (R := Two (fun _ : Empty => Unit) fun _ : Bytes => Option Bytes) (Sum.inr M) >>= k).serve (signer X b src A s1 s2 t0 tr) st =
    sample (unif Rho) >>= fun rnd => src st.1.length (List.ofFn rnd ++ X.h (tr ++ M) 64) >>= fun ys =>
      (k (reply X b A s1 s2 t0 tr M st ys).1).serve (signer X b src A s1 s2 t0 tr) (reply X b A s1 s2 t0 tr M st ys).2 := by
  rw [serve_seq, serve_call]
  exact congrArg (Prog.draw _) (funext fun rnd => Prog.bind_assoc (src st.1.length (List.ofFn rnd ++ X.h (tr ++ M) 64))
    (fun ys => .ret (reply X b A s1 s2 t0 tr M st ys)) _)

theorem serve_late {src src' : Source V} (p : Asks α) (st : State) (e : ∀ i, st.1.length ≤ i → src i = src' i) :
    p.serve (signer X b src A s1 s2 t0 tr) st = p.serve (signer X b src' A s1 s2 t0 tr) st := by
  induction p using Prog.induction_do generalizing st with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, ih _ _ e]
  | hc x k ih =>
    obtain x | M := x
    · exact x.elim
    rw [serve_ask, serve_ask, e _ le_rfl]
    refine congrArg _ (funext fun rnd => congrArg _ (funext fun ys => ih _ _ fun i hi => e i ?_))
    exact (Nat.le_succ _).trans hi
theorem serve_budget {src src' : Source V} (p : Asks α) (st : State) {n : ℕ} (hp : p.Calls (·.isRight) n)
    (e : ∀ i < st.1.length + n, src i = src' i) :
    p.serve (signer X b src A s1 s2 t0 tr) st = p.serve (signer X b src' A s1 s2 t0 tr) st := by
  induction p using Prog.induction_do generalizing st n with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, fun y => ih y _ (hp y) e]
  | hc x k ih =>
    obtain x | M := x
    · exact x.elim
    have h1 : 1 ≤ n := hp.1
    rw [serve_ask, serve_ask, e _ (by omega)]
    refine congrArg _ (funext fun rnd => congrArg _ (funext fun ys => ih _ _ (hp.2 _) fun i hi => e i ?_))
    have : i < st.1.length + 1 + (n - 1) := hi
    omega

/-- The source with u at request j. -/
def put (j : ℕ) (u : Prog Q V Nonces) (src : Source V) : Source V := fun i x => if i = j then u else src i x
theorem serve_early (l : PMF Nonces) (j : ℕ) (src : Source V) (p : Asks α) (st : State) :
    (sample l >>= fun v => p.serve (signer X b (put j (pure v) src) A s1 s2 t0 tr) st).Same
      (p.serve (signer X b (put j (sample l) src) A s1 s2 t0 tr) st) := by
  induction p using Prog.induction_do generalizing st with
  | hp a => exact Same.sample_const _ _
  | hs β l' k ih =>
    simp only [serve_seq, serve_sample, bind_map_left]
    exact (Same.sample_swap _ _ _).trans (Same.right _ fun y => ih y st)
  | hc x k ih =>
    obtain x | M := x
    · exact x.elim
    rw [serve_ask, funext fun v => serve_ask (put j (pure v) src) M k st]
    refine (Same.sample_swap _ _ _).trans (Same.right _ fun rnd => ?_)
    by_cases h : st.1.length = j
    · simp only [put, h, if_true, pure_bind]
      refine Same.right _ fun v => Same.of_eq (serve_late _ _ fun i hi => funext fun x => ?_)
      have : st.1.length + 1 ≤ i := hi
      rw [put, put, if_neg (by omega), if_neg (by omega)]
    · have e (u : Prog Q V Nonces) (x) : put j u src st.1.length x = src st.1.length x := if_neg h
      simp only [e]
      exact (Same.sample_comm _ _ _).trans (Same.right _ fun ys => ih _ _)

theorem play_via (src : Source V) (h : (x : Q) → Prog Q' V' (V x)) (rho s) :
    (play X b strong full B src rho s).via h = play X b strong full B (fun j x => (src j x).via h) rho s := by
  unfold play
  split
  · simp only [via_bind, via_serve, via_pure]
    congr 2; funext x st
    obtain x | M := x
    · exact x.elim
    · simp only [signer_eq, via_bind, via_sample, via_pure]
  · rfl
theorem play_same {src src' : Source V} (e : ∀ j x, (src j x).Same (src' j x)) (rho s) :
    (play X b strong full B src rho s).Same (play X b strong full B src' rho s) := by
  unfold play
  split
  · refine Same.left (Same.serve_host _ (fun x st => ?_) _) _
    obtain x | M := x
    · exact x.elim
    · rw [signer_eq, signer_eq]; exact Same.right _ fun _ => Same.left (e _ _) _
  · rfl
theorem play_budget {src src' : Source V} {n : ℕ} (hB : ∀ k, (B k).Calls (·.isRight) n) (e : ∀ i < n, src i = src' i) (rho s) :
    play X b strong full B src rho s = play X b strong full B src' rho s := by
  unfold play
  split
  · dsimp only
    rw [serve_budget _ _ (hB _) (by simpa using e)]
  · rfl
theorem play_early (l : PMF Nonces) (j : ℕ) (src : Source V) (rho s) :
    (sample l >>= fun v => play X b strong full B (put j (pure v) src) rho s).Same
      (play X b strong full B (put j (sample l) src) rho s) := by
  unfold play
  split
  · dsimp only
    rw [← LawfulMonad.bind_assoc]
    exact Same.left (serve_early _ _ _ _ _) _
  · exact Same.sample_const _ _
theorem play_calls {src : Source V} {o : Q → Bool} (hs : ∀ j x, (src j x).Calls o 1) {n : ℕ}
    (hB : ∀ k, (B k).Calls (·.isRight) n) (rho s) : (play X b strong full B src rho s).Calls o n := by
  unfold play
  split
  · refine Calls.bind_le (b := 0) (Calls.serve (k := 1) (fun x st => ?_) (hB _) _) (fun _ => Calls.pure _ _) (by omega)
    obtain x | M := x
    · exact x.elim
    · rw [signer_eq]; exact Calls.sample_bind fun _ => Calls.bind_le (b := 0) (hs _ _) (fun _ => Calls.pure _ _) le_rfl
  · exact Calls.pure _ _
end Fips204.Fixed

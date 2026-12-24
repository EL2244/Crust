import SeedEngine.Statement.Plain
import SeedEngine.Proof.Layouts

/-! General facts on the run on values. -/
noncomputable section
namespace SeedEngine.Proof.Plain
open Finset Function Classical Common Setting
variable {G : Setting} [G.Chosen] (P : G.Program)

theorem before_apply {r : ℕ} {p : G.Place} (e : G.Replies) (h : P.round p < r) : P.before r e p = e p := if_pos h

theorem before_apply_of_le {r : ℕ} {p : G.Place} (e : G.Replies) (h : r ≤ P.round p) : P.before r e p = 0 :=
  if_neg (not_lt.2 h)

theorem before_congr {r : ℕ} {e e' : G.Replies} (h : ∀ p, P.round p < r → e p = e' p) : P.before r e = P.before r e' := by
  funext p
  unfold Program.before
  split_ifs with hp
  exacts [h p hp, rfl]

theorem before_before {r r' : ℕ} (h : r ≤ r') (e : G.Replies) : P.before r (P.before r' e) = P.before r e :=
  before_congr P fun _ hp => before_apply P e (hp.trans_le h)

/-- A true reply reads the replies of earlier rounds only. -/
theorem truth_congr {h : G.Hand} {x : G.H → G.Priv} {e e' : G.Replies} {p : G.Place}
    (he : P.before (P.round p) e = P.before (P.round p) e') : P.truth h x e p = P.truth h x e' p := by
  unfold Program.truth
  rw [he]

theorem summed_congr {h : G.Hand} {e e' : G.Replies} {p : G.Place}
    (he : P.before (P.round p) e = P.before (P.round p) e') : P.summed h e p = P.summed h e' p := by
  unfold Program.summed
  rw [he]

variable (h : G.Hand) (x : G.H → G.Priv) (named : G.Replies)

theorem run_succ (r : ℕ) (p : G.Place) : P.run h x named (r + 1) p =
    if P.round p = r + 1 then (if P.Formed p then P.truth h x (P.run h x named r) p else named p)
    else P.run h x named r p := rfl

/-- A place of a later round has no reply yet. -/
theorem run_of_lt {r : ℕ} {p : G.Place} (hp : r < P.round p) : P.run h x named r p = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [run_succ, if_neg (by omega), ih (by omega)]

/-- A place of round zero has no reply. -/
theorem run_of_zero {p : G.Place} (hp : P.round p = 0) (r : ℕ) : P.run h x named r p = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [run_succ, if_neg (by omega), ih]

/-- A reply stays. -/
theorem run_stable {r r' : ℕ} {p : G.Place} (hp : P.round p ≤ r) (hr : r ≤ r') :
    P.run h x named r' p = P.run h x named r p := by
  induction r', hr using Nat.le_induction with
  | base => rfl
  | succ r' hr ih => rw [run_succ, if_neg (by omega), ih]

theorem run_same {r r' : ℕ} {p : G.Place} (hp : P.round p ≤ r) (hp' : P.round p ≤ r') :
    P.run h x named r p = P.run h x named r' p := by
  rw [run_stable P h x named le_rfl hp, run_stable P h x named le_rfl hp']

theorem run_before {n r r' : ℕ} (hr : n ≤ r + 1) (hr' : n ≤ r' + 1) :
    P.before n (P.run h x named r) = P.before n (P.run h x named r') :=
  before_congr P fun _ hp => run_same P h x named (by omega) (by omega)

/-- The reply at a place that has run. -/
theorem run_eq {r : ℕ} {p : G.Place} (h1 : 1 ≤ P.round p) (hp : P.round p ≤ r) :
    P.run h x named r p = if P.Formed p then P.truth h x (P.run h x named r) p else named p := by
  obtain ⟨n, hn⟩ : ∃ n, P.round p = n + 1 := ⟨P.round p - 1, by omega⟩
  rw [run_stable P h x named hn.le (hn ▸ hp), run_succ, if_pos hn,
    truth_congr P (run_before P h x named (n := P.round p) (r := n) (r' := r) hn.le (by omega))]

theorem run_formed {r : ℕ} {p : G.Place} (h1 : 1 ≤ P.round p) (hp : P.round p ≤ r) (hf : P.Formed p) :
    P.run h x named r p = P.truth h x (P.run h x named r) p := by rw [run_eq P h x named h1 hp, if_pos hf]

theorem run_named {r : ℕ} {p : G.Place} (h1 : 1 ≤ P.round p) (hp : P.round p ≤ r) (hf : ¬ P.Formed p) :
    P.run h x named r p = named p := by rw [run_eq P h x named h1 hp, if_neg hf]

/-- Two runs are equal if their true replies agree at all formed places. -/
theorem run_congr {h' : G.Hand} {x' : G.H → G.Priv} {r : ℕ}
    (he : ∀ p, 1 ≤ P.round p → P.round p ≤ r → P.Formed p →
      P.truth h x (P.run h x named r) p = P.truth h' x' (P.run h' x' named r) p) :
    P.run h x named r = P.run h' x' named r := by
  funext p
  by_cases h0 : P.round p = 0
  · rw [run_of_zero P h x named h0, run_of_zero P h' x' named h0]
  by_cases hp : P.round p ≤ r
  · rw [run_eq P h x named (by omega) hp, run_eq P h' x' named (by omega) hp]
    split_ifs with hf
    exacts [he p (by omega) hp hf, rfl]
  · rw [run_of_lt P h x named (by omega), run_of_lt P h' x' named (by omega)]

/-- A place that is not idle has a round from 1 to the last round of the program. -/
theorem round_mem {X : G.Profile} (hs : P.Shape X) {p : G.Place} (hp : P.role p ≠ .idle) :
    1 ≤ P.round p ∧ P.round p ≤ P.span := by
  refine ⟨?_, (hs.places p).2⟩
  have := (hs.places p).1
  unfold Program.Fitted at this
  split at this
  all_goals first | exact this.1 | contradiction

theorem formed_ne_idle {p : G.Place} (hf : P.Formed p) : P.role p ≠ .idle := fun e => by
  unfold Program.Formed at hf
  rw [e] at hf
  exact hf

theorem matched_ne_idle {p : G.Place} (hf : P.Matched p) : P.role p ≠ .idle := fun e => by
  unfold Program.Matched at hf
  rw [e] at hf
  exact hf

end SeedEngine.Proof.Plain

import ExactSeeds.Proof.DetachHop
import Common.Tools.Coupled
/-! # Carried parts may be drawn afresh

Game `m` draws afresh the kept part that is carried out of each attempt with an index below `m`. Game 0 is the true one, each
hop costs `2 ε_k`, and game `N` gives each of at most `N` attempts a nonce of its own. -/
noncomputable section
namespace ExactSeeds.Proof.Detach
open Classical Common Online Function
open LowerBounds.Exact (law fixedHash Plain law_bind law_pure law_map law_sample)
open scoped ENNReal
variable {α : Type} (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair)

/-- Attempts below `m` hand on a fresh part, and the others their true kept part. -/
def below (m j : ℕ) : Hand := if j < m then freshHand else trueHand
theorem below_true (k : ℕ) : update (below k) k trueHand = below k := by
  rw [update_eq_self_iff, below, if_neg (lt_irrefl k)]
theorem below_fresh (k : ℕ) : update (below k) k freshHand = below (k + 1) := funext fun j => by
  by_cases h : j = k
  · rw [h, update_self, below, if_pos (Nat.lt_succ_self k)]
  · rw [update_of_ne h, below, below]; exact if_congr (by omega) rfl rfl

theorem law_real_make (j : ℕ) (old : Option Online.Truth) :
    law ((real (fixedHash H) S a s).make j old) = made (old.elim (nonce 3) fun h => .pure (keptOf h.y)) := by
  cases old <;> simp only [real, Option.elim, law_bind, law_sample, law_pure] <;> rfl
/-- The true answers, with another way to make attempts. -/
def remake (mk : ℕ → Option Online.Truth → Plain Online.Truth) : Core Empty (fun _ => Unit) Online.Truth :=
  { real (fixedHash H) S a s with make := mk }
theorem real_eq : real (fixedHash H) S a s = remake H S a s (real (fixedHash H) S a s).make := by
  unfold remake; generalize real (fixedHash H) S a s = c; rfl
theorem detached_eq : detached H S a s = remake H S a s fun j _ => (real (fixedHash H) S a s).make j none := rfl
theorem handing_eq (ρ : Hand) : handing H S a s ρ = remake H S a s (handing H S a s ρ).make := rfl
/-- Two cores that differ in `make` alone give one step, if both make the attempt of this step alike. -/
theorem step_congr {mk mk' : ℕ → Option Online.Truth → Plain Online.Truth} (x : Ask) (st : State Online.Truth)
    (h0 : law (mk st.attempts.length none) = law (mk' st.attempts.length none))
    (h1 : ∀ j r, x = .attempt (some j) → st.attempts[j]? = some r → S.carry →
      law (mk st.attempts.length (some r.hidden)) = law (mk' st.attempts.length (some r.hidden))) :
    step S (remake H S a s mk) (.inr x) st = step S (remake H S a s mk') (.inr x) st := by
  rcases x with (_ | j) | _ | _ | _ | _ | _ | _ <;> try rfl
  · rw [step_new, step_new]; exact congrArg _ h0
  · by_cases hf : ∃ r, st.attempts[j]? = some r ∧ S.carry ∧ r.stage.Free
    · obtain ⟨r, e, f⟩ := hf
      rw [step_carry S _ e f, step_carry S _ e f]; exact congrArg _ (h1 j r rfl e f.1)
    · rw [step_carry_none S _ fun r e f => hf ⟨r, e, f⟩, step_carry_none S _ fun r e f => hf ⟨r, e, f⟩]

/-- Game 0 is the true game. -/
theorem game_zero : play H S a s (below 0) = step S (real (fixedHash H) S a s) := by
  funext x st
  rcases x with y | x; · exact y.elim
  rw [play, handing_eq, real_eq]
  refine step_congr H S a s x st ?_ fun j r e _ _ => ?_
  · simp only [law_make, law_real_make, Option.elim]
  · simp only [e, law_make, law_real_make, Option.elim, handOf, below, Nat.not_lt_zero, if_false]
/-- Game `N` answers as the game with nonces of their own, while at most `N` attempts exist. -/
theorem game_last {N : ℕ} (x : Ask) {st : State Online.Truth} (h : st.attempts.length ≤ N) :
    play H S a s (below N) (.inr x) st = step S (detached H S a s) (.inr x) st := by
  rw [play, handing_eq, detached_eq]
  refine step_congr H S a s x st ?_ fun j r e e' _ => ?_
  · simp only [law_make, law_real_make, Option.elim]
  · simp only [e, law_make, law_real_make, Option.elim, handOf, below,
      if_pos ((List.getElem?_eq_some_iff.1 e').1.trans_le h)]
theorem val_last {N : ℕ} {P : Driver α} (hP : P.Starts N) {g : α → Log → ℝ≥0∞} (hg : ∀ x l, g x l ≤ 1) :
    val (play H S a s (below N)) (onLog g) P ⟨[], []⟩ ≤ val (step S (detached H S a s)) (onLog g) P ⟨[], []⟩ := by
  have := Coupled.run (h := play H S a s (below N)) (h' := step S (detached H S a s)) (κ := 1) (δ := 0)
    (Inv := fun n st st' => st = st' ∧ st.attempts.length + n ≤ N) le_rfl (fun x st st' n hn hi => ?_)
    (Prog.Spent.of_calls hP) (s := ⟨[], []⟩) ⟨rfl, by simp⟩ (onLog g) (onLog g) (fun _ => hg _ _)
    fun r r' ⟨e, _, e', _⟩ => by simp only [onLog, e, e', le_refl]
  · simpa only [one_pow, one_mul, mul_zero, add_zero, val] using this
  obtain ⟨rfl, hi⟩ := hi
  rcases x with y | x; · exact y.elim
  rw [game_last H S a s x (le_of_add_le_left hi), one_pow, mul_zero]
  refine .of_joint ((step S (detached H S a s) (.inr x) st).map fun o => (o, o)) ?_ ?_ fun c hc => ?_
  · rw [PMF.map_comp]; exact PMF.map_id _
  · rw [PMF.map_comp]; exact PMF.map_id _
  · obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    have := (step_length S _ o ho).2
    simp only [Sum.elim_inr] at hn ⊢
    exact ⟨trivial, trivial, by omega⟩
/-- The hops add up. -/
theorem val_below (P : Driver α) {g : α → Log → ℝ≥0∞} (hg : ∀ x l, g x l ≤ 1) (m : ℕ) :
    val (play H S a s (below 0)) (onLog g) P ⟨[], []⟩ ≤
      val (play H S a s (below m)) (onLog g) P ⟨[], []⟩ + m * (2 * .ofReal (kept a.2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := hop H S a s g (below m) (k := m) hg (fun j hj => if_pos hj) P
    rw [below_true, below_fresh] at this
    refine ih.trans ?_
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * _), ← add_assoc]
    gcongr
end ExactSeeds.Proof.Detach

namespace ExactSeeds.Proof
open Common Online Detach
open LowerBounds.Exact (fixedHash)
/-- **Carried parts may be drawn afresh,** at `2 ε_k` for each attempt. -/
theorem detach : Detach := by
  intro H S a s α P N g hP hg
  rw [value_eq, value_eq]
  split_ifs with hc
  · rw [← game_zero, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]
    exact (val_below H S a s P hg N).trans (add_le_add_left (val_last H S a s hP hg) _)
  · have : step S (real (fixedHash H) S a s) = step S (detached H S a s) := by
      funext x st
      rcases x with y | x; · exact y.elim
      rw [detached_eq]
      conv_lhs => rw [real_eq]
      exact step_congr H S a s x st rfl fun _ _ _ _ h => absurd h hc
    rw [this]; exact le_self_add
end ExactSeeds.Proof

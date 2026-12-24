import RobustTables.Witness.Rows.CountsBatch

/-! # What a list and a session cost -/
noncomputable section
namespace RobustTables.Witness.Counts
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} {k : Price}
attribute [local irreducible] Cost Pays

theorem dispute_pays (W : X.Walk) (h : W.view.steps.length ≤ 32) : Pays (fee X k) (dispute W) (4 * k.r p + 34 * k.t + k.v) fun _ _ => True := by
  unfold dispute
  refine .step (round_pays _ _ (one k)) (by omega) fun ψ => ?_
  extract_lets rest
  have last (n) (h : k.r p ≤ n) : Pays (fee X k) (rest ()) n fun _ _ => True := (accounts_pays ..).mono h
  split
  · have l : (trail W.view).length * k.t ≤ 33 * k.t := Nat.mul_le_mul_right _ (by simp [trail]; omega)
    split
    have e : k.r p = k.c + p.N * k.t := rfl
    refine .step (round_pays _ _ (a := k.c + 2 * (p.N * k.t)) rfl) (by omega) fun _ => ?_
    refine .step (orders_pays _ (a := k.c + k.t) rfl) (by omega) fun _ => ?_
    refine .step (does_pays (Cost.map ((Cost.mapM (a := k.t) (fun _ => Cost.map (order_takes _ rfl)) _).mono l))) (by omega) fun _ => ?_
    refine .step (.lift (late_takes _)) (by omega) fun _ => ?_
    exact .step (raise_pays _) (Nat.zero_le _) fun _ => last _ (by omega)
  · exact last _ (by omega)
theorem laneTest_takes (v i c key S ok) : Takes (fee X k) (laneTest v i c key S ok) (k.v + 2 * k.r p) := by
  unfold laneTest
  refine .bind (.sample fun _ _ => .step (late_takes _) (by omega) fun _ => .step (order_takes _ (one k)) (by omega) fun _ => ?_)
  dsimp only
  split
  exacts [.pure trivial, .step (verdicts_takes ..) (by omega) fun _ => .pure trivial]
theorem rescue_takes (v i c key Z) : Takes (fee X k) (rescue v i c key Z) (2 * k.v + 5 * k.r p) := by
  unfold rescue
  refine .step (laneTest_takes ..) (by omega) fun _ => ?_
  split
  · exact .pure trivial
  refine .step (order_takes _ (one k)) (by omega) fun _ => ?_
  dsimp only
  split
  exacts [.pure trivial, .step (laneTest_takes ..) (by omega) fun _ => .pure trivial]
variable (pk : Public) (sumOf : Name → Vec 5 Fq)
theorem candidates_takes (l toss i) : Takes (fee X k) (candidates pk l toss i) (k.t + 34 * k.u) :=
  .step (order_takes _ (a := k.t) rfl) (by omega) fun _ => .step (.digest hashed_takes ..) (by omega) fun _ =>
    .step (.each fun _ => .challengeOf hashed_takes ..) (by omega) fun _ => .pure trivial
theorem assembled_takes (v i z) : Takes (fee X k) (assembled pk sumOf v i z) (k.t + 34 * k.u) :=
  .step (candidates_takes ..) le_rfl fun _ => .pure trivial
theorem met_takes (v i key t) : Takes (fee X k) (met v i key t) (p.N * k.v) := .step (.each fun _ => late_takes _) le_rfl fun _ => .pure trivial
/-- The cost of the last steps of a list. -/
def Price.last (k : Price) (p : Profile) : ℕ := 5 * k.r p + 34 * k.t + 72 * k.u + p.N * k.v + 2 * k.v
/-- Each position costs three calls for each holder. The last steps are paid only if the list ends. -/
theorem release_pays (m) (l : List ℕ) (W : X.Walk) (h : W.view.steps.length ≤ 32) {a : ℕ} (ha : k.last p ≤ a) :
    Pays (fee X k) (release pk sumOf m l W) (a + l.length * (3 * (p.N * k.v))) fun r n => ∀ W', r = .inl W' → W'.view = W.view ∧ a ≤ n := by
  induction l generalizing W with
  | nil => exact .pure fun _ e => by cases e; exact ⟨rfl, by simp⟩
  | cons n rest ih =>
    rw [List.length_cons, Nat.add_one_mul, release]
    unfold Price.last at ha
    refine .step (does_pays (.each fun _ => hash_takes _)) (by omega) fun b => ?_
    extract_lets inner total W₁
    refine .step (does_pays (met_takes ..)) (by omega) fun _ => .step (does_pays (met_takes ..)) (by omega) fun _ => ?_
    split
    · exact Pays.mono (ih _ (by exact h)) (by omega)
    split
    · refine .step (does_pays (.each fun _ => hash_takes _)) (by omega) fun _ => ?_
      refine .step (does_pays (assembled_takes ..)) (by omega) fun _ => .step (does_pays (.accepts hashed_takes ..)) (by omega) fun _ => ?_
      split
      · exact .step (orders_pays _ (one k)) (by omega) fun _ => .pure nofun
      refine .step (does_pays (rescue_takes ..)) (by omega) fun _ => ?_
      split
      exacts [.pure nofun, .step (does_pays (assembled_takes ..)) (by omega) fun _ => .pure nofun]
    · exact .step (dispute_pays W₁ h) (by omega) fun _ => .step (raise_pays _) (Nat.zero_le _) fun _ => .pure nofun
/-- The number of positions that the last request has masked. -/
def pending (v : View p) : ℕ := (v.steps.map (·.2)).sum - (v.steps.dropLast.map (·.2)).sum
theorem rounds_pays (toss) (plan : List ℕ) (D) (W : X.Walk) (h : W.view.steps.length + plan.length ≤ 32) :
    Pays (fee X k) (Firm.rounds pk sumOf toss plan D W) (k.last p + plan.sum * (k.t + 34 * k.u) + plan.length * (k.r p + p.N * k.v) +
      (pending W.view + plan.sum) * (3 * (p.N * k.v))) fun _ _ => True := by
  induction plan generalizing D W with
  | nil => exact .pure trivial
  | cons more plan ih =>
    rw [List.length_cons] at h
    have big : 4 * k.r p + 34 * k.t + k.v ≤ k.last p := by unfold Price.last; omega
    rw [List.length_cons, List.sum_cons, Nat.add_one_mul plan.length, Nat.add_mul more, Nat.add_mul (pending _), Firm.rounds]
    refine .step (a := more * (k.t + 34 * k.u)) (does_pays ((Cost.mapM (fun _ => Cost.map (candidates_takes ..)) _).mono (by simp))) (by omega) fun _ => ?_
    split
    · exact .step (dispute_pays W (by omega)) (by omega) fun _ => .pure trivial
    extract_lets v
    refine .step (round_pays _ _ (one k)) (by omega) fun m => ?_
    extract_lets t all W₁ rest
    have hv : W₁.view.steps.length = W.view.steps.length + 1 := List.length_append
    have last (fit n) (hn : k.last p + plan.sum * (k.t + 34 * k.u) + plan.length * (k.r p + p.N * k.v) + (more + plan.sum) * (3 * (p.N * k.v)) +
        pending W.view * (3 * (p.N * k.v)) ≤ n) : Pays (fee X k) (rest fit) n fun _ _ => True := by
      simp only [rest]
      split
      · refine .bind (((release_pays pk sumOf m _ W₁ (by omega) (a := k.last p + plan.sum * (k.t + 34 * k.u) + plan.length * (k.r p + p.N * k.v) +
          (more + plan.sum) * (3 * (p.N * k.v))) (by omega)).mono (le_trans (le_of_eq ?_) hn)).imp fun r n hr => ?_)
        · simp [done, sent, v, pending]
        · cases r with
          | inr e => exact .pure trivial
          | inl W' =>
            obtain ⟨e, l⟩ := hr W' rfl
            refine (ih _ W' (by rw [e]; omega)).mono (le_trans (le_of_eq ?_) l)
            simp [e, pending, W₁, v]
      · exact .step (dispute_pays W₁ (by omega)) (by omega) fun _ => .step (raise_pays _) (Nat.zero_le _) fun _ => .pure trivial
    split
    exacts [.step (does_pays (met_takes ..)) (by omega) fun _ => last _ _ (by omega), last _ _ (by omega)]
/-- A schedule with no two empty steps in a row is short. -/
theorem plan_short (a : ℕ) (l : List ℕ) (h : (a :: l).IsChain fun a b => 0 < a + b) : l.length ≤ 2 * l.sum + min a 1 := by
  induction l generalizing a with
  | nil => exact Nat.zero_le _
  | cons b l ih =>
    rw [List.isChain_cons_cons] at h
    have := ih b h.2
    rw [List.length_cons, List.sum_cons]; omega
/-- The cost of a list. -/
def Price.list (k : Price) (N : ℕ) : ℕ := 39 * k.c + 616 * k.u + (81 * N + 2) * k.v + (39 * N + 50) * k.t
theorem serve_takes (l : Listing p) (plan : List ℕ) (h : plan.sum ≤ 16) (c : (0 :: plan ++ [0]).IsChain fun a b => 0 < a + b) :
    Takes (fee X k) (Firm.serve pk sumOf l plan) (k.list p.N) := by
  have e : k.list p.N = k.r p + (k.last p + 16 * (k.t + 34 * k.u) + 32 * (k.r p + p.N * k.v) + 16 * (3 * (p.N * k.v))) + k.r p := by
    simp only [Price.list, Price.last, Price.r]; ring
  have s : (plan ++ [0]).sum ≤ 16 := by simpa using h
  have n : (plan ++ [0]).length ≤ 32 := (plan_short 0 (plan ++ [0]) (by simpa only [List.cons_append] using c)).trans (by omega)
  have big : 4 * k.r p + 34 * k.t + k.v ≤ k.last p := by unfold Price.last; omega
  rw [e, Firm.serve]
  refine .seq (Pays.run (P := fun _ _ => True) (.step (round_pays _ _ (one k)) (by omega) fun m => ?_)) fun _ =>
    .step (order_takes _ (one k)) le_rfl fun _ => .pure trivial
  dsimp only
  split
  · refine (rounds_pays pk sumOf _ _ _ _ (by simpa using n)).mono ?_
    rw [Nat.add_sub_cancel_left, show pending ({ list := l } : View p) = 0 from rfl, zero_add]
    gcongr
  · exact .step (dispute_pays _ (Nat.zero_le _)) (by omega) fun _ => .pure trivial
/-- The cost of one step of either kind. -/
def Price.turn (k : Price) (N β : ℕ) : ℕ := (7 * β + 39) * k.c + 616 * k.u + (β * (N + 1) ^ 2 + 81 * N + 2) * k.v + (β * (9 * N + 2) + 39 * N + 50) * k.t
variable {Q β : ℕ} {next : Books p → Turn p} (hβ : ∀ B b a, next B = .batch b a → (X.items b).length ≤ β)
include hβ
theorem session_takes (n : ℕ) (B : Books p) : Takes (fee X k) (session pk Q next n B) (n * k.turn p.N β) := by
  induction n generalizing B with
  | zero => exact .pure trivial
  | succ n ih =>
    have rest (B) : Takes (fee X k) (session pk Q next n B) (n * k.turn p.N β + k.turn p.N β) := (ih B).mono (Nat.le_add_right ..)
    rw [Nat.add_one_mul, session]
    dsimp only
    split
    · rename_i ok
      split
      · rename_i b a e
        refine .step (.map ((prepare_pays _ _ _ (hβ _ _ _ e)).run.mono (n := k.turn p.N β) ?_)) (by omega) fun _ => (ih _).mono (by omega)
        unfold Price.batch Price.turn; ring_nf; omega
      · rename_i l plan e
        rw [e] at ok
        obtain ⟨-, -, -, -, -, a, -, -, b, c⟩ := ok
        refine .step (.map ((serve_takes pk _ l plan (b ▸ a) c).mono (n := k.turn p.N β) ?_)) (by omega) fun _ => (ih _).mono (by omega)
        unfold Price.list Price.turn; gcongr <;> omega
      · exact .bind (.pure (rest _))
    · exact .bind (.pure (rest _))
theorem coordinator_takes (n : ℕ) : Takes (fee X k) (coordinator X Q next n) (2 * k.c + 2 * k.t + n * k.turn p.N β) :=
  .seq (order_takes _ rfl) fun r => by cases r; exacts [.pure trivial, session_takes _ hβ n _]

end RobustTables.Witness.Counts

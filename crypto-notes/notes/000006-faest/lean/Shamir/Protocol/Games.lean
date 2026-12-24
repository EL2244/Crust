import Shamir.Spec.Worlds
import Rep3.Protocol.Games
/-! An environment may be taken deterministic, and two worlds may be compared one history at a time. -/
namespace Faest.Shamir.Games
open Prog hiding pure bind
open Rep3 (Output)
open Rep3.Three.Games (le_of_fibres exists_ge_avg)
variable {n : Nat} {Ω Ω' : Type} [Enum Ω] [Enum Ω']

inductive Det (n : Nat) where
  | guess (b : Bool)
  | act (a : Action n) (next : Det n)
  | look (next : View n Output → Det n)

def Det.run (w : World n) : Det n → List (Action n) → Bool × List (Action n)
  | .guess b, h => (b, h)
  | .act a D, h => D.run w (h ++ [a])
  | .look k, h => (k (w h)).run w h

abbrev Payoff (n : Nat) := Bool × List (Action n) → Rat

noncomputable def val (w : World n) (φ : Payoff n) : Env n → List (Action n) → Rat
  | .pure b, h => φ (b, h)
  | .unif _ k, h => avg fun i => val w φ (k i) h
  | .query a k, h => val w φ (k (w (h ++ [a]))) (h ++ [a])

theorem expect_interact (Z : Env n) (w : World n) (φ) : (interact Z w).expect φ = val w φ Z [] := by
  suffices ∀ h, (Z.simulate (S := Acts n) (fun a h => .pure (w (h ++ [a]), h ++ [a])) h).expect φ = val w φ Z h from this []
  intro h
  induction Z generalizing h with
  | pure b => rfl
  | unif n k ih => simp only [simulate, expect_unif, ih, val]
  | query a k ih => exact ih _ _

theorem derandomise (w : Ω → World n) (φ : Ω → Payoff n) (Z : Env n) (h) (c : Ω → Rat) :
    ∃ D : Det n, avg (fun ω => c ω * val (w ω) (φ ω) Z h) ≤ avg fun ω => c ω * φ ω (D.run (w ω) h) := by
  induction Z generalizing h c with
  | pure b => exact ⟨.guess b, Rat.le_refl⟩
  | unif m k ih =>
    obtain ⟨i, hi⟩ := exists_ge_avg fun i => avg fun ω => c ω * val (w ω) (φ ω) (k i) h
    obtain ⟨D, hD⟩ := ih i h c
    refine ⟨D, Rat.le_trans ?_ hD⟩
    simp only [val, ← avg_mul_left]; rwa [avg_comm]
  | query a k ih =>
    obtain ⟨D, hD⟩ := Classical.axiomOfChoice fun v : View n Output => ih v (h ++ [a]) fun ω => ind (w ω (h ++ [a]) = v) * c ω
    refine ⟨.act a (.look D), le_of_fibres (w · (h ++ [a])) (w · (h ++ [a])) (fun v ω => c ω * val (w ω) (φ ω) (k v) (h ++ [a]))
      (fun v ω => c ω * φ ω ((D v).run (w ω) (h ++ [a]))) fun v => ?_⟩
    simpa only [Rat.mul_assoc] using hD v

noncomputable def chance (w : Ω → World n) (D : Det n) (h : List (Action n)) (b : Bool) : Rat := avg fun ω => ind ((D.run (w ω) h).1 = b)

/-- The probability of an event of the final history. -/
noncomputable def risk (w : Ω → World n) (cl : Ω → List (Action n) → Prop) (D : Det n) (h : List (Action n)) : Rat :=
  avg fun ω => ind (cl ω (D.run (w ω) h).2)

/-- The guess is b and the event does not occur. -/
noncomputable def safe (w : Ω → World n) (cl : Ω → List (Action n) → Prop) (D : Det n) (h : List (Action n)) (b : Bool) : Rat :=
  avg fun ω => ind ((D.run (w ω) h).1 = b ∧ ¬ cl ω (D.run (w ω) h).2)

theorem chance_le (w : Ω → World n) (cl D h b) : chance w D h b ≤ safe w cl D h b + risk w cl D h :=
  Rat.le_trans (avg_mono fun _ => ind_mono fun e => Classical.or_iff_not_imp_right.2 fun n => ⟨e, n⟩) (avg_ind_or_le ..)

theorem le_of_det [Nonempty Ω] [Nonempty Ω'] {w : Ω → World n} {w' : Ω' → World n} {φ : Ω → Payoff n} {φ' : Ω' → Payoff n} {ε : Rat}
    (h : ∀ D : Det n, avg (fun ω => φ ω (D.run (w ω) [])) ≤ avg (fun ω => φ' ω (D.run (w' ω) [])) + ε) (Z : Env n) :
    avg (fun ω => val (w ω) (φ ω) Z []) ≤ avg (fun ω => val (w' ω) (φ' ω) Z []) + ε := by
  have key (x : Bool × Ω × Ω') (f : World n → Payoff n → Rat) :
      (bif x.1 then 1 else -1) * f (bif x.1 then w x.2.1 else w' x.2.2) (bif x.1 then φ x.2.1 else φ' x.2.2) =
        bif x.1 then 1 * f (w x.2.1) (φ x.2.1) else -1 * f (w' x.2.2) (φ' x.2.2) := by
    obtain ⟨b, y⟩ := x; cases b <;> rfl
  obtain ⟨D, hD⟩ := derandomise (Ω := Bool × Ω × Ω') (fun x => bif x.1 then w x.2.1 else w' x.2.2)
    (fun x => bif x.1 then φ x.2.1 else φ' x.2.2) Z [] fun x => bif x.1 then 1 else -1
  have two (f : Bool → Rat) : avg f = (f false + f true) / 2 := by simp [avg, Enum.elems, Rat.add_zero]
  simp only [avg_prod, two, Bool.cond_true, Bool.cond_false, avg_mul_left, avg_const] at hD
  have := h D
  grind

theorem close_of_det [Nonempty Ω] [Nonempty Ω'] {w : Ω → World n} {w' : Ω' → World n} {cl : Ω → List (Action n) → Prop} {ε : Rat}
    (h : ∀ D b, chance w D [] b ≤ chance w' D [] b + (ε + risk w cl D [])) (Z : Env n) :
    let a := avg fun ω => val (w ω) (fun r => ind (r.1 = true)) Z []
    let a' := avg fun ω => val (w' ω) (fun r => ind (r.1 = true)) Z []
    let c := avg fun ω => val (w ω) (fun r => ind (cl ω r.2)) Z []
    a' ≤ a + (ε + c) ∧ a ≤ a' + (ε + c) := by
  intro a a' c
  have one {α : Type} [Enum α] [Nonempty α] (w : α → World n) (D) : chance w D [] true + chance w D [] false = 1 := by
    rw [chance, chance, ← avg_add, ← avg_const (α := α) 1]
    exact avg_congr fun a => by cases (Det.run (w a) D []).1 <;> simp [ind, Rat.add_zero, Rat.zero_add]
  have lin (s : Rat) : avg (fun ω => val (w ω) (fun r => ind (r.1 = true) + s * ind (cl ω r.2)) Z []) = a + s * c := by
    simp only [a, c, ← expect_interact, expect_add, expect_mul_left, avg_add, avg_mul_left]
  have lin' (s : Rat) (D : Det n) : avg (fun ω => ind ((D.run (w ω) []).1 = true) + s * ind (cl ω (D.run (w ω) []).2)) =
      chance w D [] true + s * risk w cl D [] := by
    simp only [chance, risk, avg_add, avg_mul_left]
  have x := le_of_det (w := w') (w' := w) (φ := fun _ r => ind (r.1 = true)) (φ' := fun ω r => ind (r.1 = true) + 1 * ind (cl ω r.2))
    (ε := ε) (fun D => by
      rw [lin']
      have := h D false; have := one w D; have := one w' D
      show chance w' D [] true ≤ _
      grind) Z
  have y := le_of_det (w := w) (w' := w') (φ' := fun _ r => ind (r.1 = true)) (φ := fun ω r => ind (r.1 = true) + (-1) * ind (cl ω r.2))
    (ε := ε) (fun D => by
      rw [lin']
      have := h D true
      show _ ≤ chance w' D [] true + _
      grind) Z
  rw [lin] at x y
  change a' ≤ _ at x
  change _ ≤ a' + _ at y
  grind

theorem prefix_run (w : World n) (D : Det n) (h) : h <+: (D.run w h).2 := by
  induction D generalizing h with
  | guess b => exact List.prefix_rfl
  | act a D ih => exact (List.prefix_append ..).trans (ih _)
  | look k ih => exact ih _ _

theorem run_or (w w' : World n) (D : Det n) (h) :
    D.run w' h = D.run w h ∨ ∃ p, h <+: p ∧ p <+: (D.run w h).2 ∧ p <+: (D.run w' h).2 ∧ w' p ≠ w p := by
  induction D generalizing h with
  | guess b => exact .inl rfl
  | act a D ih => exact (ih (h ++ [a])).imp id fun ⟨p, x, y⟩ => ⟨p, (List.prefix_append ..).trans x, y⟩
  | look k ih =>
    by_cases e : w' h = w h
    · simp only [Det.run, e]; exact ih _ _
    · exact .inr ⟨h, List.prefix_rfl, prefix_run .., prefix_run .., e⟩

/-- `Q` looks only at the histories from `h₀` to `h`. -/
def Between (h₀ h : List (Action n)) (Q : World n → Prop) : Prop := ∀ w w' : World n, (∀ p, h₀ <+: p → p <+: h → w' p = w p) → Q w → Q w'

theorem by_histories {w : Ω → World n} {w' : Ω' → World n} (bad : List (Action n) → Ω → Prop) {h₀}
    (H : ∀ h Q, h₀ <+: h → Between h₀ h Q → avg (fun ω => ind (Q (w ω) ∧ ¬ bad h ω)) ≤ avg fun ω => ind (Q (w' ω))) (D : Det n) (b) :
    safe w (fun ω h => bad h ω) D h₀ b ≤ chance w' D h₀ b := by
  have key (h Q) (hp : h₀ <+: h) (hQ : Between h₀ h Q) :
      avg (fun ω => ind ((Q (w ω) ∧ (D.run (w ω) h).1 = b) ∧ ¬ bad (D.run (w ω) h).2 ω)) ≤
        avg fun ω => ind (Q (w' ω) ∧ (D.run (w' ω) h).1 = b) := by
    induction D generalizing h Q with
    | guess x => exact H h (Q · ∧ x = b) hp fun _ _ e q => ⟨hQ _ _ e q.1, q.2⟩
    | act a D ih =>
      exact ih _ Q (hp.trans (List.prefix_append ..)) fun _ _ e => hQ _ _ fun p x y => e p x (y.trans (List.prefix_append ..))
    | look k ih =>
      refine le_of_fibres (w · h) (w' · h) (fun v ω => ind ((Q (w ω) ∧ ((k v).run (w ω) h).1 = b) ∧ ¬ bad ((k v).run (w ω) h).2 ω))
        (fun v ω => ind (Q (w' ω) ∧ ((k v).run (w' ω) h).1 = b)) fun v => ?_
      simpa only [← ind_and, and_assoc] using
        ih v h (fun w => w h = v ∧ Q w) hp fun _ _ e q => ⟨(e h hp List.prefix_rfl).trans q.1, hQ _ _ e q.2⟩
  have := key h₀ (fun _ => True) List.prefix_rfl fun _ _ _ => id
  simp only [true_and] at this
  exact this

/-- It is enough to compare the worlds from the moment at which they start to use their coins. -/
theorem from_ready [Nonempty Ω] [Nonempty Ω'] {w : Ω → World n} {w' : Ω' → World n} {cl : Ω → List (Action n) → Prop} {ε : Rat} (h0 : 0 ≤ ε)
    (ready : List (Action n) → Prop) (idle : ∀ h, ¬ ready h → ∀ ω ω', w' ω' h = w ω h) {b}
    (H : ∀ h, ready h → ∀ D, safe w cl D h b ≤ chance w' D h b + ε) (D h) :
    safe w cl D h b ≤ chance w' D h b + ε := by
  induction D generalizing h with
  | guess x =>
    have : safe w cl (.guess x) h b ≤ ind (x = b) := avg_le fun _ => ind_mono (·.1)
    simp only [chance, Det.run, avg_const]; grind
  | act a D ih => exact ih _
  | look k ih =>
    by_cases r : ready h
    · exact H h r _
    obtain ⟨v, a, c⟩ : ∃ v, (∀ ω, w ω h = v) ∧ ∀ ω, w' ω h = v :=
      ⟨w Classical.ofNonempty h, fun ω => (idle h r ω Classical.ofNonempty).symm.trans (idle h r _ _), idle h r _⟩
    simp only [chance, safe, Det.run, a, c]; exact ih v h

end Faest.Shamir.Games

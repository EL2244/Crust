import Rep3.Spec.Worlds
import Faest.Proof.ProbBasic
/-! An environment may be taken deterministic, and two worlds may be compared one history at a time. -/
namespace Faest.Rep3.Three.Games
open Prog hiding pure bind
variable {Ω Ω' : Type} [Enum Ω] [Enum Ω']

theorem exists_nodup {β : Type} (l : List β) : ∃ m : List β, m.Nodup ∧ ∀ b ∈ l, b ∈ m := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨m, nd, h⟩ := ih
    by_cases e : a ∈ m
    · exact ⟨m, nd, by grind⟩
    · exact ⟨a :: m, by grind, by grind⟩

theorem avg_fibres {β : Type} {m : List β} (nd : m.Nodup) (k : Ω → β) (h : ∀ ω, k ω ∈ m) (f : β → Ω → Rat) :
    avg (fun ω => f (k ω) ω) = lsum m fun v => avg fun ω => ind (k ω = v) * f v ω := by
  rw [← avg_lsum]
  refine avg_congr fun ω => ?_
  rw [lsum_congr (g := fun v => ind (v = k ω) * f (k ω) ω), lsum_mul_right, lsum_ind_eq_of_nodup nd, ind_true (h ω), Rat.one_mul]
  intro v _
  by_cases e : v = k ω
  · rw [e]
  · rw [ind_false e, ind_false (Ne.symm e), Rat.zero_mul, Rat.zero_mul]

theorem le_of_fibres {β : Type} (k : Ω → β) (k' : Ω' → β) (f : β → Ω → Rat) (g : β → Ω' → Rat)
    (h : ∀ v, avg (fun ω => ind (k ω = v) * f v ω) ≤ avg fun ω => ind (k' ω = v) * g v ω) :
    avg (fun ω => f (k ω) ω) ≤ avg fun ω => g (k' ω) ω := by
  obtain ⟨m, nd, c⟩ := exists_nodup (Enum.elems.map k ++ Enum.elems.map k')
  rw [avg_fibres nd k fun ω => c _ (List.mem_append_left _ (List.mem_map_of_mem (Enum.complete ω))),
    avg_fibres nd k' fun ω => c _ (List.mem_append_right _ (List.mem_map_of_mem (Enum.complete ω)))]
  exact lsum_mono fun v _ => h v

theorem exists_ge_avg [Nonempty Ω] (f : Ω → Rat) : ∃ a, avg f ≤ f a := by
  have (l : List Ω) : ∃ a, ∀ b ∈ l, f b ≤ f a := by
    induction l with
    | nil => exact ⟨Classical.ofNonempty, nofun⟩
    | cons x l ih =>
      obtain ⟨a, h⟩ := ih
      by_cases e : f x ≤ f a
      · exact ⟨a, by grind⟩
      · exact ⟨x, by grind⟩
  obtain ⟨a, h⟩ := this Enum.elems
  exact ⟨a, avg_le fun b => h b (Enum.complete b)⟩

inductive Det where
  | guess (b : Bool)
  | act (a : Action) (next : Det)
  | look (next : View Result → Det)

def Det.run (w : World) : Det → List Action → Bool × List Action
  | .guess b, h => (b, h)
  | .act a D, h => D.run w (h ++ [a])
  | .look k, h => (k (w h)).run w h

noncomputable def val (w : World) : Env → List Action → Rat
  | .pure b, _ => ind (b = true)
  | .unif _ k, h => avg fun i => val w (k i) h
  | .query a k, h => val w (k (w (h ++ [a]))) (h ++ [a])

theorem expect_interact (Z : Env) (w : World) : (interact Z w).expect (fun b => ind (b = true)) = val w Z [] := by
  suffices ∀ h, ((Z.simulate (S := Acts) (fun a h => .pure (w (h ++ [a]), h ++ [a])) h).bind (.pure ·.1)).expect
    (fun b => ind (b = true)) = val w Z h from this []
  intro h
  induction Z generalizing h with
  | pure b => rfl
  | unif n k ih => simp only [simulate, unif_bind, expect_unif, ih, val]
  | query a k ih => exact ih _ _

theorem derandomise (w : Ω → World) (Z : Env) (h) (c : Ω → Rat) :
    ∃ D : Det, avg (fun ω => c ω * val (w ω) Z h) ≤ avg fun ω => c ω * ind ((D.run (w ω) h).1 = true) := by
  induction Z generalizing h c with
  | pure b => exact ⟨.guess b, Rat.le_refl⟩
  | unif n k ih =>
    obtain ⟨i, hi⟩ := exists_ge_avg fun i => avg fun ω => c ω * val (w ω) (k i) h
    obtain ⟨D, hD⟩ := ih i h c
    refine ⟨D, Rat.le_trans ?_ hD⟩
    simp only [val, ← avg_mul_left]; rwa [avg_comm]
  | query a k ih =>
    obtain ⟨D, hD⟩ := Classical.axiomOfChoice fun v : View Result => ih v (h ++ [a]) fun ω => ind (w ω (h ++ [a]) = v) * c ω
    refine ⟨.act a (.look D), le_of_fibres (w · (h ++ [a])) (w · (h ++ [a])) (fun v ω => c ω * val (w ω) (k v) (h ++ [a]))
      (fun v ω => c ω * ind (((D v).run (w ω) (h ++ [a])).1 = true)) fun v => ?_⟩
    simpa only [Rat.mul_assoc] using hD v

noncomputable def chance (w : Ω → World) (D : Det) (h : List Action) (b : Bool) : Rat := avg fun ω => ind ((D.run (w ω) h).1 = b)

theorem le_of_det [Nonempty Ω] [Nonempty Ω'] {w : Ω → World} {w' : Ω' → World} {ε : Rat}
    (h : ∀ D, chance w D [] true ≤ chance w' D [] true + ε) (Z : Env) :
    avg (fun ω => val (w ω) Z []) ≤ avg (fun ω => val (w' ω) Z []) + ε := by
  obtain ⟨D, hD⟩ := derandomise (Ω := Bool × Ω × Ω') (fun x => bif x.1 then w x.2.1 else w' x.2.2) Z [] fun x => bif x.1 then 1 else -1
  have two (f : Bool → Rat) : avg f = (f false + f true) / 2 := by simp [avg, Enum.elems, Rat.add_zero]
  simp only [avg_prod, two, Bool.cond_true, Bool.cond_false, avg_mul_left, avg_const] at hD
  have := h D
  unfold chance at this
  grind

theorem close_of_det [Nonempty Ω] [Nonempty Ω'] {w : Ω → World} {w' : Ω' → World} {ε : Rat}
    (h : ∀ D b, chance w D [] b ≤ chance w' D [] b + ε) (Z : Env) :
    avg (fun ω => val (w' ω) Z []) ≤ avg (fun ω => val (w ω) Z []) + ε ∧
    avg (fun ω => val (w ω) Z []) ≤ avg (fun ω => val (w' ω) Z []) + ε := by
  have one {α : Type} [Enum α] [Nonempty α] (w : α → World) (D) : chance w D [] true + chance w D [] false = 1 := by
    rw [chance, chance, ← avg_add, ← avg_const (α := α) 1]
    exact avg_congr fun a => by cases (Det.run (w a) D []).1 <;> simp [ind, Rat.add_zero, Rat.zero_add]
  exact ⟨le_of_det (fun D => (by grind : ∀ a a' b b' e : Rat, a + a' = 1 → b + b' = 1 → a' ≤ b' + e → b ≤ a + e)
    _ _ _ _ _ (one w D) (one w' D) (h D false)) Z, le_of_det (h · true) Z⟩

theorem prefix_run (w : World) (D : Det) (h) : h <+: (D.run w h).2 := by
  induction D generalizing h with
  | guess b => exact List.prefix_rfl
  | act a D ih => exact (List.prefix_append ..).trans (ih _)
  | look k ih => exact ih _ _

theorem run_or (w w' : World) (D : Det) (h) :
    D.run w' h = D.run w h ∨ ∃ p, h <+: p ∧ p <+: (D.run w h).2 ∧ p <+: (D.run w' h).2 ∧ w' p ≠ w p := by
  induction D generalizing h with
  | guess b => exact .inl rfl
  | act a D ih => exact (ih (h ++ [a])).imp id fun ⟨p, x, y⟩ => ⟨p, (List.prefix_append ..).trans x, y⟩
  | look k ih =>
    by_cases e : w' h = w h
    · simp only [Det.run, e]; exact ih _ _
    · exact .inr ⟨h, List.prefix_rfl, prefix_run .., prefix_run .., e⟩

/-- `Q` looks only at the histories from `h₀` to `h`. -/
def Between (h₀ h : List Action) (Q : World → Prop) : Prop := ∀ w w' : World, (∀ p, h₀ <+: p → p <+: h → w' p = w p) → Q w → Q w'

theorem by_histories {w : Ω → World} {w' : Ω' → World} (bad : List Action → Ω → Prop) {h₀}
    (H : ∀ h Q, h₀ <+: h → Between h₀ h Q → avg (fun ω => ind (Q (w ω) ∧ ¬ bad h ω)) ≤ avg fun ω => ind (Q (w' ω))) (D : Det) (b) :
    chance w D h₀ b ≤ chance w' D h₀ b + avg fun ω => ind (bad (D.run (w ω) h₀).2 ω) := by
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
  exact Rat.le_trans (avg_mono fun ω => ind_mono fun e => Classical.or_iff_not_imp_right.2 fun n => ⟨e, n⟩)
    (Rat.le_trans (avg_ind_or_le ..) (Rat.add_le_add_right.2 this))

/-- It is enough to compare the worlds from the moment at which they start to use their coins. -/
theorem from_ready [Nonempty Ω] [Nonempty Ω'] {w : Ω → World} {w' : Ω' → World} {ε : Rat} (h0 : 0 ≤ ε) (ready : List Action → Prop)
    (idle : ∀ h, ¬ ready h → ∀ ω ω', w' ω' h = w ω h) {b} (H : ∀ h, ready h → ∀ D, chance w D h b ≤ chance w' D h b + ε) (D h) :
    chance w D h b ≤ chance w' D h b + ε := by
  induction D generalizing h with
  | guess x => simp only [chance, Det.run, avg_const]; grind
  | act a D ih => exact ih _
  | look k ih =>
    by_cases r : ready h
    · exact H h r _
    obtain ⟨v, a, c⟩ : ∃ v, (∀ ω, w ω h = v) ∧ ∀ ω, w' ω h = v :=
      ⟨w Classical.ofNonempty h, fun ω => (idle h r ω Classical.ofNonempty).symm.trans (idle h r _ _), idle h r _⟩
    simp only [chance, Det.run, a, c]; exact ih v h

end Faest.Rep3.Three.Games

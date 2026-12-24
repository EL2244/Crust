import LowerBounds.Copies.Statement.Budget
import LowerBounds.Copies.Proof.Prob
import LowerBounds.Leak.Main
/-! # The whole network is one signer

Seen from the key, the network with its attacker is a single signer in the sense of the averaging bound: it runs until
some process makes an attempt, and when the steps run out it makes empty attempts. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common LowerBounds.Leak Function
open scoped ENNReal NNReal
variable {Ω K ι St In Out : Type} {ℓ : ℕ} (S : Capped Ω K ι St In Out ℓ) (s : Vec ℓ ℤ) (A : List (Seen Out ℓ) → In)

theorem Net.prefix_of_run {Out : Type} (N : Net ι St In Out) (A : List Out → In) :
    ∀ (n : ℕ) (x x' : Config ι St Out), x' ∈ (N.run A n x).support → x.2 <+: x'.2
  | 0, x, x', h => by simp [Net.run] at h; simp [h]
  | n + 1, x, x', h => by
    simp only [Net.run, PMF.mem_support_bind_iff, Net.tick, PMF.mem_support_map_iff] at h
    obtain ⟨_, ⟨r, _, rfl⟩, h⟩ := h
    exact (List.prefix_append _ _).trans (N.prefix_of_run A n _ _ h)

namespace Capped
/-- The steps that are left, the configuration, and an attempt that waits for its challenge. -/
abbrev Whole (ι St Out : Type) (ℓ : ℕ) := ℕ × Config ι St (Seen Out ℓ) × Option (St × Out × Vec ℓ ℤ)

/-- The configuration after a step with the result `r`. -/
def after (x : Config ι St (Seen Out ℓ)) (r : St × Seen Out ℓ) : Config ι St (Seen Out ℓ) :=
  (update x.1 (S.who x.2.length) r.1, x.2 ++ [r.2])

/-- Runs to the next attempt. -/
def seek : ℕ → Config ι St (Seen Out ℓ) → PMF (Vec ℓ ℤ × Whole ι St Out ℓ)
  | 0, x => PMF.pure (0, 0, x, none)
  | m + 1, x => (S.code.act x.2.length (x.1 (S.who x.2.length)) (A x.2)).bind fun r => match r.2.2 with
    | none => seek m (S.after x (r.1, r.2.1, none))
    | some y => PMF.pure (y, m, x, some (r.1, r.2.1, y))

def whole : Signer (Whole ι St Out ℓ) (Vec ℓ ℤ) Poly where
  draw w := S.seek A w.1 w.2.1
  learn w c := match w.2.2 with
    | none => w
    | some (st, o, y) => (w.1, S.after w.2.1 (S.code.learn st c, o, some (c, y + scale c s)), none)

theorem seek_square {v : ℝ≥0} {η B : ℕ} (h : S.Short v η B) (k : Fin (ℓ * 256)) :
    ∀ m x, Common.mean (S.seek A m x) (fun p => .ofReal ((p.1 k : ℝ) ^ 2)) ≤ v
  | 0, x => by simp [seek, mean_pure]
  | m + 1, x => by
    set d := S.code.act x.2.length (x.1 (S.who x.2.length)) (A x.2)
    have h1 := h.square x.2.length (x.1 (S.who x.2.length)) (A x.2) k
    calc _ ≤ Common.mean d fun r => (r.2.2.elim 0 fun y => .ofReal ((y k : ℝ) ^ 2)) +
            v * ind (r ∈ {r : St × Out × Option (Vec ℓ ℤ) | r.2.2.isSome}ᶜ) := by
          rw [seek, mean_bind]
          refine mean_mono fun r _ => ?_
          rcases r with ⟨st, o, _ | y⟩
          · simpa [ind] using seek_square h k m _
          · simp [mean_pure, ind]
      _ ≤ v := by
          rw [mean_add, mean_mul, ← prob_eq]
          refine (add_le_add_left h1 _).trans ?_
          rw [← mul_add, prob_compl, mul_one]

theorem signer_succ {St α C : Type} (P : Signer St α C) (ν : PMF C) (n : ℕ) (st : St) : P.run ν (n + 1) st =
    (P.draw st).bind fun p => ν.bind fun c => (P.run ν n (P.learn p.2 c)).map fun L => (p.1, c) :: L := rfl

theorem samples_after (x : Config ι St (Seen Out ℓ)) (st : St) (o : Out) (a : Option (Poly × Vec ℓ ℤ)) :
    samples (S.after x (st, o, a)).2 = samples x.2 ++ a.toList := by
  cases a <;> simp [samples, after, List.filterMap_append]

theorem run_succ (m : ℕ) (x : Config ι St (Seen Out ℓ)) : (S.net s).run A (m + 1) x =
    (S.code.act x.2.length (x.1 (S.who x.2.length)) (A x.2)).bind fun r => match r.2.2 with
      | none => (S.net s).run A m (S.after x (r.1, r.2.1, none))
      | some y => S.chal.bind fun c =>
          (S.net s).run A m (S.after x (S.code.learn r.1 c, r.2.1, some (c, y + scale c s))) := by
  simp only [Net.run, Net.tick, net, PMF.bind_map, PMF.bind_bind]
  congr 1; funext r
  rcases r with ⟨st, o, _ | y⟩
  · simp [after]
  · simp [PMF.bind_map, after, comp_def]

theorem couple {v : ℝ≥0} {η B : ℕ} (h : S.Short v η B) (E : Set (List (Poly × Vec ℓ ℤ))) : ∀ m x Q,
    ((S.net s).run A m x).toOuterMeasure {x' | (samples x.2).length + Q ≤ (samples x'.2).length ∧
        (samples x'.2).take ((samples x.2).length + Q) ∈ E} ≤
      ((S.whole s A).run S.chal Q (m, x, none)).toOuterMeasure
        {L : List (Vec ℓ ℤ × Poly) | samples x.2 ++ Leak.shown (fun y : Vec ℓ ℤ => y) s L ∈ E ∧ ∀ p ∈ L, size p.1 ≤ B}
  | m, x, 0 => by
    rw [show (S.whole s A).run S.chal 0 (m, x, none) = PMF.pure [] from rfl, prob_eq, prob_eq, mean_pure,
      ← mean_const ((S.net s).run A m x) (ind _)]
    refine mean_mono fun x' hx' => ind_mono fun hx => ?_
    obtain ⟨t, ht⟩ := ((S.net s).prefix_of_run A m x x' hx').filterMap Prod.snd
    have : (samples x'.2).take (samples x.2).length = samples x.2 := by
      unfold samples; rw [← ht]; simp
    simpa [this, Leak.shown] using hx.2
  | 0, x, Q + 1 => by
    rw [Net.run, prob_eq, mean_pure]
    simp [ind]
  | m + 1, x, Q + 1 => by
    rw [run_succ, signer_succ]
    change _ ≤ ((S.seek A (m + 1) x).bind _).toOuterMeasure _
    rw [seek, PMF.bind_bind, prob_bind, prob_bind]
    refine mean_mono fun r hr => ?_
    rcases r with ⟨st, o, _ | y⟩
    · have := couple h E m (S.after x (st, o, none)) (Q + 1)
      rw [samples_after, signer_succ, Option.toList_none, List.append_nil] at this
      exact this
    · simp only [PMF.pure_bind]
      rw [prob_bind, prob_bind]
      refine mean_mono fun c _ => ?_
      have := couple h E m (S.after x (S.code.learn st c, o, some (c, y + scale c s))) Q
      rw [samples_after] at this
      rw [PMF.toOuterMeasure_map_apply]
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
      · congr 1; ext x'; simp [add_assoc, add_comm 1 Q]
      · congr 1; ext L
        have hy := h.nonce _ _ _ _ hr y rfl
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Option.toList_some, List.map_cons, List.append_assoc,
          List.singleton_append, List.forall_mem_cons, hy, Leak.shown, true_and]
end Capped

theorem recovery : Recovery := by
  intro Ω K ι St In Out ℓ Q n η B v ε est S A h hC
  rw [Capped.play, prob_bind, ← mean_const S.start ε]
  refine mean_mono fun ω _ => ?_
  rw [PMF.toOuterMeasure_map_apply]
  have h1 := S.couple (S.key ω) (A (S.record ω)) h {V | est V ≠ S.key ω} n (S.first ω, []) Q
  have h2 := hC _ _ (S.whole (S.key ω) (A (S.record ω))) (n, (S.first ω, []), none) (fun y => y) (S.key ω) (h.key ω)
    fun w k => S.seek_square _ h k _ _
  refine le_trans (le_of_eq ?_) (h1.trans (le_trans (le_of_eq ?_) h2))
  · congr 1; ext x; simp [samples]
  · congr 1

attribute [local irreducible] LowerBounds.Leak.Ball in
theorem meanIsCeiling : MeanIsCeiling := by
  intro ℓ τ Q η B v ν hτ hQ hv hν hb St α P st y s hs hP
  refine le_trans ?_ (Main.averaging ℓ τ Q η B v St α P st ν y s hτ hQ hv hν hs hP)
  rw [prob_eq, prob_eq]
  refine mean_mono fun L hL => ind_mono fun h => And.intro h.1 fun p hp => And.intro ?_ (h.2 p hp)
  exact hb p.2 (mem_of_mem_run _ _ _ _ L hL p hp).1
end LowerBounds.Copies

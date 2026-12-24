import Pingo.Folding.Proof.Hashed

/-! # The prover with drawn masks, and many honest proofs in one run -/
noncomputable section
namespace Pingo.Folding
open Finset Function Classical Common
open scoped ENNReal
variable {S : Shape} {F α : Type} [Field F]

theorem joined : Joined := by
  intro S F _ y E X Y p hE M σ h s
  refine ext_mean fun φ => ?_
  have l : ∀ a, mean (lawWith h (prove y (E a)) s) φ = mean (h (.first y) s) fun r =>
      mean (lawWith h ((fold S.n (update (X r.1.2) p a.2) (Y r.1.2) a.1).serve chain (0, r.1.1)) r.2)
        fun t => φ (⟨y, t.1.1.v, t.1.1.x⟩, t.2) := fun a => by
    refine (mean_bind ..).trans (congrArg _ (funext fun r => ?_))
    rw [← (hE a r.1.2).1, ← (hE a r.1.2).2.1, ← (hE a r.1.2).2.2]
    refine (mean_lawWith_seq h φ ((fold S.n _ _ _).serve chain (0, r.1.1)) _ _).trans ?_
    simp only [mean_lawWith_pure]
  rw [mean_lawWith_sample_seq]
  simp only [l]
  rw [mean_comm]
  refine ((mean_bind ..).trans (congrArg _ (funext fun r => ?_))).symm
  refine (mean_lawWith_seq h φ ((real S.n _ _ p M).serve chain (0, r.1.1)) _ _).trans ?_
  simp only [mean_lawWith_pure]
  exact mean_bind ..

theorem host_eq (ν : (c : Call S F) → PMF (Ans S F c)) (P : Prog (Call S F) (Ans S F) α) (u : Log S F × Tab (Ans S F)) :
    lawWith (host ν) P u = (lawWith (ro ν) (logs P u.1) u.2).map fun r => (r.1.1, r.1.2, r.2) :=
  ext_mean fun φ => by rw [mean_map, mean_logs]

theorem host_size {ν : (c : Call S F) → PMF (Ans S F c)} {P : Prog (Call S F) (Ans S F) α} {n : ℕ}
    (hP : P.Calls (fun _ => true) n) (u : Log S F × Tab (Ans S F)) :
    ∀ r ∈ (lawWith (host ν) P u).support, Tab.size r.2.2 ≤ Tab.size u.2 + n := by
  have := lawWith_grows (h := host ν) (μ := fun u => Tab.size u.2) (k := 1) (fun x s r hr => by
    obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    simpa using ro_size ν ht) hP.law u
  simpa using this

theorem hidesMany : HidesMany := by
  intro S F α _ _ D ν O ε h0 h1 δ A q r hq hr
  set Q := q + S.n * r
  let k (g : Job S F δ → Prog (F × F) (fun _ => F) (Shown F S.n)) :
      (x : Call S F ⊕ Job S F δ) → Prog (Call S F) (Ans S F) (Two (Ans S F) (fun _ => Shown F S.n) x) := fun
    | .inl c => call c
    | .inr j => Prod.fst <$> (g j).serve chain (0, j.h₀)
  let H g x u := lawWith (host (answers D ν O)) (k g x) u
  have run : ∀ g, A.run D ν O g = (lawWith (H g) A ([], fun _ => none)).map fun r => (r.1, r.2.1) := fun g =>
    ext_mean fun φ => by
      rw [Client.run, Env.mean_law, mean_map, ← lawWith_via]
      exact (mean_pure _ _).trans (mean_logs _ _ [] _ fun r => φ r.1)
  rw [run, run, ofReal_statDist]
  refine (excess_map ..).trans ?_
  have key : ∀ (A : Client S F δ α) (q r : ℕ) (u : Log S F × Tab (Ans S F)), A.Calls Sum.isLeft q → A.Calls Sum.isRight r →
      Tab.size u.2 + (q + S.n * r : ℕ) ≤ Q →
      excess (lawWith (H fun j => real S.n j.X j.Y j.p j.M) A u) (lawWith (H fun _ => ideal S.n) A u) ≤
        r * (ENNReal.ofReal δ + S.n * (2 * ε + Q / (Fintype.card F : ℝ≥0∞) ^ 2)) := by
    intro A
    induction A with
    | ret a => intro q r u _ _ _; simp [lawWith]
    | draw l f ih =>
      intro q r u hq hr hu
      simpa [lawWith] using excess_bind_le_add l l fun b _ => ih b q r u (hq b) (hr b) hu
    | ask x f ih =>
      intro q r u hq hr hu
      rcases x with c | j
      · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := hq.1; simp at this; omega⟩
        refine (excess_bind_le_add (H (fun _ => ideal S.n) (.inl c) u) (H (fun _ => ideal S.n) (.inl c) u) fun t ht => ih t.1 q r t.2 (hq.2 _) (hr.2 _)
          (le_trans ?_ hu)).trans (by simp [H, k])
        refine (add_le_add (host_size (Prog.Calls.call_one c) u t ht) le_rfl).trans_eq ?_
        push_cast; ring
      · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := hr.1; simp at this; omega⟩
        have calls : (k (fun j => real S.n j.X j.Y j.p j.M) (.inr j)).Calls (fun _ => true) S.n :=
          ((Prog.Calls.serve (k := 1) (fun _ _ => (Prog.Calls.call_one _).map)
            (Prog.Calls.sample_bind fun _ => calls_fold S.n _ _ _) (0, j.h₀)).map).mono (one_mul _).le
        refine (excess_bind_le_add (H (fun j => real S.n j.X j.Y j.p j.M) (.inr j) u) (H (fun _ => ideal S.n) (.inr j) u) fun t ht => ih t.1 q r t.2 (hq.2 _) (hr.2 _)
          (le_trans ?_ hu)).trans ?_
        · refine (add_le_add (host_size calls u t ht) le_rfl).trans_eq ?_
          push_cast; ring
        · rw [Nat.cast_succ, add_mul, one_mul, add_comm]
          gcongr
          have one := hidesHashed D ν O ε h0 h1 j.X j.Y j.p j.place j.M j.h₀ u.1 u.2 Q
            (le_trans (by gcongr; exact (Nat.le_mul_of_pos_right _ r.succ_pos).trans (Nat.le_add_left _ _)) hu)
          rw [ofReal_statDist] at one
          have e : ∀ g, H g (.inr j) u = (lawWith (ro (answers D ν O)) (logs ((g j).serve chain (0, j.h₀)) u.1) u.2).map
              fun t => (t.1.1.1, t.1.2, t.2) := fun g => (lawWith_map ..).trans (by rw [host_eq, PMF.map_comp]; rfl)
          exact (congrArg₂ excess (e fun j => real S.n j.X j.Y j.p j.M) (e fun _ => ideal S.n)).trans_le <|
             (excess_map ..).trans (one.trans (add_le_add (ENNReal.ofReal_le_ofReal j.near) le_rfl))
  exact key A q r _ hq hr (by simp [Tab.size, Tab.dom, Q])

end Pingo.Folding

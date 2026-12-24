import Graupel.Adaptive.Proof.Shares
import Graupel.Adaptive.Whole.Proof.SumVeilCoins
/-! # From Shamir shares to the simulator with no share, with the hidden part of each kind of noise -/
noncomputable section
namespace Graupel.Falls.Veil
open Classical Finset Function Common Graupel.Adaptive
open scoped ENNReal
variable {α : Type} {T G : ℕ} [NeZero G] (E : Evaluator) (ok : Opening → Prop) (f : Party → RQ)

theorem outline_eq (hok : ∀ x, ok x → T ≤ #x.S) (g : α → ℝ≥0∞) (p : Prog (Step 128 Opening Unit) Opened α) :
    ∀ (n : ℕ) (C : Finset Party) (s : List Opening) (t), p.Calls falling n → #C + n < T →
    mean (lawWith (under simBox (explain G)) ((p.serve (toSums E ok f) C).serve (outline fun _ => True)
      (s.map fun x => x.ints E f)) t) (fun r => g r.1.1.1) =
    mean (lawWith (under simBox (explain G)) (p.serve (getShares E ok fun i => .pure (f i)) (table f C, s)) t)
      fun r => g r.1.1 := by
  induction p with
  | ret a => intro n C s t _ _; simp only [Prog.serve, lawWith_ret, mean_pure]
  | draw d k ih => intro n C s t c h; simp only [Prog.serve, lawWith_draw, mean_bind, fun b => ih b n C s t (c b) h]
  | ask z k ih =>
    intro n C s t c h
    cases z with
    | close x =>
      by_cases o : ok x
      swap
      · simp only [Prog.serve, toSums, getShares, drawShares, if_neg o]
        exact ih _ n C s t (c.2 _) h
      have l : n < #(x.S \ C) := by have := le_card_sdiff C x.S; have := hok x o; omega
      have ne : True ∧ (x.sum E f C).H.Nonempty := ⟨trivial, card_pos.1 (Nat.zero_lt_of_lt l)⟩
      have e1 : ({j ∈ x.S | table f C j = none} : Finset Party) = x.S \ C := by ext j; simp [table]
      have e2 : x.t - ∑ j ∈ x.S, ((table f C j).elim 0 fun v => (x.m : ℝ) * ((x.part j v).val / Q)) = x.centre f C := by
        refine congrArg _ (sum_congr rfl fun j _ => ?_)
        by_cases m : j ∈ C <;> simp [table, m]
      simp only [Prog.serve, toSums, getShares, drawShares, if_pos o, Prog.bind, outline, if_pos ne]
      show mean (PMF.bind (under _ _ (Step.close (Outline.mk x.d x.m (x.S \ C) _)) t) _) _ = mean (PMF.bind (under _ _ _ t) _) _
      obtain ⟨z, hz⟩ : ∃ z : ℤ, wrap (x.sum E f C).m (x.sum E f C).t = x.centre f C + x.m * z :=
        ⟨round _ - ⌊(x.sum E f C).t / x.m⌋, by rw [wrap, Int.cast_sub, mul_sub, ← add_sub_assoc]; rfl⟩
      have w := explain_wrap (G := G) ⟨x.d, x.m, x.S \ C, x.centre f C⟩ z t.1
      rw [mean_bind, mean_bind, e1, e2, under, under, hz, w]
      exact congrArg _ (funext fun r => ih _ n C (x :: s) _ (c.2 _) h)
    | corrupt i u =>
      have n1 : 1 ≤ n := c.1
      have e1 : (table f C i).elim (PMF.pure (f i)) PMF.pure = .pure (f i) := by by_cases m : i ∈ C <;> simp [table, m]
      have e2 : update (table f C) i (some (f i)) = table f (insert i C) := by
        funext j; by_cases m : j = i <;> simp [table, m]
      simp only [Prog.serve, toSums, getShares, Prog.bind, outline, lawWith_draw, e1, PMF.pure_bind, e2]
      show mean (PMF.bind (under _ _ _ t) _) _ = mean (PMF.bind (under _ _ _ t) _) _
      rw [mean_bind, mean_bind, List.map_map]
      have l : #(insert i C) + (n - 1) < T := by have := card_insert_le i C; omega
      exact congrArg _ (funext fun r => ih (f i, r.1) (n - 1) _ s r.2 (c.2 _) l)

theorem unshared (key : RQ) (p : Prog (Step 128 Opening Unit) Opened α) (fin : α → ℝ≥0∞) (hT : 1 ≤ T) (hG : 8 ≤ G)
    (hok : ∀ x, ok x → T ≤ #x.S) (hn : p.Calls falling (T - 1)) (hc : Capped ok (·.d) (·.error key) p) (hf : ∀ b, fin b ≤ 1) :
    mean (unif _) (fun c => mean (lawWith (shareBox E ok (shares T key c)) p (∅, [])) fun r => fin r.1) ≤
      (.ofReal 1.04 * mean (lawWith (under (under simBox (explain G)) (drawShares E ok)) p ((fun _ => none, []), [], []))
        fun r => fin r.1) ^ (4095 / 4096 : ℝ) := by
  let q : Prog (Step 128 (Sum 128) Unit) Step.Reply α :=
    .draw (unif (Fin (T - 1) → RQ)) fun c => Prod.fst <$> p.serve (toSums E ok (shares T key c)) ∅
  have cap : Capped (fun _ => True) (·.d) Sum.excess q := fun d => by
    have key' (w : Step 128 (Sum 128) Unit → ℝ) (v : Step 128 Opening Unit → ℝ) (W : ℝ) (v0 : ∀ z, 0 ≤ v z)
        (w0 : ∀ i, w (.corrupt i ()) = 0) (hv : ∀ c C x, ok x → w (.close (x.sum E (shares T key c) C)) ≤ v (.close x))
        (h : Adds v p W) : Adds w q W := fun c => by
      have := (Adds.serve (v := w) (h := toSums E ok (shares T key c)) (fun z C => by
        cases z with
        | corrupt i u => exact fun _ => by simpa [Adds, w0] using v0 _
        | close x =>
          simp only [toSums]
          split_ifs with o
          exacts [fun _ => sub_nonneg.2 (hv c C x o), v0 _]) ∅ h).bind (f := fun r => .ret r.1) (B := 0) fun _ => le_rfl
      rwa [add_zero] at this
    refine ⟨key' _ _ _ (fun z => ?_) (fun _ => rfl) (fun c C x o => ?_) (hc d).1,
      key' _ _ _ (fun z => ?_) (fun _ => rfl) (fun c C x o => ?_) (hc d).2⟩
    · cases z <;> simp only [] <;> [split_ifs; skip] <;> norm_num
    · simp only [o, true_and]; rfl
    · cases z <;> simp only [] <;> [split_ifs; skip] <;> positivity
    · simp only [o, true_and]
      show (if x.d = d then _ else _) ≤ _
      split_ifs
      exacts [pow_le_pow_left₀ (le_max_left ..) (excess_le E _ C x (parts_sum hT key c x (hok x o))) 2, le_rfl]
  have h := sampled (G := G) q fin le_rfl hG cap hf
  have l := lazily E ok (under simBox (explain G)) fin p (T - 1) (T - 1) (fun _ => key) point (fun _ => none) [] ([], [])
    hn le_rfl fun j _ => point_unit j
  simp only [← shares_eq, getShares_unif] at l
  rw [mean_lawWith_serve (under simBox (explain G))] at l
  simp only [mean_lawWith_serve simBox (explain G)] at h
  rw [← l]
  simp only [q, Prog.serve, lawWith_draw, mean_bind, serve_map, mean_lawWith_map] at h
  refine le_of_eq_of_le (congrArg _ (funext fun c => real_eq_table E ok _ hok fin p (T - 1) ∅ [] hn (by simp; omega)
    (by simp))) (h.trans (le_of_eq ?_))
  congr 3
  funext c
  exact outline_eq E ok _ hok fin p (T - 1) ∅ [] _ hn (by simp; omega)
end Graupel.Falls.Veil

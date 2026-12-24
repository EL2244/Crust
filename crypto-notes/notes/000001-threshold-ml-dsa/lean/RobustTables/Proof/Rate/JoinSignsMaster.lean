import RobustTables.Proof.Rate.JoinAll
import RobustTables.Proof.Rate.PlanSigns

/-! # From a bound on sound ends to a bound on means, with the count of lists that verify -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm
open MoulinCores (bits)
open RobustTables.Luck (lazy_le_sum_of_fixed)
open scoped ENNReal
namespace JoinSigns
open Join
variable {p : Profile} {X : Firm p} {C : Finset p.Party} {Z : X.Cheats} {C' : Finset p.Party} {Q L : ℕ} {ε : ℝ} {ν : Shares → PMF Pair} {key : Key}
  {next : Books p → Turn p} {n h h' m : ℕ}

/-- The chance of the last test in the run of the coordinator. -/
theorem test_le (fine : X.Fine C C' ε) (calls : (together C Z Q next n).Calls h h' m) {G : Gauge p} (ok : G.Ok key (2 * (h + 40688 * m))) :
    2 * L * law (run C Z C' Q ν key next n >>= fun r => G.test C L r.2.2.1.desk.book r.2.2.2) (fun _ => none) True ≤
      L * (G.a + G.b) + (h + 40688 * m : ℕ) * (18 * L * .ofReal (bits 340)) + 2 * L * .ofReal ((3 * h' + 34 * m) * ε) := by
  have hε : 0 ≤ ε := eps_nonneg fine.ok
  obtain ⟨D, B, ⟨c₁, c₂⟩, d⟩ := down p X C C' Q ε ν key _ _ h h' m fine calls
  have ru := rules p C C' Q _ B fine.ok.profile fine.sub fine.card.le
  have co := counted p C C' Q _ B _ _ c₁ c₂
  rw [show h + 1088 * m + 600 * (66 * m) = h + 40688 * m by ring] at co
  set y : P Prop := run C Z C' Q ν key next n >>= fun r => G.test C L r.2.2.1.desk.book r.2.2.2
  let z : P Prop := (baseCode C C' Q B).serve (keepBy key D) {} >>= fun r => G.test C L r.1.2.2 r.2
  have s₂ : law y (fun _ => none) True ≤ law z (fun _ => none) True + .ofReal ((3 * h' + 34 * m) * ε) := by
    have := d fun S l V => Prod.fst <$> (G.total L S (complete C l) >>= weighed L).serve reads V
    rw [← ENNReal.ofReal_toReal (law_top y), ← ENNReal.ofReal_toReal (law_top z), ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal this
  have s₃ : 2 * L * law z (fun _ => none) True ≤ L * (G.a + G.b) + (h + 40688 * m : ℕ) * (18 * L * .ofReal (bits 340)) := by
    refine le_trans ?_ (meanBound_of touch p key D G L _ _ (baseCode C C' Q B) (fun r => r.2.2.committed) (fun r => complete C r.2.2.called) ok ru co)
    refine (mul_le_mul_right (drawLate p key D _ (baseCode C C' Q B) _ (fun r => G.last C L r.2.2) ru) _).trans ?_
    rw [← mean_ind_true, Join.mean_lazy_seq, Join.mean_lazy_seq, ← mean_mul]
    refine mean_mono _ fun r _ => ?_
    rw [Gauge.last, via_bind, Join.mean_lazy_seq, Join.mean_lazy, ← mean_mul]
    refine mean_mono _ fun t _ => ?_
    rw [show (weighed L t.1 : Reader p Prop).via (fromCells key r.1.2) = weighed L t.1 from rfl, lazy_weighed]
    exact scale_le L _
  refine (mul_le_mul_right s₂ _).trans ?_
  rw [mul_add]
  exact add_le_add_left s₃ _

variable (C Z C' Q ν key next n) in
/-- The run with the count of lists that verify. -/
abbrev judged : P (Books p × ℕ) := run C Z C' Q ν key next n >>= fun r => (r.1.1, ·) <$> r.1.1.verified key r.2.2.2
theorem ranVerified_eq : ranVerified C Z C' Q ν key next n = lazy (fun _ => unif Out) (judged C Z C' Q ν key next n) fun _ => none := law_eq_lazy ..
/-- The books of this run are those of the run alone. -/
theorem books_eq : (ranVerified C Z C' Q ν key next n).map (·.1) = ran C Z C' Q ν key next n := ext_mean fun φ => by
  rw [mean_map, ranVerified_eq, ran_eq, Join.mean_lazy_seq, Join.mean_lazy]
  refine mean_congr _ fun r _ => ?_
  rw [Join.mean_lazy_map]
  exact mean_const _ (φ r.1.1.1)

/-- An end of a run under a function in place of the hash. -/
abbrev End (Z : X.Cheats) := (Books p × X.Net Z.σ) × X.State × (Name → p.Party → Sent)
theorem fixed_judged (H : Bytes → Out) (φ : Books p × ℕ → ℝ≥0∞) : mean (fixed (V := fun _ => Out) H (judged C Z C' Q ν key next n)) φ =
    mean (ends C Z C' Q H ν key next n) fun r => mean (fixed (V := fun _ => Out) H (r.1.1.verified key r.2.1.2.2)) fun k => φ (r.1.1, k) := by
  rw [judged, fixed_bind, mean_bind, mean_ends]
  exact mean_congr _ fun r _ => by rw [fixed_map, mean_map]
/-- A bound under each function holds under a random oracle. -/
theorem lifted {α : Type} {x : P α} {y : P Prop} {F F' : α → ℝ≥0∞} {w k : ℝ≥0∞} (h : ∀ H, mean (fixed (V := fun _ => Out) H x) F ≤
    mean (fixed (V := fun _ => Out) H x) F' + w * mean (fixed (V := fun _ => Out) H y) ind + k) :
    mean (law x fun _ => none) F ≤ mean (law x fun _ => none) F' + w * law y (fun _ => none) True + k := by
  have s : mean (lazy (fun _ => unif Out) x fun _ => none) F ≤ ∑ i : Fin 3, mean (lazy (fun _ => unif Out)
      (![F' <$> x, (fun t => w * ind t) <$> y, pure k] i) fun _ => none) id := by
    refine lazy_le_sum_of_fixed _ _ _ _ _ _ fun H => ?_
    simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, fixed_map, fixed_pure, mean_map, mean_pure, id, mean_mul] using h H
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Join.mean_lazy_map, id, mean_mul] at s
  rw [mean_ind_true, ← law_eq_lazy y, ← law_eq_lazy x] at s
  exact s.trans_eq (congrArg _ (mean_pure _ _))
/-- One end. -/
theorem one_end {G : Gauge p} {H : Bytes → Out} {K : Book p} {V : Vault p} {κ : PMF ℕ} {x v e : ℝ≥0∞} {S : Prop} (a : x ≤ 2 * L + v)
    (b : S → ∀ t ∈ G.values C L H K V, ∀ k ∈ κ.support, x ≤ t + (v + k + e)) :
    x ≤ mean κ (fun k => v + k) + 2 * L * mean (fixed (V := fun _ => Out) H (G.test C L K V)) ind + e + 2 * L * ind (¬ S) := by
  by_cases s : S
  · refine le_add_right ?_
    rw [add_assoc, ← mean_add_const]
    refine le_mean _ fun k hk => ?_
    rw [fixed_test, ← mean_mul, add_comm _ e, ← add_assoc, add_comm _ (mean _ _), ← mean_add_const]
    exact le_mean _ fun t ht => (le_scale (a.trans (add_le_add_right (le_self_add.trans le_self_add) _)) (b s t ht k hk)).trans_eq (add_comm _ _)
  · rw [ind_pos s, mul_one]
    refine a.trans ?_
    rw [add_comm]
    exact add_le_add_left (le_add_right (le_add_right (le_mean _ fun _ _ => le_self_add))) _

variable (fine : X.Fine C C' ε) (calls : (together C Z Q next n).Calls h h' m) {G : Gauge p} (u v : Books p → ℝ≥0∞) {c δ a κ : ℝ≥0∞}
  (extra : (Bytes → Out) → End Z → ℝ≥0∞)
  (few : ∀ H, mean (ends C Z C' Q H ν key next n) (extra H) ≤ a * mean (ends C Z C' Q H ν key next n) (fun r => r.1.1.tries) + κ)
  (ends' : ∀ H, ∀ r ∈ (ends C Z C' Q H ν key next n).support, u r.1.1 + c ≤ 2 * L + v r.1.1 ∧ (Sound C next H key r.1.1 r.1.2 r.2.1 r.2.2 →
    ∀ t ∈ G.values C L H r.2.1.2.1.desk.book r.2.1.2.2, ∀ k ∈ (fixed (V := fun _ => Out) H (r.1.1.verified key r.2.1.2.2)).support,
      u r.1.1 + c ≤ t + (v r.1.1 + k + extra H r)))
include fine calls few ends'
theorem under_fixed (H : Bytes → Out) : mean (fixed (V := fun _ => Out) H (judged C Z C' Q ν key next n)) (fun r => u r.1 + c) ≤
    mean (fixed (V := fun _ => Out) H (judged C Z C' Q ν key next n)) (fun r => v r.1 + r.2 + a * r.1.tries) +
      2 * L * mean (fixed (V := fun _ => Out) H (run C Z C' Q ν key next n >>= fun r => G.test C L r.2.2.1.desk.book r.2.2.2)) ind +
      (κ + 2 * L * .ofReal (X.slip ε h' m)) := by
  have pr := progress p X C C' Z Q ε H ν key next n h h' m fine calls
  rw [← mean_ind] at pr
  rw [fixed_judged, fixed_judged, fixed_bind, mean_bind, mean_ends]
  have f := few H
  have g := ends' H
  generalize ends C Z C' Q H ν key next n = E at f pr g ⊢
  simp only [mean_const]
  refine (mean_mono _ fun r hr => one_end (g r hr).1 (g r hr).2).trans ?_
  rw [mean_add, mean_add, mean_add, mean_mul, mean_mul]
  refine (add_le_add (add_le_add_right f _) (mul_le_mul_right pr _)).trans (le_of_eq ?_)
  simp only [mean_add_const, mean_add E, mean_mul E]
  ring
theorem master (ok : G.Ok key (2 * (h + 40688 * m))) (hc : c ≠ ⊤) (hδ : L * (G.a + G.b) ≤ c + L * δ) {μ : PMF (Books p × ℕ)}
    (e : μ = ranVerified C Z C' Q ν key next n) :
    mean μ (fun r => u r.1) ≤ mean μ (fun r => v r.1) + mean μ (fun r => r.2) + a * mean μ (fun r => r.1.tries) + κ +
      L * (.ofReal (2 * (X.slip ε h' m + (3 * h' + 34 * m) * ε)) + δ + (h + 40688 * m : ℕ) * (18 * .ofReal (bits 340))) := by
  have hε : 0 ≤ ε := eps_nonneg fine.ok
  have s₂ := test_le (L := L) (Z := Z) (ν := ν) (next := next) (n := n) fine calls ok
  have s₁ := lifted (under_fixed fine calls u v extra few ends')
  rw [law_eq_lazy (judged ..), ← ranVerified_eq, ← e, mean_add_const, mean_add, mean_add, mean_mul] at s₁
  have sl := slip_nonneg (X := X) hε h' m
  have s₃ := s₁.trans (add_le_add_left (add_le_add_right (s₂.trans (add_le_add_left (add_le_add_left hδ _) _)) _) _)
  refine ENNReal.le_of_add_le_add_right hc (s₃.trans_eq ?_)
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add sl (by positivity), ENNReal.ofReal_ofNat]
  generalize ((h + 40688 * m : ℕ) : ℝ≥0∞) = k
  ring
end JoinSigns

end RobustTables.Rate

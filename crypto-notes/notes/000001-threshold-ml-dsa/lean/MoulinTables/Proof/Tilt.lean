import MoulinTables.Proof.Tilt.Walk
import MoulinCores.Proof.Join.Figures

/-! # The tilt: hops 5 and 6 -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits)
open MoulinCores.Join (bits_pos)
open scoped ENNReal

namespace Tilt
theorem level_pos (r : Row) : 0 < r.level := by
  have : (0 : ℝ) < q := by norm_num
  cases r <;> simp only [Row.level, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n] <;> positivity
/-- The mean moment of a pick from fresh values. -/
theorem mean_wt (F : Form) {ball : Seed → Out} {key : Key} (gb : GoodBall key.2 ball) :
    mean (unif (Fin 16 → Out)) (wt ball key F) ≤ .ofReal (Real.exp (256 * F.row.loss)) ∧ 0 ≤ F.row.loss := by
  have r0 := Real.exp_pos (-F.row.level)
  have r1 : Real.exp (-F.row.level) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (level_pos _))
  have b1 := bits_pos 68.1; have b2 := bits_pos 61.4
  rw [show wt ball key F = fun o => max 1 (.ofReal ((pickOf ball o).elim 1 fun c => F.row.weight (excess (shift c key.2)))) from rfl]
  simp only [Row.weight, Row.loss, GoodBall] at *
  generalize Real.exp (-F.row.level) = ρ at *
  have u0 : 0 ≤ 256 * (bits F.row.testBits + bits 52 + 2 * bits 68.1 + bits 100) ^ 2 * (1 + ρ / (2 * (1 - ρ))) := by
    have : 0 ≤ ρ / (2 * (1 - ρ)) := div_nonneg r0.le (by linarith)
    positivity
  generalize 256 * (bits F.row.testBits + bits 52 + 2 * bits 68.1 + bits 100) ^ 2 * (1 + ρ / (2 * (1 - ρ))) = u at *
  generalize bits 68.1 = l at *; generalize bits 61.4 = b at *
  refine ⟨?_, by positivity⟩
  have A0 : 1 ≤ 1 + 256 * (1.005 * ρ * (l + u)) := le_add_of_nonneg_right (by positivity)
  calc _ ≤ mean (unif (Fin 16 → Out)) fun o => .ofReal (1 + 256 * (1.005 * ρ * (l + u))) +
        .ofReal (2.01 * ρ) * .ofReal ((pickOf ball o).elim 0 fun c => excess (shift c key.2)) := mean_mono _ fun o _ => by
        refine max_le ((ENNReal.one_le_ofReal.2 A0).trans le_self_add) ?_
        cases pickOf ball o with
        | none => exact (ENNReal.ofReal_le_ofReal A0).trans le_self_add
        | some c =>
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact (ENNReal.ofReal_le_ofReal (le_of_eq (by simp only [Option.elim]; ring))).trans ENNReal.ofReal_add_le
    _ ≤ .ofReal (1 + 256 * (1.005 * ρ * (l + u))) + .ofReal (2.01 * ρ) * .ofReal (1.004 * b) := by
        rw [mean_add, mean_const, mean_mul]; gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by linarith) (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.add_one_le_exp _))
        nlinarith [mul_pos r0 b2, mul_pos r0 b1, mul_nonneg r0.le u0]

variable {F : Form} {p : Profile}
/-- The attempt stands in a complete list in which no earlier position has passed or can pass. -/
def Stuck (s : Early F p) (a : Name) : Prop := ∃ n e, ∃ (i : ℕ) (y : Position), s.seen.lists n = some e ∧ e.list.positions[i]? = some y ∧
  y.attempt = a ∧ (∀ i' < i, e.passed ≠ some i') ∧ ∀ i' < i, ∀ x : Position, e.list.positions[i']? = some x → (s.plans x.kit).bind (·.2.2.2) = none
/-- The set `P` holds committed attempts, and among them all that may still be tested. -/
def Inv (Q : ℕ) (s : Early F p) (P : Finset Name) : Prop :=
  (∀ a ∈ P, s.seen.commits a ≠ none) ∧ ∀ a, s.seen.commits a ≠ none → a ∈ P ∨ Stuck s a

theorem items_nodup {l : List Position} (h : (l.flatMap fun x => [Item.attempt x.attempt, .kit x.kit]).Nodup) :
    (l.map (·.attempt)).Nodup ∧ (l.map (·.kit)).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.nodup_append, List.map_cons, List.nodup_cons] at h ⊢
    obtain ⟨a, b⟩ := ih h.2.1
    refine ⟨⟨fun m => ?_, a⟩, fun m => ?_, b⟩ <;> obtain ⟨y, hy, e⟩ := List.mem_map.1 m
    · exact h.2.2 (.attempt x.attempt) (by simp) _ (List.mem_flatMap.2 ⟨y, hy, by simp [e]⟩) rfl
    · exact h.2.2 (.kit x.kit) (by simp) _ (List.mem_flatMap.2 ⟨y, hy, by simp [e]⟩) rfl

variable {N : Counts} {ball : Seed → Out} {key : Key}
/-- The bound at a state. -/
def At (N : Counts) (ball : Seed → Out) (key : Key) (s : Early F p) (P : Finset Name) (y : ℝ≥0∞) : ℝ≥0∞ :=
  Φ F.row.farBits (N.tries - s.seen.tries + #P)
    (.ofReal (Real.exp (256 * F.row.loss)) ^ (N.tries - s.seen.tries) * ∏ a ∈ P, wt ball key F (s.values a)) y

theorem answer_bound (one : OneTest) (shifts : Shifts) (ok : F.Ok) (good : GoodKey key) (gb : GoodBall key.2 ball) (x : Use F p) (s : Early F p)
    (P : Finset Name) (inv : Inv N.tries s P) (al : s.seen.Allows N x) (f g : x.Shown × Option (Early F p) → ℝ≥0∞) (f1 : ∀ r, f r ≤ 1)
    (h0 : ∀ r, f (r, none) ≤ Φ F.row.farBits 0 1 (g (r, none))) (h : ∀ r t P', Inv N.tries t P' → f (r, some t) ≤ At N ball key t P' (g (r, some t))) :
    mean (earlyAnswer ball key.pub (keyed F key.2) True x s) f ≤ At N ball key s P (mean (earlyAnswer ball key.pub (coinTest F) True x s) g) := by
  obtain ⟨mw, L0⟩ := mean_wt F gb
  have M1 : 1 ≤ ENNReal.ofReal (Real.exp (256 * F.row.loss)) := ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  have W1 : 1 ≤ ENNReal.ofReal (Real.exp (256 * F.row.loss)) ^ (N.tries - s.seen.tries) := one_le_pow_of_one_le' M1 _
  cases x with
  | key | nonce | kit | coin | plus =>
    simp only [earlyAnswer, lateAnswer, PMF.monad_map_eq_map, mean_map]
    exact same _ fun r _ => h _ _ P inv
  | mask a κ c =>
    simp only [earlyAnswer, PMF.monad_map_eq_map, mean_map]
    exact same _ fun r _ => h _ _ P inv
  | verdict a κ c D =>
    simp only [earlyAnswer, PMF.monad_map_eq_map, mean_map]
    refine same _ fun z hz => h _ _ P ⟨inv.1, fun b hb => (inv.2 b hb).imp_right ?_⟩
    rintro ⟨n, e, i, y, he, hy, ya, np, nz⟩
    obtain ⟨-, e', ⟨hm, hl, x, hx, -, xk⟩, -, -⟩ := al.1
    by_cases en : e'.list.coin = n
    · obtain rfl : e' = e := Option.some.inj (hl.symm.trans (en ▸ he))
      refine ⟨n, { e' with asked := e'.asked + 1, passed := z.map fun _ => e'.asked }, i, y, by simp [Seen.note, Seen.after, hm, en, he], hy, ya,
        fun i' hi eq => ?_, nz⟩
      obtain ⟨w, rfl, rfl⟩ := Option.map_eq_some_iff.1 eq
      rw [← xk, nz _ hi x hx] at hz
      simp [Seen.finish, pure] at hz
    · exact ⟨n, e, i, y, by simp [Seen.note, Seen.after, hm, en, he], hy, ya, np, nz⟩
  | commit a v =>
    obtain ⟨⟨-, hc, ht, -⟩, -⟩ := al
    have na : a ∉ P := fun m => inv.1 a m hc
    simp only [earlyAnswer, lateAnswer, bind, mean_bind, PMF.monad_map_eq_map, mean_map, pure, mean_pure]
    refine (drawn (n := N.tries - s.seen.tries + #P) (W := .ofReal (Real.exp (256 * F.row.loss)) ^ (N.tries - (s.seen.tries + 1)) *
      ∏ a ∈ P, wt ball key F (s.values a)) _ mw fun o => same _ fun e _ => same _ fun Ω _ =>
        (h _ _ (insert a P) ⟨fun b hb => ?_, fun b hb => ?_⟩).trans (Φ_mono ?_ ?_ _)).trans (Φ_mono le_rfl (le_of_eq ?_) _)
    · rcases mem_insert.1 hb with rfl | hb
      · simp [Seen.note, Seen.after]
      · simpa [Seen.note, Seen.after, update_of_ne (ne_of_mem_of_not_mem hb na)] using inv.1 b hb
    · by_cases e : b = a
      · exact .inl (e ▸ mem_insert_self ..)
      · exact (inv.2 b (by simpa [Seen.note, Seen.after, update_of_ne e] using hb)).imp_left mem_insert_of_mem
    · rw [card_insert_of_notMem na]
      show N.tries - (s.seen.tries + 1) + (#P + 1) ≤ _
      omega
    · rw [prod_insert na, mul_assoc, mul_comm (∏ a ∈ P, _)]
      refine le_of_eq (congrArg₂ _ rfl (congrArg₂ _ (by simp) (prod_congr rfl fun b hb => ?_)))
      show wt ball key F (update s.values a o b) = _
      rw [update_of_ne (ne_of_mem_of_not_mem hb na)]
    · rw [show N.tries - s.seen.tries = N.tries - (s.seen.tries + 1) + 1 by omega, pow_succ]; ring
  | complete l =>
    obtain ⟨⟨-, hl, -, nd, all⟩, -⟩ := al
    simp only [earlyAnswer, bind, mean_bind]
    refine same _ fun κ _ => ?_
    split_ifs
    · simp only [pure, mean_pure]
      exact (h0 _).trans (Φ_mono (Nat.zero_le _) (one_le_mul W1 (one_le_prod' fun _ _ => le_max_left ..)) _)
    simp only [PMF.monad_map_eq_map, mean_map]
    refine walk_bound one shifts ok good s l W1 l.positions true s.plans P (fun x hx => (inv.2 _ (all x hx).1).resolve_right ?_)
      (items_nodup nd).1 (items_nodup nd).2 _ _ (fun _ => f1 _) (h0 _) fun w P' sub rem keep =>
        h _ _ P' ⟨fun b hb => inv.1 b (sub hb), fun b hb => ?_⟩
    · rintro ⟨n, e, i, y, he, hy, ya, np, -⟩
      obtain ⟨i', hi, e'⟩ := (all x hx).2.2.2 n e i y he hy (.inl ya)
      exact np i' hi e'
    · by_cases m' : b ∈ P'
      · exact .inl m'
      refine .inr ?_
      rcases inv.2 b hb with m | ⟨n, e, i, y, he, hy, ya, np, nz⟩
      · obtain ⟨-, i, y, hy, ya, nz⟩ := rem b m m'
        exact ⟨l.coin, { list := l, picks := w.2.1.map (·.2) }, i, y, by simp [Seen.note, Seen.after], hy, ya, fun _ _ => nofun, nz⟩
      · have ne : n ≠ l.coin := fun e' => by rw [e', hl] at he; cases he
        refine ⟨n, e, i, y, by simp [Seen.note, Seen.after, update_of_ne ne, he], hy, ya, np, fun i' hi x hx => ?_⟩
        show (w.2.2 x.kit).bind _ = none
        rw [keep _ fun m => ?_]
        · exact nz i' hi x hx
        · obtain ⟨u, hu, eu⟩ := List.mem_map.1 m
          obtain ⟨j, hj, e'⟩ := (all u hu).2.2.2 n e i' x he hx (.inr eu.symm)
          exact np j (hj.trans hi) e'

theorem run (one : OneTest) (shifts : Shifts) (ok : F.Ok) (good : GoodKey key) (gb : GoodBall key.2 ball) {α : Type}
    {φ : α × Option (Early F p) → ℝ≥0∞} (hφ : ∀ r, φ r ≤ 1) (D : Prog (Use F p) Use.Shown α) :
    let H := early N ball key.pub (keyed F key.2) True; let G := early N ball key.pub (coinTest F) True
    mean (lawWith H D none) φ ≤ Φ F.row.farBits 0 1 (mean (lawWith G D none) φ) ∧
    ∀ s P, Inv N.tries s P → mean (lawWith H D (some s)) φ ≤ At N ball key s P (mean (lawWith G D (some s)) φ) := by
  intro H G
  obtain ⟨-, L0⟩ := mean_wt F gb
  have W1 (s : Early F p) (P : Finset Name) : 1 ≤ ENNReal.ofReal (Real.exp (256 * F.row.loss)) ^ (N.tries - s.seen.tries) *
      ∏ a ∈ P, wt ball key F (s.values a) := one_le_mul (one_le_pow_of_one_le' (ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))) _)
    (one_le_prod' fun _ _ => le_max_left ..)
  induction D with
  | ret a => simp only [lawWith_ret, mean_pure]; exact ⟨le_Φ le_rfl (hφ _), fun s P _ => le_Φ (W1 s P) (hφ _)⟩
  | draw d k ih =>
    simp only [lawWith, mean_bind]
    exact ⟨same _ fun b _ => (ih b).1, fun s P h => same _ fun b _ => (ih b).2 s P h⟩
  | ask x k ih =>
    simp only [lawWith, mean_bind, H, G, early, guarded]
    refine ⟨by simp only [pure, mean_pure]; exact (ih _).1, fun s P h => ?_⟩
    split_ifs with al
    · exact answer_bound one shifts ok good gb x s P h al _ _ (fun _ => mean_le_one _ hφ) (fun r => (ih r).1) fun r t P' h' => (ih r).2 t P' h'
    · simp only [pure, mean_pure]
      exact (ih _).1.trans (Φ_mono (Nat.zero_le _) (W1 s P) _)
end Tilt

theorem stepTilt (one : OneTest) (shifts : Shifts) : StepTilt := by
  intro F p N ball key ok good gb D
  have h := (Tilt.run (N := N) one shifts ok good gb (φ := fun r => ind (r.1 ∧ r.2 ≠ none)) (fun _ => ind_le_one _) D).2 {} ∅
    ⟨nofun, fun _ h => absurd rfl h⟩
  have b := bits_pos F.row.farBits
  simp only [Tilt.At, Tilt.Φ, mean_ind, prod_empty, card_empty, mul_one, add_zero, tsub_zero] at h
  refine ENNReal.toReal_le_of_le_ofReal (by have : 0 ≤ (kept (early (p := p) N ball key.pub (coinTest F) True) {}).odds D := ENNReal.toReal_nonneg
                                            positivity) (h.trans (le_of_eq ?_))
  simp only [Run.odds]
  rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ENNReal.toReal_nonneg _)), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_natCast, one_div, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← mean_ind]; exact mean_ind_le_one ..)), ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.exp_nat_mul, ← Real.exp_mul]
  congr 4; ring

end MoulinTables

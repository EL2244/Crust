import RobustTables.Witness.Controls.Forger
import RobustTables.Main

/-! # Controls: the bound at a forger that gives up, and the kit that passes each test -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (bits smoothFactor)
open MoulinTables.Witness (few made keysPass pr_zero)
open MoulinTables.Honest (only_bind only_call)
open Plays
open scoped ENNReal

section Any
variable {p : Profile} {X : Firm p} {α : Type}
/-- The right side of `Unforgeable`. -/
def bound (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (μ : PMF Shift) (F : ℝ) (A : KeyShown → X.Player (Bytes × Sig)) (h h' m : ℕ) : ℝ :=
  1.0018 * F ^ (Q * p.N) * ((3 * h' + 34 * m) * ε + floor Q (h + 1088 * m) (66 * m) +
    smoothFactor ^ (3 * Q) * Real.exp (Q * Row.three.loss) * endTerm C C' Q (reduce C C' Q ν μ A) (h + 1088 * m) (66 * m) ^ (1 - 1 / 256 : ℝ))
/-- **With all rules kept, a win has at most this chance.** -/
theorem bound_holds (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (μ : PMF Shift) (F : ℝ) (A : KeyShown → X.Player (Bytes × Sig)) (h h' m : ℕ)
    (ok : X.Fine C C' ε) (under : Under 17 p.dev ν μ F) (hF : 1 ≤ F) (hQ : Q ≤ 2 ^ 65) (calls : ∀ w, (A w).Calls h h' m) :
    Pr (gameBy {} C C' Q ν A) ≤ bound C C' Q ε ν μ F A h h' m := gameBy_all C C' Q ν A ▸ Main.unforgeable p X C C' Q ε ν μ F A h h' m ok under hF hQ calls

/-! ## A forger that gives up -/
theorem junk_refused (pk : PK) (H : Bytes → Out) : ∀ a ∈ (fixed H (accepts call 55 pk junk.1 junk.2)).support, ¬ a := fun a ha x => by
  rw [(PMF.mem_support_pure_iff _ _).1 ha] at x
  simpa [junk, length_take48] using congrArg List.length x.1.2
variable (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) {A : X.Player (Bytes × Sig)}
theorem game_junk (h : ∀ key, Sure (·.1 = junk) (played C C' Q key A)) : Pr (Firm.game C C' Q ν fun _ => A) = 0 :=
  (pr_game C C' Q ν A (fun _ => False) fun key _ _ H r hr a ha => iff_of_false (fun x => by
    obtain ⟨b, hb, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
    rw [((((h key).aside _).aside _).aside _).ends H r hr] at hb
    rw [(PMF.mem_support_pure_iff _ _).1 ha] at x
    exact junk_refused _ H b hb x.1) id).trans (by simp)
/-- The host of the first program of the reduction. -/
def aheadHost : (x : Bytes ⊕ X.Move) → X.Grove → X.AheadCode (Two (fun _ => Out) Firm.Move.Reply x × X.Grove)
  | .inl z, G => (·, G) <$> lift (call (R := Two (fun _ => Out) Mid.Reply) (.inl z))
  | .inr x, G => aheadMove C C' x G
theorem nma_junk {D : Public → P (Bytes × Sig)} (c : ∀ k, Sure (· = junk) (D k)) : World.rom.nma65 true D = 0 := by
  refine (World.rom_pr _).trans (pr_zero fun H a ha => ?_)
  obtain ⟨k, -, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
  obtain ⟨y, hy, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
  obtain rfl := (c _).ends H y hy
  exact junk_refused _ H a ha
theorem forger_junk {B : Adversary p (Bytes × Sig)} (b : Sure (· = junk) B) (k) : Sure (· = junk) (forger C C' Q B k) := by
  have : Sure (· = junk) (Prod.fst <$> around C C' Q B) := (b.serve _ _).map fun _ => id
  unfold forger toNma
  generalize Prod.fst <$> around C C' Q B = D at this
  refine Sure.map (P := fun r => r.1 = junk) ?_ fun _ h => h
  exact Sure.serve (P := (· = junk)) this _ _
theorem ahead_junk (h : Sure (·.1 = junk) (A.serve (aheadHost C C') {})) : Sure (· = junk) (ahead C C' ν (feigning fun _ => A)) := by
  have e (B : X.Player (Bytes × Sig)) : ahead C C' ν B = Prod.fst <$> aside (Ahead.law ν) (B.serve (aheadHost C C') {}) := by unfold ahead; congr
  have : Sure (·.1 = junk) ((feigning fun _ => A).serve (aheadHost C C') {}) := fun _ _ => h
  rw [e]; exact (this.aside _).map fun _ => id
theorem reduce_junk (μ : PMF Shift) (h : Sure (·.1 = junk) (A.serve (aheadHost C C') {})) : Sure (· = junk) (reduce C C' Q ν μ fun _ => A) := by
  have a := ahead_junk C C' ν h
  unfold reduce RobustTables.bare lower Firm.moving after
  generalize ahead C C' ν (feigning fun _ => A) = B at a
  refine Sure.map (P := fun r => r.1 = junk) (Sure.aside (Sure.serve (P := (· = junk)) ?_ _ _) _) fun _ h => h
  refine Sure.map (P := fun r => r.1 = junk) (Sure.aside (Sure.serve (P := (· = junk)) ?_ _ _) _) fun _ h => h
  refine Sure.via ?_ _
  exact Sure.map (P := fun r => r.1 = junk) (Sure.aside (Sure.aside (Sure.serve (P := (· = junk)) a _ _) _) _) fun _ h => h
attribute [local irreducible] reduce forger in
theorem end_junk (μ : PMF Shift) (h : Sure (·.1 = junk) (A.serve (aheadHost C C') {})) (n m : ℕ) :
    endTerm C C' Q (reduce C C' Q ν μ fun _ => A) n m = (n + 2 ^ 18 * (m + 1)) ^ 2 * bits 512 := by
  have b := reduce_junk C C' Q ν μ h
  generalize (reduce C C' Q ν μ fun _ => A) = B at b
  have c := forger_junk C C' Q b
  unfold endTerm
  generalize forger C C' Q B = D at c
  rw [nma_junk c, zero_add]

/-! ## The kit that passes each test -/
theorem top_often : .ofReal 0.2 ≤ mean Row.three.coin fun E => ind (E.2 = 123) := by
  obtain ⟨s, t⟩ := MoulinTables.coinTail .three
  have c : Row.three.circle ≤ 1.49 := by norm_num [Row.circle, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n, Common.q]
  have b : bits Row.three.tailBits ≤ 1 / 2 ^ 10 := by
    rw [← MoulinTables.Honest.bits_nat]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num [Row.tailBits])
  have t := (abs_le.1 ((t (2 ^ 15 * 123) (by decide)).trans b)).1
  have e : 0.205 ≤ Real.exp (-((2 ^ 15 * 123 : ℕ) * Row.three.circle / 2 ^ 22)) := by
    have : Real.exp (-1.44) = Real.exp (-1) * Real.exp (-0.44) := by rw [← Real.exp_add]; norm_num
    have := Real.exp_neg_one_gt_d9
    have := Real.add_one_le_exp (-0.44)
    refine le_trans (by nlinarith) (Real.exp_le_exp.2 (show -1.44 ≤ _ by push_cast; linarith))
  rw [le_sub_iff_add_le, le_div_iff₀ (Real.exp_pos _)] at t
  refine le_trans ((ENNReal.ofReal_le_iff_le_toReal (mean_ind Row.three.coin _ ▸ mean_ind_ne_top _ _)).2 (le_trans (by nlinarith) t)) ?_
  rw [← mean_ind]
  refine mean_ind_mono _ fun E hE h => ?_
  have := s E hE
  simp only [Row.total, Row.cells, Row.top, Row.k₀] at this h
  omega
theorem odds_kit {r : Rules X} {C C' Q ν key F} {W : X.Held} {V U κ} {f : _ → X.Player (Bytes × Sig)} {x : ℝ≥0∞}
    (h : W.desk.book.key = some key.pub ∧ .kit κ ∉ W.desk.book.made) (nx : ∀ e (V' : Vault p), (V'.kits κ).coin.2 = 123 →
      x ≤ odds r C C' Q ν key (f (some e, none)) (F, { W with desk := { W.desk with book := made (.kit κ) W.desk.book } }, V') U) :
    .ofReal 0.2 * x ≤ odds r C C' Q ν key (plain (.kit κ 0) >>= f) (F, W, V) U := by
  have e : runBy r C C' Q key (plain (.kit κ 0)) (F, W, V) = .draw (Vault.answer key (.kit κ 0) V) fun z =>
      .ret ((some z.1, none), F, { W with desk := { W.desk with book := made (.kit κ) W.desk.book } }, z.2) := by
    have : {y ∈ W.holds | Call.kit κ 0 ≠ .restart y.1} = W.holds := by simp
    rw [plain, late, run_act]
    simp only [moveBy, stepBy, step, Desk.Admits, Allows, and_self, if_true, booked, step_act h.1, Book.act, if_neg h.2, this]
    rfl
  rw [odds_seq, e, lawWith, mean_bind]
  refine le_trans ?_ (mean_mono (g := fun z => ind ((z.2.kits κ).coin.2 = 123) * x) _ fun z _ => ?_)
  · rw [mean_mul_const]
    refine mul_le_mul_left (top_often.trans_eq ?_) _
    simp only [Vault.answer, mean_bind', mean_pure', update_self, mean_const]
  · rw [lawWith, mean_pure]
    by_cases t : (z.2.kits κ).coin.2 = 123
    · rw [ind_pos t, one_mul]; exact nx _ _ t
    · rw [ind_neg t, zero_mul]; exact zero_le
end Any

end RobustTables.Witness.Controls

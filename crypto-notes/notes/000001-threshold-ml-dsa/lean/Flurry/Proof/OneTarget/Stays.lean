import Flurry.Proof.OneTarget.Grid
import Flurry.Proof.GridStays
/-! # The run of the solver of MLWE-G keeps the margin of precision -/
noncomputable section
open Common
namespace Flurry.OneTarget
open Classical Finset Function Bridged Turn
open Clock (wipe Quiet quiet_fips Tied Tally binders mix_ge wipe_empty tied_empty hintOr)
open scoped ENNReal
variable {G : Setting} {μ : ℝ} {α : Type}
section
variable {g : (z : Bytes ⊕ Own G) → Plain G z} {A : Mat} {τ₀ : ℕ} {s : Pair} {t : Vec 6 Fq} {a1 a2 : ℝ} {rf : Precision → Precision}
theorem never_short (keeps : G.Keeps a1 a2) (sp : G.Spares a1 a2 μ) (few : #G.C < G.T) {I : Mem G → Prop} (hI : Lasting I)
    (rho : Rho) {fin : α → (Mem G × Kept G) × Precision → ℝ≥0∞} (last : ∀ f m K w, ¬ Short μ w → fin f ((m, wipe τ₀ K), w) = 0)
    (p : Prog (Call G) Call.Reply α) :
    worth (atUnder g (hintOr (G.machine a1 a2) rf s) (asks A τ₀ t) rho A) fin p ((.empty, .empty), (G.machine a1 a2).first) = 0 := by
  refine worth_zero (fun v => ∃ K, v.1.2 = wipe τ₀ K ∧ I v.1.1 ∧ Tied τ₀ s K ∧ Tally (G.machine a1 a2) τ₀ v.1.1 K v.2 ∧ ¬ Short μ v.2)
    ?_ ?_ p _ ⟨.empty, wipe_empty.symm, hI.start, tied_empty, ?_, first_spare keeps sp⟩
  · rintro f ⟨⟨m, _⟩, w⟩ ⟨K, rfl, -, -, -, n⟩; exact last f m K w n
  · rintro x ⟨⟨m, _⟩, w⟩ F' ⟨K, rfl, i, u, y, n⟩ hF
    have fit {r m1 K1 w1} (h : Tied τ₀ s K1 ∧ Tally (G.machine a1 a2) τ₀ m1 K1 w1 ∧ ¬ Short μ w1) :
        (if I m1 then 0 else ⊤) ≥ F' (r, (m1, wipe τ₀ K1), w1) := by
      split_ifs with c; exacts [(hF r _ ⟨K1, rfl, c, h⟩).le, le_top]
    have v := hI.inv m i
    refine le_antisymm (le_trans (step_le (g := g) (A := A) (t := t) (rf := rf) mix_ge rfl rho x m K w
      (fun r => if I r.2.1 then 0 else ⊤) F'
      (fun r m1 K1 c f => fit ⟨u.fix f, y.fix f c.1 (c.2.1 ▸ fun _ h => h) c.2.2, n⟩)
      (fun r o k => ⟨fun K1 f => fit ⟨u.fix f, y.fix f rfl (fun _ => List.mem_cons_of_mem _) fun _ => .inl, n⟩,
        fun s' K2 c pl => fit ⟨u.planted c pl, y.planted u pl o, n⟩⟩) fun κ τ k d a msg ct ask => ⟨?_, ?_⟩)
      (mean_zero fun r hr => if_pos (fx_leaves g (hI.step _ _ _ _ rho A x (m, K) i) r hr)).le) zero_le
    · exact fun _ r K2 mv => fit ⟨u.moved mv, y.early ask v mv, n⟩
    · refine fun fin na p hp o => ⟨fun _ => ⟨u.at hp, fun r K2 mv => fit ⟨u.moved mv, y.final u ask v fin na hp o mv, ?_⟩⟩,
        fun e no => (no (.inr ⟨y.takes keeps few ask v (hI.inv _ (ask.after hI msg i)) fin na hp o e,
          (y.size ask v fin).trans_le ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩)).elim⟩
      split_ifs with e
      · obtain ⟨S, b, l⟩ := y.loads few ask v (hI.inv _ (ask.after hI msg i)) fin na hp o e
        exact not_not.2 (b.spare (keeps.1.1 _).1 (keeps.1.1 _).2 (sp _).1 (sp _).2 l)
      · exact n
  · exact ⟨fun _ _ _ _ h => (nomatch h), fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h),
      fun ct T _ => by simp [binders, Mem.empty, Kept.empty]⟩
theorem reading_still (h : Kernel Clock.Leak Precision) (E : Event G) (rho : Rho) (f : Forgery G) (K : Kept G) (w : Precision)
    (F : Precision → ℝ≥0∞) : mean (run (under g h) (reading (sim A (leaking A τ₀ t)) A (won E) rho f (wipe τ₀ K)) w)
      (fun r => F r.2) = F w := by
  have e : ∀ y, _ := same_f (g := g) (A := A) (τ₀ := τ₀) (s := (0 : Pair)) (t := t) h
  have q : Quiet τ₀ g h (liftM (reading (knows A τ₀ 0 t) A (won E) rho f)) (liftM (reading (asks A τ₀ t) A (won E) rho f)) := by
    simp only [reading_eq, lift_bind]
    exact .bind (quiet_fips e _) fun _ => .bind (quiet_fips e _) fun _ => .bind (quiet_fips e _) fun _ =>
      .bind (quiet_fips e _) fun _ => .bind (quiet_fips e _) fun _ => .bind (quiet_fips e _) fun _ =>
      .bind (quiet_fips e _) fun _ => .pure _
  have l := congrArg (mean · fun r => F r.2) ((q.all K).law w)
  simp only [lift_run, run_map, fx_map, mean_map, mean_const] at l
  exact l
end
theorem leak_zero {a1 a2 : ℝ} (keeps : G.Keeps a1 a2) (sp : G.Spares a1 a2 μ) (few : #G.C < G.T) (hP : 0 < G.P) (E : Event G)
    (𝒜 : Player G (Forgery G)) (τ₀ : ℕ) (A : Mat) (t : Vec 6 Fq) :
    worth (both (hintOr (G.machine a1 a2) (spoilt μ) 0)) (fun _ s => ind (Short μ s.2)) (toLeak E 𝒜 τ₀ A t)
      (fun _ => none, (G.machine a1 a2).first) = 0 := by
  obtain ⟨I, hI⟩ := keeping G few hP
  refine worth_aside _ (Short μ) (play (asks A τ₀ t) A .empty 𝒜 (reading (sim A (leaking A τ₀ t)) A (won E))) _ fun g => ?_
  rw [worth_play _ fun w => ind (Short μ w)]
  exact mean_zero fun rho _ => never_short keeps sp few hI rho
    (fun f m K w n => (reading_still _ E rho f K w fun w => ind (Short μ w)).trans (if_neg n)) _
theorem table_spare : ∀ e ∈ Rows.table, 25 * (51126272 * 2 ^ 26) * e.large + 100 * (73759 * 2 ^ 26 - 51126272) <
    (73759 * 2 ^ 26 - 51126272) * 4096 * ShortLived.Draw.norm2 e.y1 := by decide +kernel
theorem stays : Stays := by
  refine ⟨?_, fun N T U C D => ⟨?_, (rowsMargin.1 true N T U C D).2⟩⟩
  · intro G a1 a2 μ few hP keeps sp M Γ σ1 σ2 E 𝒜 τ
    have fs := not_not.1 (first_spare keeps sp)
    have room (A t) := roomy_of keeps.1 _ _ _ (leak_zero keeps sp few hP E 𝒜 τ A t)
    refine ⟨fun A t s hs => ?_, ?_⟩
    · have e := (law_state (M.watched Γ μ) (·.2) (toLeak E 𝒜 τ A t) (s, False) fun _ => none).trans (flag_zero _ _ s (hs ▸ room A t))
      refine (congrArg ENNReal.toReal (Eq.trans ?_ e)).trans ENNReal.toReal_zero
      congr 4; funext c s; cases c <;> rfl
    · rw [toKeyGrid, toKeyGrid, mlweG, mlwe_of _ _ _ win_onGrid, mlwe_of _ _ _ win_onGrid]
      have e : drawnAccepts M σ1 σ2 Γ (toLeak E 𝒜 τ) = drawnAccepts M σ1 σ2 (Γ.above μ) (toLeak E 𝒜 τ) := by
        funext A b
        refine mean_congr _ fun g _ => mean_congr _ fun ν _ => mean_congr _ fun j _ => (walked_above _ _ _ (room A _)).trans ?_
        simp only [Grid.above, M, if_pos fs]
      rw [e]
  · obtain ⟨-, -, -, -, w1, -⟩ := Rows.table_ok _ (Rows.entry_mem D)
    show (((Rows.entry D).large : ℕ) : ℝ) / (ShortLived.Draw.spread (Rows.entry D).y1 ^ 2 - 4) + 1 / 2 ^ 26 ≤
      1 / 25.28 ^ 2 - 1 / ShortLived.Draw.spread [1, 7] ^ 2
    rw [Rows.sq_piece.1]
    exact (Rows.spare w1 (by norm_num) (table_spare _ (Rows.entry_mem D)) (by norm_num)).trans_eq (by norm_num)
set_option exponentiation.threshold 600 in
/-- On a grid that serves, each key's term at `toKey` is at most that on the grid plus `2^-330`. -/
theorem serves_key_le {N T U : ℕ} {C : Finset (Fin N)} (few : #C < T) (h : N ≤ 128) {Γ : Grid} (ok : Γ.Serves) (E)
    (𝒜 : Player (Rows.setting true N T U C) _) (τ : ℕ) : |mlweG 25.2 5.6 (toKey 25.28 6 25.2 5.6 E 𝒜 τ)| ≤
      |mlweG 25.2 5.6 (toKeyGrid Γ 25.28 6 25.2 5.6 E 𝒜 τ)| + 1 / 2 ^ 330 := by
  rcases ok.2 with k | k
  · exact grid_key_le h k ok.1 E 𝒜 τ
  · rw [(stays.1 _ 25.28 6 _ few (show 0 < 640 by norm_num) (keeps N T U C) (stays.2 N T U C) Γ _ _ E 𝒜 τ).2]
    exact grid_key_le h (rowsMargin.2 Γ k) ok.1 E 𝒜 τ
end Flurry.OneTarget

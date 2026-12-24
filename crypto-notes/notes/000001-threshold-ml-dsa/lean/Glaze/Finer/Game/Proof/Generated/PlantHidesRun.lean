import Glaze.Finer.Game.Proof.Generated.PlantHidesTie
import Glaze.Finer.Game.Proof.Generated.PlantWrites
-- A copy of `Glaze.Game.Proof.Generated.PlantHidesRun` for cells of 11 bits and more signers.
/-! # Hidden seeds and keys: from single calls to the whole run -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Hiding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ} {σ α : Type} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ q : ℕ}
  {ω : Names Γ.ρ} {m u : Mach Γ R}
open Writing

/-! ## The same calls come in order -/
theorem agree_iff {p : Side Γ.ρ} {c : Core Γ.ρ} (h : Holds C (front ω) c p) (g : Good C R₀ c) {v i l s s'} {U : PieceSet Γ.ρ}
    (a : c.got (v, i) = some s) (b : c.got (v, l) = some s') (hi : i ∉ U.1) (hl : l ∉ U.1) :
    (p.got (v, l)).map (· U) = (p.got (v, i)).map (· U) ↔ (c.got (v, l)).map (· U) = (c.got (v, i)).map (· U) := by
  simp only [h.got, a, b, Option.map_some, Option.some.injEq, reseed]
  by_cases e : C ⊆ U.1
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (mt ((g.got v i s a).2.1 U).1 hi)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mt ((g.got v l s' b).2.1 U).1 hl)
    have := (g.mail v U i x e (((g.got v i s a).2.2.2 U e hi).symm.trans hx)).2.2 l y (((g.got v l s' b).2.2.2 U e hl).symm.trans hy)
    simp only [hx, hy, this, if_pos e, Option.map_some]
  · simp only [if_neg e, Option.map_id']
theorem allows_iff (h : Near C ω m u) (g : Good C R₀ (core u)) (y) : m.Allows C n Qr R₀ y ↔ u.Allows C n Qr R₀ y := by
  obtain ⟨p, rfl, -, h⟩ := h
  have got (v l) : p.got (v, l) = none ↔ u.got (v, l) = none := by rw [h.got]; exact Option.map_eq_none_iff
  have opened (v l) : p.opened v l = none ↔ u.opened v l = none := by
    rw [← Option.map_eq_none_iff (f := Prod.fst), h.opened]; exact Option.map_eq_none_iff
  rcases y with _ | _ | ⟨c, x⟩ | ⟨i, run, x⟩
  · rfl
  · rfl
  · cases x <;> rfl
  cases x with
  | digests v => exact and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => got v i
  | coin v =>
    refine and_congr_right fun hi => and_congr_right fun _ => and_congr (opened v i) ?_
    refine (and_congr_left fun _ => forall₂_congr fun l _ => not_congr (got v l)).trans (and_congr_right fun all => and_congr ?_ ?_)
    · refine forall₂_congr fun l hl => forall₃_congr fun U a b => ?_
      obtain ⟨s, e⟩ := Option.ne_none_iff_exists'.1 (all i hi)
      obtain ⟨s', e'⟩ := Option.ne_none_iff_exists'.1 (all l hl)
      exact agree_iff h g e e' a b
    · exact imp_congr_left (forall₃_congr fun l _ _ => not_congr (opened v l))
  | _ => rfl

/-! ## A stop stays -/
theorem answer_stop_two (h : m.stop) (X y) : Leaves (fun r => r.2.stop) (answer test C 2 X y m) := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact Stays.still h _ fun _ => rfl
  · exact Stays.read h _
  · exact Stays.still h _ fun _ => rfl
  cases x with
  | ora z => exact Stays.read h _
  | coin v =>
    rw [answer_coin test C le_rfl]
    intro c
    show Leaves _ ((c, ·) <$> numbering C 2 X v (Writing.tossed m i run v c))
    unfold numbering; split <;> exact h
  | commit t salt A =>
    exact leaves_bind (Stays.read h _) fun r a => leaves_bind (Stays.read a _) fun r' b =>
      Stays.byCode (by exact Or.inl b) 2 i run (t.step 1) (.commit t salt A)
  | «open» t => exact fun _ => h
  | sign x => exact Stays.byCode h 2 i run _ (.sign x)
  | check l x => exact Stays.byCode h 2 i run _ (.check l x)
  | toss => exact Stays.byCode h 2 i run _ .toss
  | deal v => exact Stays.byCode h 2 i run _ (.deal v)
  | digests v => exact Stays.byCode h 2 i run _ (.digests v)
  | test x => exact Stays.byCode h 2 i run _ (.test x)
  | load x => exact Stays.byCode h 2 i run _ (.load x)
  | session x y => exact Stays.byCode h 2 i run _ (.session x y)
theorem after_stop (y : Inner Γ) (a : y.Ans) (s : m.stop) : (m.after y a).stop := by
  rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact s
  cases x with
  | digests => simp only [Mach.after]; split <;> exact s
  | test => simp only [Mach.after]; split <;> exact s
  | session => cases a <;> exact s
  | _ => exact s
theorem machine_stop_two (X y) (m : Mach Γ R) (h : m.stop ∨ ¬ m.Allows C n Qr R₀ y) :
    Leaves (fun r => r.2.stop) (machine test C n Qr R₀ 2 X y m) := by
  have before : ((m.halt (¬ m.Allows C n Qr R₀ y)).before C y).stop := by
    rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact h
    cases x <;> exact h
  exact leaves_map (answer_stop_two before X y) fun r s => after_stop y r.1 s
theorem run_stop_two (X) (D : Prog (Inner Γ) Inner.Ans α) (m : Mach Γ R) (h : m.stop) :
    Leaves (fun r => r.2.stop) (D.serve (machine test C n Qr R₀ 2 X) m) :=
  leaves_mono (leaves_serve (I := fun m : Mach Γ R => m.stop) (fun y m s => machine_stop_two X y m (.inl s))
    (leaves_all (P := fun _ => True) _ fun _ => trivial) h) fun _ r => r.2

/-! ## The rows -/
theorem fit (row : Γ.ρ ∈ rows) (lt : Γ.ρ.T < Γ.ρ.N) (few : #C < Γ.ρ.T) : Fit C := by
  refine ⟨Seeding.lacks row (by omega), fun a ha b hb => ?_⟩
  have two : #({a, b} : Finset (Party Γ.ρ)) ≤ 2 := card_le_two
  obtain ⟨U, x, y, z⟩ := exists_subsuperset_card_eq (n := Γ.ρ.T - 1) (s := C) (t := ({a, b} : Finset (Party Γ.ρ))ᶜ)
    (subset_compl_iff_disjoint_right.2 (by simp [ha, hb])) (by omega) (by rw [card_compl, Fintype.card_fin]; omega)
  exact ⟨⟨U, z⟩, x, subset_compl_iff_disjoint_right.1 y⟩

/-! ## The run -/
/-- A test of the end that reads no table and no seed. -/
structure Final (φ : (α × Mach Γ R) × σ → ℝ≥0∞) : Prop where
  one : ∀ r, φ r ≤ 1
  stop : ∀ r, r.1.2.stop → φ r = 0
  lower : ∀ a u p h, φ ((a, lower u p), h) = φ ((a, u), h)
theorem run_le (step : ∀ y, Step test C n Qr R₀ y) (H : Host Γ σ) (X : Fin R → Full Γ) {φ : (α × Mach Γ R) × σ → ℝ≥0∞} (f : Final φ)
    (D : Prog (Inner Γ) Inner.Ans α) (paid : Hybrid.Paid cost D q) (h : σ) {ν} (g : Good C R₀ (core u)) (flat : Flat ν (act C (core u))) :
    mean ν (fun ω => best C ω u fun m => mean (lawWith H (D.serve (machine test C n Qr R₀ 2 X) m) h) φ) ≤
      mean (lawWith H (D.serve (machine test C n Qr R₀ 3 X) u) h) φ + left C R₀ q u := by
  induction D using Prog.induction_do generalizing q u h ν with
  | hp a =>
    simp only [serve_pure, mean_lawWith_pure]
    exact mean_le _ fun ω _ => le_trans (best_le fun m ⟨p, e, _⟩ => (e ▸ f.lower a u p h).le) le_self_add
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, _root_.bind_map_left, mean_lawWith_sample_seq]
    refine (mean_mono _ fun ω _ => best_le (e := mean l fun b => best C ω u fun m =>
      mean (lawWith H ((k b).serve (machine test C n Qr R₀ 2 X) m) h) φ) fun m near => mean_mono _ fun b _ => le_best near _).trans ?_
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun b hb => ih b (paid b hb) h g flat
  | hc y k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    have zero (r : (y.Ans × Mach Γ R) × σ) (s : r.1.2.stop) : mean (lawWith H ((k r.1.1).serve (machine test C n Qr R₀ 2 X) r.1.2) r.2) φ = 0 :=
      le_zero_iff.1 (mean_le _ fun z hz => (f.stop z (lawWith_leaves (run_stop_two X _ _ s) _ z hz)).le)
    by_cases a : u.Allows C n Qr R₀ y
    · have := step y R σ H X (q - cost y) (fun r => mean (lawWith H ((k r.1.1).serve (machine test C n Qr R₀ 2 X) r.1.2) r.2) φ) (fun r => mean (lawWith H ((k r.1.1).serve (machine test C n Qr R₀ 3 X) r.1.2) r.2) φ)
        ⟨fun _ _ => mean_le_one _ f.one, fun b u h ν _ g flat => ih b (paid.2 b) h g flat⟩ zero u h ν a g flat
      rw [Nat.sub_add_cancel paid.1] at this
      rw [machine_of test a]
      refine le_trans (mean_mono _ fun ω _ => best_le fun m near => ?_) this
      rw [machine_of test ((allows_iff near g y).2 a)]
      exact le_best near fun m => mean (lawWith H (go test C 2 X y m) h) fun r =>
        mean (lawWith H ((k r.1.1).serve (machine test C n Qr R₀ 2 X) r.1.2) r.2) φ
    · refine (mean_le _ fun ω _ => best_le fun m near => mean_le _ fun r hr => (zero r ?_).le).trans zero_le
      exact lawWith_leaves (machine_stop_two X y m (.inr (mt (allows_iff near g y).1 a))) _ r hr
theorem final : Final (ending (R := R) C) := ⟨Writing.final.one, Writing.final.stop, fun _ _ _ _ => rfl⟩
theorem act_start : act C (core ({} : Mach Γ R)) = ∅ := Set.eq_empty_of_forall_notMem fun ⟨_, s⟩ h => by
  rcases s with U | G
  · exact h.2.elim fun _ e => e.2 rfl
  · exact h rfl
theorem good_start : Good C R₀ (core ({} : Mach Γ R)) :=
  ⟨fun _ => ⟨Nat.zero_le _, by simp [core]⟩, nofun, nofun, nofun, fun _ _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ _ h => (h rfl).elim,
    fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim, fun _ _ _ h => (h rfl).elim⟩
theorem near_start : Near C ω ({} : Mach Γ R) {} := by
  refine ⟨(core ({} : Mach Γ R)).toSide, rfl, ⟨fun _ _ => rfl, fun _ _ _ h => ?_, fun _ _ _ _ => rfl, fun z a o => ?_⟩,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, nofun⟩
  · simp [act_start] at h
  · cases z <;> simp [Owes, core] at o
theorem left_start : left C R₀ q ({} : Mach Γ R) = q * R₀ * (2 ^ 256)⁻¹ := by
  rw [left, show asked C (core ({} : Mach Γ R)) = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨_, e, _⟩ => e rfl, pot_empty]
theorem hides_of (h : ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) n Qr R₀, Fit C → ∀ y, Step test C n Qr R₀ y) : Hides := by
  intro Γ test C n Qr R R₀ D Q row lt few paid
  rw [chance_eq, chance_eq]
  have e : (Q * R₀ * (2 ^ 256)⁻¹ : ℝ≥0∞).toReal ≤ (4 * Γ.ρ.N + 2) * R₀ * Q / 2 ^ 256 + Q ^ 2 / 2 ^ 512 := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← div_eq_mul_inv, mul_comm (Q : ℝ), mul_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) Γ.ρ.N])) (by positivity)
  refine le_trans ?_ (add_le_add_right e _)
  refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ final.one) (by finiteness) ?_
  rw [← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun X _ => ?_
  have := run_le (h Γ test C n Qr R₀ (fit row lt few)) (world₃ Γ).env.answer X (final (C := C)) D paid s (ν := PMF.pure 0) good_start
    (act_start ▸ nofun)
  rw [mean_pure, left_start] at this
  exact (le_best near_start _).trans this

end Glaze.Game.Generated.Plant.Hiding

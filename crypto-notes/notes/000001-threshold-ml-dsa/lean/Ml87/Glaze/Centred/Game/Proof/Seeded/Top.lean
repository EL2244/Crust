import Ml87.Glaze.Centred.Game.Proof.Seeded.Deal
import Ml87.Glaze.Centred.Game.Proof.Seeded.Hidden
import Ml87.Glaze.Common.Tools.Given
-- A copy of `Glaze.Centred.Game.Proof.Seeded.Top` at the constants of ML-DSA-87.
/-! # The dealer's loop, and the claims on seeds -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop JointTest Classical Function
open Finset hiding image
open scoped ENNReal
namespace Seeding
variable {ρ : Row} {Γ : Setting} {oneKey : Bool} {C : Finset (Party Γ.ρ)} {q : ℕ}

theorem calls_every {ι β : Type} [Fintype ι] {f : ι → Code₄ ρ β} {k : ℕ} (h : ∀ i, (f i).Calls (fun _ => true) k) :
    (every f).Calls (fun _ => true) (Fintype.card ι * k) := .map (.each fun _ => h _)
theorem calls_dealing : (dealing ρ oneKey).Calls (fun _ => true) (2 ^ (ρ.N + 2)) := by
  have one (z : Ora₄ ρ) : (ora₄ z).Calls (fun _ => true) 1 := .call_one z
  have sets : Fintype.card (Finset (Party ρ)) = 2 ^ ρ.N := by simp
  have pieces : Fintype.card (PieceSet ρ) ≤ 2 ^ ρ.N := sets ▸ Fintype.card_subtype_le _
  have pos : 1 ≤ 2 ^ ρ.N := Nat.one_le_two_pow
  refine .sample_bind fun m => .bind_le (b := 2 ^ ρ.N + 2 ^ ρ.N * 2) (one _) (fun x => .ite (.mono (.map (one _)) (by omega)) ?_) (by
    rw [pow_add]; omega)
  refine .bind_le (calls_every fun U => one _) (fun s => .bind (b := 0) (calls_every (k := 2) fun G => .ite (.pure ..)
    (.ite (.mono (.map (one _)) one_le_two) (.bind (one _) fun _ => .map (one _)))) fun _ => .pure ..) (by rw [sets]; omega)

/-- What the set-up gives over an ideal dealer. -/
abbrev Begin (Γ : Setting) := (types Γ).Pub × (Party Γ.ρ → (scheme₃ Γ).State) × Ideal Γ
def begin (d : Deal Γ.ρ) (a : Rho × Mat) (K : Party Γ.ρ → Party Γ.ρ → B32) : Begin Γ :=
  let k : Public := (a, image a.2 d.secret)
  ((k, d.estimate ∅), fun i => ((dealt k d K i, fun _ => none), 0, fun _ => none), {})
/-- A chance of winning after the set-up. It reads `q` points of the table, and the seeds of `C` alone. -/
structure Later (C : Finset (Party Γ.ρ)) (q : ℕ) (F : Begin Γ → (Party Γ.ρ → SeedList Γ.ρ) → Tab (Ora₄.Ans (ρ := Γ.ρ)) → ℝ≥0∞) : Prop where
  blind : ∀ x s, Blind (2 ^ 256)⁻¹ q (F x s)
  sees : ∀ x s s', (∀ i ∈ C, s i = s' i) → F x s = F x s'
variable (F : Begin Γ → (Party Γ.ρ → SeedList Γ.ρ) → Tab (Ora₄.Ans (ρ := Γ.ρ)) → ℝ≥0∞)
/-- The chance after the loop has ended with `r`. -/
def ending (oneKey : Bool) (r : Option (Deal Γ.ρ × Expanded Γ.ρ)) (T : Tab (Ora₄.Ans (ρ := Γ.ρ))) : ℝ≥0∞ :=
  let x := r.getD (⟨0, 0⟩, 0)
  mean (ro Ora₄.law (.matrix x.2.2.2.1) T) fun y => F (begin x.1 (x.2.2.2.1, y.1) x.2.2.2.2) (handed oneKey x.2.1) y.2
/-- The chance with `D` deals to go. -/
def looping (oneKey : Bool) (D : ℕ) (T : Tab (Ora₄.Ans (ρ := Γ.ρ))) : ℝ≥0∞ :=
  mean (lawWith (ro Ora₄.law) (firstSome ((fun r => if Γ.Δ.pass r.1 then some r else none) <$> dealing Γ.ρ oneKey) D) T) fun r =>
    ending F oneKey r.1 r.2
/-- The chance beside the reduction, for the deal `d`. -/
def made (oneKey : Bool) (C : Finset (Party Γ.ρ)) (d : Deal Γ.ρ) : ℝ≥0∞ :=
  mean (Common.unif (Rest Γ.ρ)) fun r => mean (Common.unif Mat) fun A => mean (Common.unif (Names Γ.ρ)) fun a =>
    F (begin d (r.1, A) r.2) (handed oneKey a.2.1) (written oneKey C (r.1, A) (fun i => if i ∈ C then d.heldBy i else ⟨0, 0⟩) a.2.1 a.2.2.2)
variable {F} (h : Later C q F)
include h
theorem blind_ending (r) : Blind (2 ^ 256)⁻¹ (q + 1) (ending F oneKey r) :=
  let x := r.getD (⟨0, 0⟩, 0)
  Blind.read (ν := Ora₄.law) (.matrix x.2.2.2.1) fun A : Mat => h.blind (begin x.1 (x.2.2.2.1, A) x.2.2.2.2) (handed oneKey x.2.1)
theorem blind_looping (D : ℕ) : Blind (2 ^ 256)⁻¹ (D * 2 ^ (Γ.ρ.N + 2) + (q + 1)) (looping F oneKey D) :=
  .run (Prog.Calls.firstSome (.map calls_dealing) D).law (blind_ending h)
theorem passed (l : Lacks C) (d : Deal Γ.ρ) : mean (Common.unif (Rest Γ.ρ)) (fun r => mean (Common.unif (Names Γ.ρ)) fun a =>
    ending F oneKey (some (d, a.2.1, a.2.2.1, r)) (table oneKey d r a)) ≤ made F oneKey C d + q * (2 ^ 256)⁻¹ := by
  rw [made, ← mean_add_const]
  refine mean_mono _ fun r _ => ?_
  have e (a : Names Γ.ρ) : ending F oneKey (some (d, a.2.1, a.2.2.1, r)) (table oneKey d r a) = mean (Common.unif Mat) fun A =>
      F (begin d (r.1, A) r.2) (handed oneKey a.2.1) (update (table oneKey d r a) (.matrix r.1) (some A)) := by
    rw [ending, ro_none _ rfl, mean_map]; rfl
  simp only [e]
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun A _ => ?_
  rw [mean_mix C, ← mean_add_const]
  refine mean_mono _ fun a _ => ?_
  simp only [h.sees _ _ _ fun i m => handed_mix m a _]
  exact (h.blind ..).near _ _ _ _ (fun _ _ => not_not.1) (near l A (fun i m => if_pos m) a)
theorem failed (l : Lacks (∅ : Finset (Party Γ.ρ))) (D : ℕ) (d : Deal Γ.ρ) (r : Rest Γ.ρ) :
    mean (Common.unif (Names Γ.ρ)) (fun a => looping F oneKey D (table oneKey d r a)) ≤
      looping F oneKey D (fun _ => none) + (D * 2 ^ (Γ.ρ.N + 2) + (q + 1) : ℕ) * (2 ^ 256)⁻¹ := by
  rw [mean_mix ∅]
  exact mean_le _ fun a _ => (blind_looping h D).near _ _ _ _ (fun _ _ => not_not.1) fun z => hit l a (by cases z <;> simp [Hidden])
/-- The loop, where one deal passes with the chance `p = 1/R`. -/
theorem loop_le (l : Lacks C) (l' : Lacks (∅ : Finset (Party Γ.ρ))) {R : ℝ≥0∞} (rate : (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d} * R = 1)
    (D₀ D : ℕ) (le : D ≤ D₀) : looping F oneKey D (fun _ => none) ≤ mean (given (deal Γ.ρ) Γ.Δ.pass) (made F oneKey C) +
      (R * (q + D₀ * 2 ^ (Γ.ρ.N + 2) : ℕ) * (2 ^ 256)⁻¹ + (deal Γ.ρ).toOuterMeasure {d | ¬ Γ.Δ.pass d} ^ D) := by
  induction D with
  | zero => exact ((blind_looping h 0).one _).trans (by rw [pow_zero, ← add_assoc]; exact le_add_self)
  | succ D ih =>
    set G := mean (given (deal Γ.ρ) Γ.Δ.pass) (made F oneKey C) with hG
    set p := (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d} with hp
    set p' := (deal Γ.ρ).toOuterMeasure {d | ¬ Γ.Δ.pass d} with hp'
    set e : ℝ≥0∞ := (q + D₀ * 2 ^ (Γ.ρ.N + 2) : ℕ) * (2 ^ 256)⁻¹ with he
    have sum : p + p' = 1 := by rw [hp, hp', ← mean_ind, ← mean_ind, mean_ind_add_not]
    have pos : 1 ≤ 2 ^ (Γ.ρ.N + 2) := Nat.one_le_two_pow
    have e₁ : (q : ℝ≥0∞) * (2 ^ 256)⁻¹ ≤ e := by rw [he]; gcongr; omega
    have e₂ : ((D * 2 ^ (Γ.ρ.N + 2) + (q + 1) : ℕ) : ℝ≥0∞) * (2 ^ 256)⁻¹ ≤ e := by
      have := Nat.mul_le_mul le (le_refl (2 ^ (Γ.ρ.N + 2)))
      rw [Nat.succ_mul] at this
      exact mul_le_mul_left (Nat.cast_le.2 (by omega)) _
    have step : looping F oneKey (D + 1) (fun _ => none) ≤ mean (deal Γ.ρ) fun d =>
        (if Γ.Δ.pass d then made F oneKey C d else 0) + e + ind (¬ Γ.Δ.pass d) * (G + (R * e + p' ^ D)) := by
      rw [looping, firstSome_succ, mean_lawWith_seq, mean_lawWith_map, mean_dealing]
      refine mean_mono _ fun d _ => ?_
      by_cases c : Γ.Δ.pass d
      · simp only [if_pos c, Option.elim_some, mean_lawWith_pure]
        exact ((passed h l d).trans (by gcongr)).trans le_self_add
      · simp only [if_neg c, Option.elim_none, ind_pos c, one_mul, zero_add]
        refine mean_le _ fun r _ => (failed h l' D d r).trans ?_
        rw [add_comm e, ← mul_assoc]
        exact add_le_add (ih (Nat.le_of_succ_le le)) e₂
    refine step.trans (le_of_eq ?_)
    rw [mean_add, mean_add_const, ← mul_mean_given, mean_mul_const, mean_ind, ← hG, ← hp, ← hp', mul_assoc R, ← he]
    calc p * G + e + p' * (G + (R * e + p' ^ D)) = (p + p') * G + ((p * R) * e + p' * (R * e) + p' ^ (D + 1)) := by rw [rate]; ring
      _ = (p + p') * G + ((p + p') * (R * e) + p' ^ (D + 1)) := by ring
      _ = _ := by rw [sum, one_mul, one_mul]

omit h
variable {D : ℕ} (M : Model (scheme₃ Γ)) (E : Env (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) (Hashes₃ Γ))
  (A : Adversary (scheme₄ Γ oneKey D) (Forgery (types Γ)))
/-- The chance of a forgery after the set-up. -/
def winning (C : Finset (Party Γ.ρ)) := after M Ora₄.law E C (M.unapproved 0) A
theorem later (c : ∀ x, Law.Calls Move.isOracle (A x) q) : Later C q (winning M E A C) :=
  ⟨blind_after _ _ _ _ _ c, fun x s s' e => by
    funext T; simp only [winning, after]
    rw [show (fun i => if i ∈ C then some (x.2.1 i, s i) else none) = fun i => if i ∈ C then some (x.2.1 i, s' i) else none from
      funext fun i => by split; exacts [by rw [e i ‹_›], rfl]]⟩
theorem real_eq : E.law (aside Ora₄.law ((sameModel M).game C ((sameModel M).unapproved 0) A)) True =
    looping (winning M E A C) oneKey D fun _ => none := by
  refine (game_eq ..).trans ?_
  simp only [setup₄, mean_lawWith_seq, mean_lawWith_pure, ora₄, lawWith_call]; rfl
theorem ideal_eq : E.law (M.game C (M.unapproved 0) (unseeded C A)) True =
    mean (given (deal Γ.ρ) Γ.Δ.pass) (made (winning M E A C) oneKey C) := by
  have draw {β : Type} (l : PMF β) (f) : E.law (sample l >>= f) True = mean l fun b => E.law (f b) True := by
    rw [Env.law_sample_seq, PMF.bind_apply, mean]
  have run (d : Deal Γ.ρ) (a : Rho × Mat) (K) : E.law (do
      let x := begin d a K
      let r ← (unseeded C A (x.1, fun i => if i ∈ C then some (x.2.1 i) else none)).serve M.answer ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩
      M.unapproved 0 r.1 r.2) True = mean (Common.unif (Names Γ.ρ)) fun b => winning M E A C (begin d a K)
        (handed oneKey b.2.1) (written oneKey C a (fun i => if i ∈ C then d.heldBy i else ⟨0, 0⟩) b.2.1 b.2.2.2) := by
    simp only [mean_unif_prod, mean_const, unseeded, serve_seq, serve_sample, serve_map, _root_.bind_map_left, LawfulMonad.bind_assoc,
      draw, winning, after]
    refine congrArg _ (funext fun s => congrArg _ (funext fun κ => ?_))
    rw [show (fun i => (if i ∈ C then some ((begin d a K).2.1 i) else none).map (·, handed oneKey s i)) =
        fun i => if i ∈ C then some ((begin d a K).2.1 i, handed oneKey s i) else none from funext fun i => by split <;> rfl,
      show (fun i => (if i ∈ C then some ((begin d a K).2.1 i) else none).elim (⟨0, 0⟩ : Deal Γ.ρ) (·.1.1.2.2.key)) =
        fun i => if i ∈ C then d.heldBy i else ⟨0, 0⟩ from funext fun i => by split <;> rfl]
    rfl
  simp only [Model.game, Model.play, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, draw]
  rw [mean_comm]
  refine congrArg _ (funext fun d => ?_)
  rw [made, mean_unif_prod, mean_unif_prod]
  exact congrArg _ (funext fun rho => (mean_comm ..).trans (congrArg _ (funext fun K => congrArg _ (funext fun A' => run d (rho, A') K))))

theorem seeds : Seeds := by
  intro Γ oneKey D C n Qr A row sound few c
  refine ⟨?_, fun x => ?_⟩
  · have fin {E : Set (Deal Γ.ρ)} : (deal Γ.ρ).toOuterMeasure E ≠ ⊤ := (mean_ind ..).symm.trans_ne (mean_ind_ne_top _ (· ∈ E))
    have fin' := fin (E := {d | ¬ Γ.Δ.pass d})
    have rate := sound.rate
    have l := later (C := C) (model₃ Γ n.Qa n.Qs Qr) (world₃ Γ).env A fun x => (c x).1
    have pos : 0 < n.R := by
      by_contra z
      nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d})) (neg_nonneg.2 (not_lt.1 z))]
    have rest : ((deal Γ.ρ).toOuterMeasure {d | ¬ Γ.Δ.pass d}).toReal = 1 - 1 / n.R := by
      rw [eq_div_of_mul_eq pos.ne' rate |>.symm]; exact toReal_event_compl _ {d | Γ.Δ.pass d}
    have := loop_le l (lacks row (by omega)) (lacks row (by simp)) (R := .ofReal n.R) (oneKey := oneKey) (by
      rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, rate, ENNReal.ofReal_one]) D D le_rfl
    replace this := (real_eq ..).trans_le (this.trans_eq (congrArg (· + _) (ideal_eq ..).symm))
    refine (toReal_le_add (PMF.apply_ne_top _ _) (by finiteness) this).trans (le_of_eq (congrArg _ ?_))
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow, rest, seedLoss]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal pos.le, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, div_eq_mul_inv]
    push_cast; rfl
  · have map {o m} {p : Prog (Move (scheme₃ Γ)) Move.Reply (Forgery (types Γ) × Tab (Ora₄.Ans (ρ := Γ.ρ)))} (h : Law.Calls o p m) :
        Law.Calls o (Prod.fst <$> p) m := calls_add (m := 0) h fun _ => trivial
    exact ⟨fun _ _ _ _ => map (calls_passing _ (fun _ => id) (fun _ _ _ => id) (fun _ _ => id) (c _).1 _),
      fun _ _ _ _ => map (calls_passing _ (fun _ => id) (fun _ _ _ => id) (fun _ _ => id) (c _).2 _)⟩
theorem seededToKeyOnly_of (h : WholeToKeyOnly) : SeededToKeyOnly := by
  intro Γ oneKey D C n Qr U j A fit tame sub c
  have few : #C < Γ.ρ.T := by
    have := card_le_card sub
    have : ∀ ρ ∈ rows, 0 < ρ.T := by decide +kernel
    have := this _ fit.row
    have := U.2; omega
  obtain ⟨a, b⟩ := seeds Γ oneKey D C n Qr A fit.row fit.dealer few c
  have := h Γ C n Qr U j _ fit tame sub b
  dsimp only at this ⊢
  linarith

end Seeding
end Glaze.Game

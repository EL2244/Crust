import Ml87.Glaze.Common.Hops.Proof.ExpandA.Exact
import Ml87.Glaze.Groups.Proof.Seeds.Loop
/-! # Seeds, for each scheme that starts from the dealt key -/
noncomputable section
namespace Glaze.Game.Joined.Groups.Sown
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop JointTest Classical Function Seeding
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {B : Begins 𝒮} {D q : ℕ} {C : Finset (Party Γ.ρ)}

variable (M : Model 𝒮) (E : Env O RO) (A : Adversary (B.seeded D) (Forgery (types Γ)))
/-- The chance of a forgery after the set-up. -/
def winning (C : Finset (Party Γ.ρ)) : Chance Γ.ρ := fun d a K s T => let k : Public := (a, image a.2 d.secret)
  mean B.first fun z => Seeding.after M Ora₄.law E C (M.unapproved 0) A ((k, 0), fun i => B.load (dealt k d K i), z) s T
theorem later (c : ∀ x, Law.Calls Move.isOracle (A x) q) : Later C q (winning M E A C) :=
  ⟨fun _ _ _ _ => Blind.draw B.first fun _ _ => blind_after _ _ _ _ _ c _ _, fun d a K s s' e => by
    funext T; simp only [winning, Seeding.after]
    rw [show (fun i => if i ∈ C then some (B.load (dealt (a, image a.2 d.secret) d K i), s i) else none) =
      fun i => if i ∈ C then some (B.load (dealt (a, image a.2 d.secret) d K i), s' i) else none from funext fun i => by split; exacts [by rw [e i ‹_›], rfl]]⟩
theorem real_eq : E.law (aside Ora₄.law ((sameModel M).game C ((sameModel M).unapproved 0) A)) True =
    looping (winning M E A C) Γ.Δ.pass D fun _ => none := by
  refine (game_eq ..).trans ?_
  simp only [Begins.dealer, mean_lawWith_seq, mean_lawWith_pure, ora, lawWith_call, lawWith_sample, mean_map]; rfl
theorem ideal_eq : E.law (M.game C (M.unapproved 0) (unseeded C A)) True =
    mean (given (deal Γ.ρ) Γ.Δ.pass) (made (winning M E A C) C) := by
  have draw {β : Type} (l : PMF β) (f) : E.law (sample l >>= f) True = mean l fun b => E.law (f b) True := by
    rw [Env.law_sample_seq, PMF.bind_apply, mean]
  have run (d : Deal Γ.ρ) (a : Rho × Mat) (K) : mean B.first (fun z => E.law (do
      let k : Public := (a, image a.2 d.secret)
      let r ← (unseeded C A ((k, (0 : Pair)), fun i => if i ∈ C then some (B.load (dealt k d K i)) else none)).serve M.answer
        ⟨⟨(k, (0 : Pair)), C.toList.map .corrupt⟩, fun i => B.load (dealt k d K i), z⟩
      M.unapproved 0 r.1 r.2) True) = mean (Common.unif (Names Γ.ρ)) fun b => winning M E A C d a K
        (handed b.2.1) (written C a (fun i => if i ∈ C then d.heldBy i else ⟨0, 0, 0⟩) b.2.1 b.2.2.2) := by
    simp only [mean_unif_prod, mean_const, unseeded, serve_seq, serve_sample, serve_map, _root_.bind_map_left, LawfulMonad.bind_assoc,
      draw, winning, Seeding.after]
    refine (mean_comm ..).trans (congrArg _ (funext fun s => (mean_comm ..).trans (congrArg _ (funext fun κ => congrArg _ (funext fun z => ?_)))))
    generalize hk : ((a, image a.2 d.secret) : Public) = k
    rw [show (fun i => (if i ∈ C then some (B.load (dealt k d K i)) else none).map (·, handed s i)) =
        fun i => if i ∈ C then some (B.load (dealt k d K i), handed s i) else none from funext fun i => by split <;> rfl,
      show (fun i => (if i ∈ C then some (B.load (dealt k d K i)) else none).elim (⟨0, 0, 0⟩ : Deal Γ.ρ) B.key) =
        fun i => if i ∈ C then d.heldBy i else ⟨0, 0, 0⟩ from funext fun i => by split; exacts [B.loads _, rfl]]
  simp only [Model.game, Model.play, B.setup, Joined.dealing, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, draw]
  rw [mean_comm]
  refine congrArg _ (funext fun d => ?_)
  rw [made, mean_unif_prod, mean_unif_prod]
  exact congrArg _ (funext fun rho => (mean_comm ..).trans (congrArg _ (funext fun K => congrArg _ (funext fun A' => run d (rho, A') K))))
omit M E A in
theorem _root_.Glaze.Game.Joined.seeds : Seeds := by
  intro Γ O RO 𝒮 B D M E C n A row sound few c
  refine ⟨?_, fun x => ?_⟩
  · have fin {E : Set (Deal Γ.ρ)} : (deal Γ.ρ).toOuterMeasure E ≠ ⊤ := (mean_ind ..).symm.trans_ne (mean_ind_ne_top _ (· ∈ E))
    have fin' := fin (E := {d | ¬ Γ.Δ.pass d})
    have rate := sound.rate
    have l := later (C := C) M E A fun x => (c x).1
    have pos : 0 < n.R := by
      by_contra z
      nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d})) (neg_nonneg.2 (not_lt.1 z))]
    have rest : ((deal Γ.ρ).toOuterMeasure {d | ¬ Γ.Δ.pass d}).toReal = 1 - 1 / n.R := by
      rw [eq_div_of_mul_eq pos.ne' rate |>.symm]; exact toReal_event_compl _ {d | Γ.Δ.pass d}
    have k := keys_class row
    have := loop_le row l (lacks k few) (lacks k k.sizes.1) (R := .ofReal n.R) (by
      rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, rate, ENNReal.ofReal_one]) D D le_rfl
    replace this := (real_eq ..).trans_le (this.trans_eq (congrArg (· + _) (ideal_eq ..).symm))
    refine (toReal_le_add (PMF.apply_ne_top _ _) (by finiteness) this).trans (le_of_eq (congrArg _ ?_))
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow, rest, seedLoss]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal pos.le, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, div_eq_mul_inv]
    push_cast; rfl
  · have map {o m} {p : Prog (Move 𝒮) Move.Reply (Forgery (types Γ) × Tab (Ora₄.Ans (ρ := Γ.ρ)))} (h : Law.Calls o p m) :
        Law.Calls o (Prod.fst <$> p) m := calls_add (m := 0) h fun _ => trivial
    exact ⟨fun _ _ _ _ => map (calls_passing _ (fun _ => id) (fun _ _ _ => id) (fun _ _ => id) (c _).1 _),
      fun _ _ _ _ => map (calls_passing _ (fun _ => id) (fun _ _ _ => id) (fun _ _ => id) (c _).2 _)⟩

end Glaze.Game.Joined.Groups.Sown

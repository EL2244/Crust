import Ml87.Glaze.Game.Statement.Streams
import Ml87.Glaze.Game.Fixed.Series
import Ml87.Glaze.Game.Closed.Code
-- A copy of `Glaze.Game.Proof.Streams.Join` at the constants of ML-DSA-87.
/-! # Streams beside the dealer's seeds, and the join of all parts -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop JointTest Classical Function Seeding OnEngine
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {oneKey : Bool} {d q : ℕ} {C : Finset (Party Γ.ρ)}
  (M : Model (scheme N)) (E : Env ((Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ) (Hashes₅ N))
  (A : Adversary (reseeded (scheme N) (All.dealer P.draws oneKey d)) (Forgery (types Γ)))

/-- The chance of a forgery after the set-up. -/
def winning (C : Finset (Party Γ.ρ)) (x : Begin Γ) :=
  Seeding.after M Ora₄.law E C (M.unapproved 0) A (x.1, fun i => (x.2.1 i, {}), x.2.2)
theorem later (c : ∀ x, Law.Calls Move.isOracle (A x) q) : Seeding.Later C q (winning M E A C) :=
  ⟨fun _ => blind_after _ _ _ _ _ c _, fun x s s' e => by
    funext T; simp only [winning, Seeding.after]
    rw [show (fun i => if i ∈ C then some ((x.2.1 i, ({} : P.draws.Store)), s i) else none) =
        fun i => if i ∈ C then some ((x.2.1 i, {}), s' i) else none from funext fun i => by split; exacts [by rw [e i ‹_›], rfl]]⟩
theorem real_eq : E.law (aside Ora₄.law ((sameModel M).game C ((sameModel M).unapproved 0) A)) True =
    looping (winning M E A C) oneKey d fun _ => none := by
  refine (game_eq ..).trans ?_
  simp only [All.dealer, mean_lawWith_map, setup₄, mean_lawWith_seq, mean_lawWith_pure, ora₄, lawWith_call]; rfl
theorem ideal_eq : E.law (M.game C (M.unapproved 0) (unseeded C A)) True =
    mean (given (deal Γ.ρ) Γ.Δ.pass) (made (winning M E A C) oneKey C) := by
  have draw {β : Type} (l : PMF β) (f) : E.law (sample l >>= f) True = mean l fun b => E.law (f b) True := by
    rw [Env.law_sample_seq, PMF.bind_apply, mean]
  have run (d : Deal Γ.ρ) (a : Rho × Mat) (K) : E.law (do
      let x := begin d a K
      let r ← (unseeded C A (x.1, fun i => if i ∈ C then some (x.2.1 i, {}) else none)).serve M.answer
        ⟨⟨x.1, C.toList.map .corrupt⟩, fun i => (x.2.1 i, {}), x.2.2⟩
      M.unapproved 0 r.1 r.2) True = mean (Common.unif (Names Γ.ρ)) fun b => winning M E A C (begin d a K)
        (handed oneKey b.2.1) (written oneKey C a (fun i => if i ∈ C then d.heldBy i else ⟨0, 0⟩) b.2.1 b.2.2.2) := by
    simp only [mean_unif_prod, mean_const, unseeded, serve_seq, serve_sample, serve_map, _root_.bind_map_left, LawfulMonad.bind_assoc,
      draw, winning, Seeding.after]
    refine congrArg _ (funext fun s => congrArg _ (funext fun κ => ?_))
    rw [show (fun i => (if i ∈ C then some ((begin d a K).2.1 i, ({} : P.draws.Store)) else none).map (·, handed oneKey s i)) =
        fun i => if i ∈ C then some (((begin d a K).2.1 i, {}), handed oneKey s i) else none from funext fun i => by split <;> rfl,
      show (fun i => (if i ∈ C then some ((begin d a K).2.1 i, ({} : P.draws.Store)) else none).elim (⟨0, 0⟩ : Deal Γ.ρ) (·.1.1.1.2.2.key)) =
        fun i => if i ∈ C then d.heldBy i else ⟨0, 0⟩ from funext fun i => by split <;> rfl]
    rfl
  simp only [Model.game, Model.play, onOracles, Common.via_bind, via_sample, Common.via_pure, _root_.map_bind, map_pure, LawfulMonad.bind_assoc,
    LawfulMonad.pure_bind, draw]
  rw [mean_comm]
  refine congrArg _ (funext fun d => ?_)
  rw [made, mean_unif_prod, mean_unif_prod]
  exact congrArg _ (funext fun rho => (mean_comm ..).trans (congrArg _ (funext fun K => congrArg _ (funext fun A' => run d (rho, A') K))))
omit M E A in
/-- The dealer's seeds cost only their guesses, also over streams. -/
theorem seeds (n : Numbers) (Qr : ℕ) (A : Adversary (protocol N oneKey d).scheme (Forgery (types Γ))) (row : Γ.ρ ∈ rows)
    (sound : Γ.Δ.Sound n.R) (few : #C < Γ.ρ.T) (c : Moves n.q n.qM A) :
    OnEngine.advantage (seededModel N oneKey d n Qr) C A ≤
      (model N n Qr).adv (.random (oracles N)) C ((model N n Qr).unapproved 0) (unseeded C A) + seedLoss n d Γ.ρ.N ∧
    ∀ x, Law.Calls Move.isOracle (unseeded C A x) n.q ∧ Law.Calls (!·.isOracle) (unseeded C A x) n.qM := by
  refine ⟨?_, fun x => ?_⟩
  · have fin {E : Set (Deal Γ.ρ)} : (deal Γ.ρ).toOuterMeasure E ≠ ⊤ := (mean_ind ..).symm.trans_ne (mean_ind_ne_top _ (· ∈ E))
    have fin' := fin (E := {d | ¬ Γ.Δ.pass d})
    have rate := sound.rate
    have l := later (C := C) (model N n Qr) (.random (oracles N)) A fun x => (c x).1
    have pos : 0 < n.R := by
      by_contra z
      nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d})) (neg_nonneg.2 (not_lt.1 z))]
    have rest : ((deal Γ.ρ).toOuterMeasure {d | ¬ Γ.Δ.pass d}).toReal = 1 - 1 / n.R := by
      rw [eq_div_of_mul_eq pos.ne' rate |>.symm]; exact toReal_event_compl _ {d | Γ.Δ.pass d}
    have := loop_le l (lacks row (by omega)) (lacks row (by simp)) (R := .ofReal n.R) (oneKey := oneKey) (by
      rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, rate, ENNReal.ofReal_one]) d d le_rfl
    replace this := (real_eq ..).trans_le (this.trans_eq (congrArg (· + _) (ideal_eq ..).symm))
    have e (p : Prog _ _ Prop) : (Env.random (protocol N oneKey d).ν).law p = (Env.random (oracles N)).law (aside Ora₄.law p) := by
      refine (Env.law_random ..).trans (.trans ?_ ((Env.law_random ..).trans (ExpandA.Swap.lazy_aside (oracles N) Ora₄.law p)).symm)
      exact congrArg (lazy · p fun _ => none) (funext fun | .inl _ => rfl | .inr _ => rfl)
    refine (congrArg (fun μ : PMF Prop => (μ True).toReal) (e _)).trans_le
      ((toReal_le_add (PMF.apply_ne_top _ _) (by finiteness) this).trans (le_of_eq (congrArg _ ?_)))
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow, rest, seedLoss]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal pos.le, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, div_eq_mul_inv]
    push_cast; rfl
  · have map {o m} {p : Prog (Move (scheme N)) Move.Reply (Forgery (types Γ) × Tab (Ora₄.Ans (ρ := Γ.ρ)))} (h : Law.Calls o p m) :
        Law.Calls o (Prod.fst <$> p) m := calls_add (m := 0) h fun _ => trivial
    exact ⟨fun _ _ _ _ => map (calls_passing _ (fun _ => id) (fun _ _ _ => id) (fun _ _ => id) (c _).1 _),
      fun _ _ _ _ => map (calls_passing _ (fun _ => id) (fun _ _ _ => id) (fun _ _ => id) (c _).2 _)⟩
omit M E A
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls unseeded unstreamed Draws.recast hardness
theorem secure_of (h : Fresh) : Secure := fun Γ P N e oneKey d C R n Qr Φ r U j A m q sp e0 e1 meets fair sub hB hA cap => by
  have T : 2 ≤ Γ.ρ.T := by
    have := sp.row; revert this; generalize Γ.ρ = ρ; revert ρ; decide
  have few : #C < Γ.ρ.T := (card_le_card sub).trans_lt (by rw [U.2]; omega)
  have t := OnEngine.Main.wireToIdealCoins Γ _ _ C R Φ r A m q sp.row sp.sized few hB
  have s := seeds n Qr (OnWire.reduce r A) sp.row sp.dealer few (t.2 _ _ hA)
  have f := h Γ P N C n Qr _ fair s.2
  have a := Fixed.Main.sampled Γ P e C n Qr _ sp.row sp.sized sp.dealer e0 e1 meets f.2
  refine ⟨t.1.trans (OnWire.total_mono (s.1.trans ?_)), (Whole.unforgeable Γ C n Qr U j _ sp sub a.2).2⟩
  have := f.1.trans (add_le_add_left (a.1.trans
    (Fixed.redrawn_mono _ _ _ ENNReal.toReal_nonneg (Whole.printed Γ C n Qr U j _ sp sub a.2 cap))) _)
  exact (add_le_add_left this _).trans_eq (by rw [add_assoc, add_comm, add_comm (seedLoss ..)]; rfl)
/-- The programs of the code meet the table at the row of each size. -/
theorem code_meets {ρ : Row} {Δ : Dealer ρ} (sized : Δ.OnRows) {reciprocal root} (start : Starts reciprocal root) :
    (Δ.code reciprocal root).Meets (2 ^ (-44.4 : ℝ)) := fun t _ => Fixed.Main.codeMeets _ (sized t) reciprocal root start
theorem closed_of (h : Fresh) : Closed := by
  intro reciprocal root start ρ row L Qa Qs q₀ qM a s Γ n P cap N oneKey d C R Qr Φ r U j A m q fair sub hB hA B
  obtain ⟨x, one, le, sp⟩ := written_specified row L a s cap
  have main := secure_of h _ P N _ oneKey d C R { Numbers.proved Qa Qs q₀ qM with R := x } Qr Φ r U j A m q sp (by positivity)
    (Fixed.finer.trans (by norm_num)) (code_meets sp.sized start) fair sub hB hA cap
  refine ⟨main.1.trans (OnWire.total_mono (add_le_add (add_le_add_left (seedLoss_rate (.proved Qa Qs q₀ qM) one le _ _) _) ?_)),
    fun o k => Law.calls_mono (main.2 o k) ?_⟩
  · exact Fixed.redrawn_mono _ _ _ (inPrint_nonneg _ (zero_le_one.trans one) _ _) (inPrint_rate (.proved Qa Qs q₀ qM) le Qr _)
  · simp only [n, Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega

end Glaze.Game.Streams

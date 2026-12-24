import Refine.Graupel.Release
import Refine.Graupel.Statement.Kmac
import Refine.Graupel.Witness.Joint
import Refine.Graupel.Proof.Kmac
/-! # The crate graupel: the term on the PRF at KMACXOF256 -/
set_option exponentiation.threshold 500
noncomputable section
namespace Refine.Graupel.Kmac
open Classical Finset Function Common Common.Hop Common.Threshold _root_.Graupel MeasureTheory
open Refine.Graupel.Hash (parts start prfInput prfAnswer standardPrf prf_separates)
open Graupel.Turns.Whole (Close)
open Graupel.Turns.Whole.OnStreams (lazy_close)
open Fips204.Keccak (kmacXof256)
/-- The strings on which a call of the model's PRF reads KMACXOF256. -/
def strings (c : PrfCall) : Strings := (c.1, ascii (prfInput c.2).1, parts (prfInput c.2).2)
def names : List String := ["graupel/pad-w", "graupel/pad-v", "graupel/pad-lock", "graupel/pad-z", "graupel/view-key", "graupel/draw"]
theorem named (x) : (prfInput x).1 ∈ names := by
  rcases x with ⟨_, _, _ | _ | _ | _, _⟩ | _ | _ <;> simp [prfInput, padName, names]
theorem names_inj : ∀ a ∈ names, ∀ b ∈ names, ascii a = ascii b → a = b := by decide
theorem strings_inj : Injective strings := fun _ _ e => Prod.ext (congrArg (·.1) e)
  (prf_separates _ _ (names_inj _ (named _) _ (named _) (congrArg (·.2.1) e)) (congrArg (·.2.2) e))
theorem step : Step := fun E F B n L own hL asks => by
  have count (D : Prog PrfCall PrfCall.Ans Bool) : ∀ n, Asks D n → Asks (teller L D) n := by
    induction D with
    | ret a => exact fun _ _ => trivial
    | draw q k ih => exact fun n c a m => ih a n (c a m)
    | ask z k ih => exact fun n c => ⟨c.1, fun v => ih _ _ (c.2 _)⟩
  refine ⟨?_, count B n asks⟩
  have serve (D : Prog PrfCall PrfCall.Ans Bool) (K : Party × Party → Key) :
      D.serve (fun c K => (pure (F.prf (K c.1) c.2, K) : Prog Empty Nothing _)) K = (teller L D).serve
        (fun s K => (pure (start (kmacXof256 (List.ofFn (K s.1)) s.2.2 s.2.1) L, K) : Prog Empty Nothing _)) K := by
    induction D with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask c k ih =>
      have e : F.prf (K c.1) c.2 = prfAnswer c.2 (ext (start (kmacXof256 (List.ofFn (K c.1)) (parts (prfInput c.2).2) (ascii (prfInput c.2).1)) L)) :=
        own ▸ reads hL c.2 fun j u => by simp only [ext, dif_pos u, start]
      exact (ih (F.prf (K c.1) c.2)).trans (by rw [e]; rfl)
  have real : (prf F true).chance (fun _ => B) = (kmacPrf L true).chance fun _ => teller L B := by
    rw [Graupel.prf, kmacPrf, chance_on, chance_on, play, play]
    simp only [serve]
  let ν (c : PrfCall) : PMF c.Ans := (unif (Fin L → Fin 256)).map fun v => prfAnswer c.2 (ext v)
  have ideal : (prf F false).chance (fun _ => B) = (lazy (fun c : PrfCall => c.2.dist) B (fun _ => none) true).toReal := by
    rw [Graupel.prf, chance_on, play, Proof.Text.pure_then, Proof.Text.serve_kept (r := call) fun _ => rfl, via_self, Proof.Text.map_then, bind_pure]
  have ideal' : (kmacPrf L false).chance (fun _ => teller L B) = (lazy ν B (fun _ => none) true).toReal := by
    rw [kmacPrf, chance_on, play, Proof.Text.pure_then, Proof.Text.serve_kept (r := call) fun _ => rfl, via_self, Proof.Text.map_then, bind_pure]
    exact congrArg (fun p : PMF Bool => (p true).toReal) (Moment.tables.1 _ _ _ _ (fun _ : Strings => Fin L → Fin 256) ν (fun _ => unif _) strings
      (fun c v => prfAnswer c.2 (ext v)) B strings_inj fun _ => rfl)
  have near (c : PrfCall) : Close (ν c) c.2.dist (1 / 2 ^ 373) := sampler_close hL c.2
  have real' {p q : PMF Bool} (h : p true ≤ q true + n * .ofReal (1 / 2 ^ 373)) : (p true).toReal ≤ (q true).toReal + n * (1 / 2 ^ 373) := by
    have top : (n : ENNReal) * .ofReal (1 / 2 ^ 373) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) h).trans_eq ?_
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast]
  have a := real' (lazy_close near B n (fun _ => none) true asks)
  have b := real' (lazy_close (fun c => Graupel.Turns.Whole.OnStreams.Close.symm (near c)) B n (fun _ => none) true asks)
  unfold advantage
  rw [real, ideal, ideal']
  refine (abs_sub_le _ (lazy ν B (fun _ => none) true).toReal _).trans (add_le_add le_rfl (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩))
/-- A bound with its term on the model's PRF gives the bound with the term on KMACXOF256. -/
theorem holds {chance reduction below core} (asks : ∀ (D : Deployment) C B (qH M : ℕ), Bounded D.F D.T D.N B qH M →
      Asks (reduction D C B) (2 ^ 14 * (M + 2)))
    (h : ∀ (D : Deployment) C ε (A : D.Attacker) (qH M : ℕ), #C < D.T → 0 ≤ ε → D.E.Correct ε →
      (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) M) → ∃ g : Table' → ℝ, Integrable g tables ∧
      (∀ O, chance D C A O ≤ g O) ∧ ∫ O, g O ∂tables ≤ bound (calls qH M) ε (advantage (prf D.F) (reduction D C (D.relay A)) +
        advCollision D.F D.T D.N C (D.relay A)) (below D C (D.relay A)) (core D C (D.relay A))) : Holds chance reduction below core :=
  fun D L C ε A qH M own hL hC hε hE hA =>
    have s := step _ _ _ _ L own hL (asks D C _ qH M (Main.counts_at_release D C A qH M hA).1)
    ⟨s.2, (h D C ε A qH M hC hε hE hA).imp fun g u => ⟨u.1, u.2.1, u.2.2.trans (by have := s.1; unfold bound; linarith)⟩⟩
/-- The counts of calls of the model's reductions to the PRF. -/
theorem early (moment) (D : Deployment) (C B) (qH M : ℕ) (h : Bounded D.F D.T D.N B qH M) :
    Asks ((toPrf D.F D.T D.N moment C).run B ()) (2 ^ 14 * (M + 2)) := by
  cases moment
  exacts [(costs _ _ _ _ C B qH M h).1, (costs_at_last_message _ _ _ _ C B qH M h).1]
theorem late (D : Deployment) (C B) (qH M : ℕ) (h : Bounded D.F D.T D.N B qH M) :
    Asks ((Release.toPrf D.F D.T D.N C).run B ()) (2 ^ 14 * (M + 2)) := (costs_at_release _ _ _ _ C B qH M h).1
theorem joined : Joined := ⟨holds (early .opened) fun D => Main.unforgeable D .opened,
  holds (early .answered) fun D => Main.unforgeable D .answered, holds late Main.unforgeable_at_release⟩
theorem joinedWith : JoinedWith := fun _ _ => ⟨fun h moment => holds (early moment) fun D => h D moment,
  fun h => holds late h⟩

/-! ## Controls -/
def c₀ : PrfCall := ((0, 0), .coins 0 (fun _ => 0) .coinOpener ⟨fun _ => 0, 0, fun _ => 0⟩)
theorem rare (n : ℕ) (f : Key → Fin n → Fin 256) :
    (((unif (Fin n → Fin 256)).bind fun v => PMF.pure (@decide (∃ k, f k = v) (propDecidable _))) true).toReal ≤ 256 ^ 32 / 256 ^ n := by
  simp only [Graupel.Turns.Whole.OnStreams.bind_unif]
  have c : (#(univ.image f) : ℝ) ≤ 256 ^ 32 := by
    have : #(univ.image f) ≤ 256 ^ 32 := card_image_le.trans_eq (by simp)
    exact_mod_cast this
  have e : ∑ v : Fin n → Fin 256, ((PMF.pure (@decide (∃ k, f k = v) (propDecidable _)) : PMF Bool) true).toReal = #(univ.image f) := by
    have (v : Fin n → Fin 256) : @decide (∃ k, f k = v) (propDecidable _) = decide (v ∈ univ.image f) := by simp
    simp only [this]
    generalize univ.image f = T
    simp [PMF.pure_apply, apply_ite ENNReal.toReal]
  rw [e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  push_cast
  exact div_le_div_of_nonneg_right c (by positivity)
/-- One call, and a search over all keys. -/
def searcher {E : Evaluator} (F : Primitives E) : Prog PrfCall PrfCall.Ans Bool :=
  .ask c₀ fun v => .ret (@decide (∃ k, F.prf k c₀.2 = v) (propDecidable _))
theorem won {E : Evaluator} (F : Primitives E) : 1 - 256 ^ 32 / 256 ^ 48 ≤ advantage (prf F) (searcher F) := by
  have real : (prf F true).chance (fun _ => searcher F) = 1 := by
    rw [Graupel.prf, chance_on, play]
    have (K : Party × Party → Key) : (searcher F).serve (fun c K => (pure (F.prf (K c.1) c.2, K) : Prog Empty Nothing _)) K = pure (true, K) := by
      have d : @decide (∃ k, F.prf k c₀.2 = F.prf (K c₀.1) c₀.2) (propDecidable _) = true := @decide_eq_true _ (propDecidable _) ⟨_, rfl⟩
      show (pure (@decide (∃ k, F.prf k c₀.2 = F.prf (K c₀.1) c₀.2) (propDecidable _), K) : Prog Empty Nothing _) = _
      rw [d]
    simp only [this]
    show (((unif (Party × Party → Key)).bind fun _ => PMF.pure true) true).toReal = 1
    simp
  have ideal : (prf F false).chance (fun _ => searcher F) ≤ 256 ^ 32 / 256 ^ 48 := by
    rw [Graupel.prf, chance_on, play, Proof.Text.pure_then, Proof.Text.serve_kept (r := call) fun _ => rfl,
      via_self, Proof.Text.map_then, bind_pure]
    exact rare 48 fun k => F.prf k c₀.2
  unfold advantage
  rw [real]
  exact le_trans (by linarith) (le_abs_self _)
/-- At L = 0 a program with one call has advantage 0. -/
theorem zero (s : Strings) (g : (Fin 0 → Fin 256) → Bool) : advantage (kmacPrf 0) (.ask s fun v => .ret (g v)) = 0 := by
  have same (v) : g v = g default := congrArg g (Subsingleton.elim _ _)
  simp only [same]
  generalize g default = b
  have real : (kmacPrf 0 true).chance (fun _ => .ask s fun _ => .ret b) = ((PMF.pure b : PMF Bool) true).toReal := by
    rw [kmacPrf, chance_on, play]
    show (((unif (Party × Party → Key)).bind fun _ => PMF.pure b) true).toReal = _
    simp
  have ideal : (kmacPrf 0 false).chance (fun _ => .ask s fun _ => .ret b) = ((PMF.pure b : PMF Bool) true).toReal := by
    rw [kmacPrf, chance_on, play, Proof.Text.pure_then, Proof.Text.serve_kept (r := call) fun _ => rfl,
      via_self, Proof.Text.map_then, bind_pure]
    show (((unif (Fin 0 → Fin 256)).bind fun _ => PMF.pure b) true).toReal = _
    simp
  unfold advantage
  rw [real, ideal, sub_self, abs_zero]
theorem calls_less {Q : Type} {R : Q → Type} {α : Type} (c : Q → Bool) {p : Prog Q R α} :
    ∀ {n m}, p.Calls (fun _ => true) n → n ≤ m → p.Calls c m := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun h le b => ih b (h b) le
  | ask x k ih =>
    intro n m h le
    have one : 1 ≤ n := h.1
    have := Bool.toNat_le (c x)
    exact ⟨by omega, fun r => ih r (h.2 r) (by show n - 1 ≤ _; omega)⟩
theorem controls : Controls := by
  obtain ⟨D, hT, -, -, own, -, -, hE, -⟩ := Witness.deploysCorrect
  obtain ⟨A, few, wins⟩ := (Main.later_at_release D).2
  refine ⟨⟨D, A, own, by omega, hE, fun v => ⟨calls_less _ (few v) le_rfl, calls_less _ (few v) le_rfl⟩, wins⟩,
    fun _ F => ⟨searcher F, ⟨le_rfl, fun _ => trivial⟩, won F⟩, fun h => ?_⟩
  have a := h _ D.F (searcher D.F) 1 0 own ⟨le_rfl, fun _ => trivial⟩
  rw [show advantage (kmacPrf 0) (teller 0 (searcher D.F)) = 0 from zero _ _] at a
  have := (won D.F).trans a
  norm_num at this
end Refine.Graupel.Kmac

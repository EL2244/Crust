import Common.Hops.Proof.LawVal
import Common.Hops.Proof.Tools
import Moulin.Proof.Lines.Chain.BridgeStep
import Moulin.Proof.Lines.Chain.OneKey
open Common Common.Hop Shared.Games.Lifted Moulin.Proof.Lines.Chain
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Trees
open Classical Function MeasureTheory Moulin.Proof.Renyi.Ad Shared.Games Common Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
open Shared.Gauss.Core (avg_bind' avg_map avg_const avg_mono avg_add avg_mul avg_zero val_ret val_draw val_ask)
open Shared.Gauss (Chal Key)
open Common.Hop (Tools val)
open scoped ENNReal

section
variable {c d : ℝ≥0∞} {θ : ℝ}
theorem avg_power (T : Tools) (h0 : 0 < θ) (h1 : θ ≤ 1) {β : Type} (q : PMF β) {x y : β → ℝ≥0∞}
    (h : ∀ b, x b ≤ c * y b ^ θ + d) : avg q x ≤ c * avg q y ^ θ + d := by
  refine (avg_mono h).trans ?_
  rw [avg_add, avg_mul, Shared.Gauss.Core.avg_const]
  exact add_le_add (mul_le_mul_right ((T.renyi 2 one_lt_two).2.2.2.1 β q y θ h0 h1) c) le_rfl
theorem avg_power_on (T : Tools) (h0 : 0 < θ) (h1 : θ ≤ 1) {β : Type} (q : PMF β) {x y : β → ℝ≥0∞}
    (h : ∀ b ∈ q.support, x b ≤ c * y b ^ θ + d) : avg q x ≤ c * avg q y ^ θ + d := by
  refine (Shared.Gauss.Core.avg_mono_on h).trans ?_
  rw [avg_add, avg_mul, Shared.Gauss.Core.avg_const]
  exact add_le_add (mul_le_mul_right ((T.renyi 2 one_lt_two).2.2.2.1 β q y θ h0 h1) c) le_rfl
theorem lazy_power (h0 : 0 < θ) (h1 : θ ≤ 1) {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z))
    {p p' : Prog Z V Bool} (h : ∀ g, fixed g p true ≤ c * fixed g p' true ^ θ + d) :
    lazy ν p (fun _ => none) true ≤ c * lazy ν p' (fun _ => none) true ^ θ + d := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have e (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
  have m := measurable_fixed p' indB
  simp only [← avg_ind, lazy_eq_integral, e] at h ⊢
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (m.pow_const θ), lintegral_const, measure_univ, mul_one]
  refine add_le_add (mul_le_mul_right ?_ c) le_rfl
  simpa using ENNReal.lintegral_mul_norm_pow_le (μ := whole ν) m.aemeasurable (g := fun _ => 1) aemeasurable_const h0.le
    (sub_nonneg.2 h1) (add_sub_cancel ..)
end

def closing (o : Claim) (σ : Pair × State) : Common.P Bool :=
  (· && decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (true → Good n.1 σ.2.A))) <$> ending o σ.2
variable {C : Caps} {L : Constants} (g : Bytes → Out) (s : Pair) (A : Mat) (T : Vec 6 Fq)
def worth (C : Caps) (w : Bool) : Prog Ask Ask.Reply Claim → Pair × State → ℝ≥0∞ :=
  val (host C g w) fun o σ => fixed g (closing o σ) true
def tilted (C : Caps) (L : Constants) (y : ℝ≥0∞) : ℝ≥0∞ := L.bound C.blocks C.opens y
theorem theta (hL : Rejects L) : 0 < ((L.a : ℝ) - 1) / L.a ∧ ((L.a : ℝ) - 1) / L.a ≤ 1 := by
  have : (2 : ℝ) ≤ L.a := by exact_mod_cast hL.2.2.2.1
  exact ⟨div_pos (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
theorem bound_mono (hL : Rejects L) (n Q : ℕ) : Monotone (L.bound n Q) := fun x y h =>
  add_le_add (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow h (theta hL).1.le) zero_le) le_rfl
theorem worth_fails {cls : Class} (h : ¬ Passes cls.row s) (rho w) (p : Prog Ask Ask.Reply Claim) (set t) :
    worth g C w p (named s A T cls rho set t) = 0 := by
  unfold worth
  induction p generalizing set t with
  | ret a =>
    have e : decide (∀ n ∈ (named s A T cls rho set t).2.named, Passes n.1.row (named s A T cls rho set t).1 ∧
      (true → Good n.1 (named s A T cls rho set t).2.A)) = false := decide_eq_false fun k => h (k _ rfl).1
    rw [Shared.Gauss.Core.val_ret, closing, e, fixed_map', ← avg_ind, Shared.Gauss.Core.avg_map]
    simp only [Bool.and_false]; exact avg_zero _
  | draw q k ih => simp only [Shared.Gauss.Core.val_draw, ih, avg_zero]
  | ask x k ih =>
    rw [Shared.Gauss.Core.val_ask]
    rcases x with y | ⟨c, k⟩ | u
    · simp only [host, named, reply, fixed_map', Shared.Gauss.Core.avg_map]
      exact (congrArg _ (funext fun o => ih o set t)).trans (avg_zero _)
    · exact (avg_pure _ _).trans (ih none set t)
    · simp only [host, named, reply, fixed_map', Shared.Gauss.Core.avg_map]
      refine (congrArg _ (funext fun o => ?_)).trans (avg_zero _)
      rcases o with _ | o
      exacts [ih none set t, ih (some o.1) o.2.2 o.2.1]
theorem worth_named (hP : Premises L) (hs : InRange s) (cls rho set) (p : Prog Ask Ask.Reply Claim) :
    worth g C true p (named s A T cls rho set ⟨[], [], []⟩) ≤ tilted C L (worth g C false p (named s A T cls rho set ⟨[], [], []⟩)) := by
  by_cases h : Passes cls.row s
  · obtain ⟨B, hB, hB0, fair, flat⟩ := hP.2 cls s hs h
    have ch : ∀ w, Game.Chances (fun _ : Fin C.blocks => Tw s cls w) := fun
      | true => fun _ a x => ⟨fair.p_nonneg a 0 x, by show (test cls.row s).p a 0 x ≤ 1; simpa using fair.p_le a x⟩
      | false => fun _ a x => ⟨fair.p₀_nonneg a 0, by
          have := fair.p₀_le a; simp only [Fin.sum_univ_one] at this; show (test cls.row s).p₀ a 0 ≤ 1; linarith⟩
    exact Game.prog_bound (N := Kit.src) (Tw := fun w _ => Tw s cls w) (h := host C g) (fill := fun α β t => named s A T cls rho set (fill α β t))
      (Inv := Inv C.opens) (fin := fun o σ => fixed g (closing o σ) true) hP.1.2.2.2.2.2 (bound_mono hP.1) (w := true) (w' := false)
      (fun _ => rfl) (fun _ => B) (fun _ => ⟨hB, hB0, fair, flat⟩) (fun t D K U inv => inv.cap) (fun x t D K U inv => is_kind ch x inv)
      (fun o t => ⟨fixed g (closing o (named s A T cls rho set t)), fun _ _ => rfl⟩) p inv_start
      (fun _ => Classical.ofNonempty) (fun _ => Classical.ofNonempty)
  · rw [worth_fails g s A T h]; exact zero_le
theorem worth_start (tools : Tools) (hP : Premises L) (hs : InRange s) (p : Prog Ask Ask.Reply Claim) :
    worth g C true p (s, .start A T) ≤ tilted C L (worth g C false p (s, .start A T)) := by
  have θ := theta hP.1
  induction p with
  | ret a =>
    rw [worth, Shared.Gauss.Core.val_ret]
    exact (PMF.pure_apply_of_ne false true (by simp)).trans_le zero_le
  | draw q k ih =>
    simp only [worth, Shared.Gauss.Core.val_draw]
    exact avg_power tools θ.1 θ.2 q ih
  | ask x k ih =>
    have step (w) (r) (e : host C g w x (s, .start A T) = .pure r) :
        worth g C w (.ask x k) (s, .start A T) = worth g C w (k r.1) r.2 := by
      rw [worth, Shared.Gauss.Core.val_ask, e, avg_pure]
    rcases x with y | ⟨cls, rho⟩ | u
    · rw [step true (g y, s, .start A T) rfl, step false (g y, s, .start A T) rfl]; exact ih _
    · rw [step true (some T, named s A T cls rho (fun _ => none) ⟨[], [], []⟩) rfl,
        step false (some T, named s A T cls rho (fun _ => none) ⟨[], [], []⟩) rfl]
      exact worth_named g s A T hP hs ..
    · rw [step true (none, s, .start A T) rfl, step false (none, s, .start A T) rfl]; exact ih _

def opener : Common.P (Mat × Pair × State) := do
  let A ← sample (unif Mat); let s ← sample keyLaw; pure (A, s, State.start A (image A s))
def run (C : Caps) (w : Bool) (B : Lines.Chain.Inner) : Common.P Bool :=
  play opener (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode w) σ.1) x σ.2) closing B
theorem chance_eq (w : Bool) (B : Lines.Chain.Inner) : (core C (mode w) true).chance B =
    (lazy (fun _ : Bytes => unif Out) (run C w B) (fun _ => none) true).toReal := chance_on ..
theorem fixed_eq (w : Bool) (B : Lines.Chain.Inner) : fixed g (run C w B) true =
    avg (unif Mat) fun A => avg keyLaw fun s => worth g C w (B A) (s, .start A (image A s)) := by
  rw [run, play, fixed_bind', bind_true, opener, fixed_bind', fixed_sample', avg_bind']
  refine congrArg _ (funext fun A => ?_)
  rw [fixed_bind', fixed_sample', avg_bind']
  exact congrArg _ (funext fun s => (avg_pure _ _).trans (fixed_run ..))
theorem tilted_real (hL : Rejects L) {x y : ℝ≥0∞} (hy : y ≠ ⊤) (h : x ≤ tilted C L y) :
    x.toReal ≤ (L.s0 ^ L.charged C.blocks C.opens * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) * y.toReal ^ (((L.a : ℝ) - 1) / L.a) +
      (L.charged C.blocks C.opens : ℕ) * L.eps := by
  have θ := theta hL
  have c : 0 ≤ L.s0 ^ L.charged C.blocks C.opens * L.σ ^ C.opens :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hL.1) _) (pow_nonneg (zero_le_one.trans hL.2.1) _)
  have a : ENNReal.ofReal (L.s0 ^ L.charged C.blocks C.opens * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) *
      y ^ (((L.a : ℝ) - 1) / L.a) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg θ.1.le hy)
  have b : ((L.charged C.blocks C.opens : ℕ) : ℝ≥0∞) * .ofReal L.eps ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨a, b⟩) h).trans_eq ?_
  rw [ENNReal.toReal_add a b, ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal c, ENNReal.toReal_ofReal hL.2.2.1, ENNReal.toReal_natCast]
theorem lazy_tilted (tools : Tools) (hP : Premises L) (B : Lines.Chain.Inner) :
    lazy (fun _ : Bytes => unif Out) (run C true B) (fun _ => none) true ≤
      tilted C L (lazy (fun _ : Bytes => unif Out) (run C false B) (fun _ => none) true) := by
  have θ := theta hP.1
  refine lazy_power θ.1 θ.2 _ fun g => ?_
  rw [fixed_eq, fixed_eq]
  exact avg_power tools θ.1 θ.2 _ fun A => avg_power_on tools θ.1 θ.2 _ fun s hs =>
    worth_start g s A _ tools hP (OneKey.key_range s hs) (B A)
end Moulin.Proof.Lines.Trees

namespace Moulin.Proof.Lines.Chain
open Moulin.Proof.Lines.Trees
theorem tilts (T : Tools) : Tilts := fun C L B hP => by
  have h := tilted_real hP.1 (PMF.apply_ne_top _ _) (lazy_tilted (C := C) T hP B)
  rwa [← Trees.chance_eq, ← Trees.chance_eq] at h
end Moulin.Proof.Lines.Chain

import Common.Hops.Proof.LawVal
import Common.Hops.Proof.Tools
import Moulin.Proof.Chain.BridgeStep
open Common Common.Hop Shared.Games.Lifted Moulin.Proof.Chain
noncomputable section
namespace Moulin.Proof.Trees
open Classical Function MeasureTheory Moulin.Proof.Renyi.Ad Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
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
def tilted (C : Caps) (L : Constants) (y : ℝ≥0∞) : ℝ≥0∞ :=
  .ofReal (L.s0 ^ min C.blocks C.opens * L.σ ^ C.opens) ^ (1 / 512 : ℝ) * y ^ (511 / 512 : ℝ) +
    (min C.blocks C.opens : ℕ) * .ofReal L.eps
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
theorem worth_named (G : Gates) (TG : TheoremG L) (mixes : Mixes) (cls rho set) (p : Prog Ask Ask.Reply Claim) :
    worth g C true p (named s A T cls rho set ⟨[], []⟩) ≤ tilted C L (worth g C false p (named s A T cls rho set ⟨[], []⟩)) := by
  by_cases h : Passes cls.row s
  · obtain ⟨bb, Smax, cap, ρ0, h1, h2, h3, h4, h5, h6, gate⟩ := G cls s h
    have c : Chances (acts cls.row s Smax) := fun j a x => ⟨gate.nonneg j a x, gate.le_one j a x⟩
    have c' : Chances (acts cls.row s Smax).sim := fun j a _ => ⟨(gate.g_pos j a).le, (gate.g_le j a).trans (by norm_num)⟩
    have concl := TG.2.2.2 (Fin 11264) (Fin 4) (Fp × Chal) layout mixer (acts cls.row s Smax) bb Smax cap ρ0
      (Fintype.card_fin _) mixes (Fintype.card_fin _).le h1 h2 h3 h4 h5 h6 gate
    have := prog_bound (A := world s cls Smax) (w := true) (w' := false) (h := host C g)
      (fill := fun ξ t => named s A T cls rho set (fill ξ t)) (fin := fun o σ => fixed g (closing o σ) true)
      source_even rfl concl c c' (fun _ _ _ => Inv.cap) (fun x t K U => is_kind (fun | true => c | false => c') x)
      (fun o t => ⟨fixed g (closing o (named s A T cls rho set t)), fun _ => rfl⟩) p inv_start default
    rwa [show (((512 : ℕ) : ℝ) - 1) / (512 : ℕ) = 511 / 512 by norm_num, Nat.cast_ofNat (R := ℝ)] at this
  · rw [worth_fails g s A T h]; exact zero_le
theorem worth_start (tools : Tools) (G : Gates) (TG : TheoremG L) (mixes : Mixes) (p : Prog Ask Ask.Reply Claim) :
    worth g C true p (s, .start A T) ≤ tilted C L (worth g C false p (s, .start A T)) := by
  induction p with
  | ret a =>
    rw [worth, Shared.Gauss.Core.val_ret]
    exact (PMF.pure_apply_of_ne false true (by simp)).trans_le zero_le
  | draw q k ih =>
    simp only [worth, Shared.Gauss.Core.val_draw]
    exact avg_power tools (by norm_num) (by norm_num) q ih
  | ask x k ih =>
    have step (w) (r) (e : host C g w x (s, .start A T) = .pure r) :
        worth g C w (.ask x k) (s, .start A T) = worth g C w (k r.1) r.2 := by
      rw [worth, Shared.Gauss.Core.val_ask, e, avg_pure]
    rcases x with y | ⟨cls, rho⟩ | u
    · rw [step true (g y, s, .start A T) rfl, step false (g y, s, .start A T) rfl]; exact ih _
    · rw [step true (some T, named s A T cls rho (fun _ => none) ⟨[], []⟩) rfl,
        step false (some T, named s A T cls rho (fun _ => none) ⟨[], []⟩) rfl]
      exact worth_named g s A T G TG mixes ..
    · rw [step true (none, s, .start A T) rfl, step false (none, s, .start A T) rfl]; exact ih _

def opener : Common.P (Mat × Pair × State) := do
  let A ← sample (unif Mat); let s ← sample keyLaw; pure (A, s, State.start A (image A s))
def run (C : Caps) (w : Bool) (B : Proof.Chain.Inner) : Common.P Bool :=
  play opener (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode w) σ.1) x σ.2) closing B
theorem chance_eq (w : Bool) (B : Proof.Chain.Inner) : (core C (mode w) true).chance B =
    (lazy (fun _ : Bytes => unif Out) (run C w B) (fun _ => none) true).toReal := chance_on ..
theorem fixed_eq (w : Bool) (B : Proof.Chain.Inner) : fixed g (run C w B) true =
    avg (unif Mat) fun A => avg keyLaw fun s => worth g C w (B A) (s, .start A (image A s)) := by
  rw [run, play, fixed_bind', bind_true, opener, fixed_bind', fixed_sample', avg_bind']
  refine congrArg _ (funext fun A => ?_)
  rw [fixed_bind', fixed_sample', avg_bind']
  exact congrArg _ (funext fun s => (avg_pure _ _).trans (fixed_run ..))
theorem tilted_real (TG : TheoremG L) {x y : ℝ≥0∞} (hy : y ≠ ⊤) (h : x ≤ tilted C L y) :
    x.toReal ≤ (L.s0 ^ min C.blocks C.opens * L.σ ^ C.opens) ^ (1 / 512 : ℝ) * y.toReal ^ (511 / 512 : ℝ) +
      (min C.blocks C.opens : ℕ) * L.eps := by
  have c : 0 ≤ L.s0 ^ min C.blocks C.opens * L.σ ^ C.opens :=
    mul_nonneg (pow_nonneg (zero_le_one.trans TG.1) _) (pow_nonneg (zero_le_one.trans TG.2.1) _)
  have a : ENNReal.ofReal (L.s0 ^ min C.blocks C.opens * L.σ ^ C.opens) ^ (1 / 512 : ℝ) * y ^ (511 / 512 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hy)
  have b : ((min C.blocks C.opens : ℕ) : ℝ≥0∞) * .ofReal L.eps ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨a, b⟩) h).trans_eq ?_
  rw [ENNReal.toReal_add a b, ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal c, ENNReal.toReal_ofReal TG.2.2.1, ENNReal.toReal_natCast]
theorem lazy_tilted (tools : Tools) (G : Gates) (TG : TheoremG L) (mixes : Mixes) (B : Proof.Chain.Inner) :
    lazy (fun _ : Bytes => unif Out) (run C true B) (fun _ => none) true ≤
      tilted C L (lazy (fun _ : Bytes => unif Out) (run C false B) (fun _ => none) true) := by
  have θ0 : (0 : ℝ) < 511 / 512 := by norm_num
  have θ1 : (511 / 512 : ℝ) ≤ 1 := by norm_num
  refine lazy_power θ0 θ1 _ fun g => ?_
  rw [fixed_eq, fixed_eq]
  exact avg_power tools θ0 θ1 _ fun A => avg_power tools θ0 θ1 _ fun s => worth_start g s A _ tools G TG mixes (B A)
end Moulin.Proof.Trees

namespace Moulin.Proof.Chain
open Moulin.Proof.Trees
theorem tilts (T : Tools) (G : Gates) : Tilts := fun C L B TG mixes => by
  have h := tilted_real TG (PMF.apply_ne_top _ _) (lazy_tilted (C := C) T G TG mixes B)
  rwa [← Trees.chance_eq, ← Trees.chance_eq] at h
end Moulin.Proof.Chain

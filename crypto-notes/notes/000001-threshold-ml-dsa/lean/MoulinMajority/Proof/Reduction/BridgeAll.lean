import Moulin.Proof.Chain.BridgeAll
import MoulinMajority.Proof.Reduction.BridgeStep
open Common.Hop Shared.Games.Lifted
noncomputable section
namespace MoulinMajority.Reduction.Bridge
open Moulin.Proof Moulin.Proof.Trees MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Function MeasureTheory Moulin.Proof.Renyi.Ad Shared.Games Common MoulinMajority.Reduction Moulin.Proof.Chain
open Shared.Gauss.Core (avg_bind' avg_map avg_const avg_mono avg_add avg_mul avg_zero val_ret val_draw val_ask)
open Shared.Gauss (Chal Key)
open Common.Hop (Tools val)
open scoped ENNReal

variable {C : Caps} {L : Constants} (g : Bytes → Out) (s : Pair) (A : Mat) (T : Vec 6 Fq)
def worth (C : Caps) (w : Bool) : Prog Ask Ask.Reply Claim → Pair × State → ℝ≥0∞ :=
  val (host C g w) fun o σ => fixed g (closing o σ) true
theorem worth_fails {cls : Moulin.Proof.Class} (h : ¬ Moulin.Proof.Passes cls.row s) (rho w) (p : Prog Ask Ask.Reply Claim) (set t) :
    worth g C w p (named s A T cls rho set t) = 0 := by
  unfold worth
  induction p generalizing set t with
  | ret a =>
    have e : decide (∀ n ∈ (named s A T cls rho set t).2.named, Moulin.Proof.Passes n.1.row (named s A T cls rho set t).1 ∧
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
  by_cases h : Moulin.Proof.Passes cls.row s
  · obtain ⟨bb, Smax, cap, ρ0, h1, h2, h3, h4, h5, h6, gate⟩ := G cls s h
    have c : Chances (acts cls.row s Smax) := fun j a x => ⟨gate.nonneg j a x, gate.le_one j a x⟩
    have c' : Chances (acts cls.row s Smax).sim := fun j a _ => ⟨(gate.g_pos j a).le, (gate.g_le j a).trans (by norm_num)⟩
    have concl := TG.2.2.2 (Fin 11264) (Fin 4) (Moulin.Fp × Chal) layout mixer (acts cls.row s Smax) bb Smax cap ρ0
      (Fintype.card_fin _) mixes (Fintype.card_fin _).le h1 h2 h3 h4 h5 h6 gate
    have := prog_bound (A := world s cls Smax) (w := true) (w' := false) (h := host C g)
      (fill := fun ξ t => named s A T cls rho set (Trees.fill ξ t)) (fin := fun o σ => fixed g (closing o σ) true)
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

def run (C : Caps) (w : Bool) (B : Inner) : P Bool :=
  play opener (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode w) σ.1) x σ.2) closing B
theorem chance_eq (w : Bool) (B : Inner) : (core C (mode w) true).chance B =
    (lazy (fun _ : Bytes => unif Out) (run C w B) (fun _ => none) true).toReal := chance_on ..
theorem fixed_eq (w : Bool) (B : Inner) : fixed g (run C w B) true =
    avg (unif Mat) fun A => avg keyLaw fun s => worth g C w (B A) (s, .start A (image A s)) := by
  rw [run, play, fixed_bind', bind_true, opener, fixed_bind', fixed_sample', avg_bind']
  refine congrArg _ (funext fun A => ?_)
  rw [fixed_bind', fixed_sample', avg_bind']
  exact congrArg _ (funext fun s => (avg_pure _ _).trans (fixed_run ..))
theorem lazy_tilted (tools : Tools) (G : Gates) (TG : TheoremG L) (mixes : Mixes) (B : Inner) :
    lazy (fun _ : Bytes => unif Out) (run C true B) (fun _ => none) true ≤
      tilted C L (lazy (fun _ : Bytes => unif Out) (run C false B) (fun _ => none) true) := by
  have θ0 : (0 : ℝ) < 511 / 512 := by norm_num
  have θ1 : (511 / 512 : ℝ) ≤ 1 := by norm_num
  refine lazy_power θ0 θ1 _ fun g => ?_
  rw [fixed_eq, fixed_eq]
  exact avg_power tools θ0 θ1 _ fun A => avg_power tools θ0 θ1 _ fun s => worth_start g s A _ tools G TG mixes (B A)
end MoulinMajority.Reduction.Bridge

namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Trees MoulinMajority.Reduction.Bridge MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
theorem tilts (T : Tools) (G : Gates) : Tilts := fun C L B TG mixes => by
  have h := tilted_real TG (PMF.apply_ne_top _ _) (Bridge.lazy_tilted (C := C) T G TG mixes B)
  rwa [← Bridge.chance_eq, ← Bridge.chance_eq] at h
end MoulinMajority.Reduction

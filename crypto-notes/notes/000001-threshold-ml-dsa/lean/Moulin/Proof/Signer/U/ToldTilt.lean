import Moulin.Proof.Chain.BridgeAll
import Moulin.Proof.Chain.GateAll
import Moulin.Proof.Chain.SetAll
import Moulin.Proof.Signer.U.ToldCore
open Common Common.Hop Shared.Games.Lifted Moulin.Proof.Trees
noncomputable section
namespace Moulin.Proof.Firm
namespace Told
section Tilt
open Classical Function MeasureTheory Moulin.Proof.Renyi.Ad Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Trees
open Shared.Gauss.Core (avg_bind' avg_map avg_const avg_mono avg_add avg_mul avg_zero val_ret val_draw val_ask)
open Shared.Gauss (Chal Key)
open Common.Hop (Tools val)
open scoped ENNReal
variable {C : Caps} {L : Constants} (g : Bytes → Out) (s : Pair) (A : Mat) (T : Vec 6 Fq)
def worth (C : Caps) (w : Bool) : Prog Ask Ask.Reply Bool → Pair × State → ℝ≥0∞ :=
  val (Trees.host C g w) fun o σ => fixed g (bit true o σ) true
theorem worth_fails {cls : Class} (h : ¬ Passes cls.row s) (rho w) (p : Prog Ask Ask.Reply Bool) (set t) :
    worth g C w p (named s A T cls rho set t) = 0 := by
  unfold worth
  induction p generalizing set t with
  | ret a =>
    have e : decide (Guard true (named s A T cls rho set t)) = false := decide_eq_false fun k => h (k _ rfl).1
    rw [Shared.Gauss.Core.val_ret, bit, e, Bool.and_false]
    exact PMF.pure_apply_of_ne _ _ (by decide)
  | draw q k ih => simp only [Shared.Gauss.Core.val_draw, ih, avg_zero]
  | ask x k ih =>
    rw [Shared.Gauss.Core.val_ask]
    rcases x with y | ⟨c, k⟩ | u
    · simp only [Trees.host, named, reply, fixed_map', Shared.Gauss.Core.avg_map]
      exact (congrArg _ (funext fun o => ih o set t)).trans (avg_zero _)
    · exact (avg_pure _ _).trans (ih none set t)
    · simp only [Trees.host, named, reply, fixed_map', Shared.Gauss.Core.avg_map]
      refine (congrArg _ (funext fun o => ?_)).trans (avg_zero _)
      rcases o with _ | o
      exacts [ih none set t, ih (some o.1) o.2.2 o.2.1]
theorem worth_named (G : Gates) (TG : TheoremG L) (mixes : Mixes) (cls rho set) (p : Prog Ask Ask.Reply Bool) :
    worth g C true p (named s A T cls rho set ⟨[], []⟩) ≤ tilted C L (worth g C false p (named s A T cls rho set ⟨[], []⟩)) := by
  by_cases h : Passes cls.row s
  · obtain ⟨bb, Smax, cap, ρ0, h1, h2, h3, h4, h5, h6, gate⟩ := G cls s h
    have c : Chances (acts cls.row s Smax) := fun j a x => ⟨gate.nonneg j a x, gate.le_one j a x⟩
    have c' : Chances (acts cls.row s Smax).sim := fun j a _ => ⟨(gate.g_pos j a).le, (gate.g_le j a).trans (by norm_num)⟩
    have concl := TG.2.2.2 (Fin 11264) (Fin 4) (Fp × Chal) layout mixer (acts cls.row s Smax) bb Smax cap ρ0
      (Fintype.card_fin _) mixes (Fintype.card_fin _).le h1 h2 h3 h4 h5 h6 gate
    have := prog_bound (A := world s cls Smax) (w := true) (w' := false) (h := Trees.host C g)
      (fill := fun ξ t => named s A T cls rho set (Trees.fill ξ t)) (fin := fun o σ => fixed g (bit true o σ) true)
      source_even rfl concl c c' (fun _ _ _ => Inv.cap) (fun x t K U => is_kind (fun | true => c | false => c') x)
      (fun o t => ⟨fixed g (bit true o (named s A T cls rho set t)), fun _ => rfl⟩) p inv_start default
    rwa [show (((512 : ℕ) : ℝ) - 1) / (512 : ℕ) = 511 / 512 by norm_num, Nat.cast_ofNat (R := ℝ)] at this
  · rw [worth_fails g s A T h]; exact zero_le
theorem worth_start (tools : Tools) (G : Gates) (TG : TheoremG L) (mixes : Mixes) (p : Prog Ask Ask.Reply Bool) :
    worth g C true p (s, .start A T) ≤ tilted C L (worth g C false p (s, .start A T)) := by
  induction p with
  | ret a =>
    rw [worth, Shared.Gauss.Core.val_ret]
    exact (PMF.pure_apply_of_ne _ true (by simp [State.start])).trans_le zero_le
  | draw q k ih =>
    simp only [worth, Shared.Gauss.Core.val_draw]
    exact avg_power tools (by norm_num) (by norm_num) q ih
  | ask x k ih =>
    have step (w) (r) (e : Trees.host C g w x (s, .start A T) = .pure r) :
        worth g C w (.ask x k) (s, .start A T) = worth g C w (k r.1) r.2 := by
      rw [worth, Shared.Gauss.Core.val_ask, e, avg_pure]
    rcases x with y | ⟨cls, rho⟩ | u
    · rw [step true (g y, s, .start A T) rfl, step false (g y, s, .start A T) rfl]; exact ih _
    · rw [step true (some T, named s A T cls rho (fun _ => none) ⟨[], []⟩) rfl,
        step false (some T, named s A T cls rho (fun _ => none) ⟨[], []⟩) rfl]
      exact worth_named g s A T G TG mixes ..
    · rw [step true (none, s, .start A T) rfl, step false (none, s, .start A T) rfl]; exact ih _
def tiltRun (C : Caps) (w : Bool) (B : Mat → Prog Ask Ask.Reply Bool) : Common.P Bool :=
  play opener (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode w) σ.1) x σ.2) (bit true) B
theorem tilt_chance (w : Bool) (B) : (told C (mode w) true).chance B =
    (lazy (fun _ : Bytes => unif Out) (tiltRun C w B) (fun _ => none) true).toReal := chance_on ..
theorem tilt_fixed (w : Bool) (B) : fixed g (tiltRun C w B) true =
    avg (unif Mat) fun A => avg keyLaw fun s => worth g C w (B A) (s, .start A (image A s)) := by
  rw [tiltRun, play, fixed_bind', bind_true, opener, fixed_bind', fixed_sample', avg_bind']
  refine congrArg _ (funext fun A => ?_)
  rw [fixed_bind', fixed_sample', avg_bind']
  exact congrArg _ (funext fun s => (avg_pure _ _).trans (fixed_run ..))
theorem tilt_lazy (tools : Tools) (G : Gates) (TG : TheoremG L) (mixes : Mixes) (B) :
    lazy (fun _ : Bytes => unif Out) (tiltRun C true B) (fun _ => none) true ≤
      tilted C L (lazy (fun _ : Bytes => unif Out) (tiltRun C false B) (fun _ => none) true) := by
  have θ0 : (0 : ℝ) < 511 / 512 := by norm_num
  have θ1 : (511 / 512 : ℝ) ≤ 1 := by norm_num
  refine lazy_power θ0 θ1 _ fun g => ?_
  rw [tilt_fixed, tilt_fixed]
  exact avg_power tools θ0 θ1 _ fun A => avg_power tools θ0 θ1 _ fun s => worth_start g s A _ tools G TG mixes (B A)
end Tilt

section Set
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Chain.SetAt
open Shared.Gauss.Core.Anew (Low)
variable (C : Caps)
def shut (b : Bool) (σ : Pair × State) : Low W Bool := pure (b && σ.2.named.isSome && decide (Guard true σ))
theorem set_chance (new : Bool) (T : Tools) (B : Mat → Prog Ask Ask.Reply Bool) :
    (Redraw.game Out new C.opens eCell).chance ((layer begin (SetAt.host C) shut).run B) =
      (told C (SetAt.mode new) true).chance B := by
  refine chance_proj T proj (fun G => ?_) (host_eq C new) (fun g a t => ?_) B
  · refine (PMF.map_bind ..).trans (Eq.trans (congrArg _ (funext fun A => ?_)) (PMF.map_bind ..).symm)
    refine (PMF.map_comp ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm)
    exact congrArg keyLaw.bind (funext fun s =>
      (PMF.pure_map (fun y : Mat × Pair × State => (y.1, proj y.2)) (A, s, State.start A (image A s))).symm)
  · rw [shut, down_pure, PMF.pure_map]; rfl
end Set
end Told
open Shared.Games Common Moulin.Proof.Chain Moulin.Proof.Firm.Told
theorem tilts (T : Tools) : Tilts := fun C L B TG mixes => by
  have h := tilted_real TG (PMF.apply_ne_top _ _) (tilt_lazy (C := C) T gates TG mixes B)
  rwa [← tilt_chance, ← tilt_chance] at h
open Moulin.Proof.Chain.SetAt in
theorem sets (T : Tools) : Sets := fun C B v bounds => by
  have := near (m := C.opens) (ε := eCell) (new := false) (f := begin) (h := SetAt.host C) (l := shut) T Ask.isOra (left C)
    (34 * C.opens + 6) (by unfold eCell; positivity) (fun x s hx => ?_) (fun y _ => by unfold left; omega) (host_counts C)
    (fun _ _ => trivial) B v bounds
  · rw [set_chance C false T, set_chance C (!false) T] at this; exact this
  · cases x with
    | f y => exact ⟨y, id, rfl⟩
    | opens => cases hx
    | use => cases hx
end Moulin.Proof.Firm

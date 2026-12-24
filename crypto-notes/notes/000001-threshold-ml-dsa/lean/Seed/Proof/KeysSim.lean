import Seed.Proof.KeysSimPlant
import Seed.Proof.Epoch
/-! # The simulated phase beside a sealed message -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.KeysSim.Frame
open Classical Finset Seed.Keys Seed.Phase
open Common hiding avg ind
open scoped ENNReal
variable {A : Kinds} {K G Col I Root R C Lb α : Type} {k f : ℕ} {w : Frame A K G Col I Root R k f C} [Fintype R]
  [Fintype Col] [Fintype K] [Fintype G] [Nonempty G] [Fintype I] [Fintype C] [Fintype Lb] {N B : ℕ} {η : ℝ}
open Seed.Epoch
open Seed.Epoch.Frame (sealHost val_le_one avg_le_one avg_redraw)

/-- The chance of a right guess under the planted key y. -/
def planted (𝒜 : w.Adversary Lb Bool) (y : Fin 2 → Keys.Vec) : ℝ≥0∞ :=
  avg w.keys.Draws fun e => avg (Sealed Lb C) fun s => avg (Fin 44 → Zp) fun ω => avg (Fin 205 → Zp) fun o =>
    val (hostK e y ω o s) (fun b => ind (b = s.2.1)) 𝒜 {}
theorem redraw_avg (g : w.keys.Draws → ℝ≥0∞) : avg _ g = avg _ fun e => avg (KeyV R → Bool) fun fl =>
    avg (KeyV R → Zp) fun fr => g (Game.redraw e fl fr) := by
  rw [← avg_put (fun e : w.keys.Draws => (e.flip, e.fresh)) (fun e c => Game.redraw e c.1 c.2) (fun _ _ => rfl)
    fun _ _ => rfl]
  simp only [avg_prod]
theorem winGate_eq (hw : w.Ok N B η) (𝒜 : w.Adversary Lb Bool) :
    winGate 𝒜 = (avg (Fin 8192 → Bool) fun b => planted 𝒜 (cbd b)).toReal := by
  rw [winGate, chance_val (E := fun b (d : w.Draws Lb) => b = d.2.1.2.1)]
  refine congrArg ENNReal.toReal ?_
  simp only [planted, avg_prod (T := w.keys.Draws)]
  rw [avg_comm (T := Fin 8192 → Bool), redraw_avg, redraw_avg fun e => avg (Fin 8192 → Bool) _]
  refine avg_congr fun e => ?_
  have := fun s : Sealed Lb C => gate_avg (e := e) (s := s) hw (fun b => ind (b = s.2.1)) 𝒜
  simp only [avg_prod] at this
  simp only [avg_prod (T := Sealed Lb C), avg_comm (T := Fin 8192 → Bool) (T' := Sealed Lb C),
    avg_comm (T := KeyV R → Zp) (T' := Sealed Lb C), avg_comm (T := KeyV R → Bool) (T' := Sealed Lb C)]
  exact avg_congr this
theorem win_toKey (𝒜 : w.Adversary Lb Bool) : Timelock.win w.kem (toKey 𝒜) = (avg (Fin 8224 → Zp) fun a =>
    if (secret a).isSome then avg (Fin 8192 → Bool) fun b => planted 𝒜 (cbd b) else 1 / 2).toReal := by
  refine (chance_val (sealHost w.kem) none (toKey 𝒜) fun b d => b = d.2.2.2.1).trans ?_
  refine congrArg ENNReal.toReal ?_
  rw [avg_prod]
  have : ∀ a : Fin 8224 → Zp, (avg ((Fin 44 → Zp) × Sealed Lb C) fun d => val (sealHost w.kem (a, d))
      (fun b => ind (b = d.2.2.1)) (toKey 𝒜) none) = (secret a).elim (1 / 2) (planted 𝒜) := fun a => by
    simp only [toKey_val]
    cases secret a with
    | none =>
      refine (avg_congr fun d => ?_).trans (avg_const _)
      simp only [Option.elim, avg_prod, avg_const]
      cases d.2.2.1 <;> simp [avg, ind]
    | some y =>
      simp only [Option.elim, avg_prod (T := Fin 44 → Zp), avg_prod (T := w.keys.Draws),
        avg_prod (T := Fin 205 → Zp), avg_const, planted, avg_comm (T := Fin 44 → Zp) (T' := Sealed Lb C),
        avg_comm (T := Fin 44 → Zp) (T' := w.keys.Draws), avg_comm (T := Sealed Lb C) (T' := w.keys.Draws)]
  exact (avg_inst _ _ _).trans ((avg_congr fun a => (avg_inst _ _ _).trans (this a)).trans
    (avg_redraw secret cbd resign resign_resign secret_resign _ _))
theorem mix_eq {T X : Type} [Fintype T] [Nonempty T] (φ : T → Option X) (k : share (fun a => φ a = none) < 1)
    {c : ℝ≥0∞} (hX : c ≠ ⊤) : c.toReal - 1 / 2 =
      ((avg T fun a => if (φ a).isSome then c else 1 / 2).toReal - 1 / 2) / (1 - share fun a => φ a = none) := by
  rw [avg_fibre (fun a => (φ a).isSome) fun b : Bool => if b then c else 1 / 2, Fintype.sum_bool]
  have e1 : share (fun a => (φ a).isSome = false) = share fun a => φ a = none := by simp
  have e2 : share (fun a => (φ a).isSome = true) = 1 - share fun a => φ a = none := by
    simp only [share, Option.isSome_iff_ne_none]
    rw [eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, add_comm, card_filter_add_card_filter_not, card_univ,
      div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  have q0 : 0 ≤ share fun a => φ a = none := by unfold share; positivity
  rw [e1, e2]
  generalize (share fun a => φ a = none) = q at k q0
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hX ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal q0, eq_div_iff (by linarith)]
  simp
  ring
theorem noKey_le : noKey ≤ 0.9 / 2 ^ 83 := keyLikely
theorem key_eq (hw : w.Ok N B η) (𝒜 : w.Adversary Lb Bool) :
    winGate 𝒜 - 1 / 2 = (Timelock.win w.kem (toKey 𝒜) - 1 / 2) / (1 - noKey) := by
  rw [winGate_eq hw, win_toKey]
  exact mix_eq secret (noKey_le.trans_lt (by norm_num)) (ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one fun _ =>
    avg_le_one fun _ => avg_le_one fun _ => avg_le_one fun _ => avg_le_one fun _ => val_le_one _ _ _ _))
theorem toKey_calls {o : Timelock.Call Lb C → Bool} (h0 : o .start = false) {𝒜 : w.Adversary Lb Bool} {n : ℕ}
    (h : 𝒜.Calls (fun | .seal x => o x | _ => false) n) : (toKey 𝒜).Calls o n := by
  refine Prog.Calls.sample_bind fun e => Prog.Calls.bind_le (a := 0) (b := n) (.call_zero h0 0) (fun y => ?_) (by simp)
  split
  · trivial
  · refine .map (one_mul n ▸ Prog.Calls.serve (k := 1) (fun x s => ?_) h _)
    rw [one_mul]
    cases x with
    | «seal» x =>
      refine .map ?_
      cases x <;> dsimp only <;> (try split_ifs) <;> first | exact .call _ | trivial
    | _ => trivial

variable (w Lb) in
theorem claim : w.Claim Lb := fun _ _ _ hw 𝒜 => ⟨fun l n hl hn => by
  rw [← key_eq hw, sub_sub_sub_cancel_right]
  exact gate_close hw 𝒜 l n hl hn, fun _ _ h0 h => toKey_calls h0 h⟩
end Seed.KeysSim.Frame

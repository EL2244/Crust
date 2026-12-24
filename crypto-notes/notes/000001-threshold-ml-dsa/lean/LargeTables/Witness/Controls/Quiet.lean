import LargeTables.Proof.Many.CountsTurn
import LargeTables.Proof.Join.Runs.Deployed

/-! # The reduction forges nothing by itself, and the right side of the bound can be small -/
noncomputable section
namespace LargeTables.Witness.Controls
open Common Common.KeyOnly Finset Function Classical LargeTables.Run LargeTables.Run.Frame
open LargeTables.Run.Several (leaves_serve)
open MoulinTables.Run.Local (leaves_bind leaves_map' leaves_seq)
open MoulinCores (bits)
open MoulinCores.Join (bits_ofNat)

/-- The response is too long for the verifier. -/
def TooLong (r : Bytes × Sig) : Prop := ¬ size (centred r.2.z) < 524288 - 196
theorem first_served {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {E : α → Prop} {x : Prog Q R α} (hx : Leaves E x)
    (h : (c : Q) → σ → Prog Q' R' (R c × σ)) (s : σ) : Leaves E (Prod.fst <$> x.serve h s) := leaves_map' (leaves_serve hx h s) fun _ e => e
theorem pr_never {Q : Type} {R : Q → Type} (E : Env Q R) {x : Prog Q R Prop} (h : Leaves Not x) : E.Pr x = 0 := by
  have all (s) : ∀ r ∈ (lawWith E.answer x s).support, ¬ r.1 := by
    induction x generalizing s with
    | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
    | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) s r hr
    | ask c k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b.1 (h b.1) b.2 r hr
  have : E.law x True = 0 := (PMF.apply_eq_zero_iff ..).2 fun m => by
    obtain ⟨s, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 m
    exact all s r hr (e ▸ trivial)
  rw [Env.Pr, this, ENNReal.toReal_zero]

theorem refused {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (k : PK) {r : Bytes × Sig} (long : TooLong r) : Leaves Not (accepts hash 55 k r.1 r.2) := by
  unfold accepts verify
  generalize recompute hash k r.1 r.2 = x
  refine MoulinTables.Run.Local.leaves_bind (J := Not) (MoulinTables.Run.Local.leaves_seq x fun _ => MoulinTables.Run.Local.leaves_seq _ fun _ => ?_) fun b nb => ?_
  · exact fun e => long e.1
  · exact fun e => nb e.1
theorem never_wins {B : Public → P (Bytes × Sig)} (h : ∀ k, Leaves TooLong (B k)) : World.rom.nma65 true B = 0 :=
  pr_never _ (leaves_seq _ fun k => leaves_bind (h k.1) fun _ long => refused _ _ long)

variable {p : Profile} {F : Frame p} (X : F.Rules) (C C' : Finset p.Party) (Q : ℕ) (dealer : Bool) {P : F.Forger}
theorem long_runs (h : Leaves TooLong P) : Leaves TooLong (toRuns C C' X P) := by
  unfold toRuns
  exact MoulinTables.Run.Local.leaves_seq _ fun _ => first_served h _ _
theorem long_wire {A : F.Runner} (h : Leaves TooLong A) : Leaves TooLong (toWire C C' Q X dealer A) := by
  unfold toWire aside
  refine leaves_map' (P := TooLong) (first_served (E := fun r : _ × _ => TooLong r.1) ?_ _ _) fun _ e => e
  exact MoulinTables.Run.Local.leaves_seq _ fun _ => leaves_serve h _ _
theorem long_steps {R : Wire.Rings p} {A : Wire.Player R (Bytes × Sig)} (h : Leaves TooLong A) : Leaves TooLong (Wire.translate C Q C' A) := by
  unfold Wire.translate aside
  exact leaves_map' (P := TooLong) (first_served (E := fun r : _ × _ => TooLong r.1) (leaves_serve h _ _) _ _) fun _ e => e
theorem long_forger {A : Adversary p (Bytes × Sig)} (h : Leaves TooLong A) (μ k) : Leaves TooLong (forger C Q (moving μ A) k) := by
  unfold forger toNma around moving
  exact first_served (first_served (MoulinTables.Run.Local.leaves_via h _) _ _) _ _
/-- **Control.** Whatever an adversary does with the holders, if it ends on a response that is too long, the key-only forger around it never wins. -/
theorem forger_adds_nothing (h : Leaves TooLong P) : World.rom.nma65 true (forger C Q (reduced X C C' Q dealer P)) = 0 :=
  never_wins (long_forger C Q (long_steps C C' Q (long_wire X C C' Q dealer (long_runs X C C' h))) _)
set_option exponentiation.threshold 600 in
/-- **For such an adversary the right side of Deployed lies under 2^-99,** at all caps and a = 200. -/
theorem right_side_small (l : Leaves TooLong P) {h m : ℕ} (cap : Q ≤ 2 ^ 65) (hh : h ≤ 2 ^ 128) (hm : m ≤ 2 ^ 128) :
    bits 120 + 1.0001 * Q * bits 165 + 2 ^ (0.191 + 200 / 256 : ℝ) * max (endTerm C Q (reduced X C C' Q dealer P) h (17 * m)) (bits 200) ≤ bits 99 := by
  have Q' : (Q : ℝ) ≤ 2 ^ 65 := by exact_mod_cast cap
  have h' : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have m' : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm
  have two : (2 : ℝ) ^ (0.191 + 200 / 256 : ℝ) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
  have e : endTerm C Q (reduced X C C' Q dealer P) h (17 * m) ≤ bits 200 := by
    rw [endTerm, forger_adds_nothing X C C' Q dealer l, zero_add, bits_ofNat 512, bits_ofNat 200]
    push_cast
    refine le_trans (b := (2 ^ 128 + 2 ^ 18 * (17 * 2 ^ 128 + 1) : ℝ) ^ 2 * (1 / 2 ^ 512)) ?_ (by norm_num)
    gcongr
  rw [max_eq_right e, bits_ofNat 120, bits_ofNat 165, bits_ofNat 200, bits_ofNat 99]
  refine le_trans (b := 1 / 2 ^ 120 + 1.0001 * 2 ^ 65 * (1 / 2 ^ 165) + 2 * (1 / 2 ^ 200)) ?_ (by norm_num)
  gcongr

end LargeTables.Witness.Controls

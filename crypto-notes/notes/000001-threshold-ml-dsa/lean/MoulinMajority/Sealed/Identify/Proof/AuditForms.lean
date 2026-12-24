import MoulinMajority.Sealed.Identify.Proof.AuditTop
import MoulinMajority.Sealed.Identify.Proof.AuditLoose
import MoulinMajority.Sealed.Identify.Proof.Forms
/-! # The other claims on the audit -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure.Audit
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sealed.Identify.Row (Top chosen)
open MoulinMajority.Find (rowDraw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Sealed.Identify.One Common.Hop in
theorem alone (h : AuditBinds) : AuditBindsAlone := fun G V D dec n A m v p s ok rd cap hp => by
  obtain ⟨u, w⟩ := One.passed (H := auditedCode dec n) (n := n) direct_joined ⟨fun z => owed_audited z (small_code.1 z), fun z => owed_audited z (small_code.2 z)⟩ cap.1 cap.gains.2
  have e : (cheaters A).audited dec n = _ := funext (audited_code _ n)
  have := h G V D dec (cheaters A) n _ _ p s ok rd (cap.gains.1.under _) hp (e ▸ u) (e ▸ w) cap.opened.1 cap.opened.2
  have same (W : Goal (layered D) (Audited G)) : (model D).adv (.random (Oracle.law G)) G.corrupt W ((coordinating call (fun _ => sample (unif Dig)) (auditedCode dec n)).run A) =
      (model D).adv (.random (Oracle.law G)) G.corrupt W ((cheaters A).audited dec n) := by
    rw [adv_eq', adv_eq', e]
    exact pads_chance _ _ _ _ (run_pads (H := auditedCode dec n) A call fun _ => sample (unif Dig))
  intro c e' a
  simp only [a, same]
  simpa only [slips, c, e', Gains.under, id, one_mul] using this
theorem share : Share := fun G S key K ok => by
  obtain ⟨a, b, ⟨r, c⟩, -⟩ := ok.2.2.2
  simp only [Task.candidates, Task.audits, Task.attempts] at *
  refine ⟨?_, fun z => by rw [if_pos z]; push_cast; linarith⟩
  have : 5 * K.attempts ≤ 4 * (K.attempts + if (Task.batch S key K : Task G).slots = 0 then K.attempts else max 4 (K.attempts / 4)) := by split_ifs <;> omega
  have : (5 * K.attempts : ℝ) ≤ 4 * ((K.attempts + if (Task.batch S key K : Task G).slots = 0 then K.attempts else max 4 (K.attempts / 4) : ℕ) : ℝ) := by exact_mod_cast this
  linarith
theorem lifted {P q : ℕ} [NeZero P] [NeZero q] (hP : (P : ZMod q) = 1) (Λ : ℕ) (R y : ZMod q) (X z : ZMod P) (e x σ : ℤ) (hx : (x : ZMod P) = z + X)
    (hσ : σ = (((P : ℤ) * (R.val + y.val) - q * ((Λ : ZMod P) * X).val - e : ℤ) : ZMod (P * q)).valMinAbs) :
    ∃ v : ℤ, (v : ZMod q) = y + R + ((-(q * Λ) * z : ZMod P).valMinAbs : ℤ) ∧ 2 * |P * v - q * Λ * x - e - σ| ≤ P := by
  have : NeZero (P * q) := ⟨Nat.mul_ne_zero (NeZero.ne P) (NeZero.ne q)⟩
  obtain ⟨j, hj⟩ : ((P * q : ℕ) : ℤ) ∣ σ - ((P : ℤ) * (R.val + y.val) - q * ((Λ : ZMod P) * X).val - e) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, hσ, ZMod.coe_valMinAbs]
  set ρ := (-(q * Λ) * z : ZMod P).valMinAbs
  obtain ⟨i, hi⟩ : (P : ℤ) ∣ ρ + q * Λ * x - q * ((Λ : ZMod P) * X).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ρ, ZMod.coe_valMinAbs, ZMod.natCast_val, ZMod.cast_id', id_eq, hx]; ring
  have e₁ : P * (R.val + y.val + q * j + i) - q * Λ * x - e - σ = ρ := by push_cast at hj; linear_combination -hj - hi
  refine ⟨R.val + y.val + q * j + i, ?_, by
    rw [e₁, Int.abs_eq_natAbs]; exact_mod_cast (Nat.mul_le_mul_left 2 (ZMod.natAbs_valMinAbs_le _)).trans (Nat.mul_div_le _ 2)⟩
  have := congrArg (fun a : ℤ => (a : ZMod q)) hi
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, hP, zero_mul, add_zero, sub_zero, one_mul] at this ⊢
  rw [← this, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_comm R]
theorem one_mod : ((Moulin.P : ℕ) : Fq) = 1 := by
  rw [show Moulin.P = q * 1966080 + 1 by simp only [Moulin.P, q], Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
theorem close : NearIfNotFar := fun G t h o T c far => by
  obtain ⟨u, far⟩ := not_forall.1 far
  obtain ⟨met, small⟩ := Classical.not_imp.1 far
  refine ⟨u, met, fun k hk z x => ?_⟩
  intro n Λ e σ hx
  refine ⟨not_lt.1 fun big => small ⟨k, hk, big⟩, lifted one_mod Λ _ _ _ z _ x σ hx ?_⟩
  have : ((Λ : ℕ) : Moulin.Fp) = if k < 1280 then (t.row.lift1 : Moulin.Fp) else t.row.lift2 := Nat.cast_ite ..
  rw [this]; rfl
theorem small_abs {N : ℕ} [NeZero N] {a : ℕ} (h : a ≤ N / 2) {b : ℤ} : ((b - (b - a) : ℤ) : ZMod N).valMinAbs = a := by
  rw [sub_sub_cancel, Int.cast_natCast, ZMod.valMinAbs_natCast_of_le_half h]
theorem eitherWay : EitherWay := fun G S key K h o c hG ok lt zero => by
  set t : Task G := .batch S key K
  have hb : t.Batch := ⟨ok, _, _, _, rfl⟩
  obtain ⟨-, card, ne⟩ := Find.rounders_facts hG ok rfl
  obtain ⟨i₀, hi₀⟩ : t.rounders.Nonempty := card_pos.1 (by omega)
  let base (k : ℕ) : ℤ := (Moulin.P : ℤ) * ((h.log.roundingSum t (2816 * c + k)).val + (maskAt t o (2816 * c + k)).2.val) -
    q * ((if k < 1280 then (t.row.lift1 : Moulin.Fp) else t.row.lift2) * (maskAt t o (2816 * c + k)).1).val
  let T (a : ℕ) : Seeds G := fun i _ _ => (0, if i = i₀ then both fun k => base k - a else 0)
  have met (a u) : Meets t h (T a) c u := fun i hi => by
    have : c ∈ places t i := by simp [places, hi, lt]
    rw [zero, List.getElem?_map, List.getElem?_idxOf this]; rfl
  have val (a : ℕ) (ha : a ≤ Moulin.P * q / 2) (u : Party G → Dig) (k) (hk : k < 2816) : slip t h o (∑ i ∈ t.rounders, (T a i c (u i)).2) c k = a := by
    have : flat (∑ i ∈ t.rounders, (T a i c (u i)).2) k = base k - a := by
      simp only [T, sum_ite_eq', if_pos hi₀]; unfold flat both; split_ifs with a
      · simp only [nth, dif_pos (show k < 5 * 256 by omega)]
      · simp only [nth, dif_pos (show k - 1280 < 6 * 256 by omega)]; rw [show 1280 + (k - 1280) = k by omega]
    rw [slip, this]; exact small_abs ha
  refine ⟨T (Moulin.P * 2 ^ 20), T 0, ⟨met _ _, fun u _ => ⟨0, by omega, ?_⟩⟩, fun far => ?_⟩
  · rw [val _ (by simp only [Moulin.P, q]; omega) u 0 (by omega)]
    have a := Find.audits_le32 t (Row.attempts_le hb)
    have r : #t.rounders ≤ 128 := (card_le_card fun j hj => Find.mem_old_of_rounder hj).trans ((card_le_card ok.1).trans (Linking.Count.card_on hG _))
    have : (2816 * t.audits * #t.rounders : ℤ) ≤ 2816 * 32 * 128 := by exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left _ a) r
    have p : (0 : ℤ) < Moulin.P ^ 2 := by simp only [Moulin.P]; positivity
    push_cast; nlinarith
  · obtain ⟨k, hk, big⟩ := far 0 (met _ _)
    rw [val 0 (Nat.zero_le _) 0 k hk] at big
    exact absurd big (by simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, not_lt]; positivity)
end MoulinMajority.Sealed.Identify.Sure.Audit

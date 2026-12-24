-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ProgSemNx`.
import MoulinMajority.Adaptive.Static.Proof.Packed.ProgPlace
import MoulinMajority.Adaptive.Static.Proof.Packed.ProgSemFour
open Moulin Moulin.Proof.Nonce
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {V : Dealt}

theorem mix_congr {x x' : ℕ → Fp} {q : ℕ} (hq : q < 256) (h : ∀ v < 256, x v = x' v) : mix x q = mix x' q := by
  rw [mix, mix, if_pos hq, if_pos hq]; exact sum_congr rfl fun v hv => by rw [h v (mem_range.1 hv)]
theorem leadAt_five {p : ℕ} (hp : p < polysPerVector t) (s : ℕ) : leadAt t γ V 5 p s =
    (2 : Fp)⁻¹ * ∑ e : Fin 14, (M e : Fp) * signAt t V (inBlock t 22 e p) s +
      out t 4 (inBlock t 3 0 p) (atSlot t V s) * out t 4 (inBlock t 3 1 p) (atSlot t V s) := by
  rw [leadAt, leading, List.getElem?_map, List.getElem?_range (show p < ahead t 5 from hp)]
  simp only [Option.map_some, Option.elim, if_true, onPoints, List.map_append, List.sum_append, signs_read, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Prog.readZero, add_zero]
  rfl
theorem leadAt_six {p : ℕ} (hp : p < polysPerVector t) (s : ℕ) : leadAt t γ V 6 p s = out t 4 (inBlock t 3 2 p) (atSlot t V s) *
    ∑ e ∈ range 44, (Pal (p / polysPerUnit t % 44) e : Fp) * mixed t (polysPerUnit t * (p / polysPerUnit t - p / polysPerUnit t % 44 + e) + p % polysPerUnit t) (atSlot t V s) := by
  rw [leadAt, leading, List.getElem?_map, List.getElem?_range (show p < ahead t 6 from hp)]
  simp only [Option.map_some, Option.elim, show ¬ (6 = 5) by decide, if_false, onPoints, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Prog.readZero, add_zero, Prog.readSum, Prog.readSmul]
  rfl
variable (h : Ok t) (hz : Sized t)
include h hz
theorem signsOf_block {b e u q : ℕ} (hb : 4 * b < t.attempts) (he : e < 22) (hu : u < 44) (hq : q < 256) :
    signsOf t V (247808 * b + (11264 * e + (256 * u + q))) = signAt t V (inBlock t 22 e (polysPerUnit t * (44 * b + u) + q % polysPerUnit t)) (q / polysPerUnit t) := by
  have hc := c_pos hz
  obtain ⟨e1, e2⟩ := aOf_block hc hb (tries_facts h).2.2 he hu hq
  have lt := unit_lt hu (Nat.mod_lt q hc)
  obtain ⟨d1, d2⟩ := div_mod_of (a := b) lt
  rw [signsOf, ← add_assoc, ← add_assoc, e1, e2, inBlock, show polysPerUnit t * (44 * b + u) + q % polysPerUnit t = 44 * polysPerUnit t * b + (polysPerUnit t * u + q % polysPerUnit t) by ring,
    d1, d2]
omit h in
theorem slot_lt {q : ℕ} (hq : q < 256) : q / polysPerUnit t < t.slots :=
  (Nat.div_lt_iff_lt_mul (c_pos hz)).2 (by have := hz.units.1; rw [mul_comm]; omega)
omit hz in
theorem poly_lt {b u i : ℕ} (hb : 4 * b < t.attempts) (hu : u < 44) (hi : i < polysPerUnit t) : polysPerUnit t * (44 * b + u) + i < polysPerVector t := by
  obtain ⟨-, -, q, hq⟩ := tries_facts h
  rw [B_eq h, hq, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
  have := unit_lt hu hi
  have : 44 * polysPerUnit t * (b + 1) ≤ 44 * polysPerUnit t * q := Nat.mul_le_mul_left _ (by omega)
  nlinarith
variable (hR : Rooted t V) (hM : Masked t γ V) {b : ℕ} (hb : 4 * b < t.attempts)
include hR hb
theorem signs_pm {n : ℕ} (hn : n < 247808) : signsOf t V (247808 * b + n) = 1 ∨ signsOf t V (247808 * b + n) = -1 := by
  have := signsOf_block (V := V) h hz hb (e := n / 11264) (u := n % 11264 / 256) (q := n % 256) (by omega) (by omega) (by omega)
  rw [show 11264 * (n / 11264) + (256 * (n % 11264 / 256) + n % 256) = n by omega] at this
  rw [this]
  have lt := inBlock_lt h hz (show n / 11264 < 22 by omega)
    (poly_lt h hb (show n % 11264 / 256 < 44 by omega) (Nat.mod_lt (n % 256) (c_pos hz)))
  exact sign_pm hR (by rw [roots]; omega) (slot_lt hz (by omega))
include hM
theorem tv_at {u q : ℕ} (hu : u < 44) (hq : q < 256) : leadAt t γ V 5 (polysPerUnit t * (44 * b + u) + q % polysPerUnit t) (q / polysPerUnit t) =
    (tv ((blockOf (signsOf t V) b).2 (.ofNat _ (256 * u + q))) : Fp) := by
  have hp := poly_lt h hb hu (Nat.mod_lt q (c_pos hz))
  have hs := slot_lt hz hq
  have val : ((Fin.ofNat 11264 (256 * u + q) : Fin 11264) : ℕ) = 256 * u + q := by simp only [Fin.val_ofNat]; omega
  rw [leadAt_five hp, lb_at h hz hM hp hs, lc_at h hz hM hp hs, ← Prog.blockOf_shift,
    ← Prog.coord_val _ (fun n hn => signs_pm h hz hR hb hn), val]
  have e1 (e : Fin 14) := signsOf_block (V := V) h hz hb (show (e : ℕ) < 22 by omega) hu hq
  simp only [e1]
  congr 2
  exact sum_congr rfl fun e he => by rw [signsOf_block h hz hb (by have := (mem_Ico.1 he).2; omega) hu hq]
theorem mixed_at (hk : Kron) {u q : ℕ} (hu : u < 44) (hq : q < 256) :
    mixed t (polysPerUnit t * (44 * b + u) + q % polysPerUnit t) (atSlot t V (q / polysPerUnit t)) =
      mix (fun v => (tv ((blockOf (signsOf t V) b).2 (.ofNat _ (256 * u + v))) : Fp)) q := by
  have hc := c_pos hz
  set X := fun e => mixed t (polysPerUnit t * (44 * b + u) + e % polysPerUnit t) (atSlot t V (e / polysPerUnit t))
  rw [mix_congr hq (x' := unmix X) fun v hv => ?_, (hk.1 X q).2]
  rw [← tv_at h hz hR hM hb hu hv, hM.mixed _ (poly_lt h hb hu (Nat.mod_lt v hc)) _ (slot_lt hz hv),
    (div_mod_of (Nat.mod_lt v hc)).2, Nat.add_sub_cancel, Nat.div_add_mod]
theorem nx_at (hk : Kron) {u q : ℕ} (hu : u < 44) (hq : q < 256) :
    nonceSlot t (γ 3) (polysPerUnit t * (44 * b + u) + q % polysPerUnit t) (q / polysPerUnit t) V = (Block.nonce (blockOf (signsOf t V) b) (.ofNat _ (256 * u + q)) : Fp) := by
  have hc := c_pos hz
  have hp := poly_lt h hb hu (Nat.mod_lt q hc)
  have hs := slot_lt hz hq
  have val : ((Fin.ofNat 11264 (256 * u + q) : Fin 11264) : ℕ) = 256 * u + q := by simp only [Fin.val_ofNat]; omega
  obtain ⟨d1, d2⟩ := div_mod_of (a := 44 * b + u) (Nat.mod_lt q hc)
  have e := hM.nx _ hp _ hs
  rw [leadAt_six hp, sg_at h hz hM hp hs, d1, d2, show (44 * b + u) % 44 = u by omega, show 44 * b + u - u = 44 * b by omega,
    ← signsOf_block h hz hb (by decide) hu hq, sum_congr rfl fun e he => by rw [mixed_at h hz hR hM hb hk (mem_range.1 he) hq]] at e
  have k2 := hk.2 (fun n => (tv ((blockOf (signsOf t V) b).2 (.ofNat _ n)) : Fp)) (.ofNat _ (256 * u + q))
  rw [val, show (256 * u + q) / 256 = u by omega, show (256 * u + q) % 256 = q by omega] at k2
  refine (show _ = nonceSlot t (γ 3) _ _ (atSlot t V (q / polysPerUnit t)) from rfl).trans (e.symm.trans ?_)
  rw [← k2, Block.nonce]
  push_cast
  rw [Prog.blockOf_fst, val, add_assoc, Prog.sign_isOne (signs_pm h hz hR hb (by omega))]
  exact congrArg _ (sum_congr rfl fun x _ => by rw [show Fin.ofNat 11264 (x : ℕ) = x from Fin.ext (by simp)])
end MoulinMajority.Adaptive.Packed.Prog

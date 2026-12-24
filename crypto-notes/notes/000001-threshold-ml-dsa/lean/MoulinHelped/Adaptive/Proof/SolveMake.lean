import Moulin.Proof.Signer.Whole.AlgRingMul
import MoulinHelped.Adaptive.Proof.SolveRules
import MoulinHelped.Adaptive.Static.Proof.Programs.MakeShape
/-! # The kept values behind the outputs of a key generation -/
open Moulin
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Shared.Games Moulin.Proof Moulin.Proof.Up.Alg

theorem mirror_neg (g : ℕ → Fp) {m : Fin 256} (h : (-m).val + m.val = 256) : mirror g (-m) = -mirror g m := by
  unfold mirror
  split_ifs
  any_goals omega
  · rw [neg_neg]; congr 1; omega
  · rw [neg_zero]
  · congr 2; omega
theorem ntt_mirror (g : ℕ → Fp) (k : Fin 256) : ntt (mirror g) k.rev = ntt (mirror g) k := by
  simp only [ntt, smul_eq_mul, pow_mul _ (2 * _ + 1), slot_rev]
  rw [← Equiv.sum_comp (Equiv.neg (Fin 256)) fun i => (psi ^ (2 * k.val + 1)) ^ i.val * mirror g i]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.neg_apply]
  by_cases h : m = 0
  · simp [h]
  · have h1 : (-m).val + m.val = 256 := by
      have := m.2; have : m.val ≠ 0 := fun e => h (Fin.ext e)
      rw [Fin.val_neg, if_neg h]; omega
    have h2 : (psi ^ (2 * k.val + 1)) ^ (-m).val * (psi ^ (2 * k.val + 1)) ^ m.val = -1 := by
      rw [← pow_add, h1, slot_pow]
    have h3 : (psi ^ (2 * k.val + 1)) ^ m.val ≠ 0 := pow_ne_zero _ (pow_ne_zero _ psi_ne)
    rw [inv_pow, inv_pow, eq_div_of_mul_eq h3 h2, mirror_neg g h1]
    ring
theorem linear_intt (a : Fin 256 → Affine) (k : Fin 256) (U : Dealt) : (intt a k).linear U = intt (fun i => (a i).linear U) k := by
  have e (s : Finset (Fin 256)) (x : Fin 256 → Affine) : (∑ i ∈ s, x i).linear U = ∑ i ∈ s, (x i).linear U := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => rw [sum_insert hi, sum_insert hi, ← ih]; rfl
  unfold intt
  show (256 : Fp)⁻¹ • (∑ i, _ : Affine).linear U = _
  rw [e]; rfl
/-- The autocorrelation from its 128 kept values. -/
def fromHalf (half : ℕ → Affine) : ℕ → Affine := below 128 fun i => intt (fun k => half (if k.val < 128 then k else 255 - k)) (.ofNat 256 i)

variable [Bad] (r : Row)
theorem fromHalf_linear {n : ℕ} {half : ℕ → Affine} (h : Cells n 128 half) {U : Dealt} {g : ℕ → Fp}
    (hU : ∀ k < 128, U true (n + k) = ntt (mirror g) (.ofNat 256 k)) (i : ℕ) : (fromHalf half i).linear U = if i < 128 then g i else 0 := by
  unfold fromHalf below
  split_ifs with hi
  swap
  · rfl
  have e : (fun k : Fin 256 => (half (if k.val < 128 then k else 255 - k)).linear U) = ntt (mirror g) := funext fun k => by
    have hk := k.2
    rw [h.linear]
    by_cases c : k.val < 128
    · rw [if_pos c, if_pos c, hU _ c]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hk)
    · rw [if_neg c, if_pos (by omega), hU _ (by omega), ← ntt_mirror g k]
      congr 1; exact Fin.ext (by rw [Fin.val_ofNat, Fin.val_rev]; omega)
  have v : (Fin.ofNat 256 i).val = i := Nat.mod_eq_of_lt (by omega)
  rw [linear_intt, e, intt_ntt, mirror, v, if_pos hi]
theorem lays_pure {α : Type} {a : α} {n : ℕ} {l : ℕ → α → Prop} (h : l n a) : (pure a : Program Affine α).Lays n l := h
attribute [local irreducible] Program.Lays Program.Uses Program.Plain
theorem lays_gram (s : ℕ → Affine) (n : ℕ) : (gram r s).Lays n fun m z => m = n + 128 ∧ ∃ half, Cells n 128 half ∧ z.1 = fromHalf half := by
  unfold gram
  refine Program.Lays.bind (lays_masked.mono fun m half h => ?_)
  exact Program.Plain.bind_lays ((uses_masked (last := fun _ => True) fun _ => trivial).plain (by simp)) fun a => lays_pure ⟨h.1, half, h.2, rfl⟩
theorem lays_keyTest (c : ℕ → Num Affine) (x : ℕ → Affine) (hc : ∀ i, (c i).g = 22) (n : ℕ) : (keyTest r c x).Lays n fun _ z => Cells n 2 z := by
  unfold keyTest
  refine Program.Plain.bind_lays ((uses_tell (last := fun _ => True) fun _ => trivial).plain rfl) fun o => ?_
  refine Program.Plain.bind_lays ?_ fun l => lays_masked.mono fun _ _ h => h.2
  refine (uses_all (n := 4) (s := 4) (w := 21) (cl := 38) (pr := 38) (m := fun b => if b then 0 else 38)
    (l := fun _ _ => True) fun n _ => ?_).plain (by simp)
  have hl : ∀ k, ((c (n / 2)).segments k).length = 22 := fun k => by simp [Num.segments, hc]
  refine Program.Uses.map ((uses_rounds 4 _).mono le_rfl ?_ ?_ ?_ ?_ fun _ _ => trivial)
  · rw [hl]
  · rw [hl]; decide
  · rw [hl]; decide
  · intro b; rw [hl]; cases b <;> decide
attribute [local irreducible] Num.less trits maskedOpen gram keyTest in
theorem lays_making (e : ℕ → Affine) : (keygenProgram r (cell true) e).Lays 5665 fun _ out => ∃ tied half bits,
    Cells 5665 4352 tied ∧ Cells 10017 128 half ∧ Cells 10145 2 bits ∧ out.shared = fun
      | .key => fun i => if i < 2816 then tied i else fromHalf half (i - 2816) | .quotient => after 2816 tied | .testBits => bits
      | .tieMask => below 21 (cell true) | .seedCoin => below 12 (after 21 (cell true))
      | .macKeys => below 2968 (after 10147 (cell true)) | .tagTest => below 56 (after 13115 (cell true)) | _ => 0 := by
  unfold keygenProgram
  have hgates := uses_all (n := 6) (s := 7) (w := 22) (cl := 62) (pr := 61) (m := fun b => if b then 0 else 61)
    (l := fun _ (_ : (ℕ → Affine) × Fp) => True)
    (p := fun c => gateProg (after (30720 + 44 * c) fun i => bit (e i))) fun c _ => uses_gate _
  refine Program.Lays.bind ((Program.Lays.par_left (l := fun m z => m = 10145 ∧ Cells 5665 4352 z.1 ∧ ∃ half, Cells 10017 128 half ∧ z.2.1 = fromHalf half)
    ?_ (hgates.plain (by simp))).mono fun m z h => ?_)
  · refine Program.Plain.bind_lays ((uses_trits 5632 _).plain rfl) fun t => ?_
    exact (Program.Lays.par_then (s := 0) (n₁ := 10017) (uses_masked (last := fun _ => True) fun _ => trivial) trivial
      (l₁ := Cells 5665 4352) lays_masked (lays_gram r _ 10017)).mono fun m z h => ⟨h.2.1, h.1, h.2.2⟩
  obtain ⟨⟨tied, gm, x1⟩, gates⟩ := z
  obtain ⟨rfl, h1, half, h2, h3⟩ := h
  dsimp only at h1 h3
  subst h3
  refine Program.Lays.bind (lays_need fun _ => ?_)
  exact Program.Lays.bind ((lays_keyTest r _ _ (fun _ => rfl) 10145).mono fun _ bits h => lays_pure ⟨tied, half, bits, h1, h2, h, rfl⟩)

attribute [local irreducible] keygenProgram in
theorem laidMake : LaidMake := by
  intro r e
  refine (lays_making r e).mono fun _ out h total U hz hU x k => ?_
  obtain ⟨tied, half, bits, h1, h2, h3, ho⟩ := h
  have at' {n : ℕ} (h : n < 13171) := hU n h
  simp only [keptMake] at at'
  have cellU (n : ℕ) : (cell true n).linear U = U true n := rfl
  have none {x : Output} (h : sizeMake x ≤ k) : (0 : Affine).linear U = (total x k).1 := (hz x k h).symm
  rw [ho]
  cases x with
  | key =>
    dsimp only
    split_ifs with c
    · rw [h1.linear, if_pos (by omega), at' (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        Nat.add_sub_cancel_left]
    · rw [fromHalf_linear h2 (g := fun i => (total .key (2816 + i)).1) fun j hj => by
        rw [at' (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
          Nat.add_sub_cancel_left]]
      split_ifs with c'
      · rw [show 2816 + (k - 2816) = k by omega]
      · exact (hz .key k (by simp only [sizeMake]; omega)).symm
  | quotient =>
    show (tied (2816 + k)).linear U = _
    rw [h1.linear]
    split_ifs with c
    · rw [at' (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show 5665 + (2816 + k) - 8481 = k by omega]
    · exact (hz .quotient k (by simp only [sizeMake]; omega)).symm
  | testBits =>
    show (bits k).linear U = _
    rw [h3.linear]
    split_ifs with c
    · rw [at' (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), Nat.add_sub_cancel_left]
    · exact (hz .testBits k (by simp only [sizeMake]; omega)).symm
  | tieMask =>
    show (if k < 21 then cell true k else 0).linear U = _
    split_ifs with c
    · rw [cellU, at' (by omega), if_pos c]
    · exact none (by simp only [sizeMake]; omega)
  | seedCoin =>
    show (if k < 12 then cell true (21 + k) else 0).linear U = _
    split_ifs with c
    · rw [cellU, at' (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · exact none (by simp only [sizeMake]; omega)
  | macKeys =>
    show (if k < 2968 then cell true (10147 + k) else 0).linear U = _
    split_ifs with c
    · rw [cellU, at' (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · exact none (by simp only [sizeMake]; omega)
  | tagTest =>
    show (if k < 56 then cell true (13115 + k) else 0).linear U = _
    split_ifs with c
    · rw [cellU, at' (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
    · exact none (by simp only [sizeMake]; omega)
  | _ => exact none (Nat.zero_le _)
end MoulinHelped.Adaptive.Patch

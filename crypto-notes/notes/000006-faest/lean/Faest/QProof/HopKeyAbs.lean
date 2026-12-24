import Faest.QProof.HopKeyMath
import Faest.Proof.ProbBasic
import Faest.Spec.QReductions
import Faest.Spec.Instances
/-! Key generation as a sum over valid keys, and the lossy-key algebra. -/
namespace Faest
open Prog Enum
namespace Ctx
variable {C : Ctx}

def goodKey (k : C.Key) : Bool := !(k.getLsbD 0 && k.getLsbD 1)
def mkKey (p : Fin 3 × BitVec (C.P.lam - 2)) : C.Key := BitVec.ofNat _ (4 * p.2.toNat + p.1.val)

theorem pow_split (hl : 2 ≤ C.P.lam) : 2 ^ C.P.lam = 4 * 2 ^ (C.P.lam - 2) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hl
  rw [hn, Nat.pow_add, Nat.add_sub_cancel_left]

theorem goodKey_iff (k : C.Key) : goodKey k = true ↔ k.toNat % 4 ≠ 3 := by
  simp only [goodKey, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  simp; omega

theorem good_perm (hl : 2 ≤ C.P.lam) :
    ((elems : List (Fin 3 × BitVec (C.P.lam - 2))).map mkKey).Perm (elems.filter goodKey) := by
  have hp := pow_split hl
  have ht : ∀ a : Fin 3 × BitVec (C.P.lam - 2), (mkKey a).toNat = 4 * a.2.toNat + a.1.val := fun a => by
    have := a.2.isLt; have := a.1.isLt
    simp only [mkKey, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine (List.perm_ext_iff_of_nodup (nodup_map_of_inj nodup fun a b h => ?_) (nodup.filter _)).2 fun k => ?_
  · have := congrArg BitVec.toNat h
    rw [ht, ht] at this
    have := a.1.isLt; have := b.1.isLt
    exact Prod.ext (Fin.ext (by omega)) (BitVec.eq_of_toNat_eq (by omega))
  · simp only [List.mem_map, List.mem_filter, complete, true_and, goodKey_iff]
    constructor
    · rintro ⟨a, rfl⟩; rw [ht]; have := a.1.isLt; omega
    · intro h
      have := k.isLt
      refine ⟨(⟨k.toNat % 4, by omega⟩, BitVec.ofNat _ (k.toNat / 4)), BitVec.eq_of_toNat_eq ?_⟩
      rw [ht]; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega

def validList (pk : PK C.P) : List C.Key := elems.filter (C.validKey pk)

theorem validList_le (hl : 2 ≤ C.P.lam) (pk : PK C.P) : 4 * (validList pk).length ≤ 3 * 2 ^ C.P.lam := by
  have h1 := (good_perm hl).length_eq
  have h2 : (validList pk).length ≤ (elems.filter (goodKey (C := C))).length := by
    rw [validList, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_mono_left fun k _ h => by simp only [validKey, Bool.and_eq_true] at h; exact h.1
  have h3 : (elems : List (Fin 3 × BitVec (C.P.lam - 2))).length = 3 * 2 ^ (C.P.lam - 2) := by
    have := card_prod (α := Fin 3) (β := BitVec (C.P.lam - 2)); rwa [card_fin, card_bitVec] at this
  rw [List.length_map] at h1
  have := pow_split hl; omega

theorem keyGen_sum (hl : 2 ≤ C.P.lam) (g : C.Key × PK C.P → Rat) :
    C.qRho * (C.keyGen (S := Sig.empty)).expect g =
      avg fun x => avg fun y => lsum (validList ⟨x, y⟩) fun k => g (k, ⟨x, y⟩) := by
  simp only [Ctx.keyGen, expect_unif, expect_bind, expect_bits, expect_pure]
  refine Eq.trans (congrArg (C.qRho * ·) (avg_prod (fun p : Fin 3 × BitVec (C.P.lam - 2) =>
    avg fun x => g (mkKey p, ⟨x, C.owf x (mkKey p)⟩))).symm) ?_
  show C.qRho * _ = _
  rw [avg_comm, ← avg_mul_left]
  refine avg_congr fun x => ?_
  have e1 : lsum elems (fun p : Fin 3 × BitVec (C.P.lam - 2) => g (mkKey p, ⟨x, C.owf x (mkKey p)⟩)) =
      lsum elems fun y => lsum (validList ⟨x, y⟩) fun k => g (k, ⟨x, y⟩) := by
    rw [← lsum_map elems mkKey fun k => g (k, ⟨x, C.owf x k⟩), lsum_perm (good_perm hl)]
    simp only [validList, lsum_filter]
    rw [lsum_comm]
    refine lsum_congr fun k _ => ?_
    rw [lsum_congr (g := fun y => ind (y = C.owf x k) * if goodKey k then g (k, ⟨x, C.owf x k⟩) else 0)
      fun y _ => by
        by_cases c : y = C.owf x k
        · subst c; rw [ind_true rfl]; simp [validKey, goodKey]
        · rw [ind_false c]; simp [validKey, Ne.symm c],
      lsum_mul_right, lsum_ind_eq_of_nodup nodup, ind_true (complete _), Rat.one_mul]
  have h1 : (0 : Rat) < 2 ^ (C.P.lam - 2) := Rat.pow_pos (by decide)
  have h2 : (0 : Rat) < 2 ^ C.P.ny := Rat.pow_pos (by decide)
  simp only [avg, e1, card_prod, card_fin, card_bitVec, qRho]
  push_cast
  grind

theorem qRho_pos : 0 < C.qRho := by
  have h1 : (0 : Rat) < 2 ^ (C.P.lam - 2) := Rat.pow_pos (by decide)
  have h2 : (0 : Rat) < 2 ^ C.P.ny := Rat.pow_pos (by decide)
  rw [qRho, Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.2 h2)

/-- The hop for an abstract value `p pk sel`. -/
theorem key_abs [GF.IsField C.P.lam] (hl : 2 ≤ C.P.lam) (p : PK C.P → (C.Key → Bool) → Rat)
    (hp : ∀ pk f, 0 ≤ p pk f) {η ε adv : Rat} (h0 : 0 ≤ η) (hη : (1 + η) * C.qRho < 1)
    (hε : avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) * p ⟨x, y⟩ fun _ => false) ≤ ε)
    (B : PK C.P → Rat) (hB : ∀ pk, B pk = avg fun s : Fin (C.P.lam + 1) => avg fun a => avg fun b =>
      p pk fun k' => C.validKey pk k' && hsel s.val a b k')
    (hadv : (C.keyGen (S := Sig.empty)).expect (fun kp => B kp.2) -
      (1 + η) * avg (fun x => avg fun y => B ⟨x, y⟩) ≤ adv) :
    (C.keyGen (S := Sig.empty)).expect (fun kp => p kp.2 (· == kp.1)) ≤
      16 * (C.P.lam + 1) / 3 * ((1 + η) * ε + adv) / (1 - (1 + η) * C.qRho) := by
  have hr := qRho_pos (C := C)
  have B0 : ∀ pk, 0 ≤ B pk := fun pk => by
    rw [hB]; exact avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => hp _ _
  have a1 : C.qRho * (C.keyGen (S := Sig.empty)).expect (fun kp => p kp.2 (· == kp.1)) ≤
      16 * (C.P.lam + 1) / 3 * (C.qRho * (C.keyGen (S := Sig.empty)).expect fun kp => B kp.2) := by
    rw [keyGen_sum hl, keyGen_sum hl, ← avg_mul_left]
    refine avg_mono fun x => ?_
    rw [← avg_mul_left]
    refine avg_mono fun y => ?_
    simp only [hB]
    exact isolate (C.validKey ⟨x, y⟩) (p ⟨x, y⟩) (hp _) (validList_le hl _)
  have a2 : avg (fun x => avg fun y => B ⟨x, y⟩) ≤
      C.qRho * (C.keyGen (S := Sig.empty)).expect (fun kp => B kp.2) + ε := by
    rw [keyGen_sum hl]
    refine Rat.le_trans ?_ (Rat.add_le_add_left.2 hε)
    rw [← avg_add]
    refine avg_mono fun x => ?_
    rw [← avg_add]
    refine avg_mono fun y => ?_
    by_cases c : ∀ k, C.validKey ⟨x, y⟩ k = false
    · have := lsum_nonneg (l := validList ⟨x, y⟩) (f := fun _ => B ⟨x, y⟩) fun _ _ => B0 _
      have e : B ⟨x, y⟩ = p ⟨x, y⟩ fun _ => false := by simp [hB, c]
      rw [ind_true c, Rat.one_mul, ← e]; grind
    · obtain ⟨k, hk⟩ := Classical.not_forall.1 c
      have := le_lsum_of_mem (l := validList ⟨x, y⟩) (f := fun _ => B ⟨x, y⟩) (fun _ _ => B0 _) (a := k)
        (by simpa [validList, complete] using hk)
      rw [ind_false c]; simpa using this
  have hn : (0 : Rat) ≤ 16 * (C.P.lam + 1) / 3 := by have := Rat.natCast_nonneg (a := C.P.lam); grind
  generalize (16 * ((C.P.lam : Rat) + 1) / 3) = κ at *
  generalize (C.keyGen (S := Sig.empty)).expect (fun kp => p kp.2 (· == kp.1)) = X at *
  generalize (C.keyGen (S := Sig.empty)).expect (fun kp => B kp.2) = P at *
  generalize avg (fun x => avg fun y => B ⟨x, y⟩) = Q at *
  generalize C.qRho = ρ at *
  have b1 : X ≤ κ * P := Rat.not_lt.1 fun h => by
    have := Rat.mul_pos hr (show 0 < X - κ * P by grind); grind
  have b2 := Rat.mul_le_mul_of_nonneg_left a2 (show 0 ≤ 1 + η by grind)
  have hd : 0 < 1 - (1 + η) * ρ := by grind
  have b3 : P * (1 - (1 + η) * ρ) ≤ (1 + η) * ε + adv := by grind
  have b4 := div_le_div_right' (Rat.le_of_lt hd) (Rat.mul_le_mul_of_nonneg_left b3 hn)
  have e : κ * (P * (1 - (1 + η) * ρ)) / (1 - (1 + η) * ρ) = κ * P := by grind
  rw [e] at b4
  exact Rat.le_trans b1 b4

end Ctx

theorem qRho_le (s : ParamSet) (T : Tables s.params) (b : Bool) : (faest s T b).qRho ≤ 3 / 4 := by
  show (3 : Rat) * 2 ^ (s.params.lam - 2) / 2 ^ s.params.ny ≤ 3 / 4
  cases s <;> decide +kernel

theorem qRho_lt (s : ParamSet) (T : Tables s.params) (b : Bool) {η : Rat} (h0 : 0 ≤ η) (h : η ≤ 1 / 8) :
    (1 + η) * (faest s T b).qRho < 1 := by
  have h1 := qRho_le s T b
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + η by grind)
  grind

end Faest

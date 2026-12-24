import Aggregate.Kernel.Proof.Frobenius
import Refine.Aggregate.Proof.Unpack.Basic
/-! # Values of the packed lists, as numbers of 256 bits -/

namespace Refine.Aggregate.Unpack

open Packed Packed.Dec Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Kernel
open Aggregate.Iop.Fidelity.Tie (Limbs valQ)

/-- The four limbs of a number. -/
def unp (n : Nat) : Limbs := (limbAt n 0, limbAt n 64, limbAt n 128, limbAt n 192)

theorem unp_pack (q : Q) : unp (pack q) = Dec.limbsOf q := by
  have := q.a.toNat_lt; have := q.b.toNat_lt; have := q.c.toNat_lt; have := q.d.toNat_lt
  simp only [unp, Dec.limbsOf, limbAt_eq, pack_eq, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem pack_unp {n : Nat} (h : n < 2 ^ 256) : pack (valQ (unp n)) = n := by
  have w : ∀ x, (x % 2 ^ 64).toUInt64.toNat = x % 2 ^ 64 := fun x => Nat.mod_mod _ _
  simp only [unp, valQ, Q.of4, limbAt_eq, pack_eq, w]
  omega

theorem unp_of {v : Limbs} (h : v.1 < 2 ^ 64 ∧ v.2.1 < 2 ^ 64 ∧ v.2.2.1 < 2 ^ 64 ∧ v.2.2.2 < 2 ^ 64) : unp (pack (valQ v)) = v := by
  have w : ∀ x, x < 2 ^ 64 → x.toUInt64.toNat = x := fun x hx => Nat.mod_eq_of_lt hx
  rw [unp_pack, Dec.limbsOf, valQ, Q.of4, w _ h.1, w _ h.2.1, w _ h.2.2.1, w _ h.2.2.2]

theorem mulL_unp {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : mulL (unp a) (unp b) = unp (nmul a b) := by
  rw [mulL, ← unp_pack, ← nmul_pack, pack_unp ha, pack_unp hb]

theorem mulK_unp {a k : Nat} (ha : a < 2 ^ 256) (hk : k < 2 ^ 64) : mulK (unp a) k = unp (nmul a k) := by
  have e : unp k = (k, 0, 0, 0) := by
    simp only [unp, limbAt_eq, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  rw [← mulL_unp ha (hk.trans (by norm_num)), e]
  rfl

theorem atLimb_one : ∀ l < 4, atLimb l 1 = unp (2 ^ (64 * l)) ∧ 2 ^ (64 * l) < 2 ^ 256 := by decide +kernel

theorem frobInv_eq {z a : Nat} (hz : z < 64) (ha : a < 64) : frobInv (2 ^ z) a = uEnt a z ∧ uEnt a z < 2 ^ 64 := by
  have run : ∀ n i (x : UInt64), iter (fun _ y => kmulN y y) n i x.toNat = (Nat.repeat (fun x => kmul x x) n x).toNat := fun n => by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro i x
      rw [iter_add _ n 1, ih]
      simp [iter, kmulN, Nat.repeat]
  have e := uEnt_eq z hz ((64 - a) % 64) (Nat.mod_lt _ (by decide))
  rw [show (64 - (64 - a) % 64) % 64 = a by omega] at e
  refine ⟨?_, e ▸ UInt64.toNat_lt _⟩
  rw [e, ← run _ 0, frobInv]
  exact congrArg _ (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hz)).symm

/-! ## The Cantor basis -/

theorem kmulN_eq {x : Nat} (h : x < 2 ^ 64) : kmulN x x = red (cl x x) := by
  rw [kmulN, ← words_mul, show x.toUInt64.toNat = x from Nat.mod_eq_of_lt h]

/-- The step of `eliminate`, on a list. -/
def elimStep (pv : List (Nat × Nat)) (k : Nat) (t : Nat × Nat) (κ : Nat × Nat → Bool) : Bool :=
  cond (Nat.beq (t.1 / 2 ^ (63 - k) % 2) 1)
    (lit (t.1 ^^^ (pv.getD (63 - k) (0, 0)).1) fun a => lit (t.2 ^^^ (pv.getD (63 - k) (0, 0)).2) fun b => κ (a, b)) (κ t)

theorem elim_sim {pv : List (Nat × Nat)} {v p κ} (h : loopK (elimStep pv) 64 0 (v, p) κ = true) : κ (eliminate pv.toArray v p) = true := by
  obtain ⟨w, rfl, e⟩ := loop_sim (Rel := fun _ w t => w = t) (step := fun k t => if t.1 / 2 ^ (63 - k) % 2 = 1 then
      (t.1 ^^^ (pv.toArray.getD (63 - k) (0, 0)).1, t.2 ^^^ (pv.toArray.getD (63 - k) (0, 0)).2) else t) (fun k w t κ r e => by
    subst r
    refine ⟨_, rfl, ?_⟩
    unfold elimStep at e
    dsimp only
    by_cases c : w.1 / 2 ^ (63 - k) % 2 = 1
    · rw [c] at e; rw [if_pos c]; simpa [lit_eq] using e
    · rw [show Nat.beq (w.1 / 2 ^ (63 - k) % 2) 1 = false from Bool.eq_false_iff.2 fun x => c (Nat.eq_of_beq_eq_true x)] at e; rwa [if_neg c]) 64 0 _ _ κ rfl h
  exact e

/-- Hands on the list with entry i replaced, with no work left in it. -/
def setL {α : Type} (x : α) : List α → Nat → (List α → Bool) → Bool
  | [], _, κ => κ []
  | _ :: l, 0, κ => κ (x :: l)
  | a :: l, i + 1, κ => setL x l i fun r => κ (a :: r)

theorem setL_eq {α : Type} (x : α) : ∀ l i κ, setL x l i κ = κ (l.set i x)
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, _ => setL_eq x l i _

noncomputable def pivotK (j : Nat) (pv : List (Nat × Nat)) (κ : List (Nat × Nat) → Bool) : Bool :=
  Nat.blt j 64 && lit (2 ^ j) fun x => lit (red (cl x x) ^^^ x) fun y =>
    loopK (elimStep pv) 64 0 (y, x) fun r => lit (topBit r.1 63) fun i => setL r pv i κ

noncomputable def cantorK (pv : List (Nat × Nat)) (i : Nat) (b : List Nat) (κ : List Nat → Bool) : Bool :=
  lit (b.getD (i - 1) 0) fun x => loopK (elimStep pv) 64 0 (x, 0) fun r => lit r.2 fun y => setL y b i κ

def cantorL : List Nat := [0x1, 0x19c9369f278adc02, 0xa181e7d66f5ff794, 0x5db84357ce785d08, 0xb973d466f5c9d0ca, 0x521ac889831a075e,
  0x33ce8beddc8a656, 0xb5846c4e07b91010, 0x4087b8cbb37a32ec, 0xd0d3888c0ae17c, 0xafd5ac70237f2222, 0xe3f5af99cc3aaaf8,
  0x5a1db3b16a0b58b8, 0x9947c54fe7ee248, 0xe8eaf0e0068f544, 0xa2a113500b4b4f5a, 0xe96f9805d6ce0bb0, 0x53496f8b5c9edd4c,
  0xad325cb6f4ac2a9e, 0x4a8dcf8bd7ede826, 0xa3e9c552b6434210, 0x5fa92ad9c9bc7ed0, 0xa389f910cd7734de, 0xe916f3dfca4609d8,
  0xf89578714bd28f96, 0x564dda59237a3352, 0xad33bc6cc75aed38, 0x57a3104fcd0e5f34, 0xb0f502e4cd60039a, 0xeb42e79f91f49f8c,
  0x54e5bf3774b3f850, 0xb66864e6ec14b4d2, 0xed57ce778f0d6244, 0x523aaf9d6148ba24, 0xa8fcbfaac14940c6, 0xe503eacfcef77780,
  0xf3746c7b5183a372, 0xec50d77d2f416218, 0xf9cdf54569fe87e6, 0xe576269915705e2c, 0xee2a197148fa8c72, 0x49e31453575f365a,
  0xb86698d88add0bc0, 0x4f35fb218e7f37c0, 0xa306feea8a242832, 0x5e5f06a9daead6e6, 0xbe13089ecc784ea0, 0xfe1a10738739c892,
  0xe2266ceb0c5bc774, 0xf490e6ed40d1dd1a, 0xf3f5f515077e92f0, 0x467c20312e7eb0f0, 0xb06caa4295d350c2, 0x5c5916d98a583c16,
  0xa04de5b4c7a1ceac, 0x41430183d6e85ec0, 0xb361d8dabe3b3632, 0x4357375d88b88b56, 0xb057dcc8a19fbc9c, 0xf26e1791be4b37c2,
  0xe9f744031bfe63e4, 0xe50803875e9ab776, 0x44ee098f4d56753e, 0x9dc338f8399031b4]

theorem cantor_run : loopK pivotK 63 1 (List.replicate 64 (0, 0)) (fun pv =>
    loopK (cantorK pv) 63 1 (List.replicate 64 1) (eqL cantorL)) = true := by decide +kernel

theorem cantor_eq : cantor = cantorL.toArray := by
  obtain ⟨pv, e, h⟩ := loop_sim (step := pivotStep) (Rel := fun _ w t => t = w.toArray) (fun j w t κ r e => by
    subst r
    rw [pivotK, Bool.and_eq_true, Nat.blt_eq, lit_eq, lit_eq] at e
    have := elim_sim e.2
    rw [lit_eq, setL_eq, ← kmulN_eq (Nat.pow_lt_pow_right (by decide) e.1)] at this
    exact ⟨_, by simp [pivotStep], this⟩) 63 1 _ (Array.replicate 64 (0, 0)) _ rfl cantor_run
  obtain ⟨b, e', h'⟩ := loop_sim (step := Dec.cantorStep pv.toArray) (Rel := fun _ w t => t = w.toArray) (fun j w t κ r e => by
    subst r
    rw [cantorK, lit_eq] at e
    have := elim_sim e
    rw [lit_eq, setL_eq] at this
    exact ⟨_, by simp [Dec.cantorStep], this⟩) 63 1 _ (Array.replicate 64 1) _ rfl h
  rw [cantor, pivots, e, e', eqL_eq h']

end Refine.Aggregate.Unpack

import RowVerifier.ArithmeticValues
import CellCircuit.BuiltFieldClosure
import TowerProofs.FieldBridge
import TowerProofs.BuiltBasis
import TowerProofs.IopInstances
/-! The field, its constants and the numbers of the row: the instance (F3, C3) that the text defines. -/
open Finset Classical
namespace CompiledCircuits.BlakeRowVerifier
open TowerField TowerProofs TowerProofs.SlotPrograms TowerProofs.IP
attribute [local irreducible] instFintypeQ
/-- words inside Q -/
noncomputable def eQ : Emb Q where
  φ := io CellTableRel.thQ
  z := Q.of 0xb6f8a0321b6aeaac7a3d0c4972949d72
  xor := io_xor _ CharTwo.two_eq_zero
  mul := io_mul _ CharTwo.two_eq_zero CellTableRel.th_root
  one := io_one _
  zz := by
    rw [show io CellTableRel.thQ WW = CellTableRel.thQ ^ 61 by simp [io, WW, BitVec.getLsbD_twoPow], show ∀ x : Q, x ^ 61 = (fun y => y * x)^[61] 1 from fun x => by rw [mul_right_iterate]; exact (one_mul _).symm]; decide +kernel
  f64 a := by
    rw [← io_ksq _ CharTwo.two_eq_zero CellTableRel.th_root]; exact congrArg _ (iK_inj ((io_ksq _ k2 (root_adj fK dvd_rfl) 64 a).trans (K_frob _)))
  fr y := by rw [← card_Q]; exact FiniteField.pow_card y
/-- the numbers; each round errs at most 2^-(128 + x) -/
def Par.ok (c : Par) : Bool := let s := c.s; let N := s.t * 2 ^ s.d
  c.P.ok && (s.w ≤ 2 ^ s.LR ∧ 1 + 2 * s.LR ≤ s.m ∧ c.P.NW / 2 ≤ s.w * s.m ∧ 62 + 2 * s.LR ≤ s.NS ∧ s.K0 + s.r ≤ 128 ∧ s.r < 8 ∧ 0 < s.t ∧ s.t ≤ 32 ∧ s.d ≤ 8 ∧ s.m ≤ 64) &&
  (s.K0 + 3 * s.r + 1 ≤ s.As ∧ (s.w + 2) ^ (s.r + 1) * N.descFactorial (s.K0 + 2 * s.r + 1) * (s.K0 + s.r).factorial * 2 ^ (128 + s.x) ≤
    (2 ^ 128) ^ (s.r + 1) * (s.As - (s.r + 1)).descFactorial (s.K0 + s.r) * (s.K0 + 2 * s.r + 1).factorial ∧ (s.As - 1) ^ s.t * 2 ^ (128 + s.x) ≤ N ^ s.t * 2 ^ s.gq)
example : Par.ok ⟨⟨348, 4, [], [], []⟩, ⟨7, 24, 4, 49, 5, 10, 90, 0, 4⟩, 10, [], []⟩ = true := by decide +kernel
example : Par.ok ⟨⟨348, 4, [], [], []⟩, ⟨6, 28, 5, 41, 4, 8, 83, 0, 4⟩, 10, [], []⟩ = true := by decide +kernel
attribute [local irreducible] Nat.descFactorial Nat.factorial in
theorem Par.el {c : Par} (o : c.ok = true) : let s := c.s; (c.P.ok = true ∧ s.w ≤ 2 ^ s.LR ∧ 1 + 2 * s.LR ≤ s.m ∧ c.P.NW / 2 ≤ s.w * s.m ∧ 62 + 2 * s.LR ≤ s.NS ∧ s.K0 + s.r ≤ 128 ∧ s.r < 8 ∧ 0 < s.t ∧ s.t ≤ 32 ∧ s.d ≤ 8 ∧ s.m ≤ 64) ∧
    s.K0 + 3 * s.r + 1 ≤ s.As ∧ (s.w + 2) ^ (s.r + 1) * (s.t * 2 ^ s.d).descFactorial (s.K0 + 2 * s.r + 1) * (s.K0 + s.r).factorial * 2 ^ (128 + s.x) ≤
    (2 ^ 128) ^ (s.r + 1) * (s.As - (s.r + 1)).descFactorial (s.K0 + s.r) * (s.K0 + 2 * s.r + 1).factorial ∧ (s.As - 1) ^ s.t * 2 ^ (128 + s.x) ≤ (s.t * 2 ^ s.d) ^ s.t * 2 ^ s.gq :=
  (Bool.and_eq_true_iff.1 o).imp (fun h => (Bool.and_eq_true_iff.1 h).imp_right of_decide_eq_true) of_decide_eq_true
theorem Par.N {c : Par} (o : c.ok = true) : c.s.t * 2 ^ c.s.d ≤ 2 ^ 13 := have h := (Par.el o).1
  (Nat.mul_le_mul (show c.s.t ≤ 32 by omega) (Nat.pow_le_pow_right two_pos (show c.s.d ≤ 8 by omega))).trans (by norm_num)
namespace Emb
variable {F Msg Cell : Type} [Field F] [CharP F 2] (e : Emb F)
theorem φ_zero {a} (h : e.φ a = 0) : a = 0#64 := by
  by_contra n
  obtain ⟨b, y⟩ := iK_surj (iK a)⁻¹
  have : kmul a b = 1 := iK_inj (by rw [iK_mul, y, mul_inv_cancel₀ (mt (iK_eq_zero a).1 n)]; exact iK_one.symm)
  have := e.mul a b ▸ congrArg e.φ this
  rw [h, zero_mul, e.one] at this; exact zero_ne_one this
theorem k_xor (a b : KK) : e.k (a.1 ^^^ b.1, a.2 ^^^ b.2) = e.k a + e.k b := by simp only [k, e.xor]; ring
theorem k1 : e.k (1, 0) = 1 := (e.k0 1).trans e.one
theorem tower : ∀ b < 7, e.k (tw b) ^ 2 ^ 2 ^ b = e.k (tw b) + 1 := fun b l => by
  have : ∀ b < 7, frK (2 ^ b) (tw b) = ((tw b).1 ^^^ 1, (tw b).2 ^^^ 0) := by decide +kernel
  rw [← k_fr, this b l, ← e.k1]; exact e.k_xor _ (1, 0)
theorem kz : e.k (0, 1) = e.z := by simp only [k, φ0, e.one]; ring
theorem z64 : e.z ^ 2 ^ 64 = e.z + 1 := e.kz ▸ e.tower 6 (by omega)
theorem k_zero {a : KK} (h : e.k a = 0) : a.1 = 0#64 ∧ a.2 = 0#64 := by
  have g := congrArg (· ^ 2 ^ 64) h
  simp only [k, add_pow_char_pow, mul_pow, e.f64, z64, zero_pow (Nat.two_pow_pos 64).ne'] at g h
  have b : e.φ a.2 = 0 := by linear_combination g - h
  exact ⟨e.φ_zero (by rw [b] at h; linear_combination h), e.φ_zero b⟩
theorem k_inj : Function.Injective e.k := fun a b h => by
  have := e.k_zero (a := (a.1 ^^^ b.1, a.2 ^^^ b.2)) (by rw [k_xor, h, CharTwo.add_self_eq_zero])
  exact Prod.ext (BitVec.xor_eq_zero_iff.1 this.1) (BitVec.xor_eq_zero_iff.1 this.2)
theorem φ_low (a : K) : ∀ n ≤ 64, e.φ (a &&& .ofNat 64 (2 ^ n - 1)) = ∑ l ∈ range n, e.φ (p2 l) * bK (a.getLsbD l)
  | 0, _ => by simp [φ0']
  | n + 1, h => by
    rw [sum_range_succ, ← φ_low a n (by omega), show e.φ (p2 n) * bK (a.getLsbD n) = e.φ (if a.getLsbD n then p2 n else 0#64) by cases a.getLsbD n <;> simp [bK, φ0'], ← e.xor]
    refine congrArg _ (BitVec.eq_of_getLsbD_eq fun i l => ?_)
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, l, apply_ite (BitVec.getLsbD · i), p2, BitVec.getLsbD_twoPow, BitVec.getLsbD_zero]
    obtain u | rfl | u := lt_trichotomy i n
    · simp [u, u.ne', show i < n + 1 by omega]
    · cases a.getLsbD i <;> simp [l]
    · simp [u.ne, u.not_gt, show ¬ i < n + 1 by omega]
theorem φ_bits (a : K) : e.φ a = ∑ l ∈ range 64, e.φ (p2 l) * bK (a.getLsbD l) := by rw [← φ_low e a 64 le_rfl]; exact congrArg _ BitVec.and_allOnes.symm
def cb (i : ℕ) : F := e.φ (can.getD i 0)
theorem cantor : Cantor e.cb := ⟨e.one, fun i l => by
  have : ∀ i < 31, kmul (can.getD (i + 1) 0) (can.getD (i + 1) 0) ^^^ can.getD (i + 1) 0 = can.getD i 0 := by decide +kernel
  rw [cb, ← e.mul, ← e.xor, this i l]; rfl⟩
variable (c : Par) (x : ℕ → K) (dK : Msg → ℕ → F)
/-- x = the words (label, u) -/
def F3 (ch : ℕ → Cell → Option F) (cta : Cell → Option (Fin 8 → F)) : Fr F Msg Cell :=
  ⟨c.P, fun n => x (4 + n), c.s.w, c.s.m, c.s.t + 1, c.s.LR, fun l => e.φ (p2 l), e.k tau6, R 7 fun i => e.k (tw ((i + 4) % 7)), dK, ch, cta⟩
omit [CharP F 2] in theorem F3_fits (ch cta) : e.Fits c (fun n => x (4 + n)) (e.F3 (Cell := Cell) c x dK ch cta) := ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
/-- a column = the label, then its words; place j = j 2^d + (d bits) -/
noncomputable def C3 (seed : Cell → Fin (c.s.r + 1) → F × F) (qch : Cell → Option (Fin c.s.t → Fin (2 ^ c.s.d))) : PC F (Fin c.s.t → Fin (2 ^ c.s.d)) Msg Cell (List K) :=
  { n := c.s.t * 2 ^ c.s.d, w := c.s.w + 2, k := c.s.K0, r := c.s.r, As := c.s.As, t := c.s.t, pt y := TowerProofs.om e.cb y, B := XP, key u := ∀ i < 4, u.getD i 0 = x i, dK
    dU u i := e.k (u.getD (4 + 2 * i) 0, u.getD (5 + 2 * i) 0), seed, qch, ps w j := finProdFinEquiv (j, w j) }
theorem F3_tau (ch cta) : ∀ b < 7, let t := (e.F3 (Cell := Cell) c x dK ch cta).τ.getD ((b + 3) % 7) 0; t ^ 2 ^ 2 ^ b = t + 1 := fun b l => by
  have := e.tower b l; interval_cases b <;> exact this
variable [Fintype F] [Fintype Cell] {c} (o : c.ok = true)
include o
theorem F3_ok {ε ch cta} (e0 : 0 ≤ ε) (h : ∀ g ≤ 2, Draw ε ((2 ^ g : ℕ) / Fintype.card F) (ch g)) (k : Draw ε ((8 : ℕ) / Fintype.card F) cta) : (e.F3 (Cell := Cell) c x dK ch cta).OK ε where
  e0 := e0
  ch := h
  cta := k
  fr := e.fr
  ind d f b z := by
    have u : (1 + e.z) * e.k tau6 = e.z := by rw [show 1 + e.z = e.k (1, 1) by rw [Emb.k, e.one, one_mul], ← k_kk, show kk (1, 1) tau6 = (0, 1) by decide +kernel, kz]
    have w : ∀ d : ℕ → F, (∀ l, d l = 0 ∨ d l = 1) → ∃ a : K, ∀ l < 64, bK (a.getLsbD l) = d l := fun d b => ⟨.ofNat 64 (Nat.ofBits fun l : Fin 64 => d l = 1), fun l m => by
      rw [BitVec.getLsbD_ofNat, Nat.testBit_ofBits_lt _ _ m]; obtain a | a := b l <;> simp [a, bK, m]⟩
    obtain ⟨p, hp⟩ := w d fun l => (b l).1; obtain ⟨q, hq⟩ := w f fun l => (b l).2
    have := e.k_zero (a := (p, q)) (by
      rw [Emb.k, φ_bits, φ_bits e q, sum_congr rfl fun l m => congrArg _ (hp l (mem_range.1 m)), sum_congr rfl fun l m => congrArg _ (hq l (mem_range.1 m))]; simp only [F3] at z
      linear_combination (1 + e.z) * z + (∑ l ∈ range 64, e.φ (p2 l) * d l - ∑ l ∈ range 64, e.φ (p2 l) * f l) * u)
    obtain ⟨rfl, rfl⟩ : p = 0#64 ∧ q = 0#64 := this
    exact fun l m => ⟨(hp l m).symm.trans (by simp [bK]), (hq l m).symm.trans (by simp [bK])⟩
  P := (Par.el o).1.1
  num := have o := (Par.el o).1.2; ⟨rfl, o.1, o.2.1, o.2.2.1, o.2.2.2.1⟩
theorem C3_ok (q : Fintype.card F = 2 ^ 128) {seed qch} (h : Draw (1 / 2 ^ (128 + c.s.x)) (1 / 2 ^ (128 + c.s.x)) fun y => some (seed y)) (k : Draw (1 / 2 ^ (128 + c.s.x)) (2 ^ c.s.gq * (1 / 2 ^ (128 + c.s.x))) qch) :
    (e.C3 (Cell := Cell) c x dK seed qch).OK (1 / 2 ^ (128 + c.s.x)) := by
  have a5 := Par.N o
  obtain ⟨a, b1, b2, b3⟩ := Par.el o
  have y : 0 < c.s.t * 2 ^ c.s.d := Nat.mul_pos (by omega) (by positivity)
  refine ⟨by positivity, fun x y z => Fin.ext (om_inj e.cantor 13 (by omega) _ (x.2.trans_le a5) _ (y.2.trans_le a5) z), XP_mon, b1, Nat.succ_pos _, fun p l => h p (l.trans ?_), _, fun I hI => ?_, k⟩
  · dsimp only [C3]; rw [q]; refine (CellTableRel.seed_le (M := 128 + c.s.x) (Nat.two_pow_pos _) (Nat.choose_pos (by omega)) (Nat.le_of_mul_le_mul_right (c := (c.s.K0 + c.s.r).factorial * (c.s.K0 + 2 * c.s.r + 1).factorial) ?_ (by positivity))).trans (by simp)
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at b2
    exact (le_of_eq (by ring)).trans (b2.trans (le_of_eq (by ring)))
  · have := q_strata (show 1 < c.s.As by unfold Sh.K0 at b1; omega) (fun _ : Unit => c.s.t) (fun _ => 2 ^ c.s.d) (fun _ => rfl) y (fun _ => finProdFinEquiv) (fun _ => finProdFinEquiv.injective) I hI
    rw [Fintype.sum_unique, ← pr_equiv (Equiv.funUnique Unit _).symm] at this
    refine le_trans (le_trans (by convert pr_mono (fun w z => _); exact fun _ j => z j) this) ?_
    rw [div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_comm (2 ^ c.s.gq : ℝ)]; exact_mod_cast b3
omit o [Fintype Cell]
/-- pairs of words are uniform elements -/
noncomputable def kE (q : Fintype.card F = 2 ^ 128) [Fintype K] : KK ≃ F := .ofBijective e.k ((Fintype.bijective_iff_injective_and_card _).2 ⟨e.k_inj, by
  rw [q, Fintype.card_prod, (Fintype.card_congr BitVec.equivFin.toEquiv).trans (Fintype.card_fin _), ← pow_add]⟩)
#print axioms F3_ok
#print axioms C3_ok
#print axioms eQ
end Emb
end CompiledCircuits.BlakeRowVerifier

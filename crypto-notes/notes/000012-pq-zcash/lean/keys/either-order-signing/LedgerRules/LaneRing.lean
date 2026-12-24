import LedgerRules.KeyTopCode
import LedgerRules.LaneSection
import SigningProofs.ClassDefinitions
/-! What the lane is asked to prove, read off the section, gives L of the one-message class under the section's matrix. The hypothesis on the lane is Rel, on the bits that the wallet proof commits, hashes and shows. -/
namespace EitherOrderSigning
open OneMessageSigner Finset LedgerRules.ChainCircuits
def wsum (f : ℕ → ℤ) (n : ℕ) (b : ℕ → Bool) : ℤ := ∑ p ∈ range n, f p * (b p).toNat
def matOf (s : ℕ → ℕ) (T : ℕ) : Mat := fun i j n => s (98 + 48 * T + 256 * (7 * i + j) + n.val)
/-- one copy: the weighted output planes are the matrix times the weighted input planes, mod q -/
def Rel (s : ℕ → ℕ) (T : ℕ) (ib : Vec 7 (ℕ → Bool)) (ob : Vec 8 (ℕ → Bool)) : Prop :=
  mq (fun q => wsum (fun p => sgn (s (26 + 2 * p))) 36 (ob q)) = Av (matOf s T) fun q => wsum (fun p => sgn (s (13 + p))) 13 (ib q)
theorem bsum (x : ℕ) : ∀ n, wsum (2 ^ ·) n x.testBit = (x % 2 ^ n : ℕ)
  | 0 => by simp [wsum, Nat.mod_one]
  | n + 1 => by rw [wsum, sum_range_succ, ← wsum, bsum x n, Nat.mod_pow_succ, Nat.toNat_testBit]; push_cast; rfl
theorem brng (b) : ∀ n, 0 ≤ wsum (2 ^ ·) n b ∧ wsum (2 ^ ·) n b < 2 ^ n
  | 0 => by simp [wsum]
  | n + 1 => by have := brng b n; simp only [wsum, sum_range_succ, pow_succ] at *; cases b n <;> simp <;> omega
theorem wcong {f g n b c} (a : ℤ) (h : ∀ p < n, f p = a * g p ∧ b p = c p) : wsum f n b = a * wsum g n c := by
  rw [wsum, wsum, mul_sum]; exact sum_congr rfl fun p m => by rw [(h p (mem_range.1 m)).1, (h p (mem_range.1 m)).2, mul_assoc]
theorem wadd (f n m b) : wsum f (n + m) b = wsum f n b + wsum (fun p => f (n + p)) m fun p => b (n + p) := sum_range_add ..
/-- the witness (r, -e'), read off the lane's bits -/
def xOf (ib : Vec 7 (ℕ → Bool)) (ob : Vec 8 (ℕ → Bool)) : Vec 7 ℤ × Vec 8 ℤ :=
  (fun q => wsum wIn 13 (ib q), fun q => -wsum (fun p => wOut (22 + p)) 14 fun p => ob q (22 + p))
/-- l = the hashed planes, vk = the public planes -/
theorem lane_ring {s T xb ib ob} (k : laneOk s T xb = true) (r : Rel s T ib ob) {vk : Vec 8 (Fin 1024)} {l : List W4} (e1 : ∀ q, ∀ p < 10, ob q p = (vk q).val.testBit p)
    (e2 : ∀ q, ∀ p < 12, ob q (10 + p) = (l.getD (8 * p + q.2.val / 32) .z).toNat.testBit (8 * (q.2.val % 32) + q.1)) :
    let E := clsOne (matOf s T); E.lift vk = E.up (dec12 l) + E.f (xOf ib ob) ∧ E.P (xOf ib ob) = true := by
  simp only [laneOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at k
  have i : ∀ b, wsum (fun p => sgn (s (13 + p))) 13 b = wsum (2 ^ ·) 12 b - 4096 * (b 12).toNat := fun b => by
    rw [wsum, sum_range_succ, ← wsum, wcong 1 fun p m => ⟨by rw [k.1.1 p (by omega), wIn, if_pos m, one_mul], rfl⟩, k.1.1 12 (by omega)]; simp [wIn]; ring
  let e := fun q => wsum (2 ^ ·) 12 (fun p => ob q (22 + p)) + 1024 * (ob q 34).toNat - 5120 * (ob q 35).toNat
  have o : ∀ q, wsum (fun p => sgn (s (26 + 2 * p))) 36 (ob q) = 8192 * (vk q).val - 2048 * (dec12 l q).val + e q := fun q => by
    rw [wsum, sum_range_succ, sum_range_succ, ← wsum, wadd _ 22 12, wadd _ 10 12, (k.1.2 34 (by omega)).1, (k.1.2 35 (by omega)).1,
      wcong (g := (2 ^ ·)) 8192 fun p m => ⟨by rw [(k.1.2 p (by omega)).1, wOut, if_pos m], e1 q p m⟩,
      wcong (n := 12) (g := (2 ^ ·)) (c := (dec12 l q).val.testBit) (-2048) fun p m => ⟨by rw [(k.1.2 _ (by omega)).1, wOut, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left], by rw [e2 q p m]; simp only [dec12, decP, bit_of _ m]⟩,
      wcong (f := fun p => sgn _) (g := (2 ^ ·)) 1 fun p m => ⟨by rw [(k.1.2 _ (by omega)).1, wOut, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, one_mul], rfl⟩,
      bsum, bsum, Nat.mod_eq_of_lt (b := 2 ^ 10) (vk q).2, Nat.mod_eq_of_lt (b := 2 ^ 12) (dec12 l q).2]
    simp [wOut, e]; ring
  rw [show xOf ib ob = (fun q => wsum (fun p => sgn (s (13 + p))) 13 (ib q), -e) from Prod.ext
    (funext fun q => by simp only [xOf, wsum]; exact sum_congr rfl fun p m => by rw [k.1.1 p (mem_range.1 m)]) (funext fun q => by simp [xOf, e, wsum, wOut, sum_range_succ]; ring)]
  refine ⟨funext fun q => ?_, decide_eq_true ⟨fun q => ?_, fun q => ?_⟩⟩
  · have := congrFun r q; simp only [mq, o] at this
    simp only [AddMonoidHom.mk'_apply, OneMessageSigner.key, scale, mq, Pi.add_apply, Pi.neg_apply]; rw [← this]; push_cast; ring
  · have := brng (ib q) 12; have := (ib q 12).toNat_le; simp only [i]; omega
  · have := brng (fun p => ob q (22 + p)) 12; have := (ob q 34).toNat_le; have := (ob q 35).toNat_le; simp only [neg_neg, e]; omega
open TowerField RowChecker Leaf CompiledCircuits in
/-- The link circuit, one-message class under the section's matrix: checkW, laneOk, the rows, and Rel for each copy on its public and hashed planes give EitherOrderSigning.L, with key tops and shifts read off the bits -/
theorem ord_lane {G : Cls W4} {J : Inst} {net chid} (cv : J.cv DomainTagNumber.ak = encW (tagCv net chid DomainTagNumber.ak)) (hk : ∀ l, J.o.H DomainTagNumber.ak l = hashT net chid DomainTagNumber.ak l) {P : LedgerRules.ChainCircuits.Par} (hP : P.Ok) (on : ∀ r, G.off r = false) (M : G.M = false) (C : G.C = P.C) (al : G.alg = 1)
    (t16 : G.T < 2 ^ 16) (d64 : G.d ≤ 64) {Lg : Calls} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {ex n p Ly gs xb s} (k : checkW P G.T G.d J.cv ex n p Ly gs xb = true) (lk : laneOk s G.T xb = true)
    {w} (one : w 168 = 1#64) (bk : ∀ b < (parse ex).NB, BK Lg (blk w b)) (rows : ∀ r ∈ table (parse ex) n, r.Holds w) {vk : ℕ → OneMessageSigner.Vec 8 (Fin 1024)} {ib : ℕ → OneMessageSigner.Vec 7 (ℕ → Bool)} {ob : ℕ → OneMessageSigner.Vec 8 (ℕ → Bool)}
    (xl : ∀ j < G.T, Rel s G.T (ib j) (ob j) ∧ (∀ q, ∀ p < 10, ob j q p = (vk j q).val.testBit p) ∧
      ∀ q, ∀ p < 12, ob j q (10 + p) = ((planes w (xb.getD j [])).getD (8 * p + q.2.val / 32) .z).toNat.testBit (8 * (q.2.val % 32) + q.1))
    {Z I Rp : Type} [DecidableEq Z] [DecidableEq I] {z0 kd mu sr r rnd slt sa co rh t K0 kap0 uw core} :
    let E : EitherOrderSigning.Env W4 := { clsOne (matOf s G.T) with o := J.o, Z, I, Rp, z0, enc := enc12, kd, mu, sr, r, rnd, slt, sa, co, rh, t, K0, kap0, uw, core }
    ∃ y, ok G (EitherOrderSigning.L E G (decW (Leaf.d4 w 169)) vk y) = true ∧ ∀ j, (y.row j).h = dec12 (planes w (xb.getD j [])) ∧ (y.row j).x = xOf (ib j) (ob j) := by
  intro E
  exact ord_dec (E := E) rfl cv hk hP on M C al t16 d64 hL k one bk rows enc12_dec12 fun j m => lane_ring lk (xl j m).1 (xl j m).2.1 (xl j m).2.2
#print axioms ord_lane
#print axioms lane_ring
end EitherOrderSigning

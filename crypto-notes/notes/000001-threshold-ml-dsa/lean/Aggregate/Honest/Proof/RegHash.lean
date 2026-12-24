import Aggregate.Circuit.Statement.Fidelity.Calls
import Aggregate.Honest.Proof.Permutation
import Aggregate.Honest.Statement.RegistrationTest
open Aggregate.Honest.Permutation Aggregate.Iop.Fidelity Aggregate.Iop.Keccak

/-! # The hash on machine words is the circuit's hash -/

open Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fields

namespace Aggregate.Honest.Reg

theorem rot_eq (x a b : UInt64) (h : a.toNat + b.toNat = 64 ∧ 0 < a.toNat ∧ 0 < b.toNat) :
    (rot x a b).toBitVec = x.toBitVec.rotateLeft a.toNat := by
  have ha : a.toNat < 64 := by omega
  have hb : b.toNat < 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [rot, BitVec.rotateLeft_def, Nat.mod_eq_of_lt ha, show 64 - a.toNat = b.toNat by omega]
  simp [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- The lanes as bit vectors. -/
def lanes (s : St) : Lanes := fun x y => (s.lane (x.val + 5 * y.val)).toBitVec

/-- The steps of a round. -/
def theta (s : St) : St :=
  let c0 := s.a0 ^^^ (s.a5 ^^^ (s.a10 ^^^ (s.a15 ^^^ s.a20)))
  let c1 := s.a1 ^^^ (s.a6 ^^^ (s.a11 ^^^ (s.a16 ^^^ s.a21)))
  let c2 := s.a2 ^^^ (s.a7 ^^^ (s.a12 ^^^ (s.a17 ^^^ s.a22)))
  let c3 := s.a3 ^^^ (s.a8 ^^^ (s.a13 ^^^ (s.a18 ^^^ s.a23)))
  let c4 := s.a4 ^^^ (s.a9 ^^^ (s.a14 ^^^ (s.a19 ^^^ s.a24)))
  ⟨s.a0 ^^^ c4 ^^^ rot c1 1 63, s.a1 ^^^ c0 ^^^ rot c2 1 63, s.a2 ^^^ c1 ^^^ rot c3 1 63,
   s.a3 ^^^ c2 ^^^ rot c4 1 63, s.a4 ^^^ c3 ^^^ rot c0 1 63, s.a5 ^^^ c4 ^^^ rot c1 1 63,
   s.a6 ^^^ c0 ^^^ rot c2 1 63, s.a7 ^^^ c1 ^^^ rot c3 1 63, s.a8 ^^^ c2 ^^^ rot c4 1 63,
   s.a9 ^^^ c3 ^^^ rot c0 1 63, s.a10 ^^^ c4 ^^^ rot c1 1 63, s.a11 ^^^ c0 ^^^ rot c2 1 63,
   s.a12 ^^^ c1 ^^^ rot c3 1 63, s.a13 ^^^ c2 ^^^ rot c4 1 63, s.a14 ^^^ c3 ^^^ rot c0 1 63,
   s.a15 ^^^ c4 ^^^ rot c1 1 63, s.a16 ^^^ c0 ^^^ rot c2 1 63, s.a17 ^^^ c1 ^^^ rot c3 1 63,
   s.a18 ^^^ c2 ^^^ rot c4 1 63, s.a19 ^^^ c3 ^^^ rot c0 1 63, s.a20 ^^^ c4 ^^^ rot c1 1 63,
   s.a21 ^^^ c0 ^^^ rot c2 1 63, s.a22 ^^^ c1 ^^^ rot c3 1 63, s.a23 ^^^ c2 ^^^ rot c4 1 63,
   s.a24 ^^^ c3 ^^^ rot c0 1 63⟩
@[inherit_doc theta] def move (s : St) : St :=
  ⟨s.a0, rot s.a6 44 20, rot s.a12 43 21, rot s.a18 21 43, rot s.a24 14 50,
   rot s.a3 28 36, rot s.a9 20 44, rot s.a10 3 61, rot s.a16 45 19, rot s.a22 61 3,
   rot s.a1 1 63, rot s.a7 6 58, rot s.a13 25 39, rot s.a19 8 56, rot s.a20 18 46,
   rot s.a4 27 37, rot s.a5 36 28, rot s.a11 10 54, rot s.a17 15 49, rot s.a23 56 8,
   rot s.a2 62 2, rot s.a8 55 9, rot s.a14 39 25, rot s.a15 41 23, rot s.a21 2 62⟩
@[inherit_doc theta] def chi (rc : UInt64) (s : St) : St :=
  ⟨s.a0 ^^^ (~~~s.a1 &&& s.a2) ^^^ rc, s.a1 ^^^ (~~~s.a2 &&& s.a3), s.a2 ^^^ (~~~s.a3 &&& s.a4),
   s.a3 ^^^ (~~~s.a4 &&& s.a0), s.a4 ^^^ (~~~s.a0 &&& s.a1), s.a5 ^^^ (~~~s.a6 &&& s.a7),
   s.a6 ^^^ (~~~s.a7 &&& s.a8), s.a7 ^^^ (~~~s.a8 &&& s.a9), s.a8 ^^^ (~~~s.a9 &&& s.a5),
   s.a9 ^^^ (~~~s.a5 &&& s.a6), s.a10 ^^^ (~~~s.a11 &&& s.a12), s.a11 ^^^ (~~~s.a12 &&& s.a13),
   s.a12 ^^^ (~~~s.a13 &&& s.a14), s.a13 ^^^ (~~~s.a14 &&& s.a10), s.a14 ^^^ (~~~s.a10 &&& s.a11),
   s.a15 ^^^ (~~~s.a16 &&& s.a17), s.a16 ^^^ (~~~s.a17 &&& s.a18), s.a17 ^^^ (~~~s.a18 &&& s.a19),
   s.a18 ^^^ (~~~s.a19 &&& s.a15), s.a19 ^^^ (~~~s.a15 &&& s.a16), s.a20 ^^^ (~~~s.a21 &&& s.a22),
   s.a21 ^^^ (~~~s.a22 &&& s.a23), s.a22 ^^^ (~~~s.a23 &&& s.a24), s.a23 ^^^ (~~~s.a24 &&& s.a20),
   s.a24 ^^^ (~~~s.a20 &&& s.a21)⟩

theorem lanes_round (rc : UInt64) (s : St) :
    lanes (round rc s) = Permutation.iota rc.toNat (Permutation.chi (pi (Permutation.rho (Permutation.theta (lanes s))))) := by
  have a : Permutation.theta (lanes s) = lanes (theta s) := by
    funext x y
    fin_cases x <;> fin_cases y <;> exact congrArg (_ ^^^ ·) (rot_eq _ 1 63 (by decide)).symm
  have b : ∀ s, pi (Permutation.rho (lanes s)) = lanes (move s) := fun s => by
    funext x y
    fin_cases x <;> fin_cases y
    · exact BitVec.eq_of_getLsbD_eq fun i hi => by simp [pi, Permutation.rho, offs, lanes, St.lane, move, hi]
    exacts [(rot_eq s.a3 28 36 (by decide)).symm, (rot_eq s.a1 1 63 (by decide)).symm, (rot_eq s.a4 27 37 (by decide)).symm,
      (rot_eq s.a2 62 2 (by decide)).symm, (rot_eq s.a6 44 20 (by decide)).symm, (rot_eq s.a9 20 44 (by decide)).symm,
      (rot_eq s.a7 6 58 (by decide)).symm, (rot_eq s.a5 36 28 (by decide)).symm, (rot_eq s.a8 55 9 (by decide)).symm,
      (rot_eq s.a12 43 21 (by decide)).symm, (rot_eq s.a10 3 61 (by decide)).symm, (rot_eq s.a13 25 39 (by decide)).symm,
      (rot_eq s.a11 10 54 (by decide)).symm, (rot_eq s.a14 39 25 (by decide)).symm, (rot_eq s.a18 21 43 (by decide)).symm,
      (rot_eq s.a16 45 19 (by decide)).symm, (rot_eq s.a19 8 56 (by decide)).symm, (rot_eq s.a17 15 49 (by decide)).symm,
      (rot_eq s.a15 41 23 (by decide)).symm, (rot_eq s.a24 14 50 (by decide)).symm, (rot_eq s.a22 61 3 (by decide)).symm,
      (rot_eq s.a20 18 46 (by decide)).symm, (rot_eq s.a23 56 8 (by decide)).symm, (rot_eq s.a21 2 62 (by decide)).symm]
  have c : ∀ s, Permutation.iota rc.toNat (Permutation.chi (lanes s)) = lanes (chi rc s) := fun s => by
    funext x y
    fin_cases x <;> fin_cases y
    · exact congrArg (_ ^^^ ·) (BitVec.ofNat_toNat 64 rc.toBitVec)
    all_goals exact BitVec.xor_zero
  rw [a, b, c]
  rfl

theorem bits_round (rc : UInt64) (s : St) : Permutation.bits (lanes (round rc s)) =
    Keccak.iota rc.toNat (Keccak.chi (piStep (rhoStep (Keccak.theta (Permutation.bits (lanes s)))))) := by
  have p : ∀ a, Permutation.bits (pi a) = piStep (Permutation.bits a) := fun _ => rfl
  rw [lanes_round, bits_iota, bits_chi, p, bits_rho, bits_theta]

theorem bits_perm (s : St) : Permutation.bits (lanes (perm s)) = Keccak.run 1 (Keccak.run 0 (Permutation.bits (lanes s)) 6) 6 := by
  simp only [perm, List.foldl_cons, List.foldl_nil, bits_round]
  rfl

theorem getD_wd (m : List UInt64) (i : ℕ) : (m.map wd).getD i 0 = wd (m.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases m[i]? <;> simp

theorem call_eq (m : List UInt64) (s : St) {cap : ℕ → K} (hc : ∀ l < 8, cap l = wd (s.lane (17 + l))) {c : ℕ} (h : 49 ≤ c)
    (h' : c < 64) : Fidelity.call limbs (m.map wd) cap c = wd ((call m s).lane (if c < 56 then c - 49 else c - 39)) := by
  refine (eq_ofBits fun z => ?_).symm
  set l := if c < 56 then c - 49 else c - 39 with hl
  have e : l = (Fin.ofNat 5 l).val + 5 * (Fin.ofNat 5 (l / 5)).val := by
    simp only [Fin.val_ofNat, hl]; split_ifs <;> omega
  rw [bit_wd, e, call]
  refine (congrFun (congrFun (congrFun (bits_perm _) _) _) z).trans ?_
  rw [← e, ← half_form one_lt_two, ← half_form two_pos]
  refine congrArg (fun A => Keccak.half 1 (Keccak.half 0 A) (Fin.ofNat 5 l) (Fin.ofNat 5 (l / 5)) z) ?_
  funext x y z
  simp only [getD_wd]
  fin_cases x <;> fin_cases y <;> simp [Permutation.bits, lanes, St.lane, lane, bit_wd, hc, bz]

theorem chain_eq : ∀ (n : ℕ) (m : List UInt64) (s : St) {cap : ℕ → K}, (∀ l < 8, cap l = wd (s.lane (17 + l))) →
    ∀ i < 7, Fidelity.chain limbs n (m.map wd) cap (49 + i) = wd ((chain n m s).lane i)
  | 0, m, s, _, hc, i, hi => by
    rw [Fidelity.chain, call_eq m s hc (by omega) (by omega), if_pos (by omega), Nat.add_sub_cancel_left, chain]
  | n + 1, m, s, _, hc, i, hi => by
    rw [Fidelity.chain, chain, ← List.map_drop, ← List.map_take]
    refine chain_eq n _ _ (fun l hl => ?_) i hi
    rw [call_eq _ s hc (by omega) (by omega), if_neg (by omega), show 56 + l - 39 = 17 + l by omega]

/-- **The hash.** -/
theorem hash_eq {s : Shown.sorts.Salt} {salt : List UInt64} (hs : ∀ i : Fin 7, s i = wd (salt.getD i 0)) (tag : ℕ) {dom : ℕ}
    (hd : dom ≠ 0x29) (m : List UInt64) : Built.hashed limbs s tag dom (m.map wd) = (hash salt tag dom m).map wd := by
  have := fun i hi => chain_eq ((m.length - 1) / 16) m ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, salt.getD 0 0,
    salt.getD 1 0, salt.getD 2 0, salt.getD 3 0, salt.getD 4 0, salt.getD 5 0,
    tag.toUInt64 ^^^ (dom * 2 ^ 16 + m.length * 2 ^ 40).toUInt64, salt.getD 6 0⟩
    (cap := fun l => if l < 6 then Shown.wide s l else if l = 6 then Fields.word tag + Fields.word (dom * 2 ^ 16 + m.length * 2 ^ 40)
      else Shown.wide s 6) (fun l hl => by
        interval_cases l <;> simp only [Shown.wide, St.lane, wd_xor, wd_toUInt64] <;> simp [hs]) i hi
  simp only [Built.hashed, Transcript.hashT, if_neg hd, List.length_map, hash, List.range_succ, List.range_zero, List.nil_append,
    List.map_append, List.map_cons, List.map_nil, List.cons_append]
  refine List.ext_getElem rfl fun i hi _ => ?_
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i <;> exact this _ (by omega)

end Aggregate.Honest.Reg

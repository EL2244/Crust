import LedgerRules.SigBytesForgery
import LedgerRules.SigBytesLayout
/-! One target an address: in every compared pair the honest input is a function of the key and of the address words that the forger's input carries. -/
namespace ChainSigSet
open TowerField Leaf CompiledCircuits LedgerRules.ChainCircuits
/-- the address of a call: two words, and the chain's tag in a chain step -/
def tweak (u : List K) : K × K × K := (u.getD 0 0, u.getD 1 0, if (u.getD 1 0).toNat % 16 = 1 then u.getD 4 0 else 0)
def low (n x : Nat) : List Bool := (List.range n).map x.testBit
section
variable (c : Cf) (k : Dg) (z : Sec) (S : Set)
def both (adr : Nat → List Bool → L K) (leaf : List Bool → Dg) (j : Nat) (b : List Bool) : List K := flat [adr (j + 1) b, lo (node c k adr leaf j (false :: b)), lo (node c k adr leaf j (true :: b))]
/-- the message that key b of layer n - 1 signs -/
def below (n : Nat) (b : List Bool) : Dg := if n = S.hs.length then kh (kL c) k (keyI c b (roots c k z S.a b S.k 0)) else node c k (adW c n) (leafW c k z n) (S.hs.getD n 0) b
/-- the honest input at an address -/
def hon (a : K × K × K) : List K := let y := a.2.1.toNat; let l := y / 16 % 1024; let r := y / 2 ^ 14; let n := (S.hs.take (l + 1)).sum; let b := low n a.1.toNat; let ib := low S.hs.sum a.1.toNat
  match y % 16 with
  | 1 => stepI c l b r a.2.2 (cval (step (kL c) k l b · · a.2.2) ((z.w l b).getD a.2.2.toNat.log2 (0, 0)) (r + 1))
  | 2 => if r = 0 then leafI (kL c) l b 0 ((vals c k z l b fun _ => 0).take 59) else two (kL c) k l b (vals c k z l b fun _ => 0)
  | 3 => both c k (adW c l) (leafW c k z l) (r - 1) (low (n - r) a.1.toNat)
  | 4 => msgI c l b (below c k z S (l + 1) b) ((ctr c k S.d l b (below c k z S (l + 1) b)).getD 0)
  | 5 => secI c ib (r / 512) (low S.a (r % 512)) (z.f ib (r / 512) (low S.a (r % 512)))
  | 6 => both c k (adF c ib (r / 512)) (leafF c k z ib (r / 512)) (l - 1) (low (S.a - l) (r % 512))
  | _ => keyI c ib (roots c k z S.a ib S.k 0)
end
variable {c : Cf} {k : Dg} {z : Sec} {S : Set}
theorem bits_lt : ∀ b : List Bool, LedgerRules.ChainCircuits.ofBits b < 2 ^ b.length
  | [] => Nat.one_pos
  | x :: b => by have := bits_lt b; cases x <;> simp [LedgerRules.ChainCircuits.ofBits, Nat.pow_succ] at * <;> omega
theorem low_bits : ∀ b : List Bool, low b.length (LedgerRules.ChainCircuits.ofBits b) = b
  | [] => rfl
  | x :: b => by
    have e : LedgerRules.ChainCircuits.ofBits (x :: b) / 2 = LedgerRules.ChainCircuits.ofBits b ∧ (LedgerRules.ChainCircuits.ofBits (x :: b)).testBit 0 = x := by cases x <;> simp [LedgerRules.ChainCircuits.ofBits] <;> omega
    simpa [low, List.range_succ_eq_map, Function.comp_def, Nat.testBit_succ, e] using low_bits b
theorem low_n {b : List Bool} {n} (e : b.length = n) (h : n ≤ 64) : low n ((kL c).n 0 b).toNat = b := by
  have := bits_lt b; have := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [show ((kL c).n 0 b).toNat = LedgerRules.ChainCircuits.ofBits b from by simp [kL, n64]; rw [e] at *; omega, ← e, low_bits]
theorem xor_add {a n} (b) (h : a < 2 ^ n) : 2 ^ n * b ^^^ a = 2 ^ n * b + a := Nat.eq_of_testBit_eq fun i => by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_two_pow_mul]
  by_cases g : i < n
  · simp [g, Nat.not_le.2 g]
  · simp [g, Nat.not_lt.1 g, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.not_lt.1 g)))]
theorem ad_nat {t l r} (a : t < 16) (b : l < 1024) (d : r < 2 ^ 50) : (ad (kL c) t l r).toNat = 2 ^ 14 * r + (2 ^ 4 * l + t) := by
  rw [← xor_add l (n := 4) a, ← xor_add r (by rw [xor_add l (n := 4) a]; omega), Nat.xor_comm _ t, ← Nat.xor_assoc, xor_add r (by omega)]
  simp only [ad, kL, n64, id, BitVec.toNat_xor, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_comm]; rfl
theorem adx_nat {t l i} {e : List Bool} (a : t < 16) (b : l < 1024) (d : i < 2 ^ 40) (h : e.length ≤ 9) : (ad (kL c) t l (512 * i) ^^^ (kL c).n 14 e).toNat = 2 ^ 14 * (512 * i + LedgerRules.ChainCircuits.ofBits e) + (2 ^ 4 * l + t) ∧ LedgerRules.ChainCircuits.ofBits e < 512 := by
  have := bits_lt e; have := Nat.pow_le_pow_right (by decide : 0 < 2) h
  refine ⟨?_, by omega⟩
  rw [BitVec.toNat_xor, ad_nat a b (by omega), ← xor_add _ (by omega), ← xor_add (512 * i + _) (by omega), Nat.xor_assoc, Nat.xor_comm (_ + t), ← Nat.xor_assoc,
    show ((kL c).n 14 e).toNat = 2 ^ 14 * LedgerRules.ChainCircuits.ofBits e from by simp [kL, n64, Nat.shiftLeft_eq]; omega, show 2 ^ 14 * (512 * i) = 2 ^ 23 * i by omega, xor_add i (by omega)]; congr 1; omega
/-- what hon reads off an address word -/
theorem dec {y t l r : Nat} (e : y = 2 ^ 14 * r + (2 ^ 4 * l + t)) (a : t < 16) (b : l < 1024) : y % 16 = t ∧ y / 16 % 1024 = l ∧ y / 2 ^ 14 = r := by omega
attribute [local irreducible] sumOk ad kh
abbrev One (c : Cf) (k : Dg) (z : Sec) (S : Set) (l : Pairs) : Prop := ∀ q ∈ l, q.2 = hon c k z S (tweak q.1)
theorem climb_one {adr leaf n h} (g : ∀ j b x, j < h → j + 1 + List.length b = n → both c k adr leaf j b = hon c k z S (tweak (flat (adr (j + 1) b :: x)))) :
    ∀ ss bs j x, j + bs.length = n → j + ss.length ≤ h → One c k z S (climbP c k adr leaf j x bs ss)
  | [], [], _, _, _, _ | [], _ :: _, _, _, _, _ | _ :: _, [], _, _, _, _ => nofun
  | _ :: ss, _ :: bs, j, _, e, f => List.forall_mem_cons.2 ⟨g j bs _ (by simp at f; omega) (by simp at e; omega), climb_one g ss bs _ _ (by simp at e; omega) (by simp at f; omega)⟩
theorem run_one {l bs i} (a : l < 1024) (b : low (S.hs.take (l + 1)).sum ((kL c).n 0 bs).toNat = bs) (d : i < 64) : ∀ n ≤ 3, ∀ v, One c k z S (runP c k l bs (.twoPow 64 i) ((z.w l bs).getD i (0, 0)) n v)
  | 0, _, _ => nofun
  | p + 1, h, v => List.forall_mem_cons.2 ⟨by
      have e := dec (adx_nat (c := c) (t := 1) (i := 0) (e := [p == 1, p == 2]) (by omega) a (by omega) (by simp)).1 (by omega) a
      have f : 512 * 0 + LedgerRules.ChainCircuits.ofBits [p == 1, p == 2] = p := by rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;> rfl
      simp only [hon, tweak, stepI, List.getD_cons_zero, List.getD_cons_succ, show ad (kL c) 1 l 0 = ad (kL c) 1 l (512 * 0) from rfl, e, f, b, ite_true, BitVec.toNat_twoPow_of_lt d, Nat.log2_two_pow], run_one a b d p (by omega) _⟩
theorem take_le (n) : (S.hs.take n).sum ≤ S.hs.sum := by rw [← List.take_append_drop n S.hs, List.sum_append, List.take_append_drop]; omega
theorem walk_one (o : S.Ok) (ol : S.hs.length ≤ 1024) : ∀ ys bs x, ys.map (·.path.length) = (S.hs.take ys.length).reverse → ys.all (·.vs.length == 64) → bs.length = (S.hs.take ys.length).sum →
    One c k z S (walkP c k z S.d ys bs x (below c k z S ys.length bs)).1
  | [], _, _, _, _, _ => nofun
  | y :: r, bs, x, e, v, f => by
    have n : r.length < S.hs.length := by have := congrArg List.length e; simp at this; omega
    have a : r.length < 1024 := by omega
    have t := take_le (S := S) (r.length + 1); have u := o.ix
    rw [List.length_cons] at e f; have b := low_n (c := c) f (by omega); have f1 := f
    rw [List.take_add_one, List.getElem?_eq_getElem n] at e f1
    simp only [Option.toList, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.cons.injEq, List.sum_append, List.sum_cons, List.sum_nil, List.all_cons, Bool.and_eq_true, beq_iff_eq] at e f1 v
    have w := walk_one o ol r (bs.drop y.path.length) (up (kL c) k r.length bs (ends (step (kL c) k r.length bs) (msg (kL c) k r.length bs x y.ctr) y.vs) y.path) e.2 v.2 (by simp; omega)
    rw [below, if_neg (by omega), show S.hs.getD r.length 0 = y.path.length by simp [n, e.1]] at w
    have d := fun t s (h : t < 16) (g : s < 2 ^ 50) => dec (ad_nat (c := c) h a g) h a
    simp only [walkP, One, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap]
    refine ⟨?_, ?_, ?_, climb_one (n := bs.length) (h := y.path.length) (fun j q _ g h => ?_) _ _ _ _ (by omega) (by omega), fun q m => ?_, w⟩
    · simp only [hon, tweak, msgI, List.getD_cons_zero, List.getD_cons_succ, d 4 0 (by omega) (by omega), b, List.length_cons]
    · simp only [hon, tweak, leafI, List.getD_cons_zero, List.getD_cons_succ, d 2 0 (by omega) (by omega), b, ite_true]
    · simp only [hon, tweak, two, leafI, List.getD_cons_zero, List.getD_cons_succ, d 2 1 (by omega) (by omega), b]; rfl
    · simp only [hon, tweak, flat, adW, List.flatMap_cons, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, d 3 (j + 1) (by omega) (by omega), low_n (c := c) (show q.length = (S.hs.take (r.length + 1)).sum - (j + 1) by omega) (by omega)]; rfl
    · have m := List.getElem?_zip_eq_some.1 (List.mem_zipIdx_iff_getElem?.1 m)
      rw [show q.1.2 = (z.w r.length bs).getD q.2 (0, 0) by simp [m.2]]
      exact run_one a b (v.1 ▸ (List.getElem?_eq_some_iff.1 m.1).1) _ (digit3 ..) _
theorem trees_one {ib} (oa : S.a ≤ 9) (b : low S.hs.sum ((kL c).n 0 ib).toNat = ib) : ∀ (l : List (L K × List (L K))) n i fb, l.map (·.2.length) = .replicate n S.a → n * S.a ≤ fb.length → i + n ≤ 2 ^ 40 →
    One c k z S (treesP c k z S.a ib i fb l)
  | [], _, _, _, _, _, _ => nofun
  | t :: l, n + 1, i, fb, s, h, g => by
    have s := List.cons.inj s; have s1 : t.2.length = S.a := s.1; rw [Nat.succ_mul] at h
    have p : (fb.take S.a).length = S.a := by simp; omega
    have d : ∀ t j (e : List Bool), t < 16 → j < 1024 → e.length ≤ 9 → let y := (ad (kL c) t j (512 * i) ^^^ (kL c).n 14 e).toNat
        y % 16 = t ∧ y / 16 % 1024 = j ∧ y / 2 ^ 14 / 512 = i ∧ y / 2 ^ 14 % 512 = LedgerRules.ChainCircuits.ofBits e := fun t j e u v w => by have := adx_nat (c := c) (i := i) u v (by omega) w; omega
    refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_append.2 ⟨climb_one (n := S.a) (h := S.a) (fun j q _ u v => ?_) _ _ _ _ (by omega) (by omega), trees_one oa b l n _ _ s.2 (by simp; omega) (by omega)⟩⟩
    · have e := low_bits (fb.take S.a); rw [p] at e
      simp only [hon, tweak, secI, List.getD_cons_zero, List.getD_cons_succ, d 5 0 _ (by omega) (by omega) (p ▸ oa), b, e]
    · simp only [hon, tweak, flat, adF, List.flatMap_cons, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, d 6 (j + 1) q (by omega) (by omega) (by omega), b, show S.a - (j + 1) = q.length by omega, low_bits]; rfl
/-- One target an address: hon reads the key's secrets and the address, neither the message nor the signature -/
theorem target_one (o : S.Ok) (ol : S.hs.length ≤ 1024) (oa : S.a ≤ 9) (ok : S.k ≤ 2 ^ 40) {ak m} {g : Sig K} (s : g.shape S) :
    ∀ q ∈ (addrPairs c z S ak m g).1, q.2 = hon c (key (kL c) S g.p) z S (tweak q.1) := by
  simp only [Sig.shape, Bool.and_eq_true, beq_iff_eq] at s
  have f := draw_fits (c := c) (k := Z) (z := z) o (digest (kL c) (key (kL c) S g.p) ak m g.r) Z
  have n : g.lays.length = S.hs.length := by simpa using congrArg List.length s.1.2
  have b := low_n (c := c) (f.1.symm.trans (List.sum_reverse _)) o.ix
  have w := fun x => walk_one (c := c) (k := key (kL c) S g.p) (z := z) o ol g.lays _ x (by rw [n, List.take_length, s.1.2]) s.2 (f.1.symm.trans (by rw [n, List.take_length, List.sum_reverse]))
  rw [below, if_pos n] at w
  refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_append.2 ⟨trees_one oa b _ _ _ _ s.1.1 f.2.1 (by omega), w _⟩⟩
  simp only [hon, tweak, keyI, List.getD_cons_zero, List.getD_cons_succ, b]; rfl
theorem std_ok (ctx) : let S := Set.of c ctx std; S.Ok ∧ 0 < S.d ∧ S.hs.length ≤ 1024 ∧ S.a ≤ 9 ∧ S.k ≤ 2 ^ 40 := ⟨⟨nofun, Nat.le_refl 64, (by decide : 23 * 8 ≤ 192)⟩, (by decide : 0 < 71), (by decide : 12 ≤ 1024), (by decide : 8 ≤ 9), (by decide : 23 ≤ 2 ^ 40)⟩
end ChainSigSet
#print axioms ChainSigSet.target_one

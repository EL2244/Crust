import LedgerRules.GroundSigForgery
import LedgerRules.SigWordsLayout
import LedgerRules.SigBytesAddress
/-! One target an address: in every compared pair the honest input is a function of the key and of the address words that the forger's input carries. -/
namespace WordSigSet
open TowerField Leaf CompiledCircuits LedgerRules.ChainCircuits
open ChainSigSet (kL kh ad Pairs low low_bits low_n bits_lt ad_nat dec)
/-- the address of a call: a word, the lower half of the next (the upper half is a counter or 0), and the chain's tag in a chain step -/
def tweak (u : List K) : K × Nat × K × K := let y := (u.getD 1 0).toNat % 2 ^ 32; (u.getD 0 0, y, if y % 16 = 1 then (u.getD 5 0, u.getD 6 0) else (0, 0))
def untag (t : K × K) : Nat := (t.1.toNat + 2 ^ 64 * t.2.toNat).log2
section
variable (c : Cf) (k : Dg) (z : Sec) (S : Set)
/-- the state whose pair key b of layer n - 1 signs -/
def below (n : Nat) (b : List Bool) : List K := if n = S.hs.length then halves (kL c) k b (roots c k z S.a b S.k 0) else node c k (adW c n) (leafW c k z n) (S.hs.getD n 0) b
/-- the honest input at an address -/
def hon (a : K × Nat × K × K) : List K := let y := a.2.1; let l := y / 16 % 1024; let r := y / 2 ^ 14; let n := (S.hs.take (l + 1)).sum; let b := low n a.1.toNat; let ib := low S.hs.sum a.1.toNat
  match y % 16 with
  | 1 => stepI c l b r a.2.2 (cval (step (kL c) k l b · · a.2.2) ((z.w l b).getD (untag a.2.2) (0, 0, 0)) (r + 1))
  | 2 => if r = 0 then one (kL c) l b (vals c k z l b fun _ => 0) else leafW c k z l b
  | 3 => node c k (adW c l) (leafW c k z l) r (low (n - r) a.1.toNat)
  | 4 => msgI (kL c) l b (below c k z S (l + 1) b) ((ctr c k S.v S.d l b (below c k z S (l + 1) b)).getD 0)
  | 5 => leafF c z ib (r / 1024) (low S.a (r % 1024))
  | 6 => node c k (adF c ib (r / 1024)) (leafF c z ib (r / 1024)) l (low (S.a - l) (r % 1024))
  | _ => keyI (kL c) ib r (if r = 0 then (roots c k z S.a ib S.k 0).take 13 else (roots c k z S.a ib S.k 0).drop 13)
end
variable {c : Cf} {k : Dg} {z : Sec} {S : Set}
theorem untag_tg {i} (h : i < 128) : untag (tg i) = i := by
  unfold untag tg; split
  · simp [BitVec.toNat_twoPow_of_lt ‹_›]
  · simp only [BitVec.toNat_twoPow_of_lt (show i - 64 < 64 by omega), ← Nat.pow_add, show 64 + (i - 64) = i by omega]; simp
theorem adx {t l i} {e : List Bool} (a : t < 16) (b : l < 1024) (d : i < 256) (h : e.length ≤ 10) : let y := (ad (kL c) t l (1024 * i) ^^^ (kL c).n 14 e).toNat % 2 ^ 32
    y % 16 = t ∧ y / 16 % 1024 = l ∧ y / 2 ^ 14 = 1024 * i + LedgerRules.ChainCircuits.ofBits e ∧ LedgerRules.ChainCircuits.ofBits e < 1024 := by
  have := bits_lt e; have := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have : (ad (kL c) t l (1024 * i) ^^^ (kL c).n 14 e).toNat = 2 ^ 14 * (1024 * i + LedgerRules.ChainCircuits.ofBits e) + (2 ^ 4 * l + t) := by
    rw [BitVec.toNat_xor, ad_nat a b (by omega), ← ChainSigSet.xor_add _ (by omega), ← ChainSigSet.xor_add (1024 * i + _) (by omega), Nat.xor_assoc, Nat.xor_comm (_ + t), ← Nat.xor_assoc,
      show ((kL c).n 14 e).toNat = 2 ^ 14 * LedgerRules.ChainCircuits.ofBits e from by simp [kL, n64, Nat.shiftLeft_eq]; omega, show 2 ^ 14 * (1024 * i) = 2 ^ 24 * i by omega, ChainSigSet.xor_add i (by omega)]; congr 1; omega
  omega
theorem ady {t l r} (a : t < 16) (b : l < 1024) (d : r < 2 ^ 18) : let y := (ad (kL c) t l r).toNat % 2 ^ 32; y % 16 = t ∧ y / 16 % 1024 = l ∧ y / 2 ^ 14 = r := by
  have := ad_nat (c := c) a b (show r < 2 ^ 50 by omega); omega
/-- a counter leaves the address alone -/
theorem adc (x : K) {t : K} (h : t &&& 0xffffffff == 0) : ((kL c).x x t).toNat % 2 ^ 32 = x.toNat % 2 ^ 32 := by
  have : t.toNat % 2 ^ 32 = 0 := (Nat.and_two_pow_sub_one_eq_mod _ 32).symm.trans (congrArg BitVec.toNat (beq_iff_eq.1 h))
  rw [show (kL c).x x t = x ^^^ t from rfl, BitVec.toNat_xor, Nat.xor_mod_two_pow, this, Nat.xor_zero]
attribute [local irreducible] sumOk ad kh grind
/-- the second input is the honest one at the address of the first, and carries that address -/
abbrev One (c : Cf) (k : Dg) (z : Sec) (S : Set) (q : List K × List K) : Prop := q.2 = hon c k z S (tweak q.1) ∧ tweak q.2 = tweak q.1
theorem climb_one {adr leaf n h} (g : ∀ j b x, j < h → j + 1 + List.length b = n → One c k z S ((adr (j + 1) b).1 :: (adr (j + 1) b).2 :: x, node c k adr leaf (j + 1) b)) :
    ∀ ss bs j w, j + bs.length = n → j + ss.length = h → h ≤ n → One c k z S (w, node c k adr leaf j bs) →
    (∀ q ∈ climbP c k adr leaf j w bs ss, One c k z S q) ∧ One c k z S (climb (kL c) k adr j w bs ss, node c k adr leaf h (bs.drop ss.length))
  | [], [], _, _, _, rfl, _, a | [], _ :: _, _, _, _, rfl, _, a => ⟨nofun, a⟩
  | _ :: _, [], _, _, e, f, u, _ => by simp at e f; omega
  | _ :: ss, _ :: bs, j, _, e, f, u, a => have t := climb_one g ss bs _ _ (by simp at e; omega) (by simp at f; omega) u (g j bs _ (by simp at f; omega) (by simp at e; omega))
    ⟨List.forall_mem_cons.2 ⟨a, t.1⟩, t.2⟩
theorem run_one {l bs i} (a : l < 1024) (b : low (S.hs.take (l + 1)).sum ((kL c).n 0 bs).toNat = bs) (d : i < 128) : ∀ n ≤ 3, ∀ v, ∀ q ∈ runP c k l bs (tg i) ((z.w l bs).getD i (0, 0, 0)) n v, One c k z S q
  | 0, _, _ => nofun
  | p + 1, h, v => List.forall_mem_cons.2 ⟨⟨by
      have e := adx (c := c) (t := 1) (i := 0) (e := [p == 1, p == 2]) (by omega) a (by omega) (by simp)
      have f : 1024 * 0 + LedgerRules.ChainCircuits.ofBits [p == 1, p == 2] = p := by rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;> rfl
      simp only [hon, tweak, stepI, List.getD_cons_zero, List.getD_cons_succ, show ad (kL c) 1 l 0 = ad (kL c) 1 l (1024 * 0) from rfl, e, f, b, ite_true, untag_tg d], rfl⟩, run_one a b d p (by omega) _⟩
theorem walk_one (o : S.Ok) (ol : S.hs.length ≤ 1024) : ∀ ys bs x, ys.map (·.path.length) = (S.hs.take ys.length).reverse → ys.all (·.vs.length == S.v) → (ys.map (·.ctr)).all (· &&& 0xffffffff == 0) →
    bs.length = (S.hs.take ys.length).sum → (ys = [] → One c k z S (x, below c k z S ys.length bs)) →
    ∀ q ∈ (walkP c k z S.v S.d ys bs x (below c k z S ys.length bs)).1 ++ (walkP c k z S.v S.d ys bs x (below c k z S ys.length bs)).2.1, One c k z S q
  | [], _, _, _, _, _, _, a => List.forall_mem_cons.2 ⟨a rfl, nofun⟩
  | y :: r, bs, x, e, v, s, f, _ => by
    have n : r.length < S.hs.length := by have := congrArg List.length e; simp at this; omega
    have a : r.length < 1024 := by omega
    have t := ChainSigSet.take_le (S := S.toSet) (r.length + 1); have u := o.ix; have ov := o.v
    rw [List.length_cons] at e f; have b := low_n (c := c) f (by omega); have f1 := f
    rw [List.take_add_one, List.getElem?_eq_getElem n] at e f1
    simp only [Option.toList, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.cons.injEq, List.sum_append, List.sum_cons, List.sum_nil, List.all_cons, Bool.and_eq_true] at e f1 v s
    have d := fun t s (h : t < 16) (g : s < 2 ^ 18) => ady (c := c) h a g
    have p := fun e => climb_one (c := c) (k := k) (z := z) (S := S) (adr := adW c r.length) (leaf := leafW c k z r.length) (n := bs.length) (h := y.path.length) (fun j q _ g h => by
      simp only [One, hon, tweak, adW, node, List.getD_cons_zero, List.getD_cons_succ, d 3 (j + 1) (by omega) (by omega), low_n (c := c) (show q.length = (S.hs.take (r.length + 1)).sum - (j + 1) by omega) (by omega)]; exact ⟨trivial, rfl⟩)
      y.path bs 0 (two (kL c) k r.length bs e) (by omega) (by omega) (by omega) (by
      simp only [One, hon, tweak, node, leafW, two, List.getD_cons_zero, List.getD_cons_succ, d 2 1 (by omega) (by omega), b]; exact ⟨rfl, rfl⟩)
    have w := fun x => walk_one o ol r (bs.drop y.path.length) x e.2 v.2 s.2 (by simp; omega)
    rw [below, ite_eq_right (by omega), show S.hs.getD r.length 0 = y.path.length by simp [n, e.1]] at w
    have w := List.forall_mem_append.1 (w _ fun _ => (p (ends (step (kL c) k r.length bs) (msg c k S.v S.d r.length bs x y.ctr) y.vs)).2)
    simp only [walkP, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap]
    refine ⟨⟨?_, (p _).1, fun q m => ?_, w.1⟩, ?_, w.2⟩
    · simp only [One, hon, tweak, one, List.getD_cons_zero, List.getD_cons_succ, d 2 0 (by omega) (by omega), b, ite_true]; exact ⟨trivial, rfl⟩
    · have m := List.getElem?_zip_eq_some.1 (List.mem_zipIdx_iff_getElem?.1 m); have := (List.getElem?_eq_some_iff.1 m.1).1; have := beq_iff_eq.1 v.1
      rw [show q.1.2 = (z.w r.length bs).getD q.2 (0, 0, 0) by simp [m.2]]
      exact run_one a b (by omega) _ (digit3 ..) _
    · have : ∀ x, (ctr c k S.v S.d r.length bs x).getD 0 &&& 0xffffffff == 0 := fun x => by
        cases t : ctr c k S.v S.d r.length bs x with
        | none => rfl
        | some => exact (grind_ok t).2
      simp only [One, hon, tweak, msgI, List.getD_cons_zero, List.getD_cons_succ, adc _ s.1, adc _ (this _), d 4 0 (by omega) (by omega), b, List.length_cons]; exact ⟨trivial, rfl⟩
theorem trees_one {ib} (oa : S.a ≤ 10) (b : low S.hs.sum ((kL c).n 0 ib).toNat = ib) : ∀ (l : List (L K × List (L K))) n i fb, l.map (·.2.length) = .replicate n S.a → n * S.a ≤ fb.length → i + n ≤ 256 →
    ∀ q ∈ treesP c k z S.a ib i fb l, One c k z S q
  | [], _, _, _, _, _, _ => nofun
  | t :: l, n + 1, i, fb, s, h, g => by
    have s := List.cons.inj s; have s1 : t.2.length = S.a := s.1; rw [Nat.succ_mul] at h
    have p : (fb.take S.a).length = S.a := by simp; omega
    have d : ∀ t j (e : List Bool), t < 16 → j < 1024 → e.length ≤ 10 → let y := (ad (kL c) t j (1024 * i) ^^^ (kL c).n 14 e).toNat % 2 ^ 32
        y % 16 = t ∧ y / 16 % 1024 = j ∧ y / 2 ^ 14 / 1024 = i ∧ y / 2 ^ 14 % 1024 = LedgerRules.ChainCircuits.ofBits e := fun t j e u v w => by have := adx (c := c) (i := i) u v (by omega) w; omega
    refine List.forall_mem_append.2 ⟨(climb_one (n := S.a) (h := S.a) (fun j q _ u v => ?_) _ _ _ _ (by omega) (by omega) (by omega) ?_).1, trees_one oa b l n _ _ s.2 (by simp; omega) (by omega)⟩
    · simp only [One, hon, tweak, adF, node, List.getD_cons_zero, List.getD_cons_succ, d 6 (j + 1) q (by omega) (by omega) (by omega), b, show S.a - (j + 1) = q.length by omega, low_bits]; exact ⟨trivial, rfl⟩
    · have e := low_bits (fb.take S.a); rw [p] at e
      simp only [One, hon, tweak, node, leafF, secI, List.getD_cons_zero, List.getD_cons_succ, d 5 0 _ (by omega) (by omega) (p ▸ oa), b, e, and_self]
/-- One target an address: hon reads the key's secrets and the address, neither the message nor the signature; both inputs of a pair carry one address -/
theorem target_one (o : S.Ok) (ol : S.hs.length ≤ 1024) (oa : S.a ≤ 10) (ok : S.k ≤ 256) {ak m} {g : Sig K} (s : verify c S ak m g) :
    ∀ q ∈ (addrPairs c z S m g).1 ++ (addrPairs c z S m g).2.1, q.2 = hon c (key (kL c) S g.p) z S (tweak q.1) ∧ tweak q.2 = tweak q.1 := by
  simp only [verify, Sig.shape, Sig.ctrs, List.all_cons, Bool.and_eq_true] at s
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, -, s4⟩, -⟩, -⟩ := s
  have s1 := beq_iff_eq.1 s1; have s2 := beq_iff_eq.1 s2
  have f := draw_fits (c := c) (k := Z) (z := z) o (digest c (key (kL c) S g.p) m g.r) []
  have n : g.lays.length = S.hs.length := by simpa using congrArg List.length s2
  have b := low_n (c := c) (f.1.symm.trans (List.sum_reverse _)) o.ix
  have w := fun x => List.forall_mem_append.1 (walk_one (c := c) (k := key (kL c) S g.p) (z := z) o ol g.lays _ x (by rw [n, List.take_length, s2]) s3 s4 (f.1.symm.trans (by rw [n, List.take_length, List.sum_reverse]))
    fun e => (o.ne (List.length_eq_zero_iff.1 (by rw [← n, e]; rfl))).elim)
  rw [below, ite_eq_left n] at w
  have d := fun s (g : s < 2 ^ 18) => ady (c := c) (t := 7) (l := 0) (by omega) (by omega) g
  refine List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_append.2 ⟨trees_one oa b _ _ _ _ s1 f.2.1 (by omega), (w _).1⟩⟩⟩, (w _).2⟩ <;>
    (simp only [hon, tweak, keyI, List.getD_cons_zero, List.getD_cons_succ, d 0 (by omega), d 1 (by omega), b]; exact ⟨rfl, rfl⟩)
theorem std_ok (ctx) : let S := Set.of c ctx std; S.Ok ∧ 0 < S.d ∧ S.hs.length ≤ 1024 ∧ S.a ≤ 10 ∧ S.k ≤ 256 :=
  ⟨⟨nofun, Nat.le_refl 64, (by decide : 26 * 8 + 11 ≤ 256), (by decide : 65 ≤ 77 ∧ 77 ≤ 77)⟩, (by decide : 0 < 84), (by decide : 12 ≤ 1024), (by decide : 8 ≤ 10), (by decide : 26 ≤ 256)⟩
end WordSigSet
#print axioms WordSigSet.target_one

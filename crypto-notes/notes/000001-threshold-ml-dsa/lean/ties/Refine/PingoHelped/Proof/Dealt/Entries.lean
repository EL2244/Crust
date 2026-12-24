import Refine.PingoHelped.Proof.Dealt.EntriesShell
/-! # The entries of a proof -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open Rust.Scalar Finset
open _root_.Pingo.Relation (spin whole)
open Refine.Pingo.En (c128 b128 mul_abs)
namespace Pr
variable (n : Numbers) (A : Public) (w : Secret)

def room : ℤ := n.b ^ 2 - ∑ i, spin A.c (whole w.κ) i ^ 2
def pad : ℤ := Nat.sqrt (room n A w).toNat
def prod : ℤ := ∑ i : Fin 257, (if h : i.val < 256 then spin A.c (whole w.κ) ⟨i, h⟩ else pad n A w) * ∑ j, A.rot i j * w.a j + 2 ^ 35
def high : ℤ := prod n A w / 2 ^ 19 % 2 ^ 17
def eta : ℤ := 2 ^ 25 * w.score + n.half + w.radius * (prod n A w / 2 ^ 36)
def carry : ℤ := A.sent + w.mask - w.score - 2 ^ 12
def rank (t : Fin 2) : ℤ := (w.u t + A.shifts t) % 2 ^ 17
def ranges : List (ℤ × ℕ × ℕ) := [(8200 ^ 2 - ∑ i, w.a i ^ 2, 20, 32), (rank A w 0 * (limit 0 w.shell - 1 - rank A w 0), 34, 51),
  (rank A w 1 * (limit 1 w.shell - 1 - rank A w 1), 34, 51), (w.radius * (Scores.ends w.shell - w.radius), 34, 34), (room n A w - pad n A w ^ 2, 24, 43),
  (2 * pad n A w - (room n A w - pad n A w ^ 2), 24, 43), (high n A w * (2 ^ 17 - 1 - high n A w), 34, 51), (n.theta - eta n A w, 30, 71), (n.theta + eta n A w, 30, 71)]
def Holds : Prop := 0 ≤ room n A w ∧ (carry A w = 0 ∨ carry A w = 2 ^ 13) ∧ w.mask ^^^ w.twins = A.chi ∧ w.shell < 16 ∧
  ∀ g ∈ ranges n A w, Fine g.1 g.2.1 g.2.2
def listed : List ℤ := List.ofFn w.a ++ [(w.u 0 : ℤ), w.u 1, w.radius, pad n A w, prod n A w / 2 ^ 36, high n A w, prod n A w % 2 ^ 19] ++
  (ranges n A w).flatMap (fun g => List.ofFn (Squares.scan (4 * g.1 + 1) g.2.1 g.2.2)) ++
  (List.ofFn fun t => ((w.u t + A.shifts t) / 2 ^ 17 : ℕ)).map Nat.cast ++ ((List.range 15).map fun l => if l + 1 = w.shell then 1 else 0) ++ [carry A w / 2 ^ 13]
theorem entriesOf_eq : entriesOf n A w = if Holds n A w then some (listed n A w) else none := by
  by_cases h : Holds n A w
  · rw [if_pos h]; exact if_pos h
  · rw [if_neg h]; exact if_neg h

theorem three_get {α : Type} (l : List α) (f : α → Fin 3 → ℤ) : ∀ g (hg : g < l.length) (t : Fin 3),
    (l.flatMap fun x => List.ofFn (f x))[3 * g + t.val]? = some (f l[g] t) := by
  induction l with
  | nil => intro g hg; simp at hg
  | cons x l ih =>
    rintro (_ | g) hg t
    · rw [List.flatMap_cons, List.getElem?_append_left (by simp)]; simp [-List.ofFn_succ]
    · rw [List.flatMap_cons, List.getElem?_append_right (by simp; omega), List.length_ofFn, show 3 * (g + 1) + t.val - 3 = 3 * g + t.val by omega]
      exact ih g _ t
theorem listed_get : (listed n A w).length = 309 ∧ (∀ j (h : j < 257), (listed n A w)[j]! = w.a ⟨j, h⟩) ∧
    (∀ j < 7, (listed n A w)[257 + j]! = [(w.u 0 : ℤ), w.u 1, w.radius, pad n A w, prod n A w / 2 ^ 36, high n A w, prod n A w % 2 ^ 19][j]!) ∧
    (∀ g (h : g < (ranges n A w).length) (t : Fin 3), (listed n A w)[264 + 3 * g + t]! =
      Squares.scan (4 * (ranges n A w)[g].1 + 1) (ranges n A w)[g].2.1 (ranges n A w)[g].2.2 t) ∧
    (∀ t : Fin 2, (listed n A w)[291 + t.val]! = ((w.u t + A.shifts t) / 2 ^ 17 : ℕ)) ∧
    (∀ l < 15, (listed n A w)[293 + l]! = if l + 1 = w.shell then 1 else 0) ∧ (listed n A w)[308]! = carry A w / 2 ^ 13 := by
  have lr : (ranges n A w).length = 9 := rfl
  have l3 : ((ranges n A w).flatMap fun g => List.ofFn (Squares.scan (4 * g.1 + 1) g.2.1 g.2.2)).length = 27 := by
    simp only [List.length_flatMap, List.length_ofFn, List.map_const', List.sum_replicate, lr]; rfl
  have t3 := three_get (ranges n A w) fun g => Squares.scan (4 * g.1 + 1) g.2.1 g.2.2
  unfold listed
  generalize (ranges n A w).flatMap _ = c at l3 t3 ⊢
  generalize e7 : [(w.u 0 : ℤ), w.u 1, w.radius, pad n A w, prod n A w / 2 ^ 36, high n A w, prod n A w % 2 ^ 19] = b
  have l7 : b.length = 7 := by rw [← e7]; rfl
  have l1 : (List.ofFn w.a).length = 257 := List.length_ofFn
  have g1 : ∀ j (h : j < 257), (List.ofFn w.a)[j]? = some (w.a ⟨j, h⟩) := fun j h => by rw [List.getElem?_ofFn, dif_pos h]
  generalize List.ofFn w.a = a at l1 g1 ⊢
  simp only [List.getElem!_eq_getElem?_getD, List.append_assoc]
  refine ⟨by simp [l1, l7, l3], fun j h => ?_, fun j h => ?_, fun g h t => ?_, fun t => ?_, fun l h => ?_, ?_⟩
  · rw [List.getElem?_append_left (by omega), g1 j h]; rfl
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), l1, Nat.add_sub_cancel_left]
  · have := t.2
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), l1, l7,
      show 264 + 3 * g + t.val - 257 - 7 = 3 * g + t.val by omega, t3 g h t]; rfl
  · have := t.2
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), l1, l7, l3,
      List.getElem?_append_left (by simp; omega), show 291 + t.val - 257 - 7 - 27 = t.val by omega]
    simp [-List.ofFn_succ, show t.val ≤ 1 by omega]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), l1, l7, l3,
      List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
    simp [show 293 + l - 257 - 7 - 27 - 2 = l by omega, h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), l1, l7, l3,
      List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
    simp

variable {n A w}
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem entries_spec (hw : Words64) {a st x} (hn : IsNumbers n a) (hA : IsPublic A st) (hs : IsSecret x w) :
    relation.entries a st x ⦃ v ok => v.val.length = 309 ∧ (ok = true ↔ Holds n A w) ∧ (Holds n A w → ints v.val.val = listed n A w) ⦄ := by
  obtain ⟨nb, nh, nt, b0, b1, bh, bt⟩ := hn
  obtain ⟨-, -, pc, bc, pm, bm, psh, bsh, pse, pch⟩ := hA
  obtain ⟨sa, su, ssh, sr, sk, sn, sm, stw, ba, bu, bs, br, bk, bn⟩ := hs
  obtain ⟨ll, g1, g2, g3, g4, g5, g6⟩ := listed_get n A w
  obtain ⟨G, eG⟩ : ∃ G : ℕ → ℤ, G = ((listed n A w)[·]!) := ⟨_, rfl⟩
  have eG' : ∀ j, (listed n A w)[j]! = G j := fun j => by rw [eG]
  simp only [eG'] at g1 g2 g3 g4 g5 g6
  have aR : relation.at.RADIUS.val = 259 := by simp [relation.at.RADIUS]
  have aP : relation.at.PAD.val = 260 := by simp [relation.at.PAD]
  have aQ : relation.at.PRODUCT.val = 261 := by simp [relation.at.PRODUCT]
  have aH : relation.at.HIGH.val = 262 := by simp [relation.at.HIGH]
  have aL : relation.at.LOW.val = 263 := by simp [relation.at.LOW]
  have aC : relation.at.CARRY.val = 308 := by simp [relation.at.CARRY]
  have aW : relation.at.ROWS.val = 309 := by simp [relation.at.ROWS]
  have cut : relation.CUT.val = 36 := by simp [relation.CUT]
  have low : relation.LOW.val = 19 := by simp [relation.LOW]
  have gap : relation.GAP.val = 25 := by simp [relation.GAP]
  have lb := limb_bits; have sb := SCORE_BITS_val
  have va : ∀ j (hj : j < 257), (x.a.val[j]!).val = w.a ⟨j, hj⟩ := fun j hj => by
    rw [getElem!_pos x.a.val j (by simpa using hj)]; exact intsAre_get sa j hj _
  have two {l : List U32} {f : Fin 2 → ℕ} (h : nats l = List.ofFn f) (t) (ht : t < 2) : (l[t]!).val = f ⟨t, ht⟩ := by
    have e := congrArg (·[t]?) h
    have : l.length = 2 := by simpa [nats] using congrArg List.length h
    rw [getElem!_pos l t (by omega)]
    simpa [nats, ht, this, -List.ofFn_succ] using e
  obtain ⟨lm, em⟩ := flat_get A.rot pm
  have sc := (scans hw).2.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at sc
  obtain ⟨sN, sP, -, sR⟩ := sc
  have := @usize_big
  have b2 : n.b ^ 2 ≤ 2 ^ 40 := by nlinarith
  have q1 := sq_nonneg n.b
  rw [abs_lt] at bh bt br bn
  clear pm sa
  unfold relation.entries
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
    uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
  step as ⟨out, ho⟩
  have a0 : Ag (Holds n A w) G out.val fun _ => False := ⟨by simp [ho, aW], fun _ _ h => h.elim⟩
  step with turned_spec st.c x.kappa pc bc sk bk as ⟨p, hkc, vl, bl⟩
  obtain ⟨kc, long⟩ := p
  dsimp only at hkc vl bl
  have l0 : 0 ≤ long.val := by rw [vl]; positivity
  step with En.deref_spec as ⟨s0, back0, es0, hb0⟩
  step with direction_spec s0 (es0 ▸ a0) x.a (fun j hj => by rw [va j hj]; exact ba _) (fun _ j hj => by rw [va j hj, g1 j hj]) as ⟨norm, s1, a1, vn, bnorm⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have pr : i1.val * i2.val = n.b ^ 2 := by rw [e1, e2, c128, nb, pow_two]
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have v4 : i4.val = room n A w := by rw [e4, sub128 _ _ (by rw [e3, pr, abs_lt]; omega), e3, pr, vl]; rfl
  have rb : room n A w ≤ 2 ^ 40 := by rw [← v4, e4, sub128 _ _ (by rw [e3, pr, abs_lt]; omega)]; omega
  step with within_spec i4 62#u32 0#u128 (by simp) as ⟨i5, bad, e5, hbad⟩
  rw [v4] at e5 hbad
  have z0 : bad.val = 0 ↔ 0 ≤ room n A w := hbad.trans ⟨fun h => h.2.1, fun h => ⟨trivial, h, by show _ < (2 : ℤ) ^ 62; omega⟩⟩
  have v5 : i5.val = (room n A w).toNat := by
    have : (2 : ℤ) ^ (62#u32).val = 2 ^ 62 := rfl
    split_ifs at e5 <;> omega
  step as ⟨rm, erm⟩
  have vrm : rm.val = (room n A w).toNat := by rw [erm, En.i128 _ (by omega), v5]
  step as ⟨i6, e6⟩
  have v6 : i6.val = (room n A w).toNat := by have := En.u128 rm (by omega); rw [← e6] at this; omega
  step with Glaze.isqrt_spec as ⟨i7, e7⟩
  have v7 : (i7.val : ℤ) = pad n A w := by rw [e7, pad, ← v6]
  have bp : 0 ≤ pad n A w ∧ pad n A w ≤ 2 ^ 20 := by
    have : Nat.sqrt (room n A w).toNat < 2 ^ 20 + 1 := Nat.sqrt_lt'.2 (by omega)
    unfold pad; omega
  have p2 : pad n A w * pad n A w ≤ 2 ^ 40 := by nlinarith
  have p0 : 0 ≤ pad n A w * pad n A w := mul_self_nonneg _
  step as ⟨pd, epd⟩
  have vp : pd.val = pad n A w := by rw [epd, En.i128 _ (by omega), v7]
  step as ⟨i8, e8⟩
  have v8 : i8.val = pad n A w := by rw [e8, IScalar.cast_val_eq, vp]; exact Sq.b64 (by omega) (by omega)
  step with product_spec st.rotation kc.val i8 x.a (fun i => if h : i < 256 then spin A.c (whole w.κ) ⟨i, h⟩ else pad n A w) lm
    (fun i hi j hj => by rw [em ⟨i, hi⟩ ⟨j, hj⟩]; exact bm ..) (fun j hj => by rw [va j hj]; exact ba _)
    (fun j hj => by rw [dif_pos hj, (hkc j hj).1]) (by rw [v8, dif_neg (by omega)])
    (fun j hj => by
      split
      · rename_i c; rw [← (hkc j c).1]; exact (hkc j c).2
      · rw [abs_le]; omega) as ⟨i9, e9, b9⟩
  have v9 : i9.val + 2 ^ 35 = prod n A w := by
    rw [e9, ← Fin.sum_univ_eq_sum_range (fun i => (if h : i < 256 then spin A.c (whole w.κ) ⟨i, h⟩ else pad n A w) *
      ∑ j ∈ range 257, (st.rotation.val[i * 257 + j]!).val * (x.a.val[j]!).val), prod]
    refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
    rw [← Fin.sum_univ_eq_sum_range (fun j => (st.rotation.val[i.val * 257 + j]!).val * (x.a.val[j]!).val)]
    exact congrArg _ (sum_congr rfl fun j _ => by rw [em i j, va j j.2])
  have vn' : norm.val = ∑ i, w.a i ^ 2 := by
    rw [vn, ← Fin.sum_univ_eq_sum_range (fun j => (x.a.val[j]!).val ^ 2)]
    exact sum_congr rfl fun k _ => by rw [va k k.2]
  clear e9 vn vl hkc em
  rw [abs_le] at b9 bnorm
  step as ⟨j1, f1⟩
  step with one128 j1 (by omega) as ⟨j2, f2⟩
  rw [show j1.val = 35 by omega] at f2
  step as ⟨y, ey⟩
  have vy : y.val = prod n A w := by rw [ey, add128 _ _ (by rw [f2, abs_lt]; omega), f2, v9]
  step as ⟨psi, epsi, _⟩
  have vpsi : psi.val = prod n A w / 2 ^ 36 := by rw [epsi, cut, shr_eq, vy]
  step as ⟨j3, f3, _⟩
  step with one128 attempt.LIMB_BITS (by omega) as ⟨j4, f4⟩
  rw [lb] at f4
  step as ⟨j5, f5⟩
  step as ⟨hi, ehi, _⟩
  have vhi : hi.val = high n A w := by rw [ehi, low128 j3 j5 (k := 17) (by omega) (by omega), f3, low, shr_eq, vy]; rfl
  have bhi : 0 ≤ high n A w ∧ high n A w < 2 ^ 17 := by unfold high; omega
  step as ⟨j6, f6⟩
  step as ⟨j7, f7, _⟩
  have u7 : j7.val = 2 ^ 25 * w.score := by
    rw [f7, f6, c128, sn, gap, Int.shiftLeft_eq, size128i, b128 (by omega) (by omega), mul_comm]
  step as ⟨j8, f8⟩
  step as ⟨j9, f9⟩
  have u9 : j9.val = 2 ^ 25 * w.score + n.half := by rw [f9, add128 _ _ (by rw [u7, f8, c128, nh, abs_lt]; omega), u7, f8, c128, nh]
  step as ⟨k1, m1⟩
  step as ⟨k2, m2⟩
  have bb := abs_le.1 (mul_abs (show |prod n A w / 2 ^ 36| ≤ 2 ^ 57 by rw [abs_le]; omega) (show |w.radius| ≤ 2 ^ 20 by rw [abs_le]; omega))
  have u2 : k2.val = prod n A w / 2 ^ 36 * w.radius := by rw [m2, mul128 _ _ (by rw [vpsi, m1, c128, sr, abs_lt]; omega), vpsi, m1, c128, sr]
  step as ⟨gp, egp⟩
  have vgp : gp.val = eta n A w := by rw [egp, add128 _ _ (by rw [u9, u2, abs_lt]; omega), u9, u2, eta, mul_comm w.radius]
  have bgp : -2 ^ 80 < eta n A w ∧ eta n A w < 2 ^ 80 := by rw [eta, mul_comm w.radius]; omega
  step as ⟨k3, m3⟩
  step as ⟨k4, m4⟩
  have b3 : st.sent.val < 2 ^ 16 := st.sent.hBounds
  have b4 : x.mask.val < 2 ^ 16 := x.mask.hBounds
  have u3 : k3.val = A.sent := by rw [m3, En.i64, pse]
  have u4 : k4.val = w.mask := by rw [m4, En.i64, sm]
  step as ⟨k5, m5⟩
  have u5 : k5.val = A.sent + w.mask := by rw [m5, add64 _ _ (by rw [abs_lt]; omega), u3, u4]
  step as ⟨k6, m6⟩
  have u6 : k6.val = A.sent + w.mask - w.score := by rw [m6, sub64 _ _ (by rw [abs_lt]; omega), u5, sn]
  have lift : relation.LIFT ⦃ r => r.val = 2 ^ 12 ⦄ := by
    unfold relation.LIFT
    step as ⟨r, hr, _⟩
    rw [hr]; simp only [I64.size, I64.numBits]; decide
  step with lift as ⟨k7, m7⟩
  step as ⟨cy, ecy⟩
  have vcy : cy.val = carry A w := by rw [ecy, sub64 _ _ (by rw [abs_lt]; omega), u6, m7]; rfl
  step as ⟨k8, m8, _⟩
  have u8 : k8.val = 2 ^ 13 := by rw [m8, sb]; simp only [I64.size, I64.numBits]; decide
  step as ⟨k9, m9⟩
  step as ⟨n1, p1, _⟩
  step as ⟨n2, p2'⟩
  step as ⟨n3, p3, _⟩
  step as ⟨n4, p4, _⟩
  step as ⟨n5, p5⟩
  step as ⟨n6, p6, _⟩
  step as ⟨bad1, p7, _⟩
  have z1 : bad1.val = 0 ↔ 0 ≤ room n A w ∧ (carry A w = 0 ∨ carry A w = 2 ^ 13) ∧ w.mask ^^^ w.twins = A.chi := by
    have : n4.val < 2 ^ 16 := n4.hBounds
    rw [p7, or_zero, p6, or_zero, p2', zero128, p1, m9, carry_bit _ _ u8, z0, vcy, p5, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by show _ < 2 ^ 128; omega),
      p4, UScalar.val_xor, p3, UScalar.val_xor, Nat.xor_eq_zero_iff, sm, stw, pch]
  rw [← hb0] at a1
  generalize back0 s1 = out1 at a1 ⊢
  clear * - hw a1 z1 eG ll g2 g3 g4 g5 g6 aR aP aQ aH aL aC low lb sb two sN sP sR this psh bsh su ssh sr bu bs br nt bt vy vpsi vhi bhi vgp bgp vcy vrm vp bp p2 p0 rb vn' bnorm
  have fit (c : Holds n A w) (g : ℕ) (h : g < (ranges n A w).length) : Fine (ranges n A w)[g].1 (ranges n A w)[g].2.1 (ranges n A w)[g].2.2 ∧
      ∀ t : Fin 3, Squares.scan (4 * (ranges n A w)[g].1 + 1) (ranges n A w)[g].2.1 (ranges n A w)[g].2.2 t = G (264 + 3 * g + t) :=
    ⟨c.2.2.2.2 _ (List.getElem_mem h), fun t => (g3 g h t).symm⟩
  step with En.deref_spec as ⟨s2, back2, es2, hb2⟩
  step with shell_spec s2 (es2 ▸ a1) x.shell (by omega) bad1 (fun _ l hl => by rw [g5 l hl, ssh]) as ⟨mo, s3, bad2, a2, hmo, z2⟩
  rw [← hb2] at a2
  rw [ssh] at hmo z2
  have ms (c : w.shell < 16) : most w.shell 16 0 = limit 0 w.shell - 1 ∧ most w.shell 16 1 = limit 1 w.shell - 1 ∧ most w.shell 16 2 = Scores.ends w.shell := by
    simp [most, c]
  have bm : ∀ i < 3, |most w.shell 16 i| ≤ 2 ^ 17 := fun i hi => by
    have be : ∀ l < 16, Scores.ends l ≤ 2 ^ 17 := by decide +kernel
    unfold most
    split
    · rename_i c
      have := limit_mem 0 _ c; have := limit_mem 1 _ c; have := be _ c
      rw [abs_le]; split_ifs <;> omega
    · simp
  step with En.deref_spec as ⟨s4, back4, es4, hb4⟩
  step with limbs_spec hw s4 (es4 ▸ a2) x.u st.shifts mo bad2 (fun t => w.u (.ofNat 2 t)) (fun t => A.shifts (.ofNat 2 t)) (most w.shell 16)
    (fun t ht => ⟨(two su t ht).trans (congrArg _ (Fin.ext (Nat.mod_eq_of_lt ht).symm)), bu _⟩)
    (fun t ht => ⟨(two psh t ht).trans (congrArg _ (Fin.ext (Nat.mod_eq_of_lt ht).symm)), bsh _⟩)
    (fun t ht => ⟨hmo t (by omega), bm t (by omega)⟩) (fun t => rank A w (.ofNat 2 t)) (fun _ => rfl) (fun c t ht => by
      obtain ⟨d0, d1, -⟩ := ms c.2.2.2.1
      interval_cases t
      · rw [d0]; exact ⟨g2 0 (by omega), g4 0, fit c 1 (by simp [ranges])⟩
      · rw [d1]; exact ⟨g2 1 (by omega), g4 1, fit c 2 (by simp [ranges])⟩) as ⟨s5, bad3, a3, z3⟩
  rw [← hb4] at a3
  step with a3.write relation.at.RADIUS (by omega) as ⟨_, w1, hw1⟩
  step as ⟨x1, y1⟩
  have a4 := hw1 x1 fun _ => by rw [y1, c128, sr, aR]; exact (g2 2 (by omega)).symm
  step with a4.write relation.at.PAD (by omega) as ⟨_, w2, hw2⟩
  have a5 := hw2 pd fun _ => by rw [vp, aP]; exact (g2 3 (by omega)).symm
  step with a5.write relation.at.PRODUCT (by omega) as ⟨_, w3, hw3⟩
  have a6 := hw3 psi fun _ => by rw [vpsi, aQ]; exact (g2 4 (by omega)).symm
  step with a6.write relation.at.HIGH (by omega) as ⟨_, w4, hw4⟩
  have a7 := hw4 hi fun _ => by rw [vhi, aH]; exact (g2 5 (by omega)).symm
  step with one128 relation.LOW (by omega) as ⟨x2, y2⟩
  rw [low] at y2
  step as ⟨x3, y3⟩
  step with a7.write relation.at.LOW (by omega) as ⟨_, w5, hw5⟩
  step as ⟨x4, y4, _⟩
  have a8 := hw5 x4 fun _ => by rw [y4, low128 y x3 (k := 19) (by omega) (by omega), vy, aL]; exact (g2 6 (by omega)).symm
  step as ⟨x5, y5, _⟩
  step with a8.write relation.at.CARRY (by omega) as ⟨_, w6, hw6⟩
  step as ⟨x6, y6⟩
  have a9 := (hw6 x6 fun _ => by rw [y6, c128, y5, sb, shr_eq, vcy, aC, g6]).mono (D' := fun j => j < 264 ∨ (267 ≤ j ∧ j < 273) ∨ (291 ≤ j ∧ j < 309))
    fun j hj => by simp only [false_or]; omega
  generalize w6 x6 = out9 at a9 ⊢
  step with Sq.get_spec mo 2#usize (by simp) as ⟨x7, y7⟩
  have v7 : x7.val = most w.shell 16 2 := by rw [y7]; exact hmo 2 (by omega)
  have b7 := abs_le.1 (bm 2 (by omega))
  step as ⟨x8, y8⟩
  have v8 : x8.val = most w.shell 16 2 - w.radius := by rw [y8, sub64 _ _ (by rw [abs_lt]; omega), v7, sr]
  step as ⟨ins, y9⟩
  have bi := abs_le.1 (mul_abs (show |w.radius| ≤ 2 ^ 20 by rw [abs_le]; omega) (show |most w.shell 16 2 - w.radius| ≤ 2 ^ 21 by rw [abs_le]; omega))
  have vi : ins.val = w.radius * (most w.shell 16 2 - w.radius) := by rw [y9, mul64 _ _ (by rw [sr, v8, abs_lt]; omega), sr, v8]
  step as ⟨pp, epp⟩
  have vpp : pp.val = pad n A w * pad n A w := by rw [epp, mul128 _ _ (by rw [vp, abs_lt]; omega), vp]
  step as ⟨lf, elf⟩
  have vlf : lf.val = (room n A w).toNat - pad n A w * pad n A w := by rw [elf, sub128 _ _ (by rw [abs_lt]; omega), vrm, vpp]
  have pos (c : 0 ≤ room n A w) : lf.val = room n A w - pad n A w ^ 2 := by rw [vlf, pow_two]; omega
  step with En.deref_spec as ⟨t3, c3, et3, hc3⟩
  step with En.norm_spec as ⟨h1, eh1⟩
  step with En.norm_spec as ⟨h2, eh2⟩
  have ph : h1.val * h2.val = 8200 ^ 2 := by rw [eh1, eh2]; rfl
  step as ⟨h3, eh3⟩
  step as ⟨h4, eh4⟩
  step as ⟨nm, enm⟩
  have vnm : nm.val = 8200 ^ 2 - ∑ i, w.a i ^ 2 := by rw [enm, c128, eh4, sub64 _ _ (by rw [abs_lt]; omega), eh3, ph, vn']
  step with roots_spec hw t3 (by rw [et3]; exact a9) 0#usize nm pingo.squares.NORM bad3 sN (by decide) (by omega) (by omega) (by omega) (by simp)
    _ (fun _ => vnm) (fun c => fit c 0 (by simp [ranges])) as ⟨o3, bad4, r3, z4⟩
  rw [← hc3] at r3
  step with En.deref_spec as ⟨t4, c4, et4, hc4⟩
  step as ⟨ri, eri⟩
  have vri : ri.val = w.radius * (most w.shell 16 2 - w.radius) := by rw [eri, c128, vi]
  step with roots_spec hw t4 (by rw [et4]; exact r3) 3#usize ri pingo.squares.RADIUS bad4 sR (by decide) (by omega) (by omega) (by omega) (by simp)
    _ (fun c => by rw [vri, (ms c.2.2.2.1).2.2]; rfl) (fun c => fit c 3 (by simp [ranges])) as ⟨o4, bad5, r4, z5⟩
  rw [← hc4] at r4
  step with En.deref_spec as ⟨t5, c5, et5, hc5⟩
  step with roots_spec hw t5 (by rw [et5]; exact r4) 4#usize lf pingo.squares.PAD bad5 sP (by decide) (by omega) (by omega) (by omega) (by simp)
    _ (fun c => pos c.1) (fun c => fit c 4 (by simp [ranges])) as ⟨o5, bad6, r5, z6⟩
  rw [← hc5] at r5
  step with En.deref_spec as ⟨t6, c6, et6, hc6⟩
  step as ⟨tw, etw⟩
  step as ⟨sh, esh⟩
  have pos' (c : 0 ≤ room n A w) : sh.val = 2 * pad n A w - (room n A w - pad n A w ^ 2) := by
    have : tw.val = 2 * pad n A w := by rw [etw, add128 _ _ (by rw [abs_lt]; omega), vp, two_mul]
    rw [esh, sub128 _ _ (by rw [abs_lt]; omega), this, pos c]
  step with roots_spec hw t6 (by rw [et6]; exact r5) 5#usize sh pingo.squares.PAD bad6 sP (by decide) (by omega) (by omega) (by omega) (by simp)
    _ (fun c => pos' c.1) (fun c => fit c 5 (by simp [ranges])) as ⟨o6, bad7, r6, z7⟩
  rw [← hc6] at r6
  step with En.deref_spec as ⟨t7, c7, et7, hc7⟩
  step with one128 attempt.LIMB_BITS (by omega) as ⟨l1, el1⟩
  rw [lb] at el1
  step as ⟨l2, el2⟩
  step as ⟨l3, el3⟩
  step as ⟨hh, ehh⟩
  have vhh : hh.val = high n A w * (2 ^ 17 - 1 - high n A w) := by
    have : l3.val = 2 ^ 17 - 1 - high n A w := by rw [el3, sub128 _ _ (by rw [abs_lt]; omega), el2, el1, vhi]
    have b := mul_abs (show |high n A w| ≤ 2 ^ 17 by rw [abs_le]; omega) (show |2 ^ 17 - 1 - high n A w| ≤ 2 ^ 17 by rw [abs_le]; omega)
    rw [ehh, mul128 _ _ (by rw [vhi, this]; omega), vhi, this]
  have sL : (relation.LIMB_SCAN.bits.val, relation.LIMB_SCAN.tries.val) = (34, 51) := by simp [relation.LIMB_SCAN]
  have sG : (relation.GAP_SCAN.bits.val, relation.GAP_SCAN.tries.val) = (30, 71) := by simp [relation.GAP_SCAN]
  step with roots_spec hw t7 (by rw [et7]; exact r6) 6#usize hh relation.LIMB_SCAN bad7 sL (by decide) (by omega) (by omega) (by omega) (by simp)
    _ (fun _ => vhh) (fun c => fit c 6 (by simp [ranges])) as ⟨o7, bad8, r7, z8⟩
  rw [← hc7] at r7
  step with En.deref_spec as ⟨t8, c8, et8, hc8⟩
  step as ⟨th, eth⟩
  step as ⟨up, eup⟩
  have vup : up.val = n.theta - eta n A w := by rw [eup, sub128 _ _ (by rw [eth, c128, abs_lt]; omega), eth, c128, nt, vgp]
  step with roots_spec hw t8 (by rw [et8]; exact r7) 7#usize up relation.GAP_SCAN bad8 sG (by decide) (by omega) (by omega) (by omega) (by simp)
    _ (fun _ => vup) (fun c => fit c 7 (by simp [ranges])) as ⟨o8, bad9, r8, z9⟩
  rw [← hc8] at r8
  step with En.deref_spec as ⟨t9, c9, et9, hc9⟩
  step as ⟨th', eth'⟩
  step as ⟨dn, edn⟩
  have vdn : dn.val = n.theta + eta n A w := by rw [edn, add128 _ _ (by rw [eth', c128, abs_lt]; omega), eth', c128, nt, vgp]
  step with roots_spec hw t9 (by rw [et9]; exact r8) 8#usize dn relation.GAP_SCAN bad9 sG (by decide) (by omega) (by omega) (by omega) (by simp)
    _ (fun _ => vdn) (fun c => fit c 8 (by simp [ranges])) as ⟨o9, bad10, r9, z10⟩
  rw [← hc9] at r9
  simp only [core.hint.black_box, ct.open, bind_tc_ok, spec_ok]
  refine ⟨r9.1, ?_, fun c => List.ext_getElem (by simp [r9.1, ll]) fun i h1 h2 => ?_⟩
  · rw [decide_eq_true_iff, show (bad10 = 0#u128) ↔ bad10.val = 0 from ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩,
      z10, z9, z8, z7, z6, z5, z4, z3, z2, z1, vdn, vup, vhh, vri, vnm, Holds]
    simp only [ranges, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, Nat.forall_lt_succ_right, Nat.not_lt_zero, true_and]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2, c3⟩, c4⟩, f1, f2⟩, f0⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩, f8⟩
      obtain ⟨d0, d1, d2⟩ := ms c4
      rw [d0] at f1; rw [d1] at f2; rw [d2] at f3; rw [pos c1] at f4; rw [pos' c1] at f5
      exact ⟨c1, c2, c3, c4, f0, f1, f2, f3, f4, f5, f6, f7, f8⟩
    · rintro ⟨c1, c2, c3, c4, f0, f1, f2, f3, f4, f5, f6, f7, f8⟩
      obtain ⟨d0, d1, d2⟩ := ms c4
      rw [d0, d1, d2, pos c1, pos' c1]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2, c3⟩, c4⟩, f1, f2⟩, f0⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩, f8⟩
  · have := r9.2 c i (by simp; omega)
    rw [eG, getElem!_pos _ i (by simpa [ints] using h1)] at this
    replace this := this.trans (getElem!_pos (listed n A w) i h2)
    simpa [ints] using this

end Pr
end Refine.PingoHelped.Dealt

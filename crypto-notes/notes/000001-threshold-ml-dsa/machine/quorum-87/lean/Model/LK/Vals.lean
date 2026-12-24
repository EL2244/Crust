import Model.LK.ValA
import Model.LK.ValB
import Model.LK.Where
/-! The values of the circuit. -/
namespace LK
open Lean.Grind MM MM.Pg Fields E2E E2E.PE
open Sig (iv sumTo sumTo_congr)
open Sig.Circ (numN numR bit)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] keygen keygenShape Sig.sumTo List.range

theorem keygen_masked {t : Nat} (h : ¬ (t < 22628 + 6500 ∨ (38099 ≤ t ∧ t < 38099 + 92 + 73))) :
    ∀ x, keygenShape.flatten[t]? = some x → x.1 ≠ none := fun x hx hn => by
  have e := ((good_keygen realC).log fun _ => 0).1
  rw [← e, List.getElem?_map, Option.map_eq_some_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine h (keygen_unmasked realC _ hy ?_)
  simpa [Ent.sh] using hn

theorem pick_congr {g g' : Nat → FP} (h : ∀ c, c < 92 → g c = g' c) (n : Nat) : pick g n = pick g' n := by
  unfold pick
  rw [List.filter_congr (q := fun c => decide (g' c = 1)) fun c hc => by rw [h c (List.mem_range.1 hc)]]
theorem pairNo_congr {g g' : Nat → FP} (h : ∀ c, c < 6500 → g c = g' c) (n : Nat) : pairNo g n = pairNo g' n := by
  unfold pairNo
  rw [List.filter_congr (q := fun c => decide (g' c = 0)) fun c hc => by rw [h c (List.mem_range.1 hc)]]
theorem getD_filter_spec (l : List Nat) (p : Nat → Bool) {n : Nat} (h : n < (l.filter p).length) : p ((l.filter p).getD n 0) = true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact (List.mem_filter.1 (List.getElem_mem h)).2
theorem KT.jOf_zero {zp : Nat → FP} (kt : KT zp) {n : Nat} (h : n < 3840) : zp (22628 + jOf zp n) = 0 :=
  of_decide_eq_true (getD_filter_spec (List.range 6500) (fun j => decide (zp (22628 + j) = 0)) (Nat.lt_of_lt_of_le h kt.many))
theorem KT.cOf_one {zp : Nat → FP} (kt : KT zp) {n : Nat} (h : n < 73) : zp (38099 + cOf zp n) = 1 :=
  of_decide_eq_true (getD_filter_spec (List.range 92) (fun c => decide (zp (38099 + c) = 1)) (Nat.lt_of_lt_of_le h kt.enough))
theorem jOf_lt (zp : Nat → FP) (n : Nat) : jOf zp n < 6500 := pairNo_lt _ _
theorem cOf_lt (zp : Nat → FP) (n : Nat) : cOf zp n < 92 := pick_lt _ _
theorem one_ne : (0 : FP) ≠ 1 := by decide +kernel

section
variable {zp : Nat → FP} {s : Pl → FP} {o : KeyOut FP} (S : KeySpec realC s o) (w1 : ∀ n, n < 22628 → o.sq n = zp n)
  (w2 : ∀ j, j < 6500 → o.z j = zp (22628 + j)) (w3 : ∀ c, c < 92 → o.good c = zp (38099 + c))
  {b : Nat → Bool} (hb : ∀ n, n < 22628 → (1 + s (.src n) / lowRoot (zp n)) / 2 = bit (b n))
include w1 hb in
theorem beta_of {n : Nat} (hn : n < 22628) : βV realC s o.sq n = bit (b n) := by rw [← hb n hn, βV, w1 n hn]; rfl
include S w1 w2 w3 hb in
theorem opens' : (∀ j, j < 6500 → zp (22628 + j) = bit (b (3 * j + 2)) * (bit (b (3 * j)) + bit (b (3 * j + 1)))) ∧
    ∀ c, c < 92 → zp (38099 + c) = iv (numN (candB b c) 34 < 16291530649) := by
  refine ⟨fun j hj => ?_, fun c hc => ?_⟩
  · rw [← w2 j hj, S.z j hj, beta_of w1 hb (by omega), beta_of w1 hb (by omega), beta_of w1 hb (by omega)]
  · rw [← w3 c hc, S.good c hc]
    exact Sig.Circ.less_correct (b := candB b c) _ primeP 17 5 (fun j hj => beta_of w1 hb (show 19500 + 34 * c + j < 22628 by omega))
      (by omega) (by omega) (by decide)
end

/-- The openings of rounds 3, 4 and 10 follow from the source bits. -/
theorem opensB {zp : Nat → FP} {s : Pl → FP} (ht : AllTrue s ((keygen realC).log zp) zp 0) :
    (∀ n, n < 22628 → s (.src n) * s (.src n) = zp n) ∧
    ∀ b : Nat → Bool, (∀ n, n < 22628 → (1 + s (.src n) / lowRoot (zp n)) / 2 = bit (b n)) →
      (∀ j, j < 6500 → zp (22628 + j) = bit (b (3 * j + 2)) * (bit (b (3 * j)) + bit (b (3 * j + 1)))) ∧
      ∀ c, c < 92 → zp (38099 + c) = iv (numN (candB b c) 34 < 16291530649) :=
  have S : KeySpec realC s ((keygen realC).out zp) := sem_keygen.run zp 0 _ ht
  have w := keygen_where realC zp
  ⟨fun n hn => (S.sq n hn).trans (w.1 n hn), fun _ hb => opens' S w.1 w.2.1 w.2.2.1 hb⟩

theorem src_bit {zp : Nat → FP} {s : Pl → FP} {n : Nat} (h : NzSquare (zp n)) (a : s (.src n) * s (.src n) = zp n) :
    s (.src n) = srcOf zp (bitOf zp s) (.src n) := by
  rw [← (root_facts h).1] at a
  simp only [srcOf, bitOf, decide_eq_true_eq]
  split
  · assumption
  · exact (Sig.sq_eq_sq a).resolve_left ‹_›
theorem opens {zp : Nat → FP} {s : Pl → FP} (ht : AllTrue s ((keygen realC).log zp) zp 0) :
    (∀ n, n < 22628 → zp n = s (.src n) * s (.src n)) ∧ ((∀ n, n < 22628 → NzSquare (zp n)) →
      (∀ j, j < 6500 → zp (22628 + j) = bit (bitOf zp s (3 * j + 2)) * (bit (bitOf zp s (3 * j)) + bit (bitOf zp s (3 * j + 1)))) ∧
      ∀ c, c < 92 → zp (38099 + c) = iv (numN (candB (bitOf zp s) c) 34 < 16291530649)) :=
  have o := opensB ht
  ⟨fun n hn => (o.1 n hn).symm, fun h => o.2 _ fun n hn => by
    rw [src_bit (h n hn) (o.1 n hn)]; exact beta_bit (h n hn) _⟩

theorem vals' {zp : Nat → FP} {s : Pl → FP} {o : KeyOut FP} (kt : KT zp) (S : KeySpec realC s o)
    (w1 : ∀ n, n < 22628 → o.sq n = zp n) (w2 : ∀ j, j < 6500 → o.z j = zp (22628 + j))
    (w3 : ∀ c, c < 92 → o.good c = zp (38099 + c)) (w4 : ∀ n, n < 73 → o.o n = zp (38191 + n)) : Vals zp s o := by
  have src : ∀ n, n < 22628 → s (.src n) = srcOf zp (bitOf zp s) (.src n) := fun n hn =>
    src_bit (kt.sq n hn) ((S.sq n hn).trans (w1 n hn))
  have hb : ∀ n, n < 22628 → (1 + s (.src n) / lowRoot (zp n)) / 2 = bit (bitOf zp s n) := fun n hn => by
    rw [src n hn]; exact beta_bit (kt.sq n hn) _
  have β := fun n (hn : n < 22628) => beta_of w1 hb hn
  obtain ⟨z, good⟩ := opens' S w1 w2 w3 hb
  generalize hb' : bitOf zp s = b at src β z good
  clear hb
  have tr : ∀ n, n < 3840 → tV (βV realC s o.sq) (pairNo o.z n) = ((((trOf zp b n).val : Int) - 2 : Int) : FP) := fun n hn => by
    have e : pairNo o.z n = jOf zp n := pairNo_congr w2 n
    have l := jOf_lt zp n
    have a := (kt.jOf_zero hn).symm.trans (z _ l)
    rw [e, tV, β _ (by omega), β _ (by omega), β _ (by omega), trOf]
    revert a
    cases b (3 * jOf zp n) <;> cases b (3 * jOf zp n + 1) <;> cases b (3 * jOf zp n + 2) <;> decide +kernel
  have key : ∀ i, i < 3840 → sV (βV realC s o.sq) o.z i = ((keyI (trOf zp b) i : Int) : FP) := fun i hi => by
    rw [sV, tr _ hi, keyI, if_pos hi]
  have cd : ∀ m j, j < 34 → candV (βV realC s o.sq) (pick o.good m) j = bit (candB b (cOf zp m) j) := fun m j hj => by
    have := cOf_lt zp m
    rw [show pick o.good m = cOf zp m from pick_congr w3 m]
    exact β _ (show 19500 + 34 * cOf zp m + j < 22628 by omega)
  have op : ∀ m, m < 73 → o.o m = ((testVal (keyI (trOf zp b)) m : Int) : FP) + ((numN (candB b (cOf zp m)) 34 : Nat) : FP) :=
    fun m hm => by rw [S.opened m hm, tested_val key hm, Sig.Circ.numR_bits (cd m)]
  have one : ∀ m, m < 73 → r16V (candV (βV realC s o.sq) (pick o.good m)) (realC.val (o.o m)) (cap m)
      = iv (testVal (keyI (trOf zp b)) m % 16291530649 ≤ testCap m) := fun m hm => by
    have lt : numN (candB b (cOf zp m)) 34 < 16291530649 := Classical.byContradiction fun n => by
      have := (kt.cOf_one hm).symm.trans (good _ (cOf_lt zp m))
      rw [Sig.Circ.iv_neg n] at this
      exact one_ne this.symm
    rw [← (cap_eq m).1]
    exact r16_correct (cd m) lt _ (cap_eq m).2 (op m hm)
  subst hb'
  refine ⟨src, ⟨z, good, fun m hm => (w4 m hm).symm.trans (op m hm)⟩, fun n hn => (S.key n hn).trans (key n hn),
    fun j hj => (ev_gam S.γ j).trans (gam_Gam key (by omega)), fun h hh => ?_⟩
  rw [S.bit h hh, sumTo_congr fun j hj => one (37 * h + j) (by omega), testSum]
  have : h = 0 ∨ h = 1 := by omega
  rcases this with rfl | rfl
  · rw [if_pos rfl]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero]
    exact (Ring.sub_eq_add_neg _ _).symm
  · rw [if_neg (by decide)]
    simp only [Nat.mul_one, Nat.reduceSub]
    exact (Ring.sub_eq_add_neg _ _).symm

theorem vals {zp : Nat → FP} {s : Pl → FP} (ht : AllTrue s ((keygen realC).log zp) zp 0) (kt : KT zp) :
    Vals zp s ((keygen realC).out zp) :=
  have w := keygen_where realC zp
  vals' kt (sem_keygen.run zp 0 _ ht) w.1 w.2.1 w.2.2.1 w.2.2.2
end LK

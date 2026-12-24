import Refine.GlazeJoined.Proof.Prove.Fields
/-! # The link, the tie and the groups of bits -/
noncomputable section
namespace Refine.GlazeJoined.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval)
open glaze_proof.field (Fp)
open Rust.Scalar
attribute [local irreducible] Glaze.Runs

theorem linked_spec {s L} (hs : InputOk s L) (w : Slice Fp) {g} (hw : Has w.val 833 g) : relation.linked s w ⦃ o => o.val = 0 ↔ ∀ j : Fin 4,
    g (529 + j) + ∑ p : Fin 4, (input s).lambda[p.val]! j * g (264 + p) = (input s).link j ∧
    g (128 + j) + ∑ i ∈ range 128, ((input s).upsilon[j.val]!).getD i 0 * g i = (input s).tie j ⦄ := by
  have P := places
  obtain ⟨-, c2, c3⟩ := hs
  have c1 : ∀ a ∈ s.lambda.val, Words a.val := fun a m w n => c3 w (by simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap]; exact .inr (.inl (.inl ⟨a, m, n⟩)))
  have l := hw.1
  have zero (x : F) : x.val = 0 ↔ x = 0 := ZMod.val_eq_zero x
  unfold relation.linked relation.linked_loop0
  refine index_loop _ (fun k (o : U64) => o.val = 0 ↔ ∀ j : Fin 4, j.val < k →
    g (529 + j) + ∑ p : Fin 4, (input s).lambda[p.val]! j * g (264 + p) = (input s).link j ∧
    g (128 + j) + ∑ i ∈ range 128, ((input s).upsilon[j.val]!).getD i 0 * g i = (input s).tie j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' o hj e h
    have hj : j.val < 4 := hj
    let J : Fin 4 := ⟨j.val, hj⟩
    simp only [relation.linked_loop0.body, e, lift, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    have hx := ex ▸ hw.get (i := i.val) (by omega)
    have cy : Canon y := c3 y (by rw [ey]; simp)
    step with Glaze.sub_spec x y hx.1 cy as ⟨u, u1, u2⟩
    have inner : relation.linked_loop0_loop0 ⟨0#usize, 4#usize⟩ s.lambda w j u ⦃ r => Canon r ∧
        fp r = fp u + ∑ p ∈ range 4, (input s).lambda[p]! J * g (264 + p) ⦄ := by
      unfold relation.linked_loop0_loop0
      refine index_loop _ (fun k r => Canon r ∧ fp r = fp u + ∑ p ∈ range k, (input s).lambda[p]! J * g (264 + p)) _ _ _ _ (by simp) (by simpa) ?_ ?_
      · rintro p it it' r hp e ⟨r1, r2⟩
        have hp : p.val < 4 := hp
        simp only [relation.linked_loop0_loop0.body, e, bind_tc_ok]
        step as ⟨a, ea⟩
        step as ⟨f, ef⟩
        step as ⟨q, eq⟩
        step as ⟨z, ez⟩
        have hz := ez ▸ hw.get (i := q.val) (by omega)
        have cf : Canon f := c1 a (by rw [ea]; simp) f (by rw [ef]; simp)
        step with Glaze.mul_spec f z cf hz.1 as ⟨m, m1, m2⟩
        step with Glaze.add_assign_spec r m r1 m1 as ⟨n, n1, n2⟩
        refine ⟨_, rfl, n1, ?_⟩
        rw [n2, r2, m2, hz.2, sum_range_succ, add_assoc, show q.val = 264 + p.val by omega, ef]
        congr 3
        simp only [input]
        rw [getElem!_pos _ _ (by simpa using hp), List.getElem_map, ← ea, fourOf_get]
      · rintro it it' r e h
        simp only [relation.linked_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, h⟩
    step with inner as ⟨v, v1, v2⟩
    step with Glaze.to_u64_spec v v1 as ⟨a, ea⟩
    step as ⟨k, ek⟩
    step as ⟨x', ex'⟩
    step as ⟨row, er⟩
    have hx' := ex' ▸ hw.get (i := k.val) (by omega)
    have cr : ∀ w ∈ row.to_slice.val, Canon w := fun w m => c2 w (List.mem_flatMap.2 ⟨row, by rw [er]; simp, by simpa using m⟩)
    obtain ⟨G, hG, gG⟩ : ∃ G, Holds w.val G ∧ ∀ n < 833, G.getD n 0 = g n := ⟨_, hw.holds, fun n hn => by
      rw [List.getD_eq_getElem _ _ (by rwa [List.length_map, List.length_range]), List.getElem_map, List.getElem_range]⟩
    step with Glaze.Argument.dot_spec row.to_slice w 128#usize _ _ (Holds.of cr) hG (by simp) (by simp [l]) as ⟨d, d1, d2⟩
    step with Glaze.add_spec x' d hx'.1 d1 as ⟨b, b1, b2⟩
    step as ⟨t, et⟩
    have ct : Canon t := c3 t (by rw [et]; simp)
    step with Glaze.sub_spec b t b1 ct as ⟨c, cc, vc⟩
    step with Glaze.to_u64_spec c cc as ⟨a', ea'⟩
    refine ⟨_, rfl, ?_⟩
    have one : a.val = 0 ∧ a'.val = 0 ↔ g (529 + J) + ∑ p : Fin 4, (input s).lambda[p.val]! J * g (264 + p) = (input s).link J ∧
        g (128 + J) + ∑ i ∈ range 128, ((input s).upsilon[J.val]!).getD i 0 * g i = (input s).tie J := by
      rw [ea, ea', zero, zero, v2, u2, vc, b2, d2, hx.2, hx'.2, ← Fin.sum_univ_eq_sum_range (fun p => (input s).lambda[p]! J * g (264 + p)),
        show i.val = 529 + J by simp only [J]; omega, show k.val = 128 + J by simp only [J]; omega, sub_eq_zero]
      refine and_congr ?_ (Eq.congr ?_ ?_)
      · rw [show (input s).link J = fp y by rw [ey]; exact fourOf_get _ J]; constructor <;> intro h <;> linear_combination h
      · refine congrArg _ (sum_congr rfl fun n hn => ?_)
        have hn : n < 128 := mem_range.1 hn
        rw [gG n (by omega)]
        simp only [input, rowsOf, J]
        rw [getElem!_pos _ _ (by simpa using hj), List.getElem_map, ← er, to_slice_val]
      · rw [et]; exact (fourOf_get _ J).symm
    rw [or_zero, or_zero, h, one]
    refine ⟨fun ⟨p, q⟩ n hn => ?_, fun p => ⟨fun n hn => p n (by omega), p J (by simp [J])⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with c | c
    · exact p n c
    · rwa [show n = J from Fin.ext c]
  · rintro it it' o e h
    simp only [relation.linked_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.trans ⟨fun p j => p j j.2, fun p j _ => p j⟩⟩

def reachOf (N S : ℤ) (k : ℕ) : ℕ := if k = 6 then (2 * N).toNat else if k = 8 then (2 * S).toNat else 2 ^ sizeOf k - 1
theorem reach_spec (n : relation.Numbers) (hn : 0 < n.n1.val ∧ n.n1.val < 2 ^ 32 ∧ 0 < n.slack.val ∧ n.slack.val < 2 ^ 32) (k : Usize)
    (hk : k.val < 9 ∧ k.val ≠ 1) : relation.reach n k ⦃ r => r.val = reachOf n.n1.val n.slack.val k.val ∧ r.val < 2 ^ 40 ⦄ := by
  unfold relation.reach reachOf
  simp only [lift, bind_tc_ok]
  split
  · have := hcastU n.n1 (by omega)
    generalize IScalar.hcast .U64 n.n1 = u at this
    step as ⟨y, hy⟩
    rw [if_pos (by assumption)]; omega
  · have := hcastU n.slack (by omega)
    generalize IScalar.hcast .U64 n.slack = u at this
    step as ⟨y, hy⟩
    rw [if_neg (by omega), if_pos (by assumption)]; omega
  · rw [if_neg (by assumption), if_neg (by assumption)]
    step with group_spec k hk.1 as ⟨c, hc⟩
    have b : c.val ≤ 33 := hc ▸ (first_succ _ hk.1).2.2.1 hk.2
    step as ⟨x, hx⟩
    have p : 2 ^ c.val ≤ 2 ^ 33 := Nat.pow_le_pow_right (by norm_num) b
    have : x.val = 2 ^ c.val := by rw [hx, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]; simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega
    have := Nat.one_le_two_pow (n := c.val)
    step as ⟨y, hy⟩
    rw [← hc]; omega
theorem first_mono : ∀ k < 9, ∀ m < 10, k < m → firstOf (k + 1) ≤ firstOf m := by decide

theorem put_bits {l L} (h : LayoutIs l L) (w : Fps) {g} (hw : Has w.val 833 g) (b : Std.Array U8 33#usize) (k n : Usize) (hk : k.val < 9 ∧ k.val ≠ 1)
    (hn : n.val = sizeOf k.val) : relation.witness_loop5_loop0 ⟨0#usize, n⟩ l ⟨w⟩ ⟨b⟩ k ⦃ r => Has r.val.val 833 fun p =>
      if L.bits + firstOf k.val ≤ p ∧ p < L.bits + firstOf k.val + n.val then ((nats b.val)[p - (L.bits + firstOf k.val)]! : F) else g p ⦄ := by
  have t := test_facts h
  have s := first_succ _ hk.1
  have big := usize_big
  unfold relation.witness_loop5_loop0
  refine index_loop _ (fun j (r : zeroize.Zeroizing Fps) => Has r.val.val 833 fun p =>
    if L.bits + firstOf k.val ≤ p ∧ p < L.bits + firstOf k.val + j then ((nats b.val)[p - (L.bits + firstOf k.val)]! : F) else g p) _ _ _ _ (by simp)
    (hw.congr fun p _ => (if_neg (by simp)).symm) ?_ ?_
  · rintro i it it' ⟨r⟩ hi e a
    simp only [relation.witness_loop5_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    have := s.2.2.1 hk.2
    step as ⟨x, ex⟩
    step as ⟨y, y1, y2⟩
    step with bits_at_spec h as ⟨u, eu⟩
    step with first_bit_spec k (by omega) as ⟨v, ev⟩
    replace ev : v.val = firstOf k.val := ev
    step as ⟨q, eq⟩
    step as ⟨p, ep⟩
    have l1 := a.1
    step as ⟨_, bk, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb]
    refine (Has.vset a p y1 y2).congr fun m _ => ?_
    by_cases c : m = p.val
    · rw [c, Function.update_self, if_pos (by omega), show p.val - (L.bits + firstOf k.val) = i.val by omega, nats_get _ _ (by simp; omega), ← ex]; simp
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e a
    simp only [relation.witness_loop5_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a⟩

/-- After the groups below k: the other places keep their values, and each group whose value is small holds its bits. -/
def Wrote5 (L : Layout) (N S : ℤ) (v : List ℤ) (g : ℕ → F) (k : ℕ) (w : List Fp) : Prop := ∃ g', Has w 833 g' ∧
  (∀ p, p < L.bits ∨ L.bits + 17 ≤ p ∧ p < L.bits + 80 → g' p = g p) ∧ ∀ m < k, m ≠ 1 → |v[m]!| < 2 ^ 62 → ∀ i < sizeOf m,
    g' (L.bits + firstOf m + i) = (split (reachOf N S m) (sizeOf m) v[m]!).1[i]!
theorem bits_loop (n : relation.Numbers) {L} (h : LayoutIs n.layout L) (hn : 0 < n.n1.val ∧ n.n1.val < 2 ^ 32 ∧ 0 < n.slack.val ∧ n.slack.val < 2 ^ 32)
    (w : Fps) {g} (hw : Has w.val 833 g) (off : U64) (v : Std.Array I64 9#usize) (b : Std.Array U8 33#usize) (c : Usize) (hc : c.val = 9) :
    relation.witness_loop5 ⟨0#usize, c⟩ n.m0 n.m1 n.b n.constant n.slack n.n1 n.layout ⟨w⟩ off ⟨v⟩ ⟨b⟩ ⦃ r o =>
      Wrote5 L n.n1.val n.slack.val (ints v.val) g 9 r.val.val ∧
      (o.val = 0 ↔ off.val = 0 ∧ ∀ m < 9, m ≠ 1 → (split (reachOf n.n1.val n.slack.val m) (sizeOf m) (ints v.val)[m]!).2 = 0) ⦄ := by
  have P := places
  unfold relation.witness_loop5
  refine index_loop _ (fun k (r : zeroize.Zeroizing Fps × U64 × zeroize.Zeroizing (Std.Array U8 33#usize)) =>
    Wrote5 L n.n1.val n.slack.val (ints v.val) g k r.1.val.val ∧
    (r.2.1.val = 0 ↔ off.val = 0 ∧ ∀ m < k, m ≠ 1 → (split (reachOf n.n1.val n.slack.val m) (sizeOf m) (ints v.val)[m]!).2 = 0)) _ _ _ _ (by simp)
    ⟨⟨g, hw, fun _ _ => rfl, nofun⟩, by simp⟩ ?_ ?_
  · rintro k it it' ⟨⟨r⟩, o, ⟨a⟩⟩ hk e ⟨⟨g', g1, g2, g3⟩, h2⟩
    simp only [relation.witness_loop5.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    dsimp only at g1 h2
    split
    · have k1 : k.val ≠ 1 := by scalar_tac
      have s := first_succ k.val (by omega)
      have := s.2.2.1 k1
      step as ⟨x, ex⟩
      have vx : (ints v.val)[k.val]! = x.val := by rw [ints_get _ _ (by simp; omega), ex]
      step with reach_spec n hn k ⟨by omega, k1⟩ as ⟨R, eR, bR⟩
      step with group_spec k (by omega) as ⟨m, em⟩
      step as ⟨u, bk, u1, u2, u3⟩
      step with split_spec x R u bR (by omega) as ⟨z, y, y1, _, y3, y4⟩
      step with group_spec k (by omega) as ⟨m', em'⟩
      step with put_bits h r g1 (bk y) k m' ⟨by omega, k1⟩ em' as ⟨r', hr⟩
      have ly : y.val.length = m.val := y1.trans u2
      rw [u2, em, eR] at y3 y4
      refine ⟨_, rfl, ⟨_, hr, fun p hp => ?_, fun j hj j1 hv i hi => ?_⟩, ?_⟩
      · have : k.val = 0 ∨ firstOf 2 ≤ firstOf k.val := by
          rcases Nat.lt_or_ge 1 k.val with c | c
          · exact .inr (first_mono 1 (by omega) _ (by omega) c)
          · omega
        have f0 : firstOf 0 = 0 ∧ sizeOf 0 = 17 ∧ firstOf 2 = 80 := by decide
        rw [if_neg (by rcases this with c | c <;> [rw [em', c]; skip] <;> omega), g2 p hp]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
        · have := first_mono j (by omega) k.val (by omega) c; have := first_succ j (by omega)
          rw [if_neg (by omega)]; exact g3 j c j1 hv i hi
        · rw [if_pos (by omega), Nat.add_sub_cancel_left, vx, ← y4 (vx ▸ hv), u3, Glaze.Argument.setSlice_zero _ _ (by rw [a.property]; show _ ≤ 33; omega),
            nats_get _ _ (by rw [List.length_append]; omega), nats_get _ _ (by omega), List.getElem_append_left]
      · dsimp only
        rw [or_zero, h2, y3, ← vx, and_assoc]
        refine and_congr_right fun _ => ⟨fun ⟨p, q⟩ j hj j1 => ?_, fun p => ⟨fun j hj => p j (by omega), p _ (by omega) k1⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
        exacts [p j c j1, q]
    · have k1 : k.val = 1 := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, ⟨g', g1, g2, fun j hj j1 => g3 j (by omega) j1⟩, h2.trans (and_congr_right fun _ => ?_)⟩
      exact ⟨fun p j hj j1 => p j (by omega) j1, fun p j hj => p j (by omega)⟩
  · rintro it it' ⟨r, o, a⟩ e h
    simp only [relation.witness_loop5.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hc] at h; exact h⟩

end Refine.GlazeJoined.Prover

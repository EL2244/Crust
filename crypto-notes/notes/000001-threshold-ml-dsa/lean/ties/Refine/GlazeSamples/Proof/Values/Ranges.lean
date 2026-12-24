import Refine.GlazeSamples.Proof.Values.Base
/-! # The ranges of a row -/
noncomputable section
namespace Refine.GlazeSamples.Score.Val
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (F fp fourOf ip Canon roundedUp)
open GlazeJoined (Words adjoined residues low high)
open GlazeJoined.Prover hiding equal_spec
open GlazeLasting.Relation (leafOf LeafOk)
open MoulinUnaided.Wire (Holding)
open _root_.Refine.MoulinUnaided (Word fp_add fp_sub fp_mul fp_reduce fp_centred fp_zero secret_new secret_deref)
open Rust.Scalar

theorem plain_spec (n : Usize) (h : n.val ≤ 20) : relation.values.plain n ⦃ r => ints r.val = plain n.val ⦄ := by
  have big := usize_big
  unfold relation.values.plain relation.values.plain_loop
  step as ⟨m, em⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec I64) => ints o.val = plain k) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' o hi e ho
    have l : o.val.length = i.val := by simpa [plain, ints] using congrArg List.length ho
    simp only [relation.values.plain_loop.body, e, bind_tc_ok]
    step as ⟨j, ej⟩
    step as ⟨p, ep⟩
    step as ⟨o', eo⟩
    refine ⟨_, rfl, ?_⟩
    have vp : p.val = 4 ^ i.val := by rw [ep, one_shl _ (by omega), ej, pow_mul]; norm_num
    rw [eo, plain, List.range_succ, List.map_append, ← plain, ← ho]; simp [ints, vp]
  · rintro it it' o e h
    simp only [relation.values.plain_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem plain_len (n : ℕ) : (plain n).length = n := by simp [plain]
/-- The count of limbs of an interval. -/
def limbCount (top : ℕ) : ℕ := Nat.find (⟨top, by have := Nat.lt_pow_self (show 1 < 4 by decide) (n := top); omega⟩ : ∃ n, top < 2 * 4 ^ n)
theorem limbCount_eq {top n : ℕ} (h1 : 2 * 4 ^ n ≤ top) (h2 : top < 2 * 4 ^ (n + 1)) : limbCount top = n + 1 := by
  rw [limbCount, Nat.find_eq_iff]
  exact ⟨h2, fun m hm => by have := Nat.pow_le_pow_right (show 0 < 4 by decide) (show m ≤ n by omega); omega⟩
theorem withBit_eq {top n : ℕ} (least : ℤ) (h1 : 2 * 4 ^ n ≤ top) (h2 : top < 2 * 4 ^ (n + 1)) : withBit top least =
    ⟨plain n ++ [min (4 ^ n) ((top - 4 ^ n + 1 : ℤ) / 3)], least, top - 4 ^ n + 1 - 3 * min (4 ^ n) ((top - 4 ^ n + 1 : ℤ) / 3)⟩ := by
  have := limbCount_eq h1 h2
  unfold limbCount at this
  simp only [withBit, this, Nat.add_sub_cancel]
theorem free_spec (top : I64) (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 16) (h1 : 2 * 4 ^ n ≤ top.val.toNat) (h2 : top.val.toNat < 2 * 4 ^ (n + 1)) (least : ℤ) :
    relation.values.with_free_bit top ⦃ w f => (⟨ints w.val, least, f.val⟩ : Range) = withBit top.val.toNat least ⦄ := by
  have big := usize_big
  have p (k : ℕ) : 0 < 4 ^ k := by positivity
  have pn : 4 ^ n ≤ 4 ^ 16 := Nat.pow_le_pow_right (by decide) hn.2
  have t0 : (top.val.toNat : ℤ) = top.val := by have := p n; omega
  have loop : relation.values.with_free_bit_loop top 1#usize ⦃ m => m.val = n + 1 ⦄ := by
    unfold relation.values.with_free_bit_loop
    refine loop.spec_decr_nat (fun m : Usize => n + 1 - m.val) (fun m => m.val ≤ n + 1) _ _ _ ?_ (by simp)
    intro m hm
    unfold relation.values.with_free_bit_loop.body
    step as ⟨j, ej⟩
    step as ⟨q, eq⟩
    have pm : 4 ^ m.val ≤ 4 ^ 17 := Nat.pow_le_pow_right (by decide) (by omega)
    have c : ((2 : ℤ) ^ j.val) = ((4 ^ m.val : ℕ) : ℤ) := by rw [ej, pow_mul]; push_cast; norm_num
    have vq : q.val = 2 * ((4 ^ m.val : ℕ) : ℤ) := by
      rw [eq, shl64 _ _ (by rw [c, abs_lt]; generalize 4 ^ m.val = y at pm; omega), c]
    split
    · rename_i c1
      have c1 : q.val ≤ top.val := c1
      have : m.val ≤ n := by
        by_contra k; rw [show m.val = n + 1 by omega] at vq; omega
      step as ⟨m', em⟩
      omega
    · rename_i c1
      have c1 : ¬ q.val ≤ top.val := c1
      refine (spec_ok _).2 ?_
      by_contra k
      have := Nat.pow_le_pow_right (show 0 < 4 by decide) (show m.val ≤ n by dsimp only at k; omega); omega
  unfold relation.values.with_free_bit
  step with loop as ⟨m, em⟩
  step as ⟨i, ei⟩
  step with plain_spec i (by omega) as ⟨w, ew⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨last, el⟩
  have vl : last.val = ((4 ^ n : ℕ) : ℤ) := by rw [el, one_shl _ (by omega), show i2.val = 2 * n by omega, pow_mul]; push_cast; norm_num
  have s4 : 4 ^ (n + 1) = 4 * 4 ^ n := pow_succ' 4 n
  have := p n
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨third, et⟩
  have vt : third.val = i4.val / 3 := by rw [et]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  refine spec_bind (Pₘ := fun y : I64 => y.val = min last.val third.val) (by
    split <;> rename_i c <;> refine (spec_ok _).2 ?_
    · have c : third.val < last.val := c; omega
    · have c : ¬ third.val < last.val := c; omega) fun y ey => ?_
  have by' : 0 ≤ y.val ∧ y.val ≤ 4 ^ 16 := by rw [ey]; omega
  have lw : w.val.length = n := by have := congrArg List.length ew; simp [ints, plain] at this; omega
  step as ⟨w1, e5⟩
  step as ⟨i5, e6⟩
  step as ⟨i6, e7⟩
  step as ⟨i7, e8⟩
  step as ⟨i8, e9⟩
  rw [withBit_eq least h1 h2, t0, e5, show (4 : ℤ) ^ n = last.val by rw [vl]; push_cast; rfl, show (top.val - last.val + 1) / 3 = third.val by omega, ← ey,
    show n = i.val by omega, ← ew]
  simp only [ints, List.map_append, List.map_cons, List.map_nil, Range.mk.injEq, true_and]; omega

/-- The range of the slack, by its size. -/
theorem slack_cases {s : ℤ} (h : 2 ^ 28 ≤ s ∧ s < 2 ^ 32) : ∃ n, (n = 14 ∨ n = 15) ∧ 2 * 4 ^ n ≤ (2 * s).toNat ∧ (2 * s).toNat < 2 * 4 ^ (n + 1) := by
  by_cases c : s < 2 ^ 30
  · exact ⟨14, .inl rfl, by omega, by omega⟩
  · exact ⟨15, .inr rfl, by omega, by omega⟩
/-- One to 16 weights, each positive and at most 2^32, with |least| at most 2^32 and free from 0 to 2^34. -/
def Fine (r : Range) : Prop := r.weights ≠ [] ∧ r.weights.length ≤ 16 ∧ (∀ w ∈ r.weights, 0 < w ∧ w ≤ 2 ^ 32) ∧ |r.least| ≤ 2 ^ 32 ∧ 0 ≤ r.free ∧ r.free ≤ 2 ^ 34
theorem plain_mem {n : ℕ} (h : n ≤ 16) : ∀ w ∈ plain n, 0 < w ∧ w ≤ 2 ^ 32 := fun w m => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
  exact ⟨by positivity, (pow_le_pow_right₀ (by norm_num) (show i ≤ 16 by have := List.mem_range.1 hi; omega)).trans (by norm_num)⟩
theorem fine {s : ℤ} (h : 2 ^ 28 ≤ s ∧ s < 2 ^ 32) : ∀ r ∈ ranges s, Fine r := by
  have pl (n : ℕ) (l : ℤ) (h1 : 1 ≤ n) (h2 : n ≤ 16) (h3 : |l| ≤ 2 ^ 32) : Fine ⟨plain n, l, 0⟩ :=
    ⟨fun e => by have := congrArg List.length e; simp [plain_len] at this; omega, by simpa [plain_len] using h2, plain_mem h2, h3, le_rfl, by norm_num⟩
  have more (n : ℕ) (w l f : ℤ) (h2 : n ≤ 15) (hw : 0 < w ∧ w ≤ 2 ^ 32) (h3 : |l| ≤ 2 ^ 32) (hf : 0 ≤ f ∧ f ≤ 2 ^ 34) : Fine ⟨plain n ++ [w], l, f⟩ :=
    ⟨by simp, by simp [plain_len]; omega, fun x m => (List.mem_append.1 m).elim (plain_mem (by omega) x) fun m => by rwa [List.mem_singleton.1 m], h3, hf⟩
  obtain ⟨n, hn, h1, h2⟩ := slack_cases h
  intro r m
  simp only [ranges, List.mem_cons, List.not_mem_nil, or_false] at m
  rw [withBit_eq _ h1 h2, withBit_eq (n := 1) _ (by norm_num) (by norm_num)] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 10 first | exact pl _ _ (by omega) (by omega) (by norm_num) | exact more _ _ _ _ (by omega) (by norm_num) (by norm_num) (by norm_num)
  rcases hn with rfl | rfl <;> refine more _ _ _ _ ?_ ?_ ?_ ?_ <;> (try rw [abs_le]) <;> omega
theorem ranges_len (s : ℤ) : (ranges s).length = 11 := rfl
theorem first_succ (s : ℤ) (k : ℕ) (h : k < (ranges s).length) : first s (k + 1) = first s k + (ranges s)[k].weights.length := by
  rw [first, first, take_succ' _ _ h, List.map_append, List.sum_append]; simp [add_assoc]
theorem count_val {s : ℤ} (h : 2 ^ 28 ≤ s ∧ s < 2 ^ 32) : 556 ≤ count s ∧ count s ≤ 557 := by
  obtain ⟨n, hn, h1, h2⟩ := slack_cases h
  simp only [count, first, ranges]
  rw [withBit_eq _ h1 h2, withBit_eq (n := 1) _ (by norm_num) (by norm_num)]
  simp [plain_len]; omega
theorem first_le {s : ℤ} (k : ℕ) (h : k ≤ 11) : first s k ≤ count s := by
  induction h using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ k hk ih => rw [first_succ s k hk] at ih; omega

theorem three {α β γ δ : Type} {A : Result α} {B : α → Result β} {C : β → Result γ} {k : γ → Result δ} {P : γ → Prop} {Q : δ → Prop} (h : (do let a ← A; let b ← B a; C b) ⦃ c => P c ⦄)
    (hk : ∀ c, P c → k c ⦃ d => Q d ⦄) : (do let a ← A; let b ← B a; let c ← C b; k c) ⦃ d => Q d ⦄ := by
  have := spec_bind h hk; simpa only [bind_assoc] using this
def rangeOf (r : relation.values.Range) : Range := ⟨ints r.weights.val, r.least.val, r.free.val⟩
theorem ranges_spec (n : relation.Numbers) (h : (numbersOf n).Taken) : relation.values.ranges n ⦃ r => RangesAre r.val n.slack.val ⦄ := by
  have hs : 2 ^ 28 ≤ n.slack.val ∧ n.slack.val < 2 ^ 32 := h.2.2.2.2.2.2.2.2
  have big := usize_big
  unfold relation.values.ranges relation.values.ranges_loop
  rw [shl_lit 15#i32 32768#i64 (by simp) (by simp) (by simp), shl_lit 19#i32 524288#i64 (by simp) (by simp) (by simp)]
  simp only [bind_tc_ok, neg_lit 32768#i64 (-32768)#i64 (by simp), neg_lit 524288#i64 (-524288)#i64 (by simp), lift]
  step as ⟨ns, ens⟩
  generalize hc : Array.make 11#usize _ _ = counts
  generalize hl : Array.make 11#usize [0#i64, _, _, _, _, _, _, _, _, _, _] _ = least
  have len : (Slice.len counts.to_slice).val = 11 := by simp
  refine index_loop _ (fun k (o : alloc.vec.Vec relation.values.Range × Usize) => o.2.val = first n.slack.val k ∧
    o.1.val.map (fun r => (r.first.val, rangeOf r)) = ((ranges n.slack.val).zipIdx.map fun (r, i) => (first n.slack.val i, r)).take k) _ _ _ _ (by simp)
    ⟨by simp [relation.values.at.LIMBS, first], rfl⟩ ?_ ?_
  · rintro i it it' ⟨o, f⟩ hi e ⟨h1, h2⟩
    rw [len] at hi
    dsimp only at h1 h2
    have lo : o.val.length = i.val := by have := congrArg List.length h2; simp [ranges_len] at this; omega
    simp only [relation.values.ranges_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have NA : relation.values.range.NA.val = 6 := by simp [relation.values.range.NA]
    have KA : relation.values.range.KAPPA.val = 1 := by simp [relation.values.range.KAPPA]
    have key : ∀ c : Usize, c = counts.val[i.val]! → ∀ l : I64, l = least.val[i.val]! → (do
        let weights ← relation.values.plain c
        let weights1 ← if i = relation.values.range.NA then alloc.vec.Vec.push weights 450475#i64 else ok weights
        if c = 0#usize then (do
          let i3 ← if i = relation.values.range.KAPPA then ok 31#i64 else 2#i64 * n.slack
          relation.values.with_free_bit i3) else ok (weights1, 0#i64)) ⦃ (w : alloc.vec.Vec I64) (fr : I64) =>
        (⟨ints w.val, l.val, fr.val⟩ : Range) = (ranges n.slack.val)[i.val]'hi ⦄ := by
      rintro c ec l el
      obtain ⟨m, hm, a1, a2⟩ := slack_cases hs
      have cs : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
      rw [← hc] at ec; rw [← hl] at el
      have c20 : c.val ≤ 20 := by rcases cs with k | k | k | k | k | k | k | k | k | k | k <;> simp [k] at ec <;> simp [ec]
      step with plain_spec c c20 as ⟨w, ew⟩
      have lw : w.val.length = c.val := by simpa [ints, plain] using congrArg List.length ew
      rcases cs with k | k | k | k | k | k | k | k | k | k | k <;> simp only [k] at ec el ⊢ <;> simp at ec el <;> subst ec el <;>
        simp only [UScalar.eq_equiv, k, NA, KA] <;> simp only [ranges, List.getElem_cons_succ, List.getElem_cons_zero]
      all_goals first
        | (simp [ew]; done)
        | (simp; exact free_spec 31#i64 1 (by omega) (by simp) (by simp) 0)
        | (simp; step as ⟨w1, e1⟩; rw [e1, ← show ints w.val = plain 10 from ew]; simp [ints])
        | (simp; step as ⟨t, et⟩; rw [ens, ← et]; exact free_spec t m (by omega) (by rw [et]; exact a1) (by rw [et]; exact a2) _)
    have ic : Array.index_usize counts i = ok counts.val[i.val]! := ok_of (by step as ⟨c, ec⟩; rw [ec, getElem!_pos])
    have il : Array.index_usize least i = ok least.val[i.val]! := ok_of (by step as ⟨c, ec⟩; rw [ec, getElem!_pos])
    simp only [ic, il, bind_tc_ok]
    refine three (key _ rfl _ rfl) ?_
    rintro ⟨w, fr⟩ hw
    generalize least.val[i.val]! = l at hw ⊢
    replace hw : (⟨ints w.val, l.val, fr.val⟩ : Range) = (ranges n.slack.val)[i.val]'hi := hw
    simp only [uncurry_apply_pair]
    have fs := first_succ n.slack.val i.val hi
    have lw : w.val.length = ((ranges n.slack.val)[i.val]'hi).weights.length := by rw [← hw]; simp [ints]
    have := first_le (s := n.slack.val) (i.val + 1) (by omega); have := count_val hs
    step as ⟨o', eo⟩
    step as ⟨f', ef⟩
    refine ⟨_, rfl, by rw [ef, fs, h1, ← lw]; simp, ?_⟩
    rw [eo, List.map_append, h2, take_succ' _ _ (by simpa [ranges_len] using hi)]
    simp [rangeOf, h1, hw]; congr
  · rintro it it' ⟨o, f⟩ e ⟨-, h⟩
    simp only [relation.values.ranges_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [len, List.take_of_length_le (by simp [ranges_len])] at h⟩
theorem ranges_get {v : List relation.values.Range} {s : ℤ} (h : RangesAre v s) : v.length = 11 ∧ ∀ k (hk : k < v.length) (hk' : k < (ranges s).length),
    v[k].first.val = first s k ∧ rangeOf v[k] = (ranges s)[k] := by
  refine ⟨by simpa [ranges_len] using congrArg List.length h, fun k hk hk' => ?_⟩
  have := congrArg (·[k]?) h
  simpa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', rangeOf] using this
theorem count_spec (n : relation.Numbers) (h : (numbersOf n).Taken) : relation.values.count n ⦃ r => r.val = count n.slack.val ∧ 556 ≤ r.val ∧ r.val ≤ 557 ⦄ := by
  have c := count_val (s := n.slack.val) h.2.2.2.2.2.2.2.2
  have big := usize_big
  have S : relation.values.range.SLACK.val = 10 := by simp [relation.values.range.SLACK]
  unfold relation.values.count
  step with ranges_spec n h as ⟨v, hv⟩
  obtain ⟨l, g⟩ := ranges_get hv
  step as ⟨r, er⟩
  step as ⟨r', er'⟩
  simp only [S] at er er'
  obtain ⟨g1, g2⟩ := g 10 (by omega) (by simp [ranges_len])
  have fs := first_succ n.slack.val 10 (by simp [ranges_len])
  have lw : r'.weights.val.length = ((ranges n.slack.val)[10]'(by simp [ranges_len])).weights.length := by rw [← g2, er']; simp [rangeOf, ints]
  rw [← er] at g1
  have e : r.first.val + r'.weights.val.length = count n.slack.val := by rw [count, fs, g1, lw]
  step as ⟨x, ex⟩
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at ex; omega

end Refine.GlazeSamples.Score.Val

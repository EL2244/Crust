import Refine.RimeEarned.Proof.Pieces.Shares.Lists
import Refine.RimeEarned.Proof.Pieces.Shares.Weights
import Refine.RimeEarned.Proof.Frame
/-! # The rest and the answering share of a party -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Signed Sh
variable {sx : shares.Shares} {i : ℕ} {s : Shares} {S : Parties} {gid : Array U8 64#usize}
namespace Sh
/-- The weight of vector number a, and its part in the answering share. -/
def weight (ρ : Row) (i : ℕ) (S : Parties) (a : ℕ) : ℤ := let U := (setsOf ρ i)[a]!
  if a < (ρ.held i).length then ρ.pieceWeight (U ∩ S).length else ρ.noiseWeight U.length (U ∩ S).length
def Answers (ρ : Row) (i : ℕ) (S : Parties) (a : ℕ) : Prop := a < (ρ.held i).length ∧ ((setsOf ρ i)[a]! ∩ S).head? = some i
section
omit [rime_earned.Ext]
theorem sum_list (l : List ℕ) (f : ℕ → ℤ) : (l.map f).sum = ∑ a ∈ range l.length, f l[a]! := by
  induction l with
  | nil => rfl
  | cons b t ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, sum_range_succ', add_comm]; simp
theorem rest_eq (p : ℕ) : ∑ a ∈ range (setsOf ρ i).length, weight ρ i S a * (s.vectors ρ i)[a]! p = s.rest ρ i S p := by
  rw [setsOf_length, sum_range_add, Shares.rest, sum_list, sum_list]
  refine congrArg₂ (· + ·) (sum_congr rfl fun a ha => ?_) (sum_congr rfl fun a ha => ?_) <;> rw [mem_range] at ha
  · simp only [weight, setsOf, Shares.vectors, both_at _ _ _ _ (show a < (ρ.held i).length + (ρ.own i).length by omega), if_pos ha]
  · simp only [weight, setsOf, Shares.vectors, both_at _ _ _ _ (Nat.add_lt_add_left ha _),
      if_neg (show ¬ (ρ.held i).length + a < (ρ.held i).length by omega), Nat.add_sub_cancel_left]
theorem answer_eq (p : ℕ) :
    ∑ a ∈ range (setsOf ρ i).length, (if Answers ρ i S a then whole (s.vectors ρ i)[a]! p else 0) = s.answer ρ i S p := by
  rw [setsOf_length, sum_range_add, Shares.answer, sum_filter', sum_list, sum_eq_zero (s := range (ρ.own i).length), add_zero]
  · refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    simp only [Answers, setsOf, Shares.vectors, both_at _ _ _ _ (show a < (ρ.held i).length + (ρ.own i).length by omega), ha, if_true, true_and]
  · exact fun a _ => if_neg fun c => by have := c.1; omega
/-- Each set of the party rises, holds the party, and has at most g members. -/
theorem setsOf_at (h : ρ ∈ rows) {a} (ha : a < (setsOf ρ i).length) :
    (setsOf ρ i)[a]!.Pairwise (· < ·) ∧ i ∈ (setsOf ρ i)[a]! ∧ (setsOf ρ i)[a]!.length ≤ ρ.g := by
  rw [setsOf_length] at ha
  rw [setsOf, both_at _ _ _ _ ha]
  split_ifs with c
  · have m := of_held (get_mem c)
    exact ⟨(holder_fine m.1).1, m.2, (mem_sets.1 (get_mem m.1)).1.le⟩
  · have m := of_own (get_mem (l := ρ.own i) (j := a - (ρ.held i).length) (by omega))
    obtain ⟨z, z1, z2⟩ := group_mem m.1
    exact ⟨(group_fine m.1).1, m.2, (mem_sets.1 z2).1 ▸ ((rows_counted ρ h).sizes.2.2 z z1).2.2.1.le⟩
theorem weight_le (h : ρ ∈ rows) (hi : i ∈ S) {a} (ha : a < (setsOf ρ i).length) : |weight ρ i S a| ≤ ρ.den := by
  obtain ⟨a1, a2, a3⟩ := setsOf_at h ha
  have := (inter_le (S := S) a1).1; have := inter_pos a2 hi; have := (rows_counted ρ h).g
  unfold weight
  dsimp only
  split_ifs
  exacts [(rows_weigh ρ h).1 _ (by omega) (by omega) (by omega), (rows_weigh ρ h).2.1 _ (by omega) _ (by omega)]
end
theorem vector_le (hρ : ρ ∈ rows) (h : IsShares sx x gid ρ i s) {a} (ha : a < (setsOf ρ i).length) :
    Within (256 * (ρ.l + ρ.k)) (2 ^ 19) (s.vectors ρ i)[a]! ∧
      (a < (ρ.held i).length → Within (256 * (ρ.l + ρ.k)) (1024 * units ρ) (s.vectors ρ i)[a]!) := by
  rw [setsOf_length] at ha
  have := (units_held hρ i).1
  rw [Shares.vectors, both_at _ _ _ _ ha]
  split_ifs with c
  · exact ⟨fun p hp => (h.range.1 _ (get_mem c) p hp).trans (by omega), fun _ => h.range.1 _ (get_mem c)⟩
  · exact ⟨h.range.2 _ (get_mem (by omega)), fun d => absurd d c⟩
theorem share_weight_spec (hx : IsRow x ρ) (h : IsShares sx x gid ρ i s) (w : Slice I64)
    (hw : w.val.length = ρ.g + 1 ∧ ∀ u, 1 ≤ u → u ≤ ρ.g → (w.val[u]!).val = ρ.pieceWeight u) (a : Usize) (ha : a.val < (setsOf ρ i).length)
    {set} (hs : IsSet set S) (hS : S ∈ ρ.sets ρ.T) (hi : i ∈ S) :
    shares.Shares.weight sx x w a set ⦃ r => r.val = weight ρ i S a.val ⦄ := by
  obtain ⟨a1, a2, a3⟩ := setsOf_at hx.1 ha
  have := inter_le (S := S) a1; have := inter_pos a2 hi; have := hx.counted.g; have := (mem_sets.1 hS).1
  have l := h.sets.1.length_eq
  unfold shares.Shares.weight weight
  dsimp only
  by_cases c : a.val < (ρ.held i).length
  · rw [if_pos (show a < sx.held from show a.val < sx.held.val from h.sets.2 ▸ c), if_pos c]
    refine spec_bind (vec_read _ a (by omega)) fun u hu => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (size_spec ((hu ▸ h.sets.1.at ha).inter hs.1)) fun n en => spec_mono (slice_read w n (by omega)) fun r hr => ?_
    rw [hr, hw.2 _ (by omega) (by omega), en]
  · rw [if_neg (show ¬ a < sx.held from show ¬ a.val < sx.held.val from h.sets.2 ▸ c), if_neg c]
    exact spec_bind (vec_read _ a (by omega)) fun u hu => noise_weight_spec hx (hu ▸ h.sets.1.at ha) hs (by omega) (by omega)
/-- One more vector enters a sum that stays within its bound. -/
theorem add_block (y : alloc.vec.Vec Long) (w : I64) (v : Slice SignedPoly) {n Z X} {z β b : ℕ} (hy : Holds n y.val Z)
    (hZ : Within (256 * n) z Z) (hv : Holds n v.val X) (hX : Within (256 * n) b X) (hw : |w.val| ≤ β) (h : z + β * b < 2 ^ 63) :
    shares.add_weighted y.slice w v
      ⦃ r => Holds n r.val (fun p => Z p + w.val * X p) ∧ Within (256 * n) (z + β * b) fun p => Z p + w.val * X p ⦄ := by
  have k (p) (hp : p < 256 * n) : |w.val * X p| ≤ (β * b : ℕ) ∧ |Z p + w.val * X p| ≤ (z + β * b : ℕ) :=
    ⟨mul_le hw (hX p hp), (abs_add_le _ _).trans (by have := hZ p hp; have := mul_le hw (hX p hp); push_cast at *; omega)⟩
  exact spec_mono (add_weighted_spec _ w v hy hv fun p hp => by have := k p hp; omega) fun r hr => ⟨hr, fun p hp => (k p hp).2⟩
theorem sums_spec (hx : IsRow x ρ) (h : IsShares sx x gid ρ i s) {set S} (hs : IsSet set S) (hS : S ∈ ρ.sets ρ.T) (hi : i ∈ S) :
    shares.Shares.sums sx x set ⦃ f good => good = true ∧ Holds (ρ.l + ρ.k) f.rest.val (s.rest ρ i S) ∧
      Holds ρ.l f.answer.val (s.answer ρ i S) ∧ Within (256 * ρ.l) (2 ^ 20) (s.answer ρ i S) ∧
      Within (256 * (ρ.l + ρ.k)) (2 ^ 55) (s.rest ρ i S) ∧ (ρ.nc ≠ 0 → Within (256 * (ρ.l + ρ.k)) (2 ^ 27 * ρ.den) (s.rest ρ i S)) ⦄ := by
  have l := h.sets.1.length_eq
  obtain ⟨b1, b2⟩ := setsOf_le (i := i) hx.1
  obtain ⟨u1, u2⟩ := units_held hx.1 i
  have hd := hx.sizes.den.2.1
  let R (k p : ℕ) : ℤ := ∑ a ∈ range k, weight ρ i S a * (s.vectors ρ i)[a]! p
  let A (k p : ℕ) : ℤ := ∑ a ∈ range k, if Answers ρ i S a then whole (s.vectors ρ i)[a]! p else 0
  let J (k : ℕ) (good : Bool) (r : List Long) (z : List SignedPoly) : Prop := good = true ∧
    (Holds (ρ.l + ρ.k) r (R k) ∧ Within (256 * (ρ.l + ρ.k)) (k * (ρ.den * 2 ^ 19)) (R k)) ∧
    Holds ρ.l z (A k) ∧ Within (256 * ρ.l) (min k (ρ.held i).length * (units ρ + 1)) (A k)
  unfold shares.Shares.sums
  refine spec_bind (piece_weights_spec hx) fun ws hw => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (both_spec hx.first) fun n hn => spec_bind (rows_spec _ (fun _ => rfl) _ _) fun y0 l0 => ?_
  refine spec_bind (both_spec hx.first) fun n1 hn1 => spec_bind (zeros_spec _ (fun _ => rfl) _ rfl _) fun r0 hr0 => ?_
  refine spec_bind (l1_spec hx.first) fun n2 hn2 => spec_bind (zeros_spec _ (fun _ => rfl) _ rfl _) fun z0 hz0 => ?_
  rw [hn1] at hr0
  rw [hn2] at hz0
  unfold shares.Shares.sums_loop
  refine spec_bind (index_loop _ (fun k (y : alloc.vec.Vec SignedPoly × Bool × alloc.vec.Vec Long × alloc.vec.Vec SignedPoly) =>
    y.1.val.length = ρ.l + ρ.k ∧ J k y.2.1 y.2.2.1.val y.2.2.2.val)
    (fun y : Bool × alloc.vec.Vec Long × alloc.vec.Vec SignedPoly => J (setsOf ρ i).length y.1 y.2.1.val y.2.2.val) _ _ _ (by simp)
    ⟨l0.trans hn, rfl, ⟨hr0, fun _ _ => by simp [R]⟩, hz0, fun _ _ => by simp [A]⟩ ?_ ?_) ?_
  · rintro a it it' ⟨y, good, r, z⟩ ha e ⟨ly, rfl, ⟨hr, br⟩, hz, bz⟩
    have ha : a.val < (setsOf ρ i).length := by simpa [l] using ha
    obtain ⟨v1, v2⟩ := vector_le hx.1 h ha
    obtain ⟨a1, a2, -⟩ := setsOf_at hx.1 ha
    simp only [shares.Shares.sums_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (h.vector a y.slice ha ly) ?_
    rintro ⟨_, w⟩ ⟨rfl, hV⟩
    dsimp only at hV ⊢
    refine spec_bind (share_weight_spec hx h _ (by rw [deref_val]; exact hw) a ha hs hS hi) fun wt hwt => ?_
    have t : a.val * (ρ.den * 2 ^ 19) ≤ 31180 * (2 ^ 19 * 2 ^ 19) := Nat.mul_le_mul (by omega) (by omega)
    refine spec_bind (add_block r wt _ (β := ρ.den) hr br (by rw [deref_val]; exact hV) v1 (hwt ▸ weight_le hx.1 hi ha) (by omega))
      fun r' ⟨r1, r2⟩ => ?_
    have eR : (fun p => R a.val p + wt.val * (s.vectors ρ i)[a.val]! p) = R (a.val + 1) := funext fun p => by
      simp only [R, sum_range_succ, hwt]
    rw [eR] at r1 r2
    rw [← Nat.succ_mul] at r2
    have no (c : ¬ Answers ρ i S a.val) : Holds ρ.l z.val (A (a.val + 1)) ∧
        Within (256 * ρ.l) (min (a.val + 1) (ρ.held i).length * (units ρ + 1)) (A (a.val + 1)) := by
      have eA : A (a.val + 1) = A a.val := funext fun p => by simp only [A, sum_range_succ, if_neg c, add_zero]
      rw [eA]
      exact ⟨hz, fun p hp => (bz p hp).trans (by exact_mod_cast Nat.mul_le_mul_right _ (by omega))⟩
    split_ifs with c
    · have c : a.val < (ρ.held i).length := h.sets.2 ▸ c
      refine spec_bind (vec_read _ a (by omega)) fun u hu => ?_
      refine spec_bind (least_spec ((hu ▸ h.sets.1.at ha).inter hs.1) (List.ne_nil_of_mem (List.mem_inter_iff.2 ⟨a2, hi⟩))) fun j hj => ?_
      have q : j = sx.i ↔ Answers ρ i S a.val := by
        rw [UScalar.eq_equiv, hj, h.party.1, Answers, and_iff_right c]
        have := h.party.2.1
        cases (setsOf ρ i)[a.val]! ∩ S <;> simp
        omega
      split_ifs with d
      · have t : min a.val (ρ.held i).length * (units ρ + 1) ≤ (ρ.held i).length * (units ρ + 1) := Nat.mul_le_mul_right _ (by omega)
        refine spec_bind (add_whole_spec z.slice _ hz (by rw [deref_val]; exact hV) (by omega) bz (by omega)
          (fun p hp => v2 c p (by omega)) (by omega)) fun z' ⟨z1, z2⟩ => ?_
        have eA : (fun p => A a.val p + whole (s.vectors ρ i)[a.val]! p) = A (a.val + 1) := funext fun p => by
          simp only [A, sum_range_succ, if_pos (q.1 d)]
        rw [eA] at z1 z2
        rw [← Nat.succ_mul, show (min a.val (ρ.held i).length).succ = min (a.val + 1) (ρ.held i).length by omega] at z2
        exact (spec_ok _).2 ⟨_, rfl, hV.1, rfl, ⟨r1, r2⟩, z1, z2⟩
      · exact (spec_ok _).2 ⟨_, rfl, hV.1, rfl, ⟨r1, r2⟩, no (mt q.2 d)⟩
    · exact (spec_ok _).2 ⟨_, rfl, hV.1, rfl, ⟨r1, r2⟩, no fun q => c (show a.val < sx.held.val from h.sets.2 ▸ q.1)⟩
  · rintro it it' ⟨y, good, r, z⟩ e ⟨-, hy⟩
    simp only [shares.Shares.sums_loop.body, e, bind_tc_ok]
    rw [show sx.sets.len.val = (setsOf ρ i).length by simp [l]] at hy
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
  · rintro ⟨good, r, z⟩ ⟨g, ⟨hr, br⟩, hz, bz⟩
    rw [show R _ = s.rest ρ i S from funext rest_eq] at hr br
    rw [show A _ = s.answer ρ i S from funext answer_eq] at hz bz
    have t : min (setsOf ρ i).length (ρ.held i).length * (units ρ + 1) ≤ (ρ.held i).length * (units ρ + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have t1 : (setsOf ρ i).length * (ρ.den * 2 ^ 19) ≤ 31180 * (2 ^ 19 * 2 ^ 19) := Nat.mul_le_mul b1 (by omega)
    refine (spec_ok _).2 ⟨g, hr, hz, fun p hp => (bz p hp).trans (by omega), fun p hp => (br p hp).trans (by omega), fun c p hp => ?_⟩
    have t2 : (setsOf ρ i).length * (ρ.den * 2 ^ 19) ≤ 130 * (ρ.den * 2 ^ 19) := Nat.mul_le_mul_right _ (b2 c)
    exact (br p hp).trans (by omega)
theorem form_spec (hx : IsRow gx.row ρ) (h : IsShares sx gx.row gx.gid ρ i s) (j : U16) (hj : j.val = i) {set S} (hs : IsSet set S) (hS : S ∈ ρ.sets ρ.T)
    (hi : i ∈ S) : shares.Shares.form sx gx j set ⦃ (Forms ρ · (s.formed ρ i S)) ⦄ := by
  have nc : gx.row.nc > 0#u64 ↔ ρ.nc ≠ 0 := by rw [← hx.nc]; exact Nat.pos_iff_ne_zero
  unfold shares.Shares.form Shares.formed
  rw [if_neg (by simp [(UScalar.eq_equiv j sx.i).2 (hj.trans h.party.1.symm)]), holds_of (h.sealed gx rfl rfl), bind_tc_ok, if_pos rfl]
  refine spec_bind (sums_spec hx h hs hS hi) ?_
  rintro ⟨f, good⟩ ⟨g, r1, z1, z2, r2, r3⟩
  have z3 (p) (hp : p < 256 * ρ.l) : |s.answer ρ i S p| ≤ 2 ^ 24 := (z2 p hp).trans (by norm_num)
  show (if good = true then _ else _) ⦃ _ ⦄
  rw [if_pos g]
  by_cases c : ρ.nc = 0
  · rw [if_neg fun d => nc.1 d c]
    refine spec_bind (in_range_spec hx.first _ (by rw [deref_val]; exact r1) fun p hp => (r2 p hp).trans (by norm_num)) fun b1 h1 => ?_
    step as ⟨b2, h2⟩
    by_cases d : ρ.InRange (s.rest ρ i S)
    · rw [if_pos (h2.trans (h1.2 d)), if_neg fun q => q.2 d]
      exact (spec_ok _).2 ⟨r1, z1, InRange.small hx.first.1 d, z3⟩
    · rw [if_neg fun q => d (h1.1 (h2 ▸ q)), if_pos ⟨c, d⟩]
      exact (spec_ok _).2 trivial
  · rw [if_pos (nc.2 c), if_neg fun q => c q.1]
    refine (spec_ok _).2 ⟨r1, z1, fun p hp => ?_, z3⟩
    have := r3 c p hp
    have o := (hx.counted.small c).2.2.1
    have := hx.counted.odd.2
    dsimp only
    constructor <;> omega
theorem signer_spec (hg : IsGroup gx g) (hk : g.ρ.kind = .pieces) (j : U16) (h : IsShares sx gx.row gx.gid g.ρ j.val s) :
    IsSigner ⟨gx, j, .Pieces sx⟩ (signer g j.val s) := by
  have hx := IsRow.of hg.row hk
  have base : g.ρ.base = 1 := if_neg (by simp [hk])
  have p := h.party
  refine ⟨hg, ⟨rfl, ?_⟩, (spec_ok _).2 h.keys.1, fun _ l l1 l2 _ => ?_, fun set hq hm => ?_,
    (UScalar.eq_equiv j sx.i).2 p.1.symm ▸ paired_of (h.brief gx rfl rfl)⟩
  · show g.ρ.base ≤ j.val ∧ j.val < g.ρ.base + g.ρ.N
    omega
  · exact key_of_spec hx.1 h l (by change g.ρ.base ≤ _ at l1; change _ < g.ρ.base + g.ρ.N at l2; omega)
  · obtain ⟨a, b⟩ := quorum_mem hk set hq
    exact form_spec hx h j rfl a b hm
end Sh
end Refine.RimeEarned.Pieces

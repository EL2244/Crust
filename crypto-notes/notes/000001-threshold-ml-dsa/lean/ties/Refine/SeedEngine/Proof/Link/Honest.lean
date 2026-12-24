import Refine.SeedEngine.Proof.Link.Base
import Refine.SeedEngine.Proof.Link.Slack
import Refine.SeedEngine.Statement.LinkModel
import SeedEngine.Proof.Moduli
/-! # The leaves of an honest dealer multiply to its claim -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {s : store.Store} {x : Mem} {d : Dealer} {y : Linked} {χ : ℕ → Expo}

theorem prod_two (f : ℕ → K) (n : ℕ) : ∏ i ∈ range (2 * n), f i = (∏ i ∈ range n, f (2 * i + 1)) * ∏ i ∈ range n, f (2 * i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, prod_range_succ, prod_range_succ, ih, prod_range_succ, prod_range_succ]; ring
theorem prod_index (n : ℕ) (f : ℕ → K) : ∏ b : List.Vector Bool n, f (indexOf b.toList) = ∏ i ∈ range (2 ^ n), f i := by
  induction n generalizing f with
  | zero => simp [indexOf]
  | succ n ih =>
    let e : Bool × List.Vector Bool n ≃ List.Vector Bool (n + 1) :=
      ⟨fun p => p.1 ::ᵥ p.2, fun v => (v.head, v.tail), fun p => Prod.ext (List.Vector.head_cons p.1 p.2) (List.Vector.tail_cons p.1 p.2),
        fun v => v.cons_head_tail⟩
    rw [← e.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool, show 2 ^ (n + 1) = 2 * 2 ^ n from pow_succ' 2 n, prod_two,
      ← ih fun i => f (2 * i + 1), ← ih fun i => f (2 * i)]
    simp [e, indexOf]
theorem prod_getD (l : List K) {n : ℕ} (h : l.length ≤ n) : ∏ i ∈ range n, l.getD i 1 = l.prod := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    rw [prod_range_succ', List.prod_cons, ← ih (n := n) (by simpa using h), mul_comm]
    simp
theorem pw_list {α : Type} (l : List α) (f : α → Expo) : (l.map fun a => gen ^ (f a).val).prod = gen ^ (l.map f).sum.val := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, pw_add]
theorem list_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]
theorem sum_mul_range' {M : Type} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ n ∈ range (a * b), f n = ∑ i ∈ range a, ∑ j ∈ range b, f (i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- The exponent that a leaf adds. -/
def gain (x : Mem) (c : ℕ × ℕ × Expo) : Expo := if (x.values c.1).ks.getD c.2.1 0 = 1 then c.2.2 else 0
theorem bit_values (h : Stands P s x) {w c : ℕ} (hw : IsWire P w .Bit c) (i : ℕ) :
    ((x.values w).ks.getD i 0 = 0 ∨ (x.values w).ks.getD i 0 = 1) ∧ (c ≤ i → (x.values w).ks.getD i 0 = 0) := by
  have v := h.value hw.1
  rw [hw.2.1, hw.2.2] at v
  by_cases t : (x.values w).There
  · have p := v.wordsOf t
    refine ⟨?_, fun hi => List.getD_eq_default _ _ (p.length ▸ hi)⟩
    by_cases hi : i < c
    · rw [p.bits, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
      cases bit _ _ <;> simp
    · exact .inl (List.getD_eq_default _ _ (by rw [p.length]; omega))
  · rw [not_not.1 t]; simp [Vec.ks]
/-- The values of wires of bits are bits, and zero past their end. -/
def Bitwise (P : Plan) (x : Mem) : Prop := ∀ w c, IsWire P w .Bit c → ∀ i,
  ((x.values w).ks.getD i 0 = 0 ∨ (x.values w).ks.getD i 0 = 1) ∧ (c ≤ i → (x.values w).ks.getD i 0 = 0)
theorem leaf_gain {c : ℕ × ℕ × Expo} (h : (x.values c.1).ks.getD c.2.1 0 = 0 ∨ (x.values c.1).ks.getD c.2.1 0 = 1) :
    leaf gen c.2.2 ((x.values c.1).ks.getD c.2.1 0) = gen ^ (gain x c).val := by
  rw [leaf, gain]
  rcases h with h | h <;> rw [h]
  · rw [if_neg zero_ne_one, pw_zero, zero_mul, add_zero]
  · rw [if_pos rfl, one_mul, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
theorem cell_wire {c} (hc : c ∈ leafCells P y χ d) : c.1 ∈ leafWires P d := by
  simp only [leafCells, runs, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨r, hr, i, -, rfl⟩ := hc
  simp only [leafWires, numberWires, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  rcases hr with ⟨l, hl, b, hb, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact .inl ⟨l, hl, b, hb, rfl⟩
  · exact .inr ⟨u, hu, .inl rfl⟩
  · exact .inr ⟨u, hu, .inr rfl⟩
theorem leaf_is (h : LinkOk P) (hd : DealerOk P d) {w : ℕ} (hw : w ∈ leafWires P d) : ∃ c, IsWire P w .Bit c := by
  simp only [leafWires, numberWires, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ⟨l, hl, b, hb, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact ⟨_, (numbersOk h (nats_lt hd hl)).2.2.2.1 b hb⟩
  · exact ⟨_, (hd.sums u hu).2.2.1⟩
  · exact ⟨_, (hd.sums u hu).2.2.2.1⟩
/-- The gains of a run of c lanes. -/
theorem run_gain (h : Bitwise P x) {w c : ℕ} (hw : IsWire P w .Bit c) (η : ℕ → Expo) : ((runCells P (w, η)).map (gain x)).sum =
    ∑ i ∈ range c, if (x.values w).ks.getD i 0 = 1 then η i else 0 := by
  rw [runCells, List.map_map, list_range, hw.2.2]
  refine (sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_).symm
  rw [Function.comp, gain, (h _ _ hw i).2 (by simpa using hi), if_neg zero_ne_one]
theorem num_gain (L : LinkOk P) (h : Bitwise P x) {n : ℕ} (hn : n < P.numbers.val.length) :
    ((numCells P y χ n).map (gain x)).sum =
      ∑ t ∈ range (sumCount (numbersAt P n).modulus.val), χ (9 * (numbersAt P n).modulus.val + t) * sumN P y x t n := by
  have all : ∀ l : List (Wire × U32), (∀ b ∈ l, IsWire P b.1.val .Bit (numbersAt P n).count.val) →
      ((l.flatMap fun b => runCells P (b.1.val, fun i => b.2.val * etaBase P y χ n i)).map (gain x)).sum =
      ∑ i ∈ range (numbersAt P n).count.val,
        ((l.map fun b => if (x.values b.1.val).ks.getD i 0 = 1 then b.2.val else 0).sum : ℕ) * etaBase P y χ n i := fun l hl => by
    induction l with
    | nil => simp
    | cons b l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih fun a ha => hl a (by simp [ha]), run_gain h (hl b (by simp)),
        ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
      split_ifs <;> simp
  rw [numCells, all _ (numbersOk L hn).2.2.2.1]
  simp only [etaBase, sumN, mul_sum, Nat.cast_sum, Nat.cast_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_
  rw [numberAt]; ring
/-- The gains of c numbers in lanes. -/
theorem lanes_gain {w c : ℕ} (h0 : 0 < w) (n : ℕ → ℕ) (η : ℕ → Expo) :
    (∑ i ∈ range (w * c), if (inLanes w c n).ks.getD i 0 = 1 then η i else 0) =
      ∑ t ∈ range c, ∑ i : Fin w, ((n t).testBit i).toNat * η (t * w + i) := by
  rw [Nat.mul_comm, sum_mul_range']
  refine sum_congr rfl fun t ht => ?_
  rw [sum_range]
  refine sum_congr rfl fun i _ => ?_
  have ht := mem_range.1 ht
  have hi := i.isLt
  have lt : t * w + i < w * c := by nlinarith
  rw [inLanes, Vec.ks, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_range, Nat.mul_add_mod_of_lt hi,
    Nat.add_comm, Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt hi, Nat.zero_add]
  cases (n t).testBit i <;> simp

theorem etaN_at {m t i : ℕ} (hm : m ≤ 1) (hi : i < widthN m) : etaN m χ (t * widthN m + i) = -(weightOfN m i * χ (9 * m + t)) := by
  rcases two_cases hm with rfl | rfl
  · have : i < 23 := hi
    rw [etaN, show (t * widthN 0 + i) / widthN 0 = t by show (t * 23 + i) / 23 = t; omega, weightOfN, weightOfN, if_pos rfl, if_pos rfl,
      show Fin.ofNat 23 (t * widthN 0 + i) = Fin.ofNat 23 i from Fin.ext (by show (t * 23 + i) % 23 = i % 23; omega)]
  · have : i < 10 := hi
    rw [etaN, show (t * widthN 1 + i) / widthN 1 = t by show (t * 10 + i) / 10 = t; omega, weightOfN, weightOfN, if_neg one_ne_zero,
      if_neg one_ne_zero, show (t * widthN 1 + i) % 10 = i % 10 by show (t * 10 + i) % 10 = _; omega]
theorem etaK_at {m t i : ℕ} (hi : i < widthK m) : etaK m χ (t * widthK m + i) = -(modValue m * 2 ^ i * χ (9 * m + t)) := by
  rw [etaK, Nat.mul_add_mod_of_lt hi, Nat.add_comm (t * _), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]

theorem model : LinkModel := by
  intro P y x χ l n m w η
  refine ⟨fun h i b => ?_, fun t i => ?_, fun t i => ?_, fun h i => ?_, fun t i => ?_, fun t i hi => ?_, fun i => ?_, fun j a t i e => ?_⟩
  · have h : (numbersAt P l).modulus.val = 0 := h
    simp only [etaBase, h, Nat.mul_zero, Nat.zero_add]
    rw [show sumCount 0 = 9 from rfl, sum_range]; rfl
  · have := etaN_at (χ := χ) (m := 0) (t := t) (i := i) (by omega) i.isLt
    rw [weightOfN, if_pos rfl, show Fin.ofNat 23 i.val = i from Fin.ext (by simp), Nat.mul_zero, Nat.zero_add] at this
    rw [Nat.mul_comm 23]; exact this.symm
  · have := etaK_at (χ := χ) (m := 0) (t := t) (i := i) i.isLt
    rw [Nat.mul_zero, Nat.zero_add] at this
    rw [Nat.mul_comm 43]; exact this.symm
  · have h : (numbersAt P l).modulus.val = 1 := h
    simp only [etaBase, h, Nat.mul_one]
    rw [show sumCount 1 = 20 from rfl, sum_range]
  · have := etaN_at (χ := χ) (m := 1) (t := t) (i := i) le_rfl i.isLt
    rw [weightOfN, if_neg one_ne_zero, Nat.mod_eq_of_lt i.isLt] at this
    rw [Nat.mul_comm 10]; exact this
  · rw [Nat.mul_comm 31]; exact etaK_at (m := 1) hi
  · rw [numberAt, SeedEngine.number, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
    refine sum_congr rfl fun b _ => ?_
    split_ifs with c
    · exact (mul_one _).symm.trans (congrArg (fun z : Bool => w i b * z.toNat) (decide_eq_true c).symm)
    · exact (congrArg (fun z : Bool => w i b * z.toNat) (decide_eq_false c)).symm
  · rw [factor, SeedEngine.hat, show (numbersAt P l).factors = _ from e, sum_eq_single i (fun b _ c => by rw [if_neg c, mul_zero])
      (by simp), if_pos rfl, ← Nat.cast_mul, ZMod.val_natCast]

/-- The gains of the numbers, modulus by modulus. -/
theorem nums_gain (L : LinkOk P) (h : Bitwise P x) (l : List ℕ) (hl : ∀ n ∈ l, n < P.numbers.val.length) :
    ((l.flatMap (numCells P y χ)).map (gain x)).sum =
      ([0, 1].map fun m => ∑ t ∈ range (sumCount m), χ (9 * m + t) * ((l.map (sumIn P y x m t)).sum : ℕ)).sum := by
  induction l with
  | nil => simp
  | cons n l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih fun a ha => hl a (by simp [ha]), num_gain L h (hl n (by simp))]
    rcases two_cases (numbersOk L (hl n (by simp))).1 with c | c <;>
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, sumIn, c, Nat.cast_add, mul_add, sum_add_distrib] <;> simp <;>
      ring
theorem sum_filter_zero {α M : Type} [AddCommMonoid M] (l : List α) (p : α → Prop) [DecidablePred p] (f : α → M)
    (h : ∀ a ∈ l, ¬ p a → f a = 0) : ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    by_cases c : p a
    · simp [c, this]
    · simp [c, this, h a List.mem_cons_self c]
/-- The same over the sums of the dealer. -/
theorem dealer_gain (L : LinkOk P) (h : Bitwise P x) (hd : DealerOk P d) : (((nats d.numbers.val).flatMap (numCells P y χ)).map (gain x)).sum =
    (d.sums.val.map fun u => ∑ t ∈ range (sumCount u.modulus.val), χ (9 * u.modulus.val + t) * sumZ P y x d u.modulus.val t).sum := by
  rw [nums_gain L h _ fun n hn => nats_lt hd hn, ← sum_filter_zero _ (fun m => ∃ l ∈ nats d.numbers.val, (numbersAt P l).modulus.val = m) _
    fun m _ c => sum_eq_zero fun t _ => ?_, ← hd.moduli, List.map_map]
  · simp only [sumZ_eq]; rfl
  · rw [List.sum_eq_zero fun z hz => ?_, Nat.cast_zero, mul_zero]
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hz
    exact if_neg fun e => c ⟨n, hn, e⟩
theorem sum_flatMap {α β M : Type} [AddCommMonoid M] (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem cells_eq' : leafCells P y χ d = (nats d.numbers.val).flatMap (numCells P y χ) ++ d.sums.val.flatMap fun u =>
    runCells P (u.nu_bits.val, etaN u.modulus.val χ) ++ runCells P (u.quotients.val, etaK u.modulus.val χ) := by
  simp only [leafCells, runs, List.flatMap_append, List.flatMap_assoc, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rfl
/-- The product of the leaves, by the gains of the numbers and of the bits of N and k. -/
theorem leaves_gain (L : LinkOk P) (h : Bitwise P x) (hd : DealerOk P d) : ∏ b : List.Vector Bool d.depth.val, leaves P y χ x d b.toList =
    gen ^ (d.sums.val.map fun u => let m := u.modulus.val
      ∑ t ∈ range (sumCount m), χ (9 * m + t) * sumZ P y x d m t +
      ((∑ i ∈ range (widthN m * sumCount m), if (x.values u.nu_bits.val).ks.getD i 0 = 1 then etaN m χ i else 0) +
        ∑ i ∈ range (widthK m * sumCount m), if (x.values u.quotients.val).ks.getD i 0 = 1 then etaK m χ i else 0)).sum.val := by
  have dp := depth_facts L hd
  simp only [leaves]
  rw [prod_index _ fun n => List.getD _ n 1, prod_getD _ (by rw [List.length_map, cells_length L hd]; omega),
    List.map_congr_left fun c hc => leaf_gain (h _ _ (leaf_is L hd (cell_wire hc)).choose_spec _).1, pw_list,
    cells_eq', List.map_append, List.sum_append, dealer_gain L h hd, sum_flatMap, ← List.sum_map_add]
  congr 3
  refine List.map_congr_left fun u hu => ?_
  obtain ⟨-, -, a, b, -⟩ := hd.sums u hu
  rw [List.map_append, List.sum_append, run_gain h a, run_gain h b]
/-- The bits of step 1 give ν. -/
theorem preimage_sum {m ν : ℕ} (hm : m ≤ 1) (h : ν < modValue m) : ∑ i : Fin (widthN m), weightOfN m i *
    ((if m = 0 then min (ν + ν / 1023) (2 ^ 23 - 1) else ν).testBit i).toNat = ν := by
  rcases two_cases hm with rfl | rfl
  · have v : (ν : ZMod 8380417).val = ν := ZMod.val_cast_of_lt h
    have : ∑ i : Fin 23, gammaWeight i * ((min ((ν : ZMod 8380417).val + (ν : ZMod 8380417).val / 1023) (2 ^ 23 - 1)).testBit i).toNat =
      (ν : ZMod 8380417).val := (SeedEngine.Proof.largeFits 9).onto (ν : ZMod 8380417)
    rw [v] at this
    refine Eq.trans (sum_congr rfl fun i _ => ?_) this
    rw [weightOfN, if_pos rfl, if_pos rfl, show Fin.ofNat 23 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  · refine Eq.trans (sum_congr rfl fun i _ => ?_) ((SeedEngine.Proof.sum_testBit 10 ν).trans
      (Nat.mod_eq_of_lt (h.trans (by decide))))
    rw [weightOfN, if_neg one_ne_zero, if_neg one_ne_zero, Nat.mod_eq_of_lt (show i.val < 10 from i.isLt)]

theorem honest : LinkHonest := by
  intro P s x y χ h hs d hd e
  have D := h.link.dealers d hd
  rw [leaves_gain h.link (fun _ _ => bit_values h.stands) D, claimOf]
  congr 3
  refine List.map_congr_left fun u hu => ?_
  have hm := (sums_modulus D hu).1
  have sz := sizes hm
  dsimp only
  rw [(e u hu).1, (e u hu).2, bitsOfN, bitsOfK, lanes_gain (by omega), lanes_gain (by omega), ← sum_add_distrib, ← sum_add_distrib, claimed,
    sum_range]
  refine sum_congr rfl fun t _ => ?_
  obtain ⟨k1, -, k2⟩ := quotient_facts (x := x) h.link hs D u t
  have c1 := congrArg (Nat.cast : ℕ → Expo) (preimage_sum hm (show nuAt x u t < _ from residue_lt ..))
  have c2 := congrArg (Nat.cast : ℕ → Expo) ((SeedEngine.Proof.sum_testBit _ (quotientK P y x d u t)).trans (Nat.mod_eq_of_lt k1))
  have c3 := congrArg (Nat.cast : ℕ → Expo) k2
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_two] at c1 c2 c3
  have b1 : ∑ i : Fin (widthN u.modulus.val), (((if u.modulus.val = 0 then min (nuAt x u t + nuAt x u t / 1023) (2 ^ 23 - 1)
      else nuAt x u t).testBit i).toNat : Expo) * etaN u.modulus.val χ (t * widthN u.modulus.val + i) =
      -(χ (9 * u.modulus.val + t) * nuAt x u t) := by
    conv_rhs => rw [← c1, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [etaN_at hm i.isLt]; ring
  have b2 : ∑ i : Fin (widthK u.modulus.val), (((quotientK P y x d u t).testBit i).toNat : Expo) *
      etaK u.modulus.val χ (t * widthK u.modulus.val + i) = -(χ (9 * u.modulus.val + t) * (modValue u.modulus.val * quotientK P y x d u t)) := by
    conv_rhs => rw [← c2, mul_sum, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [etaK_at i.isLt]; ring
  rw [b1, b2]
  linear_combination χ (9 * u.modulus.val + t) * c3

end Refine.SeedEngine.Batch.Proof.Link

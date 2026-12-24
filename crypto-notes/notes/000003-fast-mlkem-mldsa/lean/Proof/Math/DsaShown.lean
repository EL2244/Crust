import Proof.Dsa.Keys
/-! # The leakage of signing and key generation, in terms of the values that the code computes -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa
variable [π : Perm]

open Classical in
noncomputable def refusals {P s A μ ρ κ} (a : Attempt P s A μ ρ κ) : List Bool :=
  upTo P.l (fun j => decide (¬ Below (P.γ1 - P.β) (a.z j))) ++ upTo P.k fun i => decide (¬ Below (P.γ2 - P.β) (a.low i))

variable {π}

theorem normGe_one (f : Poly) (b : Nat) : normGe [f] b = true ↔ ∃ k < 256, b ≤ (modPM (f.at k) q).natAbs := by
  simpa using normGe_range 1 b fun _ => f

theorem hash_eq {P s A μ ρ κ} (a : Attempt P s A μ ρ κ) : commitHash P A μ ρ κ = a.tilde := by
  rw [commitHash, a.hw, each_range]; rfl

theorem firstRefused_eq {P s A μ ρ κ} (a : Attempt P s A μ ρ κ) : firstRefused P s A μ ρ κ = some ((refusals a).findIdx id) := by
  have t (n : Nat) (f : Nat → Poly) : (scalarVectorNTT (ntt (ofOffsets a.os)) (((List.range n).map f).map ntt)).map nttInv =
      (List.range n).map fun i => a.times (f i) := by simp [scalarVectorNTT, Attempt.times]
  have b : sampleInBall P (commitHash P A μ ρ κ) = some (ofOffsets a.os) := hash_eq a ▸ a.ball
  simp only [firstRefused, b, Option.bind_eq_bind, Option.bind_some, a.hw, a.hs1, a.hs2, t, each2_range, each_range, Option.pure_def]
  rw [a.hy, each2_range, List.map_map, List.map_map, refusals]
  refine congrArg (fun l : List Bool => some (l.findIdx id)) (congrArg₂ (· ++ ·) ?_ ?_)
  · refine List.map_congr_left fun j hj => Bool.eq_iff_iff.2 ?_
    simp only [Function.comp, normGe_one, decide_eq_true_eq, Below, not_forall, Nat.not_lt, exists_prop]
    exact exists_congr fun k => and_congr_right fun hk => by rw [a.z_eq (List.mem_range.1 hj) hk]
  · refine List.map_congr_left fun i hi => Bool.eq_iff_iff.2 ?_
    simp only [Function.comp, normGe_one, decide_eq_true_eq, Below, not_forall, Nat.not_lt, exists_prop]
    exact exists_congr fun k => and_congr_right fun hk => by rw [at_map _ _ hk]; exact (a.low_facts (List.mem_range.1 hi) hk).1

theorem findIdx_at : ∀ {l : List Bool} {t : Nat}, t < l.length → (∀ u < t, l[u]? = some false) → (l[t]? = some true ↔ l.findIdx id = t)
  | b :: _, 0, _, _ => by cases b <;> simp [List.findIdx_cons]
  | b :: l, t + 1, h, k => by
    obtain rfl : b = false := by simpa using k 0 (by omega)
    have := findIdx_at (l := l) (t := t) (by simpa using h) fun u hu => by simpa using k (u + 1) (by omega)
    simpa [List.findIdx_cons] using this

theorem byte_inj {a b : Nat} (ha : a < 256) (hb : b < 256) (e : integerToBytes a 1 = integerToBytes b 1) : a = b := by
  have := congrArg Keccak.little e
  rwa [little_integerToBytes, little_integerToBytes, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem count_verdicts (η : Nat) (z : Bytes) : (halves η z).length = (verdicts η z).count 1 := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    simp only [halves, verdicts, List.flatMap_cons, List.length_append, List.count_append, List.map_cons, List.map_nil] at ih ⊢
    rw [ih]
    cases coeffFromHalfByte η (b.toNat % 16) <;> cases coeffFromHalfByte η (b.toNat / 16) <;> simp

theorem verdicts_append (η : Nat) (a b : Bytes) : verdicts η (a ++ b) = verdicts η a ++ verdicts η b := List.flatMap_append
theorem length_verdicts (η : Nat) (z : Bytes) : (verdicts η z).length = 2 * z.length := by
  induction z with
  | nil => rfl
  | cons b z ih => simp only [verdicts, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢; simp; omega

theorem verdicts_part {η : Nat} {f g : Nat → Byte} {n lo k : Nat} (e : verdicts η (take f n) = verdicts η (take g n)) (h : lo + k ≤ n) :
    verdicts η (bytesAt f lo k) = verdicts η (bytesAt g lo k) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [← bytesAt_zero, bytesAt_add, verdicts_append, Nat.zero_add] at e
  have l : ∀ a b, (verdicts η (bytesAt f a b)).length = (verdicts η (bytesAt g a b)).length := fun a b => by simp [length_verdicts, bytesAt]
  exact (List.append_inj (List.append_inj' e (l ..)).1 (l ..)).2

theorem map_byte_inj : ∀ {a b : List Nat}, (∀ x ∈ a, x < 256) → (∀ x ∈ b, x < 256) → a.map (BitVec.ofNat 8) = b.map (BitVec.ofNat 8) → a = b
  | [], [], _, _, _ => rfl
  | x :: a, y :: b, h, k, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    have := congrArg BitVec.toNat e.1
    have hx := h x (by simp)
    have hy := k y (by simp)
    simp only [BitVec.toNat_ofNat] at this
    rw [map_byte_inj (fun x hx => h x (by simp [hx])) (fun x hx => k x (by simp [hx])) e.2, show x = y by omega]

theorem flat_inj {f g : Nat → List Nat} : ∀ {k}, (List.range k).flatMap f = (List.range k).flatMap g →
    (∀ i ≤ k, ((List.range i).flatMap f).length = ((List.range i).flatMap g).length) → ∀ i < k, f i = g i
  | k + 1, e, l, i, hi => by
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton] at e
    obtain ⟨a, b⟩ := List.append_inj e (l k (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · exact flat_inj a (fun j hj => l j (by omega)) i c
    · exact b

theorem places_inj {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (e : places a = places b) : a = b :=
  Nat.eq_of_testBit_eq fun j => by
    by_cases h : j < 256
    · have : j ∈ places a ↔ j ∈ places b := by rw [e]
      simp only [places, List.mem_filter, List.mem_range, h, true_and] at this
      exact Bool.eq_iff_iff.2 this
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem packHints_inj {ω k : Nat} {f g : Nat → Nat} (hω : ω < 256) (hf : ((upTo k f).flatMap places).length ≤ ω)
    (hg : ((upTo k g).flatMap places).length ≤ ω) (e : packHints ω (upTo k f) = packHints ω (upTo k g)) : ∀ i < k, places (f i) = places (g i) := by
  have pre : ∀ (f : Nat → Nat) i, i ≤ k → ((upTo k f).take i).flatMap places = (List.range i).flatMap fun j => places (f j) := fun f i h => by
    rw [upTo, ← List.map_take, List.take_range, Nat.min_eq_left h, List.flatMap_map]
  have le : ∀ (f : Nat → Nat) i, (((upTo k f).take i).flatMap places).length ≤ ((upTo k f).flatMap places).length := fun f i => by
    conv => rhs; rw [← List.take_append_drop i (upTo k f), List.flatMap_append, List.length_append]
    omega
  have lk : ∀ f : Nat → Nat, (upTo k f).length = k := fun f => by simp [upTo]
  simp only [packHints, lk] at e
  obtain ⟨e1, e2⟩ := List.append_inj' e (by simp)
  have cnt : ∀ i ≤ k, (((upTo k f).take i).flatMap places).length = (((upTo k g).take i).flatMap places).length := fun i hi => by
    cases i with
    | zero => rfl
    | succ i =>
      have := congrArg (BitVec.toNat ·) (List.map_inj_left.1 e2 i (List.mem_range.2 hi))
      have a := le f (i + 1)
      have b := le g (i + 1)
      simp only [BitVec.toNat_ofNat] at this; omega
  have all := cnt k (Nat.le_refl k)
  rw [List.take_of_length_le (by rw [lk]), List.take_of_length_le (by rw [lk])] at all
  have small : ∀ (f : Nat → Nat), ∀ x ∈ (upTo k f).flatMap places, x < 256 := fun f x hx => by
    obtain ⟨_, -, hx⟩ := List.mem_flatMap.1 hx; exact List.mem_range.1 (List.mem_filter.1 hx).1
  have := map_byte_inj (small f) (small g) (List.append_inj e1 (by simpa using all)).1
  rw [← List.take_of_length_le (l := upTo k f) (Nat.le_of_eq (lk f)), ← List.take_of_length_le (l := upTo k g) (Nat.le_of_eq (lk g)),
    pre f k (Nat.le_refl _), pre g k (Nat.le_refl _)] at this
  exact flat_inj this fun i hi => by rw [← pre f i hi, ← pre g i hi, cnt i hi]

theorem offsets_inj {n : Nat} {a b : Bytes} (ha : 2 * n ≤ a.length) (hb : 2 * n ≤ b.length) (e : offsetsOf n a = offsetsOf n b) :
    a.take (2 * n) = b.take (2 * n) := by
  rw [← flatMap_part 2 n a, ← flatMap_part 2 n b]
  refine List.flatMap_congr fun j hj => eq_of_little (by have := List.mem_range.1 hj; simp [part]; omega) ?_
  have f : ∀ x : Bytes, Keccak.little (part x (2 * j) 2) = (field 16 false x j).toNat := fun x => by
    rw [part, little_eq, List.map_take, List.map_drop,
      (join_take_drop (c := 8) (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop hx); exact y.isLt) 2).1,
      (join_take_drop (c := 8) (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact y.isLt) (2 * j)).2, ← little_eq,
      field, Lanes.bits, show 8 * (2 * j) = 16 * j by omega]
    simp only [Bool.false_eq_true, false_and, ite_false, Nat.shiftRight_eq_div_pow, Bool.false_and]
    rfl
  rw [f, f]; exact List.map_inj_left.1 e j hj

open Classical in
/-- The entry for attempt n, if all earlier ones were rejected. -/
theorem attempts_at {P sk μ rnd A n} (hn : n < 1024) (e : expandA P (part sk 0 32) = some A) (ir : InRange P sk ∧ FullA P (part sk 0 32))
    (r : ∀ m < n, attempt P (skDecode P sk) A μ (H (part sk 32 32 ++ rnd ++ μ) 64) (m * P.l) = some none ∧
      FullC P (commitHash P A μ (H (part sk 32 32 ++ rnd ++ μ) 64) (m * P.l))) :
    let ρ := H (part sk 32 32 ++ rnd ++ μ) 64
    (attempts P sk μ rnd)[n]? = some (commitHash P A μ ρ (n * P.l) ++ if FullC P (commitHash P A μ ρ (n * P.l)) then
      integerToBytes ((firstRefused P (skDecode P sk) A μ ρ (n * P.l)).getD 0) 1 ++ (attempt P (skDecode P sk) A μ ρ (n * P.l)).join.getD [] else []) := by
  simp only [attempts, List.getElem?_map, List.getElem?_range hn, e, Option.map_some, Option.getD_some, ite_eq_left (And.intro ir.1 (And.intro ir.2 r))]

end PQ.Dsa

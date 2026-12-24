import Mathlib
/-! The evidence root is unique (Proposition 8): a prefix tree that splits on fixed bits of each value. -/
open Finset
namespace InheritedNames.NameRangeEvidence

def cls (S : List ℕ) (d b : ℕ) : List ℕ := S.filter fun x => x % 2^d = b

/-- stable Part commutes with Concat; splitting a class on bit d gives the two child classes. -/
theorem cls_append (S T : List ℕ) (d b : ℕ) : cls (S ++ T) d b = cls S d b ++ cls T d b :=
  List.filter_append ..
theorem cls_split (S : List ℕ) (d b : ℕ) (hb : b < 2^d) (β : ℕ) (hβ : β < 2) :
    cls S (d+1) (b + 2^d * β) = (cls S d b).filter fun x => x / 2^d % 2 = β := by
  unfold cls; rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  have h := Nat.mod_lt x (Nat.two_pow_pos d)
  rw [Nat.mod_pow_succ, ← Bool.decide_and, decide_eq_decide]
  have : x / 2^d % 2 < 2 := Nat.mod_lt _ (by norm_num)
  generalize x / 2^d % 2 = e at *
  interval_cases e <;> interval_cases β <;> omega
theorem cls_len (S : List ℕ) (d b : ℕ) (hb : b < 2^d) :
    (cls S (d+1) b).length + (cls S (d+1) (b + 2^d)).length = (cls S d b).length := by
  have h0 := cls_split S d b hb 0 (by norm_num)
  have h1 := cls_split S d b hb 1 (by norm_num)
  rw [mul_zero, add_zero] at h0; rw [mul_one] at h1
  rw [h0, h1]
  generalize cls S d b = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rcases Nat.mod_two_eq_zero_or_one (x / 2^d) with h | h <;> simp [h] <;> omega
theorem cls_bound (S : List ℕ) (hS : S.Nodup) (w d b : ℕ) (hw : ∀ x ∈ S, x < 2^w) :
    (cls S d b).length ≤ 2^(w-d) := by
  rw [cls, ← List.toFinset_card_of_nodup (hS.filter _), ← card_range (2^(w-d))]
  refine card_le_card_of_injOn (· / 2^d) ?_ ?_
  · intro x hx
    simp at hx ⊢
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d), ← pow_add]
    exact (hw x hx.1).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro x hx y hy h
    simp at hx hy h
    rw [← Nat.div_add_mod x (2^d), ← Nat.div_add_mod y (2^d), h, hx.2, hy.2]

variable {ρ : Type*} (S : List ℕ) (cap : ℕ) (Hl : ℕ → ℕ → List ℕ → ρ) (Hf : ℕ → ℕ → ℕ → ρ → ρ → ρ)
/-- accepted headers (depth, bits, m, root, deepest leaf). A leaf's list is the true class
(a modelling premise: inheritance with cls_append, cls_split and collision resistance of the anchor). -/
inductive Acc : ℕ → ℕ → ℕ → ρ → ℕ → Prop
  | leaf (d b) : (cls S d b).length ≤ cap → Acc d b (cls S d b).length (Hl d b (cls S d b)) d
  | split_node {d b m0 m1 r0 r1 h0 h1} : Acc (d+1) b m0 r0 h0 → Acc (d+1) (b + 2^d) m1 r1 h1 →
      cap < m0 + m1 → Acc d b (m0 + m1) (Hf d b (m0+m1) r0 r1) (max h0 h1)
variable {S cap Hl Hf}
lemma acc_size {d b m r h} (a : Acc S cap Hl Hf d b m r h) (hb : b < 2^d) : m = (cls S d b).length := by
  induction a with
  | leaf => rfl
  | split_node _ _ _ i0 i1 => rw [i0 (by omega), i1 (by omega), cls_len _ _ _ hb]
theorem evidence_unique {d b m r h} (a : Acc S cap Hl Hf d b m r h) (hb : b < 2^d) :
    ∀ {m' r' h'}, Acc S cap Hl Hf d b m' r' h' → m = m' ∧ r = r' := by
  induction a with
  | leaf d b hl =>
    intro _ _ _ a'
    have := acc_size a' hb
    cases a' with
    | leaf => exact ⟨rfl, rfl⟩
    | split_node => omega
  | split_node a0 a1 hc i0 i1 =>
    intro _ _ _ a'
    have := acc_size (Acc.split_node a0 a1 hc) hb
    cases a' with
    | leaf => omega
    | split_node b0 b1 _ =>
      obtain ⟨rfl, rfl⟩ := i0 (by omega) b0
      obtain ⟨rfl, rfl⟩ := i1 (by omega) b1
      exact ⟨rfl, rfl⟩
/-- If S has no repeats, its values are below 2^256 and 2^k ≤ cap, every accepted tree rooted at depth at most 256 - k has its deepest leaf at depth at most 256 - k. -/
theorem evidence_depth (hS : S.Nodup) (hw : ∀ x ∈ S, x < 2^256) (k : ℕ) (hk : k ≤ 256)
    (hc : 2^k ≤ cap) {d b m r h}
    (a : Acc S cap Hl Hf d b m r h) (hb : b < 2^d) (hd : d ≤ 256 - k) : h ≤ 256 - k := by
  induction a with
  | leaf => exact hd
  | @split_node d b _ _ _ _ _ _ a0 a1 hc' i0 i1 =>
    have h1 := acc_size (Acc.split_node a0 a1 hc') hb
    have h2 := cls_bound S hS 256 d b hw
    have : d ≠ 256 - k := by
      rintro rfl
      rw [show 256 - (256 - k) = k by omega] at h2
      omega
    exact max_le (i0 (by omega) (by omega)) (i1 (by omega) (by omega))
theorem evidence_exists (hS : S.Nodup) (w : ℕ) (hw : ∀ x ∈ S, x < 2^w) (hc : 1 ≤ cap) (k : ℕ) :
    ∀ d b, b < 2^d → w ≤ d + k → ∃ m r h, Acc S cap Hl Hf d b m r h := by
  induction k with
  | zero =>
    intro d b _ hd
    have := cls_bound S hS w d b hw
    rw [show w - d = 0 by omega] at this
    exact ⟨_, _, _, .leaf d b (by omega)⟩
  | succ k ih =>
    intro d b hb hd
    by_cases h : (cls S d b).length ≤ cap
    · exact ⟨_, _, _, .leaf d b h⟩
    · obtain ⟨_, _, _, a0⟩ := ih (d+1) b (by omega) (by omega)
      obtain ⟨_, _, _, a1⟩ := ih (d+1) (b+2^d) (by omega) (by omega)
      have := acc_size a0 (by omega); have := acc_size a1 (by omega); have := cls_len S d b hb
      exact ⟨_, _, _, .split_node a0 a1 (by omega)⟩
theorem range'_add' (s a c : ℕ) : List.range' s (a + c) = List.range' s a ++ List.range' (s + a) c := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + c = (a + c) + 1 by omega, List.range'_succ, List.range'_succ, ih (s+1),
      show s + 1 + a = s + (a + 1) by omega]
    rfl

/-- The values of the stamps i, …, j − 1, in the ledger's order. -/
def span (stamps : ℕ → List ℕ) (i j : ℕ) : List ℕ := ((List.range' i (j - i)).map stamps).flatten

theorem span_append (stamps : ℕ → List ℕ) {i j k : ℕ} (h1 : i ≤ j) (h2 : j ≤ k) :
    span stamps i k = span stamps i j ++ span stamps j k := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h2
  unfold span
  rw [show i + a + c - i = a + c by omega, show i + a - i = a by omega,
    show i + a + c - (i + a) = c by omega]
  rw [range'_add', List.map_append, List.flatten_append]

theorem cls_zero (L : List ℕ) : cls L 0 0 = L := by
  unfold cls
  exact List.filter_eq_self.2 fun a _ => by simp <;> omega

/-- Parcels: a range of stamps, a level, a prefix and a list, made by Ingest, Empty, Join and Split. -/
inductive Parcel (stamps : ℕ → List ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Prop
  | ingest (i) : Parcel stamps i (i+1) 0 0 (stamps i)
  | empty (i) : Parcel stamps i i 0 0 []
  | join {i j k d b L R} : Parcel stamps i j d b L → Parcel stamps j k d b R → Parcel stamps i k d b (L ++ R)
  | split {i j d b L} (β) : β < 2 → Parcel stamps i j d b L →
      Parcel stamps i j (d+1) (b + 2^d * β) (L.filter fun x => x / 2^d % 2 = β)

theorem parcel_span (stamps : ℕ → List ℕ) (i n : ℕ) :
    Parcel stamps i (i+n) 0 0 (span stamps i (i+n)) := by
  induction n with
  | zero => simpa [span] using Parcel.empty (stamps := stamps) i
  | succ n ih =>
    have h := Parcel.join ih (Parcel.ingest (stamps := stamps) (i+n))
    rw [show i + n + 1 = i + (n+1) by omega] at h
    convert h using 1
    rw [span_append stamps (Nat.le_add_right i n) (show i + n ≤ i + (n+1) by omega)]
    congr 1
    unfold span
    rw [show i + (n + 1) - (i + n) = 1 by omega]
    simp [List.range'_succ]

/-- A list is a parcel's exactly if it holds the values of the range that have the prefix. -/
theorem parcel_iff (stamps : ℕ → List ℕ) (i j d b : ℕ) (L : List ℕ) :
    Parcel stamps i j d b L ↔ i ≤ j ∧ b < 2^d ∧ L = cls (span stamps i j) d b := by
  constructor
  · intro p
    induction p with
    | ingest i =>
      refine ⟨by omega, by norm_num, ?_⟩
      have hs : span stamps i (i+1) = stamps i := by simp [span]
      rw [hs, cls_zero]
    | empty i =>
      refine ⟨le_rfl, by norm_num, ?_⟩
      simp [cls, span]
    | join _ _ ih1 ih2 =>
      obtain ⟨h1, hb, rfl⟩ := ih1
      obtain ⟨h2, -, rfl⟩ := ih2
      exact ⟨h1.trans h2, hb, by rw [span_append stamps h1 h2, cls_append]⟩
    | @split i j d b L β hβ _ ih =>
      obtain ⟨hij, hb, rfl⟩ := ih
      refine ⟨hij, ?_, (cls_split _ _ _ hb β hβ).symm⟩
      have := pow_succ 2 d
      interval_cases β <;> omega
  · rintro ⟨hij, hb, rfl⟩
    induction d generalizing b with
    | zero =>
      have hb0 : b = 0 := by rw [pow_zero] at hb; omega
      subst hb0
      rw [cls_zero]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
      exact parcel_span stamps i n
    | succ d ih =>
      have hb0 : b % 2^d < 2^d := Nat.mod_lt _ (Nat.two_pow_pos d)
      have hβ : b / 2^d < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)]
        rw [pow_succ] at hb; omega
      have e := Nat.mod_add_div b (2^d)
      have p := Parcel.split _ hβ (ih (b % 2^d) hb0)
      rw [← cls_split _ _ _ hb0 _ hβ, e] at p
      exact p

/-- More than cap copies of one value have no tree at a prefix of that value. -/
theorem evidence_repeat_needed {ρ : Type*} {cap : ℕ} {Hl : ℕ → ℕ → List ℕ → ρ}
    {Hf : ℕ → ℕ → ℕ → ρ → ρ → ρ} (x : ℕ) {d b m r h}
    (a : Acc (List.replicate (cap+1) x) cap Hl Hf d b m r h) : b ≠ x % 2^d := by
  induction a with
  | leaf d b hl => rintro rfl; simp [cls] at hl
  | @split_node d b m0 m1 r0 r1 h0 h1 a0 a1 hc i0 i1 =>
    intro hb
    rw [Nat.mod_pow_succ] at i0 i1
    rcases Nat.mod_two_eq_zero_or_one (x / 2^d) with e | e <;> rw [e] at i0 i1 <;> omega

/-- Canonical evidence root at depth 0. -/
theorem canonical_evidence_root (hS : S.Nodup) (hw : ∀ x ∈ S, x < 2^256) (k : ℕ) (hk : k ≤ 256)
    (hc : 2^k ≤ cap) :
    ∃ r, (∃ m h, Acc S cap Hl Hf 0 0 m r h) ∧
      ∀ m r' h, Acc S cap Hl Hf 0 0 m r' h → r' = r ∧ m = S.length ∧ h ≤ 256 - k := by
  have hc1 : 1 ≤ cap := le_trans Nat.one_le_two_pow hc
  obtain ⟨m, r, h, a⟩ := evidence_exists (Hl := Hl) (Hf := Hf) hS 256 hw hc1 256 0 0 (by norm_num) le_rfl
  refine ⟨r, ⟨m, h, a⟩, fun m' r' h' a' => ⟨(evidence_unique a' (by norm_num) a).2, ?_,
    evidence_depth hS hw k hk hc a' (by norm_num) (by omega)⟩⟩
  rw [acc_size a' (by norm_num)]; simp [cls, Nat.mod_one]

#print axioms cls_split
#print axioms evidence_repeat_needed
#print axioms canonical_evidence_root
#print axioms evidence_depth
/-- The roots that a builder can make from parcels of the range i, …, j − 1. -/
inductive Built {ρ : Type*} (stamps : ℕ → List ℕ) (i j cap : ℕ) (Hl : ℕ → ℕ → List ℕ → ρ)
    (Hf : ℕ → ℕ → ℕ → ρ → ρ → ρ) : ℕ → ℕ → ℕ → ρ → Prop
  | leaf {d b L} : Parcel stamps i j d b L → L.length ≤ cap →
      Built stamps i j cap Hl Hf d b L.length (Hl d b L)
  | node {d b m0 m1 r0 r1} : Built stamps i j cap Hl Hf (d+1) b m0 r0 →
      Built stamps i j cap Hl Hf (d+1) (b + 2^d) m1 r1 → cap < m0 + m1 →
      Built stamps i j cap Hl Hf d b (m0 + m1) (Hf d b (m0 + m1) r0 r1)

theorem built_acc {ρ : Type*} (stamps : ℕ → List ℕ) {i j cap : ℕ} {Hl : ℕ → ℕ → List ℕ → ρ}
    {Hf : ℕ → ℕ → ℕ → ρ → ρ → ρ} {d b m : ℕ} {r : ρ}
    (hB : Built stamps i j cap Hl Hf d b m r) :
    ∃ h, Acc (span stamps i j) cap Hl Hf d b m r h := by
  induction hB with
  | leaf p hl =>
    obtain ⟨-, -, rfl⟩ := (parcel_iff _ _ _ _ _ _).1 p
    exact ⟨_, Acc.leaf _ _ hl⟩
  | node _ _ hc i0 i1 =>
    obtain ⟨h0, a0⟩ := i0
    obtain ⟨h1, a1⟩ := i1
    exact ⟨_, Acc.split_node a0 a1 hc⟩

theorem acc_built {ρ : Type*} (stamps : ℕ → List ℕ) {i j cap : ℕ} {Hl : ℕ → ℕ → List ℕ → ρ}
    {Hf : ℕ → ℕ → ℕ → ρ → ρ → ρ} {d b m : ℕ} {r : ρ} {h : ℕ}
    (a : Acc (span stamps i j) cap Hl Hf d b m r h) (hij : i ≤ j) (hb : b < 2^d) :
    Built stamps i j cap Hl Hf d b m r := by
  induction a with
  | leaf d b hl => exact Built.leaf ((parcel_iff _ _ _ _ _ _).2 ⟨hij, hb, rfl⟩) hl
  | split_node _ _ hc i0 i1 => exact Built.node (i0 (by omega)) (i1 (by omega)) hc

/-- Proposition 8 in this model: builders can make exactly one root. -/
theorem built_root_unique {ρ : Type*} (stamps : ℕ → List ℕ) {i j cap : ℕ} (Hl : ℕ → ℕ → List ℕ → ρ)
    (Hf : ℕ → ℕ → ℕ → ρ → ρ → ρ) (hij : i ≤ j) (hS : (span stamps i j).Nodup)
    (hw : ∀ x ∈ span stamps i j, x < 2^256) (hc : 1 ≤ cap) :
    ∃! r, ∃ m, Built stamps i j cap Hl Hf 0 0 m r := by
  obtain ⟨r, ⟨m, h, a⟩, H⟩ := canonical_evidence_root (cap := cap) (Hl := Hl) (Hf := Hf) hS hw 0
    (by norm_num) (by simpa using hc)
  refine ⟨r, ⟨m, acc_built stamps a hij (by norm_num)⟩, ?_⟩
  rintro r' ⟨m', b'⟩
  obtain ⟨h', a'⟩ := built_acc stamps b'
  exact (H m' r' h' a').1

end InheritedNames.NameRangeEvidence
#print axioms InheritedNames.NameRangeEvidence.parcel_iff
#print axioms InheritedNames.NameRangeEvidence.built_root_unique

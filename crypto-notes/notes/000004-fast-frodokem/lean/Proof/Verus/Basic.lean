import Spec.Contracts
import Proof.Common.Call
import Proof.Common.MemoryWords
import Proof.Frodo.Mem

/-! # The definitions of `Spec/Verus.lean` inside their ranges -/

namespace FrodoAsm.Verus

variable [Unspecified] {α : Type}

theorem asNat_eq {x : Int} {n : Nat} (h : x = n) : asNat x = n := by
  subst h; simp [asNat]

theorem asU_eq {w : Nat} {x : Int} {n : Nat} (h : x = n) (hn : n < 2 ^ w) :
    asU w x = BitVec.ofNat w n := by
  subst h
  rw [asU, ite_eq_left ⟨by omega, by exact_mod_cast hn⟩, Int.toNat_natCast]

theorem div_eq {x y : Nat} (hy : 0 < y) : div x y = (x / y : Nat) := by
  rw [div, ite_eq_right (by omega)]; rfl

theorem mod_eq {x y : Nat} (hy : 0 < y) : mod x y = (x % y : Nat) := by
  rw [mod, ite_eq_right (by omega)]; rfl

theorem index_eq [Inhabited α] [OfNat α 0] (s : List α) {x : Int} {i : Nat} (h : x = i)
    (hi : i < s.length) : Seq.index s x = nth i s := by
  subst h; simp [Seq.index, nth, hi]

theorem subrange_eq (s : List α) {x y : Int} {i j : Nat} (hx : x = i) (hy : y = j) (hij : i ≤ j)
    (hj : j ≤ s.length) : Seq.subrange s x y = Frodo.subrange s i j := by
  subst hx hy
  rw [Seq.subrange, ite_eq_left (by omega)]; rfl

omit [Unspecified] in
theorem new_eq {n : Nat} {f : Int → α} {g : Nat → α} (h : ∀ i, i < n → f i = g i) :
    Seq.new n f = (List.range n).map g :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

omit [Unspecified] in
theorem length_new (n : Nat) (f : Int → α) : (Seq.new n f).length = n := by simp [Seq.new]

theorem sum_eq {n : Nat} {f : Int → Int} {g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sum n f = Frodo.sum n g := by
  induction n with
  | zero => rw [sum]; rfl
  | succ n ih =>
    have hn : ((n + 1 : Nat) : Int) - 1 = n := by omega
    rw [sum, ite_eq_right (by omega), asNat_eq hn, hn, ih fun i hi => h i (by omega), h n (by omega)]
    rfl

theorem word_eq (m : List (BitVec 8)) {x : Int} {i : Nat} (h : x = i) (hi : 2 * i + 2 ≤ m.length) :
    word m x = Frodo.word m i := by
  rw [word, index_eq m (i := 2 * i) (by omega) (by omega),
    index_eq m (i := 2 * i + 1) (by omega) (by omega)]
  rfl

omit [Unspecified] in
/-- A quantifier over the integers of a range is one over natural numbers. -/
theorem forall_range {n : Nat} {P : Int → Prop} :
    (∀ i : Int, 0 ≤ i ∧ i < n → P i) ↔ ∀ i : Nat, i < n → P i :=
  ⟨fun h i hi => h i (by omega), fun h i hi => by
    have := h i.toNat (by omega)
    rwa [Int.toNat_of_nonneg hi.1] at this⟩

omit [Unspecified] in
theorem forall_range₂ {m n : Nat} {P : Int → Int → Prop} :
    (∀ i j : Int, 0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < n → P i j) ↔ ∀ i j : Nat, i < m → j < n → P i j :=
  ⟨fun h i j hi hj => h i j (by omega), fun h i j hi => by
    have := h i.toNat j.toNat (by omega) (by omega)
    rwa [Int.toNat_of_nonneg hi.1, Int.toNat_of_nonneg hi.2.2.1] at this⟩

omit [Unspecified] in
theorem u8.length_view (x : Slice) (m : Memory) : (u8.view x m).length = x.len :=
  length_load_list _ _ _

omit [Unspecified] in
theorem u64.length_view (x : Slice) (m : Memory) : (u64.view x m).length = x.len :=
  memory_words_length _ _ _

end FrodoAsm.Verus

namespace FrodoAsm

open Verus

/-! ## From the statement of a routine to its contract -/

theorem ofNat_eq {x : BitVec 64} {n : Nat} (h : x.toNat = n) : BitVec.ofNat 64 n = x := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem length_round_constants : Keccak.round_constants.length = 24 := rfl

variable {k : Convention} {mc : List (BitVec 8)} {pc sp ra : BitVec 64} {args : List (BitVec 64)}
  {c : Contract} {tables : List Table} {ro rr rr' ws ws' fixed : List (BitVec 64 × Nat)}
  {mem : Memory}

theorem separate_of_ready (h : ready c tables [(pc, mc.length), (sp, k.pop)] ws mem)
    (hws : ws'.Sublist ws) (hro : ro ⊆ c.reads ++ tables.map fun t => (t.1, 8 * t.2.length)) :
    separate k mc pc sp ro ws' := by
  obtain ⟨_, _, hp, hs⟩ := h
  refine ⟨hp.sublist hws, fun w hw r hr => hs w (hws.subset hw) r ?_⟩
  rw [List.append_assoc]
  exact List.cons_subset_cons _ (List.cons_subset_cons _ hro) hr

theorem table_of_ready {p : BitVec 64} {t : List (BitVec 64)} {n : Nat}
    (h : ready c tables fixed ws mem) (hm : (p, t) ∈ tables) (hk : t.length = n) :
    memory_words p n mem = t ∧
      (p, 8 * n) ∈ c.reads ++ tables.map fun t => (t.1, 8 * t.2.length) := by
  subst hk
  exact ⟨h.2.1 (p, t) hm, List.mem_append_right _ (List.mem_map.2 ⟨(p, t), hm, rfl⟩)⟩

theorem one_subset {α : Type} {a : α} {l : List α} (h : a ∈ l) : [a] ⊆ l :=
  List.cons_subset.2 ⟨h, List.nil_subset _⟩

theorem call_safe_exists {evs} (h : call_safe k mc pc sp ra args rr ws evs) (hws : ws ⊆ ws')
    (hr : rr ⊆ rr') : ∃ evs, call_safe k mc pc sp ra args rr' ws' evs :=
  ⟨evs, call_safe_mono h hws hr⟩

end FrodoAsm

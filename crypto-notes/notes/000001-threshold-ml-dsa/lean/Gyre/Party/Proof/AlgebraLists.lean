import Gyre.Party.Statement.Member
import Gyre.Engine.Proof.Points
/-! # Lists of parties on bytes, and sets of parties -/
noncomputable section
namespace Gyre.Party
open Common Classical Finset
open Gyre.Engine (Setup point)

/-! ## Lengths and numbers -/
theorem packedLen_strictMono : StrictMono packedLen := fun a b h => by unfold packedLen; omega
theorem val_byte {n : ℕ} (h : n < 256) : (byte n).val = n := Nat.mod_eq_of_lt h
theorem byte_val (x : Fin 256) : byte x.val = x := Fin.ext (val_byte x.isLt)
theorem number_digits : ∀ (L n : ℕ), number ((List.range L).map fun j => byte (n / 256 ^ j)) = n % 256 ^ L
  | 0, n => by simp [number, Nat.mod_one]
  | L + 1, n => by
    have := number_digits L (n / 256)
    simp only [number, List.range_succ_eq_map, List.map_cons, List.map_map, List.foldr_cons, Function.comp_def, pow_succ',
      ← Nat.div_div_eq_div_mul] at this ⊢
    rw [this, Nat.mod_mul]; simp [byte]
theorem number_word {n : ℕ} (h : n < 2 ^ 32) : number (word n) = n := (number_digits 4 n).trans (Nat.mod_eq_of_lt h)

/-! ## Lists of parties -/
theorem length_putParties (l : List ℕ) : (putParties l).length = 1 + l.length := by simp [putParties, add_comm]
theorem map_val_byte {l : List ℕ} (h : ∀ x ∈ l, x < 256) : (l.map byte).map Fin.val = l := by
  rw [List.map_map]; exact (List.map_congr_left fun x hx => val_byte (h x hx)).trans (List.map_id _)
theorem putParties_inj {l l' : List ℕ} (h : ∀ x ∈ l, x < 256) (h' : ∀ x ∈ l', x < 256) (e : putParties l = putParties l') :
    l = l' := by
  rw [← map_val_byte h, ← map_val_byte h', (List.cons.inj e).2]
/-- What a parsed list meets, and the bytes that spell it. -/
theorem parties_some {b : Bytes} {i : ℕ} {within l : List ℕ} (h : parties b i within = some l) :
    cut b i (1 + l.length) = putParties l ∧ i + 1 + l.length ≤ b.length ∧ l.length < 256 ∧ l.Pairwise (· < ·) ∧
      ∀ x ∈ l, 0 < x ∧ x < 256 ∧ x ∈ within := by
  unfold parties at h
  dsimp only at h
  split_ifs at h with c
  obtain ⟨hi, len, rise, mem⟩ := c
  obtain rfl := Option.some.inj h
  refine ⟨?_, ?_, len.trans_lt (b.getD i 0).isLt, rise, fun x hx => ⟨(mem x hx).1, ?_, (mem x hx).2⟩⟩
  · rw [putParties, len, byte_val, List.map_map, show byte ∘ Fin.val = id from funext byte_val, List.map_id, cut, cut,
      List.drop_eq_getElem_cons hi, add_comm 1, List.take_succ_cons, List.getD_eq_getElem _ _ hi]
  · simp only [cut, List.length_map, List.length_take, List.length_drop] at len ⊢; omega
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.isLt
theorem parties_putParties (a c : Bytes) {within l : List ℕ} (len : l.length < 256) (rise : l.Pairwise (· < ·))
    (mem : ∀ x ∈ l, 0 < x ∧ x < 256 ∧ x ∈ within) : parties (a ++ putParties l ++ c) a.length within = some l := by
  have head : ((a ++ putParties l ++ c).getD a.length 0).val = l.length := by simp [putParties, val_byte len]
  have body : (cut (a ++ putParties l ++ c) (a.length + 1) l.length).map Fin.val = l := by
    refine .trans (congrArg _ ?_) (map_val_byte fun x hx => (mem x hx).2.1)
    simp [cut, putParties, ← List.drop_drop]
  unfold parties
  simp only [head, body]
  exact if_pos ⟨by simp [putParties], trivial, rise, fun x hx => ⟨(mem x hx).1, (mem x hx).2.2⟩⟩
theorem mem_upTo {n x : ℕ} : x ∈ upTo n ↔ 0 < x ∧ x ≤ n := by simp [upTo, List.mem_range'_1]; omega

/-! ## Sets of parties as rising lists -/
variable {p : Setup}
/-- The number of a party, the rising list of a set, and the set of a list. -/
def num (j : Engine.Party p) : ℕ := j.val + 1
def rising (G : Finset (Engine.Party p)) : List ℕ := (G.sort (· ≤ ·)).map num
def setOf (p : Setup) (l : List ℕ) : Finset (Engine.Party p) := {j | num j ∈ l}

theorem num_injective : Function.Injective (num (p := p)) := fun _ _ e => Fin.ext (Nat.succ_injective e)
theorem cast_num (j : Engine.Party p) : (num j : Fq) = point j := by simp [num, point]
theorem num_lt_num {i j : Engine.Party p} : num i < num j ↔ i < j := Nat.succ_lt_succ_iff
theorem exists_num {x : ℕ} : (∃ j : Engine.Party p, num j = x) ↔ x ∈ upTo p.N := by
  rw [mem_upTo]
  exact ⟨fun ⟨j, e⟩ => e ▸ ⟨Nat.succ_pos _, j.isLt⟩, fun h => ⟨⟨x - 1, by omega⟩, by simp only [num]; omega⟩⟩
@[simp] theorem mem_setOf {l : List ℕ} {j : Engine.Party p} : j ∈ setOf p l ↔ num j ∈ l := by simp [setOf]
theorem mem_rising {G : Finset (Engine.Party p)} {x : ℕ} : x ∈ rising G ↔ ∃ j ∈ G, num j = x := by simp [rising]
@[simp] theorem num_mem_rising {G : Finset (Engine.Party p)} {j} : num j ∈ rising G ↔ j ∈ G := by
  simp [mem_rising, num_injective.eq_iff]
@[simp] theorem length_rising (G : Finset (Engine.Party p)) : (rising G).length = #G := by simp [rising]
theorem rising_rises (G : Finset (Engine.Party p)) : (rising G).Pairwise (· < ·) :=
  List.pairwise_map.2 ((G.sortedLT_sort.pairwise).imp num_lt_num.2)
theorem rising_nodup (G : Finset (Engine.Party p)) : (rising G).Nodup := (rising_rises G).imp ne_of_lt
@[simp] theorem setOf_rising (G : Finset (Engine.Party p)) : setOf p (rising G) = G := by ext; simp
theorem eq_of_rises {l l' : List ℕ} (h : l.Pairwise (· < ·)) (h' : l'.Pairwise (· < ·)) (e : ∀ x, x ∈ l ↔ x ∈ l') : l = l' :=
  List.Pairwise.eq_of_mem_iff h h' e
theorem rising_setOf {l : List ℕ} (rise : l.Pairwise (· < ·)) (mem : ∀ x ∈ l, x ∈ upTo p.N) : rising (setOf p l) = l :=
  eq_of_rises (rising_rises _) rise fun x => by
    rw [mem_rising]
    exact ⟨fun ⟨j, hj, e⟩ => e ▸ mem_setOf.1 hj, fun hx => let ⟨j, e⟩ := exists_num.2 (mem x hx); ⟨j, mem_setOf.2 (e ▸ hx), e⟩⟩
theorem rising_erase (G : Finset (Engine.Party p)) (j) : rising (G.erase j) = (rising G).erase (num j) :=
  eq_of_rises (rising_rises _) ((rising_rises G).sublist List.erase_sublist) fun x => by
    rw [(rising_nodup G).mem_erase_iff, mem_rising, mem_rising]
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ ⟨num_injective.ne (ne_of_mem_erase hi), i, mem_of_mem_erase hi, rfl⟩,
      fun ⟨n, i, hi, e⟩ => ⟨i, mem_erase.2 ⟨fun k => n (k ▸ e.symm), hi⟩, e⟩⟩
/-- Sums and products along the rising list are those over the set. -/
theorem sum_rising {M : Type} [AddCommMonoid M] (G : Finset (Engine.Party p)) (g : ℕ → M) :
    ((rising G).map g).sum = ∑ j ∈ G, g (num j) := by
  rw [rising, List.map_map, ← sum_map_toList]
  exact ((sort_perm_toList G _).map _).sum_eq
theorem prod_rising {M : Type} [CommMonoid M] (G : Finset (Engine.Party p)) (g : ℕ → M) :
    ((rising G).map g).prod = ∏ j ∈ G, g (num j) := by
  rw [rising, List.map_map, ← prod_map_toList]
  exact ((sort_perm_toList G _).map _).prod_eq
/-- A parsed list among the members of a set is the rising list of a subset. -/
theorem parties_rising {b : Bytes} {i : ℕ} {M : Finset (Engine.Party p)} {l : List ℕ} (h : parties b i (rising M) = some l) :
    rising (setOf p l) = l ∧ setOf p l ⊆ M := by
  obtain ⟨-, -, -, rise, mem⟩ := parties_some h
  refine ⟨rising_setOf rise fun x hx => ?_, fun j hj => num_mem_rising.1 (mem _ (mem_setOf.1 hj)).2.2⟩
  obtain ⟨j, -, e⟩ := mem_rising.1 (mem x hx).2.2
  exact exists_num.1 ⟨j, e⟩
theorem rising_univ : rising (univ : Finset (Engine.Party p)) = upTo p.N :=
  eq_of_rises (rising_rises _) List.pairwise_lt_range' fun x => by rw [mem_rising, ← exists_num]; simp
end Gyre.Party

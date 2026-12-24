import SeedEngine.Specified.Witness.SizeCode

/-! # The engine as specified at its sizes: positions in long streams

A long stream is cut into *cells* of four bytes. A cell holds 32 bits, one string for a residue modulo `q`, or three strings of ten bits.
Each string has a number, which names its 32 spare strings. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common

/-- The kinds of entries in a long stream: bits, residues modulo `q` and residues modulo 1021. -/
inductive Lane
  | bit
  | big
  | small

instance : Fintype Lane := Fintype.ofEquiv _ (proxy_equiv% Lane)

namespace Lane
/-- The number of values. -/
@[reducible] def m : Lane → ℕ
  | bit => 2
  | big => q
  | small => 1021
/-- The bits of a string. -/
def bits : Lane → ℕ
  | bit => 1
  | big => 23
  | small => 10
/-- The number of spare strings. -/
def spares : Lane → ℕ
  | bit => 0
  | _ => 32
/-- The strings in a cell. -/
def room : Lane → ℕ
  | bit => 32
  | big => 1
  | small => 3

instance (a : Lane) : NeZero a.m := ⟨by cases a <;> decide⟩

theorem sum_eq {M : Type} [AddCommMonoid M] (f : Lane → M) : ∑ a, f a = f bit + f big + f small := by
  rw [show (univ : Finset Lane) = {bit, big, small} by ext a; cases a <;> simp, sum_insert (by simp), sum_pair (by simp), add_assoc]
theorem place_eq (a : Lane) {x y β γ : ℕ} (hβ : β < a.bits) (hγ : γ < a.bits) (h : a.bits * x + β = a.bits * y + γ) : x = y := by
  cases a <;> simp only [bits] at * <;> omega
theorem string_eq (a : Lane) {c d x y : ℕ} (hx : x < a.room) (hy : y < a.room) (h : a.room * c + x = a.room * d + y) : c = d ∧ x = y := by
  cases a <;> simp only [room] at * <;> omega
theorem spare_eq {a b : Lane} {s t : ℕ} (hs : s < a.spares + 1) (ht : t < b.spares + 1) (p : s ≠ 0) (p' : t ≠ 0)
    (h : decide (a = small) = decide (b = small)) : a = b := by
  cases a <;> cases b <;> simp [spares] at * <;> omega
end Lane

/-- A cell: the kind of its strings, and the entry at each place. -/
abbrev Cell (ι : Type) := Lane × (ℕ → Option ι)

variable {ι : Type}

/-- The cells of a list of entries. Bits fill words of eight bytes. -/
def wire (a : Lane) (x : List ι) : List (Cell ι) :=
  (List.range (if a = .bit then 2 * ((x.length + 63) / 64) else (x.length + a.room - 1) / a.room)).map fun c =>
    (a, fun π => x[a.room * c + π]?)
/-- A region ends with a block of 16 bytes. -/
def region (x : List (Cell ι)) : List (Cell ι) := x ++ List.replicate ((4 - x.length % 4) % 4) (.bit, fun _ => none)

theorem length_region (x : List (Cell ι)) : (region x).length ≤ x.length + 3 := by
  rw [region, List.length_append, List.length_replicate]; omega
theorem length_wire (a : Lane) (x : List ι) : (wire a x).length ≤ x.length / a.room + 2 := by
  rw [wire, List.length_map, List.length_range]
  cases a <;> simp [Lane.room] <;> omega

variable [Fintype ι] (kind : ι → Lane)

/-- All entries once more, which gives a place to those that a program does not use. -/
def rest : List (Cell ι) := [Lane.bit, .big, .small].flatMap fun a => region (wire a (univ.filter (kind · = a)).toList)

/-- The entry stands in cell `c` of the list, at the place `π`. -/
def Stands (l : List (Cell ι)) (i : ι) (c π : ℕ) : Prop := ∃ f, l[c]? = some (kind i, f) ∧ π < (kind i).room ∧ f π = some i

/-- Some cell of the list holds the entry. -/
def Held (l : List (Cell ι)) (i : ι) : Prop := ∃ f π, (kind i, f) ∈ l ∧ π < (kind i).room ∧ f π = some i

omit [Fintype ι] in
theorem held_wire {x : List ι} {i : ι} {a} (e : kind i = a) (h : i ∈ x) : Held kind (wire a x) i := by
  subst e
  have lt : x.idxOf i < x.length := List.idxOf_lt_length_of_mem h
  have pos : 0 < (kind i).room := by cases kind i <;> decide
  refine ⟨fun π => x[(kind i).room * (x.idxOf i / (kind i).room) + π]?, x.idxOf i % (kind i).room,
    List.mem_map.2 ⟨_, List.mem_range.2 ?_, rfl⟩, Nat.mod_lt _ pos, by
      simp only [Nat.div_add_mod, List.getElem?_eq_getElem lt, List.getElem_idxOf]⟩
  generalize x.idxOf i = n at lt
  cases kind i <;> simp [Lane.room] <;> omega

omit [Fintype ι] in
theorem Held.mono {l l' : List (Cell ι)} {i : ι} (h : Held kind l i) (s : l ⊆ l') : Held kind l' i :=
  let ⟨f, π, a, b⟩ := h
  ⟨f, π, s a, b⟩

omit [Fintype ι] in
theorem Held.stands {l : List (Cell ι)} {i : ι} (h : Held kind l i) : ∃ c π, Stands kind l i c π :=
  let ⟨f, π, a, b⟩ := h
  let ⟨c, hc⟩ := List.mem_iff_getElem?.1 a
  ⟨c, π, f, hc, b⟩

theorem exists_stands (l : List (Cell ι)) (i : ι) : ∃ c π, Stands kind (l ++ rest kind) i c π :=
  ((held_wire kind (x := (univ.filter (kind · = kind i)).toList) rfl (by simp)).mono kind fun _ h => List.mem_append_right _
    (List.mem_flatMap.2 ⟨kind i, by cases kind i <;> simp, List.mem_append_left _ h⟩)).stands

theorem length_rest : (rest kind).length ≤ #{i | kind i = .bit} / 32 + #{i | kind i = .big} + #{i | kind i = .small} / 3 + 15 := by
  have k (a) := (length_region (wire a (univ.filter (kind · = a)).toList)).trans (Nat.add_le_add_right (length_wire ..) 3)
  have a := k .bit
  have b := k .big
  have c := k .small
  simp only [length_toList, Lane.room] at a b c
  simp only [rest, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil]
  omega

/-- The first cell that holds the entry, and its place there. -/
def cellOf (l : List (Cell ι)) (i : ι) : ℕ := Nat.find (exists_stands kind l i)
@[inherit_doc cellOf] def placeOf (l : List (Cell ι)) (i : ι) : ℕ := Nat.find (Nat.find_spec (exists_stands kind l i))

theorem stands (l : List (Cell ι)) (i : ι) : Stands kind (l ++ rest kind) i (cellOf kind l i) (placeOf kind l i) :=
  Nat.find_spec (Nat.find_spec (exists_stands kind l i))

/-- An entry that the list holds gets its place there. -/
theorem Held.first {l : List (Cell ι)} {i : ι} (h : Held kind l i) : cellOf kind l i < l.length :=
  let ⟨_, π, f, a, b⟩ := h.stands
  have lt := (List.getElem?_eq_some_iff.1 a).1
  (Nat.find_min' (exists_stands kind l i) ⟨π, f, (List.getElem?_append_left lt).trans a, b⟩).trans_lt lt

/-- The number of the string of an entry. -/
def stringOf (l : List (Cell ι)) (i : ι) : ℕ := (kind i).room * cellOf kind l i + placeOf kind l i

/-- A cell among the first `M` of a stream, or a spare string by modulus, number and rank. -/
abbrev Where (M : ℕ) := Fin M ⊕ (Bool × Fin (3 * M)) × Fin 32

variable (home : ι → Fin 3) (main : Fin 3 → List (Cell ι)) {M : ℕ} (fit : ∀ k, (main k ++ rest kind).length ≤ M)

/-- The bits of all strings. -/
abbrev Bits := Σ i, Fin ((kind i).spares + 1) × Fin (kind i).bits

include fit in
theorem cellOf_lt (k i) : cellOf kind (main k) i < M :=
  let ⟨_, h, _⟩ := stands kind (main k) i
  (List.getElem?_eq_some_iff.1 h).1.trans_le (fit k)

/-- The stream, the cell and the bit in it. -/
def position (x : Bits kind) : Fin 3 × Where M × Fin 32 :=
  have a := cellOf_lt kind main fit (home x.1) x.1
  have b : placeOf kind (main (home x.1)) x.1 < (kind x.1).room := (stands kind _ _).choose_spec.2.1
  have c := x.2.1.2
  have d := x.2.2.2
  (home x.1, if h : x.2.1.val = 0 then
    (.inl ⟨_, a⟩, ⟨(kind x.1).bits * placeOf kind (main (home x.1)) x.1 + x.2.2, by
      generalize x.2.2.val = y at *
      revert b d; cases kind x.1 <;> simp only [Lane.room, Lane.bits] <;> omega⟩)
    else (.inr ((kind x.1 = .small, ⟨stringOf kind (main (home x.1)) x.1, by
        generalize x.2.1.val = y at *
        unfold stringOf; revert b c; cases kind x.1 <;> simp only [Lane.room, Lane.spares] <;> omega⟩),
      ⟨x.2.1 - 1, by generalize x.2.1.val = y at *; revert c; cases kind x.1 <;> simp only [Lane.spares] <;> omega⟩),
      ⟨x.2.2, by generalize x.2.2.val = y at *; revert d; cases kind x.1 <;> simp only [Lane.bits] <;> omega⟩))

/-- **No bit serves two strings.** -/
theorem position_injective : Injective (position kind home main fit) := by
  rintro ⟨i, ⟨s, hs⟩, β, hβ⟩ ⟨j, ⟨t, ht⟩, γ, hγ⟩ h
  obtain ⟨hk, h⟩ := Prod.mk.inj h
  dsimp only at hk h
  obtain ⟨f, a, b, c⟩ := stands kind (main (home i)) i
  obtain ⟨g, a', b', c'⟩ := stands kind (main (home j)) j
  have same (e : cellOf kind (main (home i)) i = cellOf kind (main (home j)) j) : kind i = kind j ∧
      (placeOf kind (main (home i)) i = placeOf kind (main (home j)) j → i = j) := by
    rw [e, hk, a'] at a
    obtain ⟨x, rfl⟩ := Prod.mk.inj (Option.some.inj a)
    exact ⟨x.symm, fun y => Option.some.inj (c.symm.trans (y ▸ c'))⟩
  split_ifs at h with p p' p'
  · obtain ⟨x, y⟩ := Prod.mk.inj h
    obtain ⟨z, w⟩ := same (congrArg Fin.val (Sum.inl.inj x))
    replace y := congrArg Fin.val y
    dsimp only at y
    obtain rfl : i = j := w ((kind i).place_eq hβ (z ▸ hγ) (y.trans (by rw [z])))
    obtain rfl : s = t := p.trans p'.symm
    obtain rfl : β = γ := by omega
    rfl
  · cases h
  · cases h
  · obtain ⟨x, y⟩ := Prod.mk.inj h
    obtain ⟨x, u⟩ := Prod.mk.inj (Sum.inr.inj x)
    obtain ⟨x, v⟩ := Prod.mk.inj x
    replace u := congrArg Fin.val u
    replace v := congrArg Fin.val v
    replace y := congrArg Fin.val y
    dsimp only [stringOf] at u v y
    have z : kind i = kind j := Lane.spare_eq hs ht p p' x
    have w := (kind i).string_eq b (z ▸ b') (v.trans (by rw [z]))
    obtain rfl : i = j := (same w.1).2 w.2
    obtain rfl : s = t := by omega
    obtain rfl : β = γ := y
    rfl

/-! ## Reading -/
section Read
variable {V Raw T : Type} (C : Coded Lane.m V) (bits : Raw ≃ (T → Fin 2)) (pos : Bits C.kind ↪ T)

/-- The strings of all entries, and a set of strings for each entry. -/
abbrev Coded.Strings := (i : C.ι) → Fin ((C.kind i).spares + 1) → Fin (2 ^ (C.kind i).bits)
@[inherit_doc Coded.Strings] abbrev Coded.Marks := (i : C.ι) → Finset (Fin ((C.kind i).spares + 1))

/-- The strings in a stream. -/
def stringsAt (t : Raw) : C.Strings := fun i s => finFunctionFinEquiv fun β => bits t (pos ⟨i, s, β⟩)
/-- Each entry is the first of its strings that fits, or zero. -/
def readAt (t : Raw) : V := C.e fun i => spared 1 _ (stringsAt C bits pos t i)
/-- The strings of each entry that do not fit. -/
def refusedIn (t : Raw) : C.Marks := fun i => refusedAt (C.kind i).m (stringsAt C bits pos t i)

/-- The strings, and the bits that serve none. -/
def cutAt : Raw ≃ C.Strings × ({x // ¬ x ∈ Set.range pos} → Fin 2) :=
  bits.trans ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range pos) _).trans (Equiv.prodCongr
    ((Equiv.arrowCongr (Equiv.ofInjective pos pos.injective).symm (.refl _)).trans ((Equiv.piCurry fun _ _ => Fin 2).trans
      (Equiv.piCongrRight fun _ => (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv)))) (.refl _)))

/-- An entry modulo `q` has refused strings in one stream and none in another. -/
theorem refusedIn_varies {i : C.ι} (h : C.kind i = .big) : ∃ t t', refusedIn C bits pos t ≠ refusedIn C bits pos t' := by
  have one (x : Fin 2) : 0 ∈ refusedIn C bits pos (bits.symm fun _ => x) i ↔ (C.kind i).m ≤ ∑ β : Fin (C.kind i).bits, x.val * 2 ^ β.val := by
    rw [refusedIn, refusedAt, mem_filter, stringsAt, finFunctionFinEquiv_apply]
    simp only [mem_univ, true_and, Equiv.apply_symm_apply]
  refine ⟨bits.symm fun _ => 0, bits.symm fun _ => 1, fun e => ?_⟩
  have := (one 0).symm.trans (e ▸ one 1)
  rw [h] at this
  exact absurd this (by decide)

theorem sum_refusals : ∑ i, (1 - ((C.kind i).m : ℝ) / 2 ^ (C.kind i).bits) ^ ((C.kind i).spares + 1) ≤
    C.tally .big / 2 ^ 320 + C.tally .small / 2 ^ 277 := by
  rw [C.sum_kind fun a => (1 - (a.m : ℝ) / 2 ^ a.bits) ^ (a.spares + 1), Lane.sum_eq]
  have a := Proof.stringFigures.2.2.2.1.le
  have b := Proof.stringFigures.2.2.2.2.le
  have c : (C.tally .bit : ℝ) * (1 - (Lane.bit.m : ℝ) / 2 ^ Lane.bit.bits) ^ (Lane.bit.spares + 1) = 0 := by
    norm_num [Lane.bits, Lane.spares]
  rw [c, zero_add, div_eq_mul_one_div (C.tally .big : ℝ), div_eq_mul_one_div (C.tally .small : ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))

variable [Fintype Raw] [Nonempty Raw] [Fintype V] [Nonempty V]

theorem readAt_near : statDist ((unif Raw).map (readAt C bits pos)) (unif V) ≤ C.tally .big / 2 ^ 320 + C.tally .small / 2 ^ 277 :=
  (Proof.sparedAll_one C.ι Raw _ V (fun i => (C.kind i).m) (fun i => (C.kind i).bits) (fun i => (C.kind i).spares)
    (fun i => by cases C.kind i <;> decide) (cutAt C bits pos) C.e).trans (sum_refusals C)

theorem readAt_timed : leak (readAt C bits pos) (refusedIn C bits pos) ≤ C.tally .big / 2 ^ 320 + C.tally .small / 2 ^ 277 := by
  have := Proof.sparedTimed.2 C.ι Raw _ V (fun _ => 1) (fun i => (C.kind i).m) (fun i => (C.kind i).bits) (fun i => (C.kind i).spares)
    (fun i => ⟨le_rfl, by cases C.kind i <;> decide⟩) (cutAt C bits pos) C.e
  simp only [Nat.cast_one, one_mul] at this
  exact this.trans (sum_refusals C)
end Read

/-- Bytes as cells of 32 bits, lowest first. -/
def cells (w : ℕ) : (Fin (w * 4) → Fin 256) ≃ (Fin w → Fin 32 → Fin 2) :=
  flat.symm.trans (Equiv.piCongrRight fun _ => (Equiv.piCongrRight fun _ => (finFunctionFinEquiv (m := 2) (n := 8)).symm).trans (flat (a := 4) (b := 8)))

/-- The bits of three streams, each a list of units of `w` cells. -/
def allBits (n w : ℕ) : (Fin 3 → Fin n → Fin (w * 4) → Fin 256) ≃ (Fin 3 × (Fin n × Fin w) × Fin 32 → Fin 2) :=
  (Equiv.piCongrRight fun _ => (Equiv.piCongrRight fun _ => cells w).trans ((Equiv.curry _ _ _).symm.trans (Equiv.curry _ _ _).symm)).trans
    (Equiv.curry _ _ _).symm

end SeedEngine.Specified.Witness.Size

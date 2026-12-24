import SeedEngine.Specified.Proof.StringsTimed

/-! # The engine as specified at its sizes: values as lists of entries, and courses in a given order -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common

/-- A value as a tuple of entries. Each entry has a kind `a` and is a residue modulo `m a`. -/
structure Coded {A : Type} (m : A → ℕ) (V : Type) where
  ι : Type
  [fin : Fintype ι]
  kind : ι → A
  e : ((i : ι) → ZMod (m (kind i))) ≃ V

attribute [instance] Coded.fin

namespace Coded
variable {A V W X : Type} {m : A → ℕ}

/-- One entry. -/
@[reducible] def one (a : A) (f : ZMod (m a) ≃ V) : Coded m V := ⟨Unit, fun _ => a, (Equiv.funUnique _ _).trans f⟩
/-- `n` entries of one kind. -/
@[reducible] def many (a : A) (n : ℕ) (f : (Fin n → ZMod (m a)) ≃ V) : Coded m V := ⟨Fin n, fun _ => a, f⟩
/-- The same entries for another type. -/
@[reducible] def via (C : Coded m V) (f : V ≃ W) : Coded m W := ⟨C.ι, C.kind, C.e.trans f⟩
/-- Pairs. -/
@[reducible] def prod (C : Coded m V) (D : Coded m W) : Coded m (V × W) :=
  ⟨C.ι ⊕ D.ι, Sum.elim C.kind D.kind, (Equiv.sumPiEquivProdPi _).trans (C.e.prodCongr D.e)⟩
/-- Families. -/
@[reducible] def pi [Fintype X] {V : X → Type} (C : (x : X) → Coded m (V x)) : Coded m ((x : X) → V x) :=
  ⟨Σ x, (C x).ι, fun i => (C i.1).kind i.2,
    (Equiv.piCurry fun x (i : (C x).ι) => ZMod (m ((C x).kind i))).trans (Equiv.piCongrRight fun x => (C x).e)⟩

/-- The number of entries of a kind. -/
def tally (C : Coded m V) (a : A) : ℕ := ∑ i, if C.kind i = a then 1 else 0

theorem tally_one (a : A) (f : ZMod (m a) ≃ V) (b) : (one a f).tally b = if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [tally, h]
theorem tally_many (a : A) (n) (f : (Fin n → ZMod (m a)) ≃ V) (b) : (many a n f).tally b = if a = b then n else 0 := by
  by_cases h : a = b <;> simp [tally, h]
theorem tally_via (C : Coded m V) (f : V ≃ W) (b) : (C.via f).tally b = C.tally b := rfl
theorem tally_prod (C : Coded m V) (D : Coded m W) (b) : (C.prod D).tally b = C.tally b + D.tally b := Fintype.sum_sum_type _
theorem tally_pi [Fintype X] {V : X → Type} (C : (x : X) → Coded m (V x)) (b) : (pi C).tally b = ∑ x, (C x).tally b :=
  Fintype.sum_sigma _
theorem tally_eq (C : Coded m V) (a) : C.tally a = #{i | C.kind i = a} := (card_filter _ _).symm
theorem card_eq [Fintype A] (C : Coded m V) : Fintype.card C.ι = ∑ a, C.tally a := by
  simp only [tally_eq]
  exact card_eq_sum_card_fiberwise (f := C.kind) (s := univ) (t := univ) fun _ _ => mem_univ _
theorem sum_kind [Fintype A] (C : Coded m V) (f : A → ℝ) : ∑ i, f (C.kind i) = ∑ a, C.tally a * f a := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := C.kind) fun _ _ => mem_univ _]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, sum_const, tally_eq, nsmul_eq_mul]
end Coded

/-! ## Courses -/

/-- On zeros no string is refused. -/
theorem none_refused : ∀ (n : ℕ) (ds : List Rule) (L : ℕ), (∀ d ∈ ds, 0 < d.m) → true ∉ refusals n ds (.replicate L 0)
  | n, [], _, _ => by simp [Proof.Strings.refusals_nil]
  | 0, _ :: _, _, _ => by simp [refusals]
  | n + 1, d :: ds, L, h => by
    have z : d.string (.replicate L 0) = 0 := by
      rw [Rule.string, List.take_replicate, List.map_replicate, Fin.val_zero, Nat.ofDigits_replicate_zero, Nat.zero_mod]
    rw [refusals, z, if_pos (h d List.mem_cons_self), List.drop_replicate]
    split_ifs
    · simp
    · simpa using none_refused n ds _ fun e he => h e (List.mem_cons_of_mem _ he)

/-- On bytes with all bits set BelowQ refuses its string. -/
theorem some_refused : ∀ (n : ℕ) (ds : List Rule) (L : ℕ), ds.length ≤ n → 32 * ds.length ≤ L → (∀ d ∈ ds, d.bytes ≤ 32) → .belowQ ∈ ds →
    true ∈ refusals n ds (.replicate L 255)
  | _, [], _, _, _, _, h => nomatch h
  | 0, _ :: _, _, h, _, _, _ => by simp at h
  | n + 1, d :: ds, L, a, b, c, h => by
    have e := c d List.mem_cons_self
    rw [List.length_cons] at a b
    rw [refusals, if_neg (by rw [List.length_replicate]; omega), List.drop_replicate]
    split_ifs with k
    · rcases List.mem_cons.1 h with rfl | h
      · rw [Rule.string, List.take_replicate, min_eq_left (by omega)] at k
        exact absurd k (by decide)
      · exact List.mem_cons_of_mem _ (some_refused n ds _ (by omega) (by omega) (fun x hx => c x (List.mem_cons_of_mem _ hx)) h)
    · exact List.mem_cons_self

/-- Lists joined in order. -/
def flat {a b : ℕ} {X : Type} : (Fin a → Fin b → X) ≃ (Fin (a * b) → X) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (.refl _))

/-- The entries of the list `u` in its order, and then all others. -/
def ahead {ι : Type} [Fintype ι] (u : List ι) : List ι := u.dedup ++ (univ.filter (· ∉ u)).toList

theorem mem_ahead {ι : Type} [Fintype ι] (u : List ι) (i : ι) : i ∈ ahead u := by
  by_cases h : i ∈ u <;> simp [ahead, h]
theorem nodup_ahead {ι : Type} [Fintype ι] (u : List ι) : (ahead u).Nodup :=
  List.nodup_append.2 ⟨List.nodup_dedup _, nodup_toList _, fun a x b y e => by
    subst e; simp only [List.mem_dedup, mem_toList, mem_filter] at x y; exact y.2 x⟩
/-- A list without repeats stands at the front as it is. -/
theorem prefix_ahead {ι : Type} [Fintype ι] {u : List ι} (h : u.Nodup) : u <+: ahead u := by
  rw [ahead, h.dedup]; exact List.prefix_append _ _

section Courses
variable {A V Tail : Type} (rule : A → Rule) (C : Coded (fun a => (rule a).m) V) {n : ℕ} (home : C.ι → Fin n) (u : List C.ι)

/-- The entries of part `k`, in order. -/
def entries (k : Fin n) : List C.ι := (ahead u).filter (home · = k)

variable {len : Fin n → ℕ} (cut : Tail ≃ ((k : Fin n) → Fin (len k) → Fin 256))

/-- The course that reads the entries of each part by the rules of their kinds. -/
@[reducible] def course : Course Tail := ⟨n, len, cut, fun k => (entries rule C home u k).map fun i => rule (C.kind i)⟩

/-- Each entry takes the number at its place. -/
def decode (v : Fin n → List ℕ) : V := C.e fun i => ((v (home i)).getD ((entries rule C home u (home i)).idxOf i) 0 : ℕ)

theorem mem_entries {i k} : i ∈ entries rule C home u k ↔ home i = k := by simp [entries, mem_ahead]
theorem nodup_entries (k) : (entries rule C home u k).Nodup := (nodup_ahead u).filter _
theorem length_entries (k) : (entries rule C home u k).length ≤ Fintype.card C.ι := (nodup_entries rule C home u k).length_le_card

theorem fits (ok : ∀ a, (rule a).Ok) : (course rule C home u cut).Fits (decode rule C home u) := by
  have (a : A) : NeZero (rule a).m := ⟨(ok a).2.2.1.ne'⟩
  refine Proof.Strings.fits_of_bijOn ⟨fun k d hd => ?_, Set.mapsTo_univ _ _, fun (v : Fin n → List ℕ) hv (w : Fin n → List ℕ) hw h => funext fun (k : Fin n) => ?_, fun y _ => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
    exact ok _
  · have a := (hv k).length_eq
    have b := (hw k).length_eq
    simp only [List.length_map] at a b
    refine List.ext_getElem (a.symm.trans b) fun x h₁ h₂ => ?_
    have lt : x < (entries rule C home u k).length := a ▸ h₁
    obtain ⟨i, hi⟩ : ∃ i, (entries rule C home u k)[x] = i := ⟨_, rfl⟩
    have hk : home i = k := (mem_entries rule C home u).1 (hi ▸ List.getElem_mem lt)
    have e := congrFun (C.e.injective h) i
    have ix : (entries rule C home u k).idxOf i = x := hi ▸ (nodup_entries rule C home u k).idxOf_getElem x lt
    simp only [hk, ix] at e
    have c := (hv k).get (i := x) (by simpa [course] using lt) h₁
    have d := (hw k).get (i := x) (by simpa [course] using lt) h₂
    simp only [course, List.get_eq_getElem, List.getElem_map, hi] at c d
    rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt c,
      Nat.mod_eq_of_lt d] at e
    exact e
  · refine ⟨fun k => (entries rule C home u k).map fun i => (C.e.symm y i).val, fun k => ?_, ?_⟩
    · simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun i _ => ZMod.val_lt _
    · refine C.e.eq_symm_apply.1 (funext fun i => ?_)
      have lt := List.idxOf_lt_length_of_mem ((mem_entries rule C home u (i := i)).2 rfl)
      rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map,
        congrArg (fun j => (C.e.symm y j).val) (List.getElem_idxOf lt), ZMod.natCast_zmod_val]

/-- With room for twice the entries and 64 more strings, a part runs out with chance under `2⁻⁴⁵⁰`. -/
theorem seldom [Fintype Tail] (ok : ∀ a, (rule a).Ok ∧ (rule a).bytes ≤ 32 ∧ (rule a).refusal ≤ 1 / 2 ^ 8) (t : ℕ)
    (ht : Fintype.card C.ι ≤ t) (room : ∀ k, 32 * (2 * t + 64) ≤ len k) :
    (#{x | (course rule C home u cut).Short x} : ℝ) ≤ n * (1 / 2 ^ 450) * Fintype.card Tail := by
  refine (Proof.runsOut Tail (course rule C home u cut) t 32 (t + 64) (1 / 2 ^ 8) (fun k => ⟨?_, ?_, fun d hd => ?_⟩)
    (by positivity)).trans ?_
  · exact (List.length_map _).trans_le ((length_entries ..).trans ht)
  · exact le_of_eq_of_le (by ring) (room k)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
    exact ok _
  · have := (Proof.stringFigures.2.1 t).le
    show (n : ℝ) * _ * _ ≤ _
    gcongr
end Courses

end SeedEngine.Specified.Witness.Size

import MoulinCores.Proof.Engine.Counted.Adders
import MoulinCores.Proof.Engine.Counted.Kept

/-! # The circuit of a new group: adders along the chain, and products of middle digits -/
noncomputable section
namespace MoulinCores.Run.Make
open Common Classical Circuits CoreGates Adders
open Finset hiding val sum
variable (e : Engine) (s : ℕ)

abbrev In := Fin e.dealers × Digit
/-- A carry of a binary addition, or a product of middle digits. -/
abbrev Gate := ((a : Fin (additions e).length) × Fin ((additions e)[a].length - 1) × Fin (e.b + 3)) ⊕
  Fin e.lines × (γ : Fin e.cuts.length) × Big e.cuts[γ]
abbrev V := In e ⊕ Gate e
def layer : Gate e → ℕ | .inl y => y.2.2.val + 1 | .inr y => e.b + 2 + #y.2.2.1
variable {e}
def padVar {n : ℕ} (f : Fin n → V e) (i : ℕ) : Lin Unit (V e) := if h : i < n then .var (f ⟨i, h⟩) else 0
/-- The index of a dealer. -/
def indexWd (d : Fin e.dealers) : Wd (V e) := fun i =>
  if i < e.b then padVar (fun j => .inl (d, .inl j)) (23 - e.b + i) else if i = e.b then .var (.inl (d, .inl 0)) + .var (.inl (d, .inl 10))
  else padVar (fun j => .inl (d, .inr j)) (i - e.b - 1)
/-- The carry into column `i` of adder `k` in addition `a`. -/
def carryWd (a k : ℕ) : Wd (V e)
  | 0 => 0
  | i + 1 => if h : ∃ ha : a < (additions e).length, k < (additions e)[a].length - 1 ∧ i < e.b + 3 then
      .var (.inr (.inl ⟨⟨a, h.1⟩, ⟨k, h.2.1⟩, ⟨i, h.2.2⟩⟩)) else 0
variable (e) in
/-- The words after `m` additions. -/
def words : ℕ → List (Wd (V e))
  | 0 => List.ofFn indexWd
  | m + 1 => words m ++ [sum (carryWd m) (words m) ((additions e).getD m [])]
/-- The words that addition `a` reads. -/
def before (a : ℕ) : List (Wd (V e)) := words e (min a e.inner.length)
def lineWd (l : Fin e.lines) : Wd (V e) := sum (carryWd (e.inner.length + l)) (before (e.inner.length + l)) (e.last l)
def middle (l : Fin e.lines) (γ : Fin e.cuts.length) (i : Fin e.cuts[γ]) : Lin Unit (V e) := lineWd l (s + (offset e.cuts γ + i))
def form : Gate e → Quad Unit (V e)
  | .inl y => gate (carryWd y.1) (before y.1) (additions e)[y.1] y.2.1 y.2.2
  | .inr y => prodForm (middle s y.1 y.2.1) (fun S => .inr (.inr ⟨y.1, y.2.1, S⟩)) y.2.2
variable (e) in
@[reducible] def circuit : Circuit Unit (In e) := { Gate := Gate e, layer := layer e, depth := e.b + 3 + widest e, form := form s }
def keep (l : Fin e.lines) : Kept' e.cuts → Lin Unit (V e)
  | .inl t => lineWd l (e.b + t)
  | .inr y => prodLin (middle s l y.1) (fun S => .inr (.inr ⟨l, y.1, S⟩)) y.2.1

theorem le_foldr {L : List ℕ} {v} (h : v ∈ L) : v ≤ L.foldr max 0 := by
  induction L with
  | nil => cases h
  | cons a L ih => rcases List.mem_cons.1 h with rfl | h; exacts [le_max_left _ _, (ih h).trans (le_max_right _ _)]
theorem line_at (l : Fin e.lines) : (additions e).getD (e.inner.length + l) [] = e.last l := by
  rw [additions, List.getD_append_right _ _ _ _ (Nat.le_add_right ..)]; simp

/-! ## Layers -/
theorem reads_carry {i r : ℕ} (h : i < r ∨ e.b + 3 < r) (a k) : (carryWd (e := e) a k i).Reads (Under (layer e) r) := by
  cases i with
  | zero => exact Lin.reads_zero
  | succ i =>
    rw [carryWd]; split_ifs with z
    · have := z.2.2; exact (Lin.reads_var _).2 (show i + 1 < r by omega)
    · exact Lin.reads_zero
theorem reads_words {i r : ℕ} (h : i < r ∨ e.b + 3 < r) (m) : ∀ w ∈ words e m, ∀ j ≤ i, (w j).Reads (Under (layer e) r) := by
  induction m generalizing i with
  | zero =>
    intro w hw j _
    obtain ⟨d, rfl⟩ := List.mem_ofFn.1 hw
    unfold indexWd padVar; split_ifs <;> simp [Under]
  | succ m ih =>
    intro w hw j hj
    rcases List.mem_append.1 hw with hw | hw
    · exact ih h w hw j hj
    · rw [List.mem_singleton.1 hw]
      exact reads_sum (ih (by omega)) (reads_carry (by omega) _) _
theorem reads_line {r : ℕ} (h : e.b + 3 < r) (l i) : (lineWd (e := e) l i).Reads (Under (layer e) r) :=
  reads_sum (reads_words (.inr h) _) (reads_carry (.inr h) _) _
theorem layered : (circuit e s).Layered
  | .inl y => ⟨Nat.succ_pos _, le_add_right y.2.2.2, reads_gate (reads_words (.inl (Nat.lt_succ_self _)) _)
      (reads_carry (.inl (Nat.lt_succ_self _)) _) _ _⟩
  | .inr ⟨l, γ, S⟩ => by
    have a : #S.1 ≤ widest e := ((card_le_univ _).trans_eq (Fintype.card_fin _)).trans (le_foldr (List.getElem_mem _))
    have := S.2
    refine ⟨show 1 ≤ e.b + 2 + #S.1 by omega, show e.b + 2 + #S.1 ≤ e.b + 3 + widest e by omega,
      reads_prodForm (fun i => reads_line (show _ < e.b + 2 + #S.1 by omega) _ _) fun S' h => ?_⟩
    exact Nat.add_lt_add_left h _

/-! ## Sizes -/
variable (e) in
def sizes (m : ℕ) : List ℕ := ((additions e).take m).foldl (fun w a => w ++ [weigh w a]) (List.replicate e.dealers 2)
theorem sizes_succ {m} (h : m < (additions e).length) : sizes e (m + 1) = sizes e m ++ [weigh (sizes e m) ((additions e).getD m [])] := by
  rw [sizes, List.take_succ_eq_append_getElem h, List.foldl_append, List.getD_eq_getElem _ _ h]; rfl
theorem sizes_prefix {m m'} (h : m ≤ m') (h' : m' ≤ (additions e).length) : sizes e m <+: sizes e m' := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [sizes_succ h']; exact (ih (Nat.le_of_succ_le h')).trans (List.prefix_append _ _)
theorem getD_prefix {L L' : List ℕ} (h : L <+: L') (j) : L.getD j 0 ≤ L'.getD j 0 := by
  obtain ⟨t, rfl⟩ := h
  by_cases hj : j < L.length
  · rw [List.getD_append _ _ _ _ hj]
  · rw [List.getD_eq_default _ _ (not_lt.1 hj)]; exact Nat.zero_le _
theorem len_carry (a k i) : (carryWd (e := e) a k i).len ≤ 1 := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => rw [carryWd]; split_ifs <;> simp
theorem len_words {m} (h : m ≤ (additions e).length) :
    (words e m).length = (sizes e m).length ∧ ∀ j i, ((words e m).getD j 0 i).len ≤ (sizes e m).getD j 0 := by
  induction m with
  | zero =>
    refine ⟨by simp [words, sizes], fun j i => ?_⟩
    by_cases hj : j < e.dealers
    · have : (indexWd (e := e) ⟨j, hj⟩ i).len ≤ 2 := by unfold indexWd padVar; split_ifs <;> simp
      simpa [words, sizes, List.getD_eq_getElem?_getD, hj] using this
    · rw [words, List.getD_eq_default _ _ (by simpa using hj)]; exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨a, b⟩ := ih (Nat.le_of_succ_le h)
    rw [sizes_succ h, words]
    refine ⟨by simp [a], fun j i => ?_⟩
    rcases lt_trichotomy j (words e m).length with hj | rfl | hj
    · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ (a ▸ hj)]; exact b j i
    · rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ a.ge, a, Nat.sub_self]
      exact len_sum b (len_carry m) i _
    · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
theorem len_before {a} (h : a < (additions e).length) (j i) : ((before (e := e) a).getD j 0 i).len ≤ (sizes e a).getD j 0 :=
  ((len_words ((min_le_left _ _).trans h.le)).2 j i).trans (getD_prefix (sizes_prefix (min_le_left _ _) h.le) j)
theorem weigh_le {a} (h : a < (additions e).length) : weigh (sizes e a) ((additions e).getD a []) ≤ spread e := by
  have := (sizes_prefix (e := e) h le_rfl).subset (sizes_succ h ▸ List.mem_append_right _ (List.mem_singleton_self _))
  rw [sizes, sizes, List.take_length] at this
  exact le_foldr this
theorem line_lt (l : Fin e.lines) : e.inner.length + l < (additions e).length := by simp [additions]
theorem len_line (l i) : (lineWd (e := e) l i).len ≤ spread e + 1 :=
  (len_sum (len_before (line_lt l)) (len_carry _) i _).trans ((line_at l ▸ weigh_le (line_lt l)).trans (Nat.le_succ _))
theorem small_mono {φ : Quad Unit (V e)} {k n n'} (h : φ.Small k n) (le : n ≤ n') : φ.Small k n' :=
  ⟨h.1, fun t ht => ⟨(h.2.1 t ht).1.trans le, (h.2.1 t ht).2.trans le⟩, h.2.2.trans le⟩
theorem sum_fin {α : Type} (L : List α) (f : α → ℕ) : ∑ i : Fin L.length, f L[i] = (L.map f).sum := by
  rw [← List.sum_ofFn]; congr 1
  exact List.ext_getElem (by simp) fun _ _ _ => by simp
theorem within : (circuit e s).Within (adders e * (e.b + 3) + e.lines * (e.cuts.map fun s => 2 ^ s - s - 1).sum) (e.b + 3 + widest e) 1
    (spread e + 1) := by
  refine ⟨le_of_eq ?_, le_rfl, fun | .inl y => ?_ | .inr y => small_prodForm le_rfl (Nat.le_add_left ..) (fun _ => len_line _ _) _⟩
  · simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, card_big, ← sum_mul]
    rw [sum_fin (additions e) (·.length - 1), sum_fin e.cuts fun s => 2 ^ s - s - 1, adders]
  · refine small_mono (small_gate (len_before y.1.2) (len_carry _) _ y.2.1.2 _) (le_add_right ?_)
    have := weigh_le (e := e) y.1.2
    rwa [List.getD_eq_getElem _ _ y.1.2] at this
theorem small_keep (l) : ∀ y, (keep (e := e) s l y).Small (spread e + 1)
  | .inl _ => len_line _ _
  | .inr _ => len_prodLin (Nat.le_add_left ..) (fun _ => len_line _ _) _

/-! ## Values -/
variable (hf : ∀ a ∈ additions e, ∀ t ∈ a, |t.2| ≤ 2) (ω : In e → Bit)
include hf
theorem val_addition {a} (h : a < (additions e).length) : let x := (circuit e s).wires () ω
    val x (e.b + 4) (sum (carryWd a) (before a) ((additions e).getD a [])) = addUp ((before a).map (val x (e.b + 4))) ((additions e).getD a []) := by
  intro x
  rw [List.getD_eq_getElem _ _ h]
  refine val_sum (c := carryWd a) _ (hf _ (List.getElem_mem h)) (fun _ => Lin.value_zero) (fun k hk i hi => ?_) _ List.suffix_rfl
  rw [Adders.bits, carryWd, dif_pos ⟨h, hk, hi⟩, Lin.value_var]
  exact Circuit.gate_value (layered s) () ω _
theorem val_words {m} (h : m ≤ e.inner.length) : let x := (circuit e s).wires () ω
    (words e m).map (val x (e.b + 4)) = (e.inner.take m).foldl (fun w a => w ++ [addUp w a])
      (List.ofFn fun d => ((low (indexBit e.b fun j => ω (d, j)) (e.b + 4) : ℕ) : ZMod (2 ^ (e.b + 4)))) := by
  intro x
  induction m with
  | zero =>
    rw [words, List.map_ofFn]
    refine congrArg List.ofFn (funext fun d => congrArg (fun b => ((Circuits.low b (e.b + 4) : ℕ) : ZMod (2 ^ (e.b + 4))))
      (funext fun i => (?_ : Adders.bits x (indexWd d) i = _)))
    unfold Adders.bits indexWd indexBit padVar pad; split_ifs <;> first | exact Lin.value_zero | simp [x, Circuit.wires]
  | succ m ih =>
    have a := val_addition s hf ω (a := m) (by simp [additions]; omega)
    simp only [before, min_eq_left (Nat.le_of_succ_le h)] at a
    rw [words, List.map_append, List.map_singleton, a, ih (Nat.le_of_succ_le h), List.take_succ_eq_append_getElem h, List.foldl_append,
      additions, List.getD_append _ _ _ _ h, List.getD_eq_getElem _ _ h]
    rfl
theorem bits_line (l) {i} (hi : i < e.b + 4) : (lineWd l i).value () ((circuit e s).wires () ω) = bitAt (totalOf e (e.b + 4) ω l) i := by
  have a := val_addition s hf ω (line_lt l)
  simp only [line_at, before, min_eq_right (Nat.le_add_right _ _), val_words s hf ω le_rfl, List.take_length] at a
  rw [totalOf, Engine.line, ← a, val, ZMod.val_natCast, bitAt_mod _ hi, bitAt_low _ hi]
  simp only [lineWd, before, min_eq_right (Nat.le_add_right _ _), Adders.bits]
theorem value_keep (hs : s + e.cuts.sum = e.b) (l y) (I : ℕ) (hI : I = totalOf e (e.b + 4) ω l) :
    (keep s l y).value () ((circuit e s).wires () ω) = keptOf e.cuts (fun t => bitAt I (e.b + t)) (I % 2 ^ e.b / 2 ^ s) y := by
  have line (i) (hi : i < e.b + 4) := hI ▸ bits_line s hf ω l hi
  have eqs (γ) (S : Big e.cuts[γ]) : (circuit e s).wires () ω (.inr (.inr ⟨l, γ, S⟩)) =
      (prodForm (middle s l γ) (fun S => .inr (.inr ⟨l, γ, S⟩)) S).value () ((circuit e s).wires () ω) :=
    Circuit.gate_value (layered s) () ω (.inr ⟨l, γ, S⟩)
  generalize (circuit e s).wires () ω = x at line eqs
  clear hI
  rcases y with t | ⟨γ, S⟩
  · exact line _ (by have := t.2; omega)
  · rw [keep, keptOf, value_prodLin (eqs γ)]
    refine prod_congr rfl fun i _ => ?_
    have : offset e.cuts γ + e.cuts[γ] ≤ e.cuts.sum := by
      have := List.sum_take_succ e.cuts γ γ.2
      have := ((List.take_sublist (γ + 1) e.cuts).sum_le_sum fun _ _ => Nat.zero_le _)
      simp only [offset, Fin.getElem_fin]; omega
    have lt : s + (offset e.cuts γ + i) < e.b := by have := i.2; omega
    rw [bitAt_div, bitAt_mod _ lt]
    exact line _ (by omega)
end MoulinCores.Run.Make

namespace MoulinCores.Run
open Common Finset Classical Circuits Make CoreGates

/-- The own claims on the upper bits. -/
def upperForm : Fin 3 → Quad Unit Digit :=
  let lo (k : Fin 23) : Lin Unit Digit := .var (.inl k); let a (k : Fin 3) : Lin Unit Digit := .var (.inr k)
  ![⟨[(lo 0 + lo 10, lo 0)], a 0 + lo 1 + lo 11⟩, ⟨[(a 0, lo 1), (a 0 + lo 1, a 0 + lo 1 + lo 11)], a 1 + lo 2 + lo 12⟩,
    ⟨[(a 1, lo 2), (a 1 + lo 2, a 1 + lo 2 + lo 12)], a 2 + lo 3 + lo 13⟩]
theorem value_upperForm (i β) : (upperForm i).value () β = claimOn β i := by
  fin_cases i <;> simp [upperForm, Quad.value, claimOn, claim, pad] <;> ring
theorem small_upperForm (i) : (upperForm i).Small 2 3 := by
  fin_cases i <;> simp [upperForm, Quad.Small, Lin.small_iff]

theorem coreCircuit_small (carry : CarryCircuit) (e : Engine) (r r₂ n : ℕ) (ok : e.Ok r r₂) (hf : ∀ a ∈ additions e, ∀ t ∈ a, |t.2| ≤ 2) :
    ∃ c : CoreCircuit e, c.holders = n ∧ c.Ok r r₂ ∧ c.Counted := by
  obtain ⟨h4, hr, -, hb4, hb, hc⟩ := ok.sizes
  obtain ⟨g, top, lay, few, small, sums⟩ := carry e.cuts n
  let s := e.b + 4 - r₂
  let c : CoreCircuit e := ⟨keptCount e.cuts, n, upperForm, circuit e s, fun l i => keep s l ((keptName _).symm i), g, top⟩
  refine ⟨c, rfl, ⟨⟨layered s, lay⟩, fun β => (forall_congr' fun i => by rw [← value_upperForm]).trans (claimOn_iff β), fun B l J d hJ => ?_⟩,
    rfl, small_upperForm, within s, fun l i => small_keep s l _, few, small⟩
  have kept : c.keptBits (fun d => spell (B d)) l =
      keptOf e.cuts (fun t => bitAt (e.total B l) (e.b + t)) (e.total B l % 2 ^ e.b / 2 ^ s) ∘ (keptName _).symm := funext fun i => by
    exact value_keep s hf _ (by omega) l _ _ (totalOf_spell hb B l).symm
  have lt : e.total B l / 2 ^ e.b < 2 ^ 4 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [← pow_add, add_comm]; exact ZMod.val_lt _)
  have t : number (fun t : Fin 4 => bitAt (e.total B l) (e.b + t)) = e.total B l / 2 ^ e.b := by
    rw [← number_bitAt lt]; exact congrArg number (funext fun i => (bitAt_div ..).symm)
  have := sums (fun t => bitAt (e.total B l) (e.b + t)) (e.total B l % 2 ^ e.b / 2 ^ s) J d
  rw [← kept, t] at this
  rw [Nat.cast_add, show ((number (c.topBits J (c.keptBits (fun d => spell (B d)) l) d) : ℕ) : ZMod 16) = _ from this, Engine.arc,
    Nat.mul_div_cancel _ (by positivity)]
  simp only [Nat.cast_add, s]
  ring

end MoulinCores.Run

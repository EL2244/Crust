import Graupel.Keygen.Program.Proof.Less
/-! # The gadgets on true values -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)
variable {τ V : ℕ → Fp} {x y : ℕ → Val}

theorem intt_at {i : ℕ} (e : ∀ j < 256, x (256 * (i / 256) + j) τ = y (256 * (i / 256) + j) τ) : intt x i τ = intt y i τ := by
  simp only [intt, Finset.sum_apply, Pi.smul_apply]
  exact sum_congr rfl fun j hj => by rw [e j (mem_range.1 hj)]
theorem fromSmall_at (e : ∀ n < 30464, x n τ = y n τ) (i : ℕ) : fromSmall x i τ = fromSmall y i τ := intt_at fun j _ => by
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact sum_congr rfl fun k hk => by rw [e _ (by have := mem_range.1 hk; omega)]
theorem fromMain_at (e : ∀ n < 121856, x n τ = y n τ) (i : ℕ) : fromMain x i τ = fromMain y i τ := intt_at fun j _ => by
  simp only [Finset.sum_apply, Pi.smul_apply]
  refine sum_congr rfl fun r hr => congrArg _ (sum_congr rfl fun k hk => ?_)
  rw [e _ (by have := mem_range.1 hk; have := mem_range.1 hr; omega)]
theorem smul_coords (m : Fp) (f : Fin 3 → Fp) : m • coords.symm f = coords.symm fun l => f l * m := by
  rw [← map_smul]
  exact congrArg _ (funext fun l => mul_comm _ _)
theorem ties_fit : ∀ l ∈ order, match l with | .tie f c => f + c ≤ 222786 | _ => True := by
  intro l hl
  cases l <;> try trivial
  rename_i f c
  have : ∀ l ∈ order, (match l with | .tie f c => decide (f + c ≤ 222786) | _ => true) = true := by decide +kernel
  exact of_decide_eq_true (this _ hl)
theorem carrier_line {k : ℕ} {z} (e : carrier k = some z) : ∃ f c, Line.tie f c ∈ order ∧ f ≤ k ∧ k < f + c ∧ z = (.tie f c, k - f) := by
  obtain ⟨l, hl, e⟩ := List.exists_of_findSome?_eq_some e
  cases l <;> try cases e
  rename_i f c
  dsimp only at e
  split_ifs at e with q
  exact ⟨f, c, hl, q.1, q.2, (Option.some.inj e).symm⟩
theorem carrier_bare {k : ℕ} (e : carrier k = none) : 222786 ≤ k := by
  have a := List.findSome?_eq_none_iff.1 e
  have no (f c) (m : Line.tie f c ∈ order) : ¬ (f ≤ k ∧ k < f + c) := fun q => by
    have := a _ m
    dsimp only at this
    rw [if_pos q] at this; cases this
  have := no 0 61440 (by decide); have := no 61440 61440 (by decide); have := no 122880 15360 (by decide)
  have := no 138240 4800 (by decide); have := no 143040 15360 (by decide); have := no 158400 15360 (by decide)
  have := no 173760 15360 (by decide); have := no 189120 15360 (by decide); have := no 204480 15360 (by decide)
  have := no 219840 2816 (by decide); have := no 222656 128 (by decide); have := no 222784 2 (by decide)
  omega

variable (h : Opened τ V)
include h
theorem Opened.carried (k : ℕ) : τ (longMask k) + tie V k = if k < 222786 then secret V k τ else τ (longMask k) := by
  unfold tie
  rcases e : carrier k with _ | z
  · rw [if_neg (by have := carrier_bare e; omega)]; simp
  · obtain ⟨f, c, m, lo, hi, rfl⟩ := carrier_line e
    have : f + c ≤ 222786 := ties_fit _ m
    rw [if_pos (by omega), Option.elim_some, h.masked m (show k - f < c by omega) rfl]
    simp only [value, Nat.add_sub_cancel' lo]
    ring
theorem Opened.mac {k l : ℕ} (hk : k < 256974) (hl : l < 3) : τ (prod (stack (k / 3) l) (longMask k)) +
    link V k l * τ (longMask k) = τ (stack 0 l) * τ (longMask k) := by
  rw [link, longMask, h.meets (meets_row (by omega) hl (Nat.mod_lt _ (by decide)))]
  split_ifs with c
  · rw [Nat.div_eq_of_lt c]; ring
  · rw [h.masked (l := .links) (by decide) (show _ < 256971 by omega) rfl]
    simp only [value, cell, show (3 * (k / 3 - 1) + l) % 3 = l by omega, show (3 * (k / 3 - 1) + l) / 3 + 1 = k / 3 by omega]
    ring
theorem Opened.locks {j n : ℕ} (hj : j < 5) (hn : n < 30464) :
    Program.times V (.lock j) (30464 * j + n) n τ = smallPoints (spread V j) n τ * smallPoints (okey V) n τ := by
  rw [h.times ((by decide : ∀ j < 5, Line.lock j ∈ order) j hj) (show _ < 60928 by omega) (by omega)
    (by simp only [Line.mask, show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega])
    (by simp only [Line.mask, show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega])]
  simp only [value, show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega, show (2 * n + 1) / 2 = n by omega,
    show (2 * n + 1) % 2 = 1 by omega, if_true, one_ne_zero, if_false]
theorem Opened.mirror {b n : ℕ} (hb : b < 11) (hn : n < 128) : Program.times V .mirror (152320 + (128 * b + n)) (128 * b + n) τ =
    ntt (signing V) (256 * b + n) τ * ntt (signing V) (256 * b + (255 - n)) τ := by
  generalize e : 128 * b + n = i
  rw [h.times (l := .mirror) (by decide) (show _ < 2816 by omega) (by omega)
    (by simp only [Line.mask, show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega])
    (by simp only [Line.mask, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega])]
  simp only [value, show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega, show (2 * i + 1) / 2 = i by omega,
    show (2 * i + 1) % 2 = 1 by omega, if_true, one_ne_zero, if_false, show i / 128 = b by omega, show i % 128 = n by omega]
theorem Opened.gram {k : ℕ} (hk : k < 128) : gram V k τ = intt (fun n => ∑ b ∈ range 11, (if b < 5 then 1 else 36 : Fp) •
    (ntt (signing V) (256 * b + n) * ntt (signing V) (256 * b + (255 - n)))) k τ := intt_at fun j hj => by
  rw [Nat.div_eq_of_lt (show k < 256 by omega), Nat.mul_zero, Nat.zero_add]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply]
  refine sum_congr rfl fun b hb => congrArg _ ?_
  split_ifs with c
  · exact h.mirror (mem_range.1 hb) c
  · rw [h.mirror (mem_range.1 hb) (by omega), show 255 - (255 - j) = j by omega, mul_comm]
theorem Opened.tested0 : tested V 0 τ = ∑ i ∈ range 61440, skSquare V i τ ^ 2 := by
  rw [tested, if_pos rfl, Finset.sum_apply]
  exact sum_congr rfl fun i hi => h.square (l := .norm) (by decide) rfl (mem_range.1 hi)
theorem Opened.tested1 : tested V 1 τ = 171500 * Program.gram V 0 τ + ∑ i ∈ range 127, Program.gram V (i + 1) τ ^ 2 := by
  rw [tested, if_neg one_ne_zero, Pi.add_apply, Finset.sum_apply]
  exact congrArg _ (sum_congr rfl fun i hi => h.square (l := .squares) (by decide) rfl (mem_range.1 hi))
omit h


theorem Tests.cubes (T : Tests V) {i : ℕ} (hi : i < 5632) : (∃ y, y ^ 3 = told V .cubes i) ∧ told V .cubes i ≠ 0 := (T.2 5).1 rfl i hi
theorem Tests.two (T : Tests V) : 2 ≤ (goods V).length := ((T.2 10).2 rfl).2
theorem Opened.skSquare (h : Opened τ V) (i : ℕ) :
    skSquare V i τ = fromMain (fun n => mainPoints (Program.sk V 3) n * mainPoints (Program.sk V 3) n) i τ := by
  refine fromMain_at (fun n hn => ?_) i
  rw [h.square (l := .points) (by decide) rfl hn, value, pow_two]
  exact (Pi.mul_apply (mainPoints (Program.sk V 3) n) (mainPoints (Program.sk V 3) n) τ).symm
theorem Opened.lockOk (h : Opened τ V) {j : ℕ} (hj : j < 5) (i : ℕ) :
    lockOk V j i τ = fromSmall (fun n => smallPoints (spread V j) n * smallPoints (okey V) n) i τ := by
  refine fromSmall_at (fun n hn => ?_) i
  beta_reduce
  rw [h.locks hj hn, Pi.mul_apply]

/-! ## The list of all openings -/
/-- Each opened value is the value of its form. -/
def Openings (τ V : ℕ → Fp) : Prop := ∀ i f, (shown.map cell ++ forms V order)[i]? = some f → V i = f τ
theorem forms_at (V : ℕ → Fp) {l : Line} {i : ℕ} (hl : l ∈ order) (hi : i < l.len) :
    (shown.map cell ++ forms V order)[l.start + i]? = some (value V l i - (l.mask i).elim 0 cell) := by
  obtain ⟨pre, post, e⟩ := List.append_of_mem hl
  have s := start_eq (ls := pre) (l := l) ⟨post, by rw [e]; simp⟩
  have f : forms V order = forms V pre ++ (((List.range l.len).map fun i => value V l i - (l.mask i).elim 0 cell) ++ forms V post) := by
    rw [e]; simp [forms]
  rw [s, f, Nat.add_assoc, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
    List.getElem?_append_right (by rw [forms_length]; omega), forms_length, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hi)]
  simp [hi]
end Graupel.Keygen.Program

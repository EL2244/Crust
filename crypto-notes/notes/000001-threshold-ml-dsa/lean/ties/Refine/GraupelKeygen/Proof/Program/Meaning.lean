import Refine.GraupelKeygen.Proof.Program.MeaningLess
import Refine.GraupelKeygen.Proof.Program.MeaningOpen
/-! # The gadgets on true values -/
noncomputable section
namespace Refine.GraupelKeygen.Program.Mean
open Classical _root_.Moulin Finset Refine.MoulinUnaided Layout
open _root_.MoulinUnaided.Box (root unity cubeRoot)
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
theorem el_coords (m : Fp) (f : Fin 3 → Fp) : _root_.MoulinUnaided.el m * coords.symm f = coords.symm fun l => f l * m := by
  rw [← Algebra.smul_def, ← map_smul]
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
theorem check_holds {a : Wire.Abort} {p : Prop} (e : Wire.check a p = .ok ()) : p := by
  unfold Wire.check at e; split_ifs at e; assumption
theorem _root_.Refine.GraupelKeygen.Program.Truly.cubes (T : Truly τ V) {i : ℕ} (hi : i < 5632) : told V .cubes i ≠ 0 :=
  (check_holds (p := ∀ i < 5632, (∃ y, y ^ 3 = told V .cubes i) ∧ told V .cubes i ≠ 0) (T.tests.2 5) i hi).2
theorem _root_.Refine.GraupelKeygen.Program.Truly.two (T : Truly τ V) : 2 ≤ (goods V).length := by
  have e : (Wire.check .OpenedValue (∀ c < 6, told V .good c = 0 ∨ told V .good c = 1) >>= fun _ =>
      Wire.check .FewCandidates (2 ≤ (goods V).length)) = .ok () := T.tests.2 10
  unfold Wire.check at e
  split_ifs at e <;> first | assumption | cases e

variable (h : Opened τ V)
include h
theorem Opened.carried (k : ℕ) : τ (longMask k) + ((carrier k).elim 0 fun y => Program.told V y.1 y.2) =
    if k < 222786 then secret V k τ else τ (longMask k) := by
  rcases e : carrier k with _ | z
  · rw [if_neg (by have := carrier_bare e; omega)]; simp
  · obtain ⟨f, c, m, lo, hi, rfl⟩ := carrier_line e
    have : f + c ≤ 222786 := ties_fit _ m
    rw [if_pos (by omega), Option.elim_some, h.masked m (show k - f < c by omega) rfl]
    simp only [value, Nat.add_sub_cancel' lo]
    ring
theorem Opened.mac {k l : ℕ} (hk : k < 256974) (hl : l < 3) : τ (prod (stack (k / 3) l) (longMask k)) +
    (if k < 3 then 0 else Program.told V .links (3 * (k / 3 - 1) + l)) * τ (longMask k) = τ (stack 0 l) * τ (longMask k) := by
  rw [longMask, h.meets (meets_row (by omega) hl (Nat.mod_lt _ (by decide)))]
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

theorem _root_.Refine.GraupelKeygen.Program.means : Means := fun τ V T => by
  have h := T.opened; have S := T.tests.1
  refine ⟨fun k => h.carried k, fun r k => ?_, fun r k => ?_, fun k hk => ?_, fun i hi => ?_, fun i _ => ?_, fun j hj i _ => ?_,
    fun k hk => h.gram hk, ?_, ?_⟩
  · exact (congrArg coords.symm (funext fun l => h.mac k.2 l.2)).trans (el_coords _ _).symm
  · refine (congrArg coords.symm (funext fun l => h.meets (meets_row ?_ l.2 k.2))).trans (el_coords _ _).symm
    have := r.2; unfold small; omega
  · have t : IsTrit (secret V k τ) := by
      unfold secret
      split_ifs <;> first | omega | skip
      · exact h.sk S ‹_› 3 le_rfl
      · exact h.half S (by omega)
      · exact h.half S (by omega)
    obtain ⟨j, a, e⟩ := t.int
    exact (abs_le_of e).trans a
  · obtain ⟨a, ha, ea⟩ := (h.trit (i := i) (by omega) (T.cubes (by omega))).int
    obtain ⟨b, hb, eb⟩ := (h.trit (i := 2816 + i) (by omega) (T.cubes (by omega))).int
    refine (abs_le_of (j := a + 3 * b) ?_).trans (by rw [abs_le] at *; omega)
    simp only [signing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ea, eb]
    push_cast; rfl
  · refine fromMain_at (fun n hn => ?_) i
    rw [h.square (l := .points) (by decide) rfl hn, value, pow_two]
    exact (Pi.mul_apply (mainPoints (sk V 3) n) (mainPoints (sk V 3) n) τ).symm
  · refine fromSmall_at (fun n hn => ?_) i
    beta_reduce
    rw [h.locks hj hn, Pi.mul_apply]
  · have e : secret V 222784 = passes V 0 := by unfold secret; repeat rw [if_neg (by omega)]
    show secret V 222784 τ = _
    rw [← h.tested0, e, h.passes S (by decide) T.two, cap, if_pos rfl]
  · have e : secret V 222785 = passes V 1 := by unfold secret; repeat rw [if_neg (by omega)]
    show secret V 222785 τ = _
    rw [← h.tested1, e, h.passes S (by decide) T.two, cap, if_neg one_ne_zero]

theorem root_one : root (1 : Fp) = (1 : Fp) := by
  have ex : ∃ s : Fp, 2 * s.val < Moulin.P ∧ s * s = 1 := ⟨1, by decide +kernel, one_mul 1⟩
  obtain ⟨lt, e⟩ : 2 * (_root_.MoulinUnaided.Box.root 1).val < Moulin.P ∧ _root_.MoulinUnaided.Box.root 1 * _root_.MoulinUnaided.Box.root 1 = 1 := epsilon_spec ex
  refine (mul_self_eq_one_iff.1 e).resolve_right fun n => ?_
  rw [n] at lt
  revert lt; decide +kernel
/-- All slots of ciphertexts hold -1, so that all bits are 0. -/
theorem _root_.Refine.GraupelKeygen.Program.possible : Possible := by
  let τ : ℕ → Fp := fun a => if a < 16384 * 95 then -1 else 1
  obtain ⟨V, hV⟩ := exists_openings τ
  have low {a : ℕ} (ha : a < 16384 * 95) : τ a = -1 := if_pos ha
  have h : Opened τ V := ⟨if_neg (by decide), fun a b m _ => by
    have := (by decide +kernel : ∀ p ∈ pairs, p.1 < 95 ∧ p.2 < 95) _ m
    rw [low (a := a) (by dsimp only at this; omega), low (a := b) (by dsimp only at this; omega)]
    exact (if_neg (by unfold prod; omega)).trans (by ring), hV⟩
  have sq1 {a} (s : Source a) : sq V a = 1 := by rw [h.sq s, low (meets_source s).2]; ring
  have S : Squares V := fun a s => by rw [sq1 s]; exact ⟨IsSquare.one, one_ne_zero⟩
  have good (c) (hc : c < 6) : told V .good c = 1 := by
    rw [h.good S hc, if_pos]
    rw [number, sum_eq_zero fun j hj => ?_]
    · decide
    have s : Source (free (163200 + 44 * c + j)) := .inr ⟨_, by have := mem_range.1 hj; omega, rfl⟩
    have : bitOf V c j τ = 0 := by
      simp only [bitOf, bit, Pi.smul_apply, Pi.add_apply, smul_eq_mul, unit, cell, h.one, sq1 s, root_one, low (meets_source s).2]
      ring
    rw [bitsOf, this, if_neg zero_ne_one, mul_zero]
  refine ⟨τ, V, h.one, h.products, hV, S, fun n => ?_⟩
  unfold test Wire.check
  split_ifs with a b c d e <;> try rfl
  · refine absurd (fun i hi => ?_) b
    rw [h.cube hi, low ((twin_lt (by omega) (by decide)).trans (by decide))]
    exact ⟨⟨_, rfl⟩, by decide +kernel⟩
  · refine absurd ?_ e
    rw [goods, List.filter_eq_self.2 fun c hc => decide_eq_true (good c (List.mem_range.1 hc))]; decide
  all_goals exact absurd (fun c hc => .inr (good c hc)) d
end Refine.GraupelKeygen.Program.Mean

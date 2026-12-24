import Refine.MoulinLines.Proof.Sums
/-! # The terms of the sums are what a line reads -/
noncomputable section
namespace Refine.MoulinLines.Factor
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

variable {M : Profile} {first : Fin 3 → M.Line} {y : Common.Bytes} {e : ℕ → Fp} {a b c : ℕ} {l : M.Line}

theorem place_lt {q : ℕ} (hb : b < q) (hc : c < q) : q * b + c < q ^ 2 := by nlinarith
theorem place_parts {q : ℕ} (hb : b < q) (hc : c < q) : (q ^ 2 * a + (q * b + c)) / q ^ 2 = a ∧
    (q ^ 2 * a + (q * b + c)) % q ^ 2 / q = b ∧ (q ^ 2 * a + (q * b + c)) % q ^ 2 % q = c := by
  have h := place_lt hb hc
  rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.mul_add_div (by omega),
    Nat.mul_add_mod, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]
  exact ⟨rfl, rfl, rfl⟩

theorem term_read (hb : b < M.q) (hc : c < M.q) (hl : listed M l = M.q ^ 2 * a + (M.q * b + c)) (κ : ℕ) (k : Fin M.length) :
    term M first y e κ a b c k = levelWeight M first κ k * read M (publicOf M y) e l k := by
  obtain ⟨ea, eb, ec⟩ := place_parts (a := a) hb hc
  have e1 : bitNo M l k = 8 * rowAt M a k b + c := by simp only [bitNo, hl, ea, eb, ec]
  have e2 : pointNo M (M.point l k) = (M.q * k + (b + a * k) % M.q) * M.q + (c + a ^ 2 * k) % M.q := by
    have hm : (if l < M.skip.1 then l.val else l + M.skip.2) = M.q ^ 2 * a + (M.q * b + c) := hl
    simp only [pointNo, Profile.point, hm, ea, eb, ec, Fin.val_ofNat]
  rw [term, read, publicOf, e1, e2]

theorem sum_levels {n lo hi : ℕ} (hhi : hi ≤ n) (f : ℕ → Fp) (g : Fin n → Fp) (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ k, p k ↔ lo ≤ k.val ∧ k.val < hi) (h : ∀ k, p k → f k = g k) : ∑ k ∈ Ico lo hi, f k = ∑ k : Fin n with p k, g k := by
  refine (sum_bij (fun k _ => k.val) (fun k hk => ?_) (fun _ _ _ _ => Fin.ext) (fun k hk => ?_) fun k hk => ?_).symm
  · exact mem_Ico.2 ((hp k).1 (mem_filter.1 hk).2)
  · have := mem_Ico.1 hk
    exact ⟨⟨k, by omega⟩, mem_filter.2 ⟨mem_univ _, (hp _).2 this⟩, rfl⟩
  · exact (h k (mem_filter.1 hk).2).symm

theorem short_eq (G : Good M first) (hb : b < M.q) (hc : c < M.q) (hl : listed M l = M.q ^ 2 * a + (M.q * b + c)) :
    short M (publicOf M y) e l = 4⁻¹ * (40 * e (pointCount M + l) +
      ∑ k ∈ Ico 0 4, term M first y e (classAt M first (M.q ^ 2 * a + (M.q * b + c))) a b c k) := by
  have h3 : classAt M first (M.q ^ 2 * a + (M.q * b + c)) < 3 := (G.kept (hl ▸ G.listed_lt l)).2 ⟨l, hl⟩
  rw [short, sum_levels G.length.1 _ (read M (publicOf M y) e l) (fun k => k.val < 4) (by simp) fun k hk => ?_]
  rw [term_read hb hc hl, levelWeight, dif_pos h3, if_neg (by omega), Int.cast_one, one_mul]

theorem long_eq (G : Good M first) (hb : b < M.q) (hc : c < M.q) (hl : listed M l = M.q ^ 2 * a + (M.q * b + c)) :
    long M (publicOf M y) e l = M.own * e (pointCount M + M.lines + l) +
      ∑ k ∈ Ico 4 M.length, term M first y e (classAt M first (M.q ^ 2 * a + (M.q * b + c))) a b c k := by
  rw [long, sum_levels le_rfl _ (fun k => M.weight l k * read M (publicOf M y) e l k) (fun k => 4 ≤ k.val) (by simp)
    fun k hk => ?_]
  rw [term_read hb hc hl, G.weight l k hk k.isLt, hl]

/-- The words v hold f at each line whose place in the list of all lines lies below m. -/
def Filled (M : Profile) (f : M.Line → Fp) (m : ℕ) (v : List U64) : Prop :=
  v.length = M.lines ∧ ∀ l : M.Line, listed M l < m → Fp1 v[l.val]! (f l)
variable {f : M.Line → Fp} {m : ℕ} {v : List U64}
theorem Filled.skip (h : Filled M f m v) (hm : ¬ ∃ l, listed M l = m) : Filled M f (m + 1) v :=
  ⟨h.1, fun l hl => h.2 l (lt_of_le_of_ne (by omega) fun e => hm ⟨l, e⟩)⟩
theorem Filled.set (h : Filled M f m v) (hl : listed M l = m) {x : U64} (hx : Fp1 x (f l)) :
    Filled M f (m + 1) (v.set l x) := by
  refine ⟨by simp [h.1], fun l' hl' => ?_⟩
  have lt : l'.val < v.length := by rw [h.1]; exact l'.isLt
  rw [getElem!_pos (v.set l x) _ (by simpa using lt), List.getElem_set]
  by_cases c : l = l'
  · rwa [if_pos (congrArg _ c), ← c]
  · have := h.2 l' (lt_of_le_of_ne (by omega) fun e => c (listed_injective (hl.trans e.symm)))
    rwa [if_neg fun e => c (Fin.ext e), ← getElem!_pos v _ lt]
theorem Filled.below (G : Good M first) (h : Filled M f (directions M * M.q ^ 2) v) : Below P v f := by
  have : Fps v M.lines fun i => if hi : i < M.lines then f ⟨i, hi⟩ else 0 :=
    ⟨h.1, fun i hi => by simpa only [dif_pos hi] using h.2 ⟨i, hi⟩ (G.listed_lt _)⟩
  simpa using fps_below this
end Refine.MoulinLines.Factor

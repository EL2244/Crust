import Rime.Counted.Proof.Samplers.DrawBits
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q scale modq image)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Le)
variable {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n W : ℕ}
set_option maxRecDepth 20000
set_option exponentiation.threshold 400
namespace Samplers
open Rime.Lemmas.Sampler
def total (B : Blk) : ℕ := wsum (ladW B.m) (fun _ => true) 0
structure Good (B : Blk) (k : ℕ) : Prop where
  cells : ∀ i < 256, 0 ≤ B.thr.getD i 0 ∧ B.thr.getD i 0 < 2 ^ 96 ∧ B.al.getD i 0 < 256
  levels : B.m.length ≤ 12
  bits : B.m.sum ≤ k
  total : total B < 2 ^ 16
theorem length_ladW (l : List ℕ) : (ladW l).length = l.sum := by
  rw [ladW, List.length_flatMap]; congr 1
  exact List.ext_getElem (by simp) fun i a b => by simp [List.getElem?_eq_getElem b]
theorem mem_ladW {l : List ℕ} (h : l.length ≤ 12) : ∀ y ∈ ladW l, y < 2 ^ 12 := fun y e => by
  obtain ⟨i, hi, e⟩ := List.mem_flatMap.1 e
  rw [(List.mem_replicate.1 e).2]; exact Nat.pow_lt_pow_right (by decide) ((List.mem_range.1 hi).trans_le h)
theorem half_total (B : Blk) : half B.m = (total B / 2 : ℕ) := by
  have := ladSum_eq B.m fun _ => true
  rw [ladSum_all] at this
  change Int.fdiv (ladTot B.m) 2 = _
  rw [this, Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]; rfl
abbrev Facts := ((Fin 256 → ℕ) × (Fin 256 → ℕ)) × List ℕ × (ℕ × ℕ) × ℕ × ℕ
def factsOf (B : Blk) (a s : ℕ) : Facts := ((fun i => (B.thr.getD i 0).toNat, fun i => B.al.getD i 0), ladW B.m, (2 ^ B.m.length, total B / 2), a, s)
abbrev facts (k : ℕ) : _root_.Cost.Rep Facts := both (both (table (sized 97)) (table (sized 9))) (both (many (sized 13) k) (both (both (sized 14) (sized 17)) (both (sized 14) (sized 6))))
theorem facts_made (B : Blk) (a s k : ℕ) : Made (27900 + 14 * k) fun c => Good B k → a < 2 ^ 13 → s ≤ 24 → ∀ E v, Ev E v (factsOf B a s) (facts k) c (69400 + 14 * k) :=
  ⟨_, fun h ha hs E v => by
    have T := (constant_made 97 (factsOf B a s).1.1).spec (fun i => size_lt.2 (by have := h.cells i i.2; simp only [factsOf]; omega)) E v
    have A := (constant_made 9 (factsOf B a s).1.2).spec (fun i => size_lt.2 (h.cells i i.2).2.2) E v
    have m : many (sized 13) k (ladW B.m) (code (ladW B.m)) :=
      (many_code fun y e => ⟨rfl, size_lt.2 (mem_ladW h.levels y e)⟩).le (length_ladW _ ▸ h.bits)
    have L : Ev E v (ladW B.m) (many (sized 13) k) _ _ := ((held_made (k * 14 + 1) (ladW B.m)).spec ((code_of_many m).2.trans
      (by have := m.1; omega)) E v).as fun _ g => g.1 ▸ m
    have P := (held_made 14 (2 ^ B.m.length)).spec (size_lt.2 (Nat.pow_lt_pow_right (by decide) (by have := h.levels; omega))) E v
    have H := (held_made 17 (total B / 2)).spec (size_lt.2 (by have := h.total; omega)) E v
    exact (Ev.beside' (Ev.beside' T A) (Ev.beside' L (Ev.beside' (Ev.beside' P H) (Ev.beside' ((held_made 14 a).spec (size_lt.2 ha) E v)
      ((held_made 6 s).spec (size_lt.2 (by omega)) E v))))).le (by rw [show wd 256 = 10 by decide +kernel]; omega),
    Sized.out.trans (by rw [show wd 256 = 10 by decide +kernel]; omega)⟩
def finish (z : ((ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ × ℕ) × Bool) : ℤ × Bool :=
  let y := (if decide (z.2.1.2.1 * 2 ^ 60 + z.2.1.2.2 < z.1.1.1) then z.2.1.1.2 else z.1.1.2) * z.1.2.1
  (if z.2.2 then diff z.2.1.1.1 (y + z.1.2.2) else diff (y + z.2.1.1.1) z.1.2.2, decide (z.2.1.2.1 = z.1.1.1 / 2 ^ 60))
abbrev found : _root_.Cost.Rep (((ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ × ℕ) × Bool) := both (both (both (sized 97) (sized 9)) (both (sized 14) (sized 17)))
  (both (both (both (sized 17) (sized 9)) (both (sized 37) (sized 61))) (sized 2))
theorem finish_made : Made 600 fun c => ∀ E z w, found z w → Ev E w (finish z) (both (sized 30) (sized 2)) c 1300 :=
  ⟨_, fun E z w p => by
    have : Has _ z w := ⟨p⟩
    have S := (inferInstance : Ev E w z.2.1.2.1 (sized 37) _ _).shl (ev_num 60 7) le_rfl
    have S' := Ev.plus S (inferInstance : Ev E w z.2.1.2.2 (sized 61) _ _)
    have C : Ev E w (decide (z.2.1.2.1 * 2 ^ 60 + z.2.1.2.2 < z.1.1.1)) (sized 2) _ _ :=
      (Ev.beside' S' (inferInstance : Ev E w z.1.1.1 (sized 97) _ _)).once (f := fun y => decide (y.1 < y.2)) fun _ => inferInstance
    have Y := (Ev.beside' C (ev_id p)).once (f := fun y => (y.2, (if y.1 then y.2.2.1.1.2 else y.2.1.1.2) * y.2.1.2.1))
      (r' := both found (sized _)) fun _ => inferInstance
    have H := Y.once
      (f := fun y => (if y.1.2.2 then diff y.1.2.1.1.1 (y.2 + y.1.1.2.2) else diff (y.2 + y.1.2.1.1.1) y.1.1.2.2, decide (y.1.2.1.2.1 = y.1.1.1.1 / 2 ^ 60)))
      (r' := both (sized _) (sized _)) fun _ => inferInstance
    exact Ev.mono (r := both (sized _) (sized _)) H (fun _ t => ⟨sized_le (by decide +kernel) t.1, t.2⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def valueBy (X : ℕ → Bool) (B : Blk) (a s g lo : ℕ) : ℤ × Bool :=
  (2 ^ B.m.length * magOf B (idxOf X g) (hiOf X g) lo * (1 - 2 * if X (352 + g) then 1 else 0) + ladSum B.m (fun r => X (a + g + s * r)) - half B.m,
    decide ((hiOf X g : ℤ) = (B.thr.getD (idxOf X g) 0).fdiv (2 ^ 60)))
def valueAt (X : ℕ → Bool) (b₁ b₂ : Blk) (g lo : ℕ) : ℤ × Bool :=
  valueBy X (if g < 20 then b₁ else b₂) (if g < 20 then 2289 else 2269 + 20 * b₁.m.sum) (if g < 20 then 20 else 24) g lo
theorem value_at (X : ℕ → Bool) (b₁ b₂ : Blk) (g : ℕ) : value X b₁ b₂ g = valueAt X b₁ b₂ g (loOf X g) := by
  by_cases h : g < 20
  · have : ladBit X b₁.m.sum g = fun r => X (2289 + g + 20 * r) := funext fun r => by rw [ladBit, if_pos h]; congr 1; omega
    simp only [value, valueAt, valueBy, if_pos h, this]
  · have : ladBit X b₁.m.sum g = fun r => X (2269 + 20 * b₁.m.sum + g + 24 * r) := funext fun r => by rw [ladBit, if_neg h]; congr 1; omega
    simp only [value, valueAt, valueBy, if_neg h, this]
theorem lo_lt (X g) : loOf X g < 2 ^ 60 := bitsNat_lt (fun t => X (1980 + t) ^^ X (2040 + g + t) ^^ X (2143 + 2 * g + t)) id 60
theorem valueBy_untied {X B a s g lo} (l : lo < 2 ^ 60) (h : (valueBy X B a s g 0).2 = false) : valueBy X B a s g lo = valueBy X B a s g 0 := by
  have e : magOf B (idxOf X g) (hiOf X g) lo = magOf B (idxOf X g) (hiOf X g) 0 := by
    simp only [valueBy, decide_eq_false_iff_not] at h
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)] at h
    unfold magOf; refine if_congr ?_ rfl rfl
    generalize hiOf X g = x at *; generalize B.thr.getD (idxOf X g) 0 = t at *; omega
  simp only [valueBy, e]
theorem idx_lt (X g) : idxOf X g < 256 := bitsNat_lt X _ 8
theorem finish_eq (T : ℤ) (p : 0 ≤ T) (al P h l i hi lo : ℕ) (s : Bool) :
    (((P : ℤ) * (if ((hi * 2 ^ 60 + lo : ℕ) : ℤ) < T then i else al : ℕ) * (1 - 2 * if s then 1 else 0) + l - h, decide ((hi : ℤ) = T.fdiv (2 ^ 60))) : ℤ × Bool) =
      finish (((T.toNat, al), P, h), ((l, i), hi, lo), s) := by
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le p
  have e : ((hi : ℤ) = (t : ℤ).fdiv (2 ^ 60)) ↔ hi = t / 2 ^ 60 := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity), ← Int.natCast_inj, Int.natCast_div, Nat.cast_pow, Nat.cast_ofNat]
  simp only [finish, Int.toNat_natCast, Nat.cast_lt, decide_eq_true_eq, diff, e]
  generalize (if hi * 2 ^ 60 + lo < t then i else al) = y
  cases s <;> simp <;> ring
theorem valueBy_eq {B : Blk} (h : Good B k) (X : ℕ → Bool) (a s g lo : ℕ) : valueBy X B a s g lo =
    finish ((((B.thr.getD (idxOf X g) 0).toNat, B.al.getD (idxOf X g) 0), 2 ^ B.m.length, total B / 2),
      ((wsum (ladW B.m) (fun r => X (a + g + s * r)) 0, idxOf X g), hiOf X g, lo), X (352 + g)) := by
  rw [← finish_eq _ (h.cells _ (idx_lt X g)).1, valueBy, magOf, ladSum_eq, half_total, Nat.cast_pow, Nat.cast_ofNat]
theorem abs_valueBy {B : Blk} (h : Good B k) (X : ℕ → Bool) (a s g lo : ℕ) : |(valueBy X B a s g lo).1| ≤ 255 * 2 ^ B.m.length + total B := by
  have m : (magOf B (idxOf X g) (hiOf X g) lo : ℤ) ≤ 255 := by
    have := idx_lt X g; have := (h.cells _ this).2.2; unfold magOf; split_ifs <;> omega
  have l := wsum_le_all (ladW B.m) (fun r => X (a + g + s * r)) 0
  have : (0 : ℤ) < 2 ^ B.m.length := by positivity
  have y : (2 : ℤ) ^ B.m.length * magOf B (idxOf X g) (hiOf X g) lo ≤ 255 * 2 ^ B.m.length := by nlinarith
  have y' : (0 : ℤ) ≤ 2 ^ B.m.length * magOf B (idxOf X g) (hiOf X g) lo := by positivity
  simp only [valueBy, ladSum_eq, half_total, abs_le]; unfold total at *
  split_ifs <;> constructor <;> norm_num <;> omega
theorem valueBy_made : Made 1500 fun c => ∀ k E (X : ℕ → Bool) B a s g lo u w t y, Good B k → k ≤ 127 → s ≤ 24 → a + g + s * B.m.sum < 5440 + s → bitsAt X u →
    upto 43 g w → facts k (factsOf B a s) t → sized 61 lo y →
    Ev E (pair (pair u w) (pair t y)) (valueBy X B a s g lo) (both (sized 30) (sized 2)) c (20300 + 290 * k) :=
  ⟨_, fun k E X B a s g lo u w t y h hk hs ha p p' q q' => by
    have I := (((strided_made 0 8).spec (by decide) (by decide) E X g u w p p').inRound (s := pair t y)).as (e' := idxOf X g) (r' := sized 9)
      fun _ e => by simpa [idxOf] using e
    have J := ((strided_made 396 36).spec le_rfl le_rfl E X g u w p p').inRound (s := pair t y)
    have L : Ev E (pair (pair u w) (pair t y)) lo (sized 61) (.comp .snd .snd) 3 := ⟨_, _, rfl, q', le_rfl⟩
    have U : Ev E (pair (pair u w) (pair t y)) X bitsAt (.comp .fst .fst) 3 := ⟨_, _, rfl, p, le_rfl⟩
    have G : Ev E (pair (pair u w) (pair t y)) g (sized 7) (.comp .snd .fst) 3 := ⟨_, _, rfl, sized_le (by decide +kernel) (upto_sized p'), le_rfl⟩
    have S := ev_bit U ((Ev.plus (ev_num 352 10) G).as fun _ => sized_le (by decide)) (by have := p'.2; omega)
    have A := Ev.codes (Ev.plus (⟨_, 11, rfl, q.2.2.2.1, le_rfl⟩ : Ev E (pair (pair u w) (pair t y)) a (sized 14) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst .snd))))) 11) G)
      (⟨_, 11, rfl, q.2.2.2.2, le_rfl⟩ : Ev E (pair (pair u w) (pair t y)) s (sized 6) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .snd))))) 11)
    have W := ((U.two (⟨_, 7, rfl, q.2.1, le_rfl⟩ : Ev E (pair (pair u w) (pair t y)) (ladW B.m) (many (sized 13) k) (.comp .fst (.comp .snd (.comp .fst .snd))) 7)).two A).comp
      fun _ ⟨_, _, e, ⟨u', t', e', g₁, g₂⟩, g₃⟩ => by
        rw [e, e', g₃]; exact ladder_made.spec k E X _ (a + g) s u' t' g₁ g₂ hs (length_ladW _ ▸ ha) h.total hk
    have F := (Ev.beside' (Ev.beside' (⟨_, 3, rfl, q, le_rfl⟩ : Ev E (pair (pair u w) (pair t y)) (factsOf B a s) (facts k) (.comp .fst .snd) 3) (I.fin (i := ⟨_, idx_lt X g⟩) rfl)) (Ev.beside' (Ev.beside' W (Ev.beside' J L)) S)).once
      (f := fun y => (((y.1.1.1.1 y.1.2, y.1.1.1.2 y.1.2), y.1.1.2.2.1), ((y.2.1.1, y.1.2.val), y.2.1.2), y.2.2)) (r' := found) fun _ => inferInstance
    rw [valueBy_eq h]
    exact (F.comp (finish_made.spec E _)).le (by omega), Sized.out.trans (by decide +kernel)⟩
structure Both (b₁ b₂ : Blk) (k : ℕ) : Prop where
  one : Good b₁ k
  two : Good b₂ k
  few : k ≤ 127
  room : 2289 + 20 * b₁.m.sum + 24 * b₂.m.sum ≤ 5440
abbrev given (b₁ b₂ : Blk) (k : ℕ) (t : Val) : Prop := both (facts k) (facts k) (factsOf b₁ 2289 20, factsOf b₂ (2269 + 20 * b₁.m.sum) 24) t
theorem valueAt_made : Made 1600 fun c => ∀ k E (X : ℕ → Bool) b₁ b₂ g lo u w t y, Both b₁ b₂ k → bitsAt X u → given b₁ b₂ k t → upto 43 g w → sized 61 lo y →
    Ev E (pair (pair (pair u t) w) y) (valueAt X b₁ b₂ g lo) (both (sized 30) (sized 2)) c (20360 + 290 * k) :=
  ⟨_, fun k E X b₁ b₂ g lo u w t y h p q p' q' => by
    have := h.room; have := p'.2
    have G : Ev E (pair (pair (pair u t) w) y) g (upto 43) (.comp .snd .fst) 3 := ⟨_, _, rfl, p', le_rfl⟩
    have U := (⟨_, 5, rfl, p, le_rfl⟩ : Ev E (pair (pair (pair u t) w) y) X bitsAt (.comp .fst (.comp .fst .fst)) 5).two G
    have F := (inferInstance : Ev E (pair (pair (pair u t) w) y) (g < 20) (sized 2) _ _).branch (r := facts k) (e := factsOf (if g < 20 then b₁ else b₂)
      (if g < 20 then 2289 else 2269 + 20 * b₁.m.sum) (if g < 20 then 20 else 24)) (fun _ => test_zero)
      (c' := .comp .fst (.comp .snd (.comp .fst .fst))) (c'' := .comp .snd (.comp .snd (.comp .fst .fst))) (m' := 7) (m'' := 7)
      (fun l => ⟨_, _, rfl, by simp only [if_pos l]; exact q.1, le_rfl⟩) fun l => ⟨_, _, rfl, by simp only [if_neg l]; exact q.2, le_rfl⟩
    have H := U.via (F.two (ev_snd q')) fun _ _ ⟨a, b, e, p₁, p₂⟩ ⟨a', b', e', p₃, p₄⟩ => e ▸ e' ▸ valueBy_made.spec k E X _ _ _ g lo a b a' b'
      (by split_ifs; exacts [h.one, h.two]) h.few (by split_ifs <;> omega) (by split_ifs <;> omega) p₁ p₂ p₃ p₄
    exact H.le (by simp only [wd_eq, show Nat.size 43 = 6 ∧ Nat.size 20 = 5 by decide +kernel]; omega), Sized.out.trans (by decide +kernel)⟩
theorem abs_valueAt {b₁ b₂ : Blk} (h : Both b₁ b₂ k) (l : ∀ B ∈ [b₁, b₂], 255 * 2 ^ B.m.length + total B < 2 ^ b) (X g lo) :
    |(valueAt X b₁ b₂ g lo).1| < 2 ^ b := by
  unfold valueAt; split_ifs
  · exact (abs_valueBy h.one ..).trans_lt (by exact_mod_cast l b₁ (by simp))
  · exact (abs_valueBy h.two ..).trans_lt (by exact_mod_cast l b₂ (by simp))
end Samplers
end Rime.Counted

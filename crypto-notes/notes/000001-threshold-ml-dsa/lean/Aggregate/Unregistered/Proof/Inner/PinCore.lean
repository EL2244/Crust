import Aggregate.Unregistered.Statement.Inner.PinDefs
import Aggregate.Unregistered.Statement.Inner.Step
open Aggregate.Iop.Inner.Tables

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables Aggregate.Iop.Inner.Prog Aggregate.Iop.Inner.Step
open Aggregate.Iop.Inner.Tables.Tabs (kwNat kw_sum sum_get inF_map)

variable {K : Type} [Field K] [Algebra (ZMod 2) K]

section Cells
variable (M : Rm K) (b : Tab K) (π : Fin 2)

theorem limbAt_hw {g e w h : ℕ} (he : e < 2 ^ M.le) (hw' : w < 8) (hh : h < 2) :
    M.limbAt b π (hw M.le g e w h) = limb M.β (M.c3 b π g e w) h := by
  have e1 : hw M.le g e w h / 16 = 2 ^ M.le * g + e := by unfold hw; omega
  have e2 : hw M.le g e w h / 2 % 8 = w := by unfold hw; omega
  have e3 : hw M.le g e w h % 2 = h := by unfold hw; omega
  unfold Rm.limbAt
  rw [e1, e2, e3, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt he, Nat.mul_add_mod,
    Nat.mod_eq_of_lt he, add_zero]

theorem base_row {a : ℕ} (ha : a < 2 ^ M.lr) : inF π (M.baseVec b π a) = M.value b π a := by
  unfold Rm.baseVec Rm.value
  simp only [if_pos ha]

variable {M}

theorem lt_none {ρ : ℕ} (h : ∀ i < 32, M.gamma (32 * ρ + i) = none) :
    M.ltVec b π ρ = fun _ => 0 := by
  funext t
  exact sum_eq_zero fun i hi => by rw [h i (mem_range.1 hi)]

theorem cell_le (hM : M.Ok) (c t : ℕ) : M.cellVec b π c t ≤ 16 * 2 ^ 47 := by
  unfold Rm.cellVec
  refine (sum_le_card_nsmul _ _ (2 ^ 47) fun j _ => ?_).trans (by simp)
  split
  · rename_i x y hx _
    have h1 := (limb_lt M.β (M.c3 b π (y / 16 / 2 ^ M.le) (y / 16 % 2 ^ M.le) (y / 2 % 8)) (y % 2)).le
    have h2 : M.baseVec b π x t ≤ 2 ^ 24 := by
      have hτ : ∀ a u, M.tau b π a u < 2 ^ 23 := fun _ _ => limb_lt _ _ _
      have hn := (hM.ranges.2.2 _ _ hx).2
      unfold Rm.baseVec
      simp only
      split_ifs with p1 p2
      · exact (hτ _ _).le.trans (by norm_num)
      · exact absurd ⟨not_lt.1 p1, by rwa [pow_succ, mul_two] at p2⟩ hn
      · exact (hτ _ _).le.trans (by norm_num)
      · have := hτ (M.mult + x % 2 ^ M.lm) (t + 9 - (x / 2 ^ M.lm + 1 - 2 ^ (M.hb + 1))); omega
      · exact Nat.zero_le _
    exact (Nat.mul_le_mul h1 h2).trans (by norm_num)
  · exact Nat.zero_le _

theorem lt_le (hM : M.Ok) (ρ t : ℕ) : M.ltVec b π ρ t ≤ 2 ^ 56 := by
  unfold Rm.ltVec
  refine (sum_le_card_nsmul _ _ (16 * 2 ^ 47) fun j _ => ?_).trans (by simp)
  split
  · exact cell_le b π hM _ _
  · exact Nat.zero_le _

end Cells

namespace Tabs
variable (T : Tabs)

def limbX (h : ℕ) : X := strict h fun h =>
  if T.kw0 ≤ h / 2 then two (kwNat 0 (h / 2) T.kw % 2 ^ 64 / 2 ^ (32 * (h % 2)) % 2 ^ 23)
    (kwNat 1 (h / 2) T.kw % 2 ^ 64 / 2 ^ (32 * (h % 2)) % 2 ^ 23)
  else v 7 h 0

def expo (y : ℕ) : X := strict y fun y =>
  if 48 * 2 ^ T.le ≤ y ∧ y < 48 * 2 ^ T.le + 2 * T.nclear then T.limbX (y - 48 * 2 ^ T.le)
  else v 3 y 0

def src (ref : ℕ → X) (y d : ℕ) : X := strict y fun y => strict d fun d =>
  if d = 1 ∧ y % 16 = 0 ∧ y < 16 * 2 ^ T.le then ref (y / 16)
  else if 48 * 2 ^ T.le ≤ y ∧ y + d * 8 < 48 * 2 ^ T.le + 2 * T.nclear then
    (if T.kw0 ≤ (y - 48 * 2 ^ T.le) / 2 then
      sumX (fun u => .mul (T.limbX (y - 48 * 2 ^ T.le + d * u)) (.pow (v 4 0 0) u)) 9
    else v 6 (y - 48 * 2 ^ T.le) d)
  else v 2 y d

def cellX (ref : ℕ → X) (c : ℕ) : X := strict c fun c =>
  match T.cell c with
  | .prod a y d => strict a fun a => if T.mult ≤ a ∧ a < T.mult + 2 ^ T.lm then .mul (ref a) (T.src ref y d)
      else v 1 c 0
  | .scal l => if l.length ≤ 16 ∧ l.all (fun x => x.1 < 2 ^ T.lr) then
      sumL (fun x => .mul (T.expo x.2) (ref x.1)) l else v 1 c 0

def rowX (ref : ℕ → X) (ρ : ℕ) : X :=
  if (T.cells ρ).length ≤ 32 then sumL (T.cellX ref) (T.cells ρ) else v 0 ρ 0

def refX (lab : ℕ → Option (ℕ × ℕ × ℕ × ℕ)) (repl : ℕ → ℕ → ℕ → X) (r : ℕ) : ℕ → ℕ → X
  | 0, ρ => v 0 ρ 0
  | fuel + 1, ρ => strict ρ fun ρ =>
    if ρ = T.one then .num 1 else if ρ < 3328 ∨ 2 ^ T.lr ≤ ρ then v 0 ρ 0
    else match lab ρ with
      | some L => if L.2.2.2 < r then repl L.1 L.2.1 L.2.2.1 else v 0 ρ 0
      | none => T.rowX (refX lab repl r fuel) ρ

variable {T} {β : Module.Basis (Fin 64) (ZMod 2) K} {s : ℕ} {t : Items K}
  {b : Tab K} {π : Fin 2}

noncomputable def half (M : Rm K) (t : Items K) (π : Fin 2) (h : ℕ) : F π :=
  (limb M.β (M.clearWord t π (h / 2)) (h % 2) : F π)

structure Basic (M : Rm K) (t : Items K) (b : Tab K) (π : Fin 2) (sem : ℕ → ℕ → ℕ → F π) :
    Prop where
  row : ∀ ρ, sem 0 ρ 0 = M.value b π ρ
  cell : ∀ c, sem 1 c 0 = inF π (M.cellVec b π c)
  src : ∀ y d, sem 2 y d = ∑ u ∈ range 9, (M.limbAt b π (y + d * u) : F π) * AdjoinRoot.root _ ^ u
  expo : ∀ y, sem 3 y 0 = M.limbAt b π y
  theta : sem 4 0 0 = AdjoinRoot.root _
  words : ∀ h d, sem 6 h d = ∑ u ∈ range 9, half M t π (h + d * u) * AdjoinRoot.root _ ^ u
  limb : ∀ h, sem 7 h 0 = half M t π h

def Cleared (M : Rm K) (t : Items K) (b : Tab K) (π : Fin 2) : Prop :=
  ∀ j < 2 ^ M.lclear, M.c3 b π 3 (j / 8) (j % 8) = M.clearWord t π j

def Steps (M : Rm K) (t : Items K) (b : Tab K) (π : Fin 2) : Prop :=
  (∀ ρ < 2 ^ M.lr, 64 * 52 ≤ ρ →
    M.value b π ρ = inF π (M.ltVec b π ρ) + if ρ = M.one then 1 else 0) ∧ Cleared M t b π

variable {sem : ℕ → ℕ → ℕ → F π}

theorem den_limbX (hM : (T.rm β s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (B : Basic (T.rm β s) t b π sem) (h : ℕ) :
    den (Tables.val sem) (T.limbX h) = half (T.rm β s) t π h := by
  rw [limbX, strict_eq]
  split_ifs with c
  · obtain ⟨x, hx, e⟩ := List.mem_map.1 hk
    have hn : (T.kw.map Prod.fst).Nodup := by
      have := hM.places.2.1
      simpa [rm, List.map_map, Function.comp_def] using this
    rw [den_two, half, Rm.clearWord, sum_eq_zero fun i hi => if_neg fun p => by
      have := (hM.places.1 i (mem_range.1 hi)).2.2 _ (List.mem_map_of_mem hx)
      simp only at this
      omega, zero_add]
    rw [show (T.rm β s).kw = T.kw.map _ from rfl, kw_sum _ _ hn, limb,
      show (T.rm β s).β = β from rfl, FrontProof.wordNat_wordOf]
    fin_cases π <;> rfl
  · rw [den_v, B.limb]

theorem limbAt_clear (hM : (T.rm β s).Ok) (hr : Cleared (T.rm β s) t b π) {h : ℕ}
    (hh : h < 2 * T.nclear) :
    ((T.rm β s).limbAt b π (48 * 2 ^ T.le + h) : F π) = half (T.rm β s) t π h := by
  have h1 : T.nclear ≤ 2 ^ (T.rm β s).lclear :=
    (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  have h2 : 2 ^ (T.rm β s).lclear ≤ 2 ^ T.le * 8 := by
    rw [show 8 = 2 ^ 3 from rfl, ← pow_add]
    exact Nat.pow_le_pow_right two_pos hM.sizes.2.2.2.2.2.2.2.1
  have := limbAt_hw (T.rm β s) b π (g := 3) (e := h / 2 / 8) (w := h / 2 % 8) (h := h % 2)
    (show _ < 2 ^ T.le by omega) (by omega) (by omega)
  rw [hr _ (by omega), show hw (T.rm β s).le 3 (h / 2 / 8) (h / 2 % 8) (h % 2) =
    48 * 2 ^ T.le + h by change hw T.le _ _ _ _ = _; unfold hw; omega] at this
  rw [this, half]

theorem den_expo (hM : (T.rm β s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Cleared (T.rm β s) t b π) (B : Basic (T.rm β s) t b π sem) (y : ℕ) :
    den (Tables.val sem) (T.expo y) = (T.rm β s).limbAt b π y := by
  rw [expo, strict_eq]
  split_ifs with c
  · rw [den_limbX hM hk B, ← limbAt_clear hM hr (by omega), Nat.add_sub_cancel' c.1]
  · rw [den_v, B.expo]

theorem lanes {g e : ℕ} (he : e < 2 ^ T.le) : ∑ u ∈ range 9,
    ((T.rm β s).limbAt b π (16 * (2 ^ T.le * g + e) + 1 * u) : F π) * AdjoinRoot.root _ ^ u =
      readF β π ((T.rm β s).c3 b π g e) := by
  refine sum_congr rfl fun u hu => ?_
  have := mem_range.1 hu
  have h := limbAt_hw (T.rm β s) b π (g := g) (w := u / 2) (h := u % 2) he (by omega) (by omega)
  rw [show hw (T.rm β s).le g e (u / 2) (u % 2) = 16 * (2 ^ T.le * g + e) + 1 * u by
    change hw T.le _ _ _ _ = _; unfold hw; omega] at h
  rw [h]
  rfl

theorem den_src (hM : (T.rm β s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Cleared (T.rm β s) t b π) (B : Basic (T.rm β s) t b π sem) {ref : ℕ → X}
    (href : ∀ ρ, den (Tables.val sem) (ref ρ) = (T.rm β s).value b π ρ) (y d : ℕ) :
    den (Tables.val sem) (T.src ref y d) = ∑ u ∈ range 9,
      ((T.rm β s).limbAt b π (y + d * u) : F π) * AdjoinRoot.root _ ^ u := by
  rw [src, strict_eq, strict_eq]
  split_ifs with c1 c3 c4
  · have := lanes (β := β) (s := s) (b := b) (π := π) (g := 0)
      (show y / 16 < 2 ^ T.le by omega)
    rw [show 16 * (2 ^ T.le * 0 + y / 16) = y by omega] at this
    rw [href, c1.1, this]
    rfl
  · rw [den_sumX]
    refine sum_congr rfl fun u hu => ?_
    have := Nat.mul_le_mul_left d (show u ≤ 8 by have := mem_range.1 hu; omega)
    rw [den, den, den_v, B.theta, den_limbX hM hk B, ← limbAt_clear hM hr (by omega),
      ← add_assoc, Nat.add_sub_cancel' c3.1]
  · rw [den_v, B.words]
    refine sum_congr rfl fun u hu => ?_
    have := Nat.mul_le_mul_left d (show u ≤ 8 by have := mem_range.1 hu; omega)
    rw [← limbAt_clear hM hr (by omega), ← add_assoc, Nat.add_sub_cancel' c3.1]
  · rw [den_v, B.src]

theorem base_at (hM : (T.rm β s).Ok) {a u : ℕ} (h1 : T.mult ≤ a) (h2 : a < T.mult + 2 ^ T.lm)
    (h0 : u ≠ 0) (hu : u < 9) : inF π ((T.rm β s).baseVec b π
      (a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + u - 1))) =
      AdjoinRoot.root _ ^ u * (T.rm β s).value b π a := by
  have hp : 0 < 2 ^ T.lm := by positivity
  have hq : 0 < 2 ^ (T.lr - T.lm) := by positivity
  have hb : T.mult + 2 ^ T.lm ≤ 2 ^ T.lr := hM.blocks.2.2.2.2.2.1.2
  have hl : T.lm ≤ T.lr := (Nat.pow_le_pow_iff_right one_lt_two).1 (by omega)
  have e : 2 ^ T.lm * 2 ^ (T.lr - T.lm + 1) = 2 ^ (T.lr + 1) := by
    rw [← pow_add]; congr 1; omega
  have hge := Nat.mul_le_mul_left (2 ^ T.lm)
    (show 2 ^ (T.lr - T.lm + 1) ≤ 2 ^ (T.lr - T.lm + 1) + u - 1 by omega)
  rw [e] at hge
  have hs : 2 ^ (T.lr + 1) = 2 ^ T.lr * 2 := pow_succ _ _
  have hlt : a - T.mult < 2 ^ T.lm := by omega
  have d : (a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + u - 1)) / 2 ^ T.lm + 1 -
      2 ^ (T.lr - T.lm + 1) = u := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt]; omega
  have r : T.mult + (a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + u - 1)) % 2 ^ T.lm = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]; omega
  unfold Rm.baseVec Rm.hb
  simp only [rm, d, r, if_pos hu,
    if_neg (show ¬ a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + u - 1) < 2 ^ T.lr by omega),
    if_neg (show ¬ a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + u - 1) < 2 ^ (T.lr + 1) by omega)]
  exact inF_shift π _ hu

theorem den_cellX (hM : (T.rm β s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Cleared (T.rm β s) t b π) (B : Basic (T.rm β s) t b π sem) {ref : ℕ → X}
    (href : ∀ ρ, den (Tables.val sem) (ref ρ) = (T.rm β s).value b π ρ) (c : ℕ) :
    den (Tables.val sem) (T.cellX ref c) = inF π ((T.rm β s).cellVec b π c) := by
  have hs : ∀ j ∈ range 16, (T.rm β s).beta (16 * c + j) = T.beta (T.cell c) j ∧
      (T.rm β s).alpha (16 * c + j) = alpha (T.cell c) j := by
    intro j hj
    have := mem_range.1 hj
    simp only [rm, show (16 * c + j) / 16 = c by omega, show (16 * c + j) % 16 = j by omega,
      and_self]
  rw [cellX, strict_eq]
  split
  · rename_i a y d hc
    rw [strict_eq]
    split_ifs with p
    · have hb : T.mult + 2 ^ T.lm ≤ 2 ^ T.lr := hM.blocks.2.2.2.2.2.1.2
      have : (T.rm β s).cellVec b π c = fun u => ∑ j ∈ range 9,
          (T.rm β s).limbAt b π (y + d * j) * (T.rm β s).baseVec b π (if j = 0 then a else
            a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + j - 1)) u := by
        funext u
        unfold Rm.cellVec
        rw [sum_congr rfl fun j hj => by rw [(hs j hj).1, (hs j hj).2, hc]]
        simp [sum_range_succ, beta, alpha]
      rw [this, inF_sum, den, href, den_src hM hk hr B href, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [inF_mul]
      split_ifs with h0
      · rw [base_row _ b π (show a < 2 ^ T.lr by omega), h0]; ring
      · rw [base_at hM p.1 p.2 h0 (mem_range.1 hj)]; ring
    · rw [den_v, B.cell]
  · rename_i l hc
    split_ifs with p
    · have : (T.rm β s).cellVec b π c = fun u => (l.map fun x =>
          (T.rm β s).limbAt b π x.2 * (T.rm β s).baseVec b π x.1 u).sum := by
        funext u
        unfold Rm.cellVec
        rw [← sum_get _ l 16 p.1]
        refine sum_congr rfl fun j hj => ?_
        rw [(hs j hj).1, (hs j hj).2, hc, beta, alpha]
        cases l[j]? <;> rfl
      rw [this, inF_map, den_sumL]
      refine congrArg _ (List.map_congr_left fun x hx => ?_)
      rw [den, den_expo hM hk hr B, href, inF_mul,
        base_row _ b π (of_decide_eq_true (List.all_eq_true.1 p.2 x hx))]
    · rw [den_v, B.cell]

theorem den_lt (hM : (T.rm β s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Cleared (T.rm β s) t b π) (B : Basic (T.rm β s) t b π sem) {ref : ℕ → X}
    (href : ∀ ρ, den (Tables.val sem) (ref ρ) = (T.rm β s).value b π ρ) {ρ : ℕ}
    (p : (T.cells ρ).length ≤ 32) :
    den (Tables.val sem) (T.rowX ref ρ) = inF π ((T.rm β s).ltVec b π ρ) := by
  have : (T.rm β s).ltVec b π ρ = fun u =>
      ((T.cells ρ).map fun c => (T.rm β s).cellVec b π c u).sum := by
    funext u
    unfold Rm.ltVec
    rw [← sum_get _ _ 32 p]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [show (T.rm β s).gamma (32 * ρ + i) = (T.cells ρ)[i]? by
      simp only [rm, show (32 * ρ + i) / 32 = ρ by omega, show (32 * ρ + i) % 32 = i by omega]]
    cases (T.cells ρ)[i]? <;> rfl
  rw [rowX, if_pos p, this, inF_map, den_sumL]
  exact congrArg _ (List.map_congr_left fun c _ => den_cellX hM hk hr B href c)

theorem den_rowX (hM : (T.rm β s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Steps (T.rm β s) t b π) (B : Basic (T.rm β s) t b π sem) {ref : ℕ → X}
    (href : ∀ ρ, den (Tables.val sem) (ref ρ) = (T.rm β s).value b π ρ) {ρ : ℕ} (h1 : ρ ≠ T.one)
    (h2 : 3328 ≤ ρ) (h3 : ρ < 2 ^ T.lr) :
    den (Tables.val sem) (T.rowX ref ρ) = (T.rm β s).value b π ρ := by
  by_cases p : (T.cells ρ).length ≤ 32
  · rw [den_lt hM hk hr.2 B href p, hr.1 ρ h3 h2, if_neg (show ρ ≠ (T.rm β s).one from h1),
      add_zero]
  · rw [rowX, if_neg p, den_v, B.row]

theorem den_refX (hM : (T.rm β s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Steps (T.rm β s) t b π) (B : Basic (T.rm β s) t b π sem)
    {lab : ℕ → Option (ℕ × ℕ × ℕ × ℕ)} {repl : ℕ → ℕ → ℕ → X} {r : ℕ}
    (ih : ∀ ρ L, ρ ≠ T.one → 3328 ≤ ρ → ρ < 2 ^ T.lr → lab ρ = some L → L.2.2.2 < r →
      den (Tables.val sem) (repl L.1 L.2.1 L.2.2.1) = (T.rm β s).value b π ρ) :
    ∀ fuel ρ, den (Tables.val sem) (T.refX lab repl r fuel ρ) = (T.rm β s).value b π ρ
  | 0, ρ => by rw [refX, den_v, B.row]
  | fuel + 1, ρ => by
    rw [refX, strict_eq]
    split_ifs with c1 c2
    · have h := hr.1 _ hM.blocks.2.2.2.2.2.2 hM.bare.1
      rw [lt_none b π (hM.bare.2 _ (Or.inr rfl)), inF_zero, zero_add, if_pos rfl] at h
      rw [c1, den, Int.cast_one]
      exact h.symm
    · rw [den_v, B.row]
    · split
      · rename_i L hL
        split_ifs with c3
        · exact ih ρ L c1 (by omega) (by omega) hL c3
        · rw [den_v, B.row]
      · exact den_rowX hM hk hr B (den_refX hM hk hr B ih fuel) c1 (by omega) (by omega)

noncomputable def rowOk (T : Tabs) (lab : ℕ → Option (ℕ × ℕ × ℕ × ℕ)) (repl defn : ℕ → ℕ → ℕ → X)
    (valid : ℕ → ℕ → ℕ → Bool) (ρ : ℕ) : Bool :=
  match lab ρ with
  | none => true
  | some L => valid L.1 L.2.1 L.2.2.1 &&
    same (T.rowX (T.refX lab repl L.2.2.2 128) ρ) (defn L.1 L.2.1 L.2.2.1)

def RowGood (T : Tabs) (π : Fin 2) (lab : ℕ → Option (ℕ × ℕ × ℕ × ℕ)) (repl defn : ℕ → ℕ → ℕ → X)
    (valid : ℕ → ℕ → ℕ → Bool) (ρ : ℕ) : Prop :=
  ∀ L, lab ρ = some L → valid L.1 L.2.1 L.2.2.1 = true ∧ ∀ g : ℕ → F π,
    den g (T.rowX (T.refX lab repl L.2.2.2 128) ρ) = den g (defn L.1 L.2.1 L.2.2.1)

theorem good_of {lab : ℕ → Option (ℕ × ℕ × ℕ × ℕ)} {repl defn : ℕ → ℕ → ℕ → X}
    {valid : ℕ → ℕ → ℕ → Bool} {ρ : ℕ} (h : T.rowOk lab repl defn valid ρ = true) :
    T.RowGood π lab repl defn valid ρ := by
  intro L hL
  rw [rowOk, hL, Bool.and_eq_true] at h
  exact ⟨h.1, fun g => den_eq_of g (both_zero π) h.2⟩

theorem labelled (hM : (T.rm β s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Steps (T.rm β s) t b π) (B : Basic (T.rm β s) t b π sem)
    {lab : ℕ → Option (ℕ × ℕ × ℕ × ℕ)} {repl defn : ℕ → ℕ → ℕ → X} {valid : ℕ → ℕ → ℕ → Bool}
    (hd : ∀ tag i j, valid tag i j = true →
      den (Tables.val sem) (defn tag i j) = den (Tables.val sem) (repl tag i j))
    (hc : ∀ ρ < 2 ^ T.lr, T.RowGood π lab repl defn valid ρ) (r : ℕ) :
    ∀ ρ L, ρ ≠ T.one → 3328 ≤ ρ → ρ < 2 ^ T.lr → lab ρ = some L → L.2.2.2 < r →
      den (Tables.val sem) (repl L.1 L.2.1 L.2.2.1) = (T.rm β s).value b π ρ := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro ρ L h1 h2 h3 hL hlt
    have h := hc ρ h3 L hL
    rw [← hd _ _ _ h.1, ← h.2]
    exact den_rowX hM hk hr B (den_refX hM hk hr B (ih _ hlt) 128) h1 h2 h3

end Tabs

end Aggregate.Iop.Inner.Any.Pin

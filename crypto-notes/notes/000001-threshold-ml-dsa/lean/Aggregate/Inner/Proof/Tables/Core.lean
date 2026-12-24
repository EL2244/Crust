import Aggregate.Inner.Statement.TableData
import Aggregate.Inner.Statement.Verifier
open Aggregate.Iop.Inner.Tables

open Finset
open scoped Classical

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner Aggregate.Iop.Inner.Prog Aggregate.Iop.Inner.Step Aggregate.Iop.Inner.Tables Aggregate.Iop.Inner.Tables.Tabs
/-- The tables of the inner layer and their packed form, under the names of this namespace. -/
abbrev Tabs : Type := Inner.Tables.Tabs
@[inherit_doc Tabs]
abbrev Packed : Type := Inner.Tables.Packed
@[inherit_doc Tabs]
abbrev Packed.tabs (P : Packed) : Tabs := Inner.Tables.Packed.tabs P

namespace Tabs
variable (T : Tabs) {K : Type} [Field K] [Algebra (ZMod 2) K]

noncomputable def rm (β : Module.Basis (Fin 64) (ZMod 2) K) (bm : Finset ℕ) (s : ℕ) : Rm K where
  β := β
  n := T.n
  lr0 := 7
  hc := T.hc
  kappa := 7
  KB := T.KB
  grind := T.grind
  lr := T.lr
  le := T.le
  lc := T.lc
  we := T.we
  wk := T.wk
  ck := T.ck
  lck := 2
  mc := T.mc
  lmc := T.lmc
  mult := T.mult
  lm := T.lm
  one := T.one
  wec := T.wec
  wkc := T.wkc
  nclear := T.nclear
  gamma i := (T.cells (i / 32))[i % 32]?
  beta i := T.beta (T.cell (i / 16)) (i % 16)
  alpha i := alpha (T.cell (i / 16)) (i % 16)
  nItems := nItems T.n T.nq
  len := itemLen pinned T.n T.nq
  clearAt := T.place
  kw := T.kw.map fun x => (x.1, fun π => wordOf β (if π = 0 then x.2.1 else x.2.2))
  bm := bm
  s := s

variable {T} {β : Module.Basis (Fin 64) (ZMod 2) K} {bm : Finset ℕ} {s : ℕ} {t : Items K}
  {b : Tab K} {π : Fin 2} {sem : ℕ → ℕ → ℕ → F π}

theorem den_limbX (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (B : Basic (T.rm β bm s) t b π sem) (h : ℕ) :
    den (Tables.val sem) (T.limbX h) = half (T.rm β bm s) t π h := by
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
    rw [show (T.rm β bm s).kw = T.kw.map _ from rfl, kw_sum _ _ hn, limb,
      show (T.rm β bm s).β = β from rfl, FrontProof.wordNat_wordOf]
    fin_cases π <;> rfl
  · rw [den_v, B.limb]

theorem limbAt_clear (hM : (T.rm β bm s).Ok) (hr : Cleared (T.rm β bm s) t b π) {h : ℕ}
    (hh : h < 2 * T.nclear) :
    ((T.rm β bm s).limbAt b π (48 * 2 ^ T.le + h) : F π) = half (T.rm β bm s) t π h := by
  have h1 : T.nclear ≤ 2 ^ (T.rm β bm s).lclear :=
    (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  have h2 : 2 ^ (T.rm β bm s).lclear ≤ 2 ^ T.le * 8 := by
    rw [show 8 = 2 ^ 3 from rfl, ← pow_add]
    exact Nat.pow_le_pow_right two_pos hM.sizes.2.2.2.2.2.2.2.1
  have := limbAt_hw (T.rm β bm s) b π (g := 3) (e := h / 2 / 8) (w := h / 2 % 8) (h := h % 2)
    (show _ < 2 ^ T.le by omega) (by omega) (by omega)
  rw [hr _ (by omega), show hw (T.rm β bm s).le 3 (h / 2 / 8) (h / 2 % 8) (h % 2) =
    48 * 2 ^ T.le + h by change hw T.le _ _ _ _ = _; unfold hw; omega] at this
  rw [this, half]

theorem den_expo (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Cleared (T.rm β bm s) t b π) (B : Basic (T.rm β bm s) t b π sem) (y : ℕ) :
    den (Tables.val sem) (T.expo y) = (T.rm β bm s).limbAt b π y := by
  rw [expo, strict_eq]
  split_ifs with c
  · rw [den_limbX hM hk B, ← limbAt_clear hM hr (by omega), Nat.add_sub_cancel' c.1]
  · rw [den_v, B.expo]

theorem lanes {g e : ℕ} (he : e < 2 ^ T.le) : ∑ u ∈ range 9,
    ((T.rm β bm s).limbAt b π (16 * (2 ^ T.le * g + e) + 1 * u) : F π) * AdjoinRoot.root _ ^ u =
      readF β π ((T.rm β bm s).c3 b π g e) := by
  refine sum_congr rfl fun u hu => ?_
  have := mem_range.1 hu
  have h := limbAt_hw (T.rm β bm s) b π (g := g) (w := u / 2) (h := u % 2) he (by omega) (by omega)
  rw [show hw (T.rm β bm s).le g e (u / 2) (u % 2) = 16 * (2 ^ T.le * g + e) + 1 * u by
    change hw T.le _ _ _ _ = _; unfold hw; omega] at h
  rw [h]
  rfl

theorem den_src (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Cleared (T.rm β bm s) t b π) (B : Basic (T.rm β bm s) t b π sem) {ref : ℕ → X}
    (href : ∀ ρ, den (Tables.val sem) (ref ρ) = (T.rm β bm s).value b π ρ) (y d : ℕ) :
    den (Tables.val sem) (T.src ref y d) = ∑ u ∈ range 9,
      ((T.rm β bm s).limbAt b π (y + d * u) : F π) * AdjoinRoot.root _ ^ u := by
  rw [src, strict_eq, strict_eq]
  split_ifs with c1 c2 c3 c4
  · have := lanes (β := β) (bm := bm) (s := s) (b := b) (π := π) (g := 0)
      (show y / 16 < 2 ^ T.le by omega)
    rw [show 16 * (2 ^ T.le * 0 + y / 16) = y by omega] at this
    rw [href, c1.1, this]
    rfl
  · have := lanes (β := β) (bm := bm) (s := s) (b := b) (π := π) (g := 2)
      (show y / 16 - 2 * 2 ^ T.le < 2 ^ T.le by omega)
    rw [show 16 * (2 ^ T.le * 2 + (y / 16 - 2 * 2 ^ T.le)) = y by omega] at this
    rw [den_v, B.ehat, c2.1, this]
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

theorem base_at (hM : (T.rm β bm s).Ok) {a u : ℕ} (h1 : T.mult ≤ a) (h2 : a < T.mult + 2 ^ T.lm)
    (h0 : u ≠ 0) (hu : u < 9) : inF π ((T.rm β bm s).baseVec b π
      (a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + u - 1))) =
      AdjoinRoot.root _ ^ u * (T.rm β bm s).value b π a := by
  have hp : 0 < 2 ^ T.lm := by positivity
  have hq : 0 < 2 ^ (T.lr - T.lm) := by positivity
  have hb : T.mult + 2 ^ T.lm ≤ 2 ^ T.lr := hM.blocks.2.2.2.2.1.2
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

theorem den_cellX (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Cleared (T.rm β bm s) t b π) (B : Basic (T.rm β bm s) t b π sem) {ref : ℕ → X}
    (href : ∀ ρ, den (Tables.val sem) (ref ρ) = (T.rm β bm s).value b π ρ) (c : ℕ) :
    den (Tables.val sem) (T.cellX ref c) = inF π ((T.rm β bm s).cellVec b π c) := by
  have hs : ∀ j ∈ range 16, (T.rm β bm s).beta (16 * c + j) = T.beta (T.cell c) j ∧
      (T.rm β bm s).alpha (16 * c + j) = alpha (T.cell c) j := by
    intro j hj
    have := mem_range.1 hj
    simp only [rm, show (16 * c + j) / 16 = c by omega, show (16 * c + j) % 16 = j by omega,
      and_self]
  rw [cellX, strict_eq]
  split
  · rename_i a y d hc
    rw [strict_eq]
    split_ifs with p
    · have hb : T.mult + 2 ^ T.lm ≤ 2 ^ T.lr := hM.blocks.2.2.2.2.1.2
      have : (T.rm β bm s).cellVec b π c = fun u => ∑ j ∈ range 9,
          (T.rm β bm s).limbAt b π (y + d * j) * (T.rm β bm s).baseVec b π (if j = 0 then a else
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
    · have : (T.rm β bm s).cellVec b π c = fun u => (l.map fun x =>
          (T.rm β bm s).limbAt b π x.2 * (T.rm β bm s).baseVec b π x.1 u).sum := by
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

theorem den_lt (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Cleared (T.rm β bm s) t b π) (B : Basic (T.rm β bm s) t b π sem) {ref : ℕ → X}
    (href : ∀ ρ, den (Tables.val sem) (ref ρ) = (T.rm β bm s).value b π ρ) {ρ : ℕ}
    (p : (T.cells ρ).length ≤ 32) :
    den (Tables.val sem) (T.rowX ref ρ) = inF π ((T.rm β bm s).ltVec b π ρ) := by
  have : (T.rm β bm s).ltVec b π ρ = fun u =>
      ((T.cells ρ).map fun c => (T.rm β bm s).cellVec b π c u).sum := by
    funext u
    unfold Rm.ltVec
    rw [← sum_get _ _ 32 p]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [show (T.rm β bm s).gamma (32 * ρ + i) = (T.cells ρ)[i]? by
      simp only [rm, show (32 * ρ + i) / 32 = ρ by omega, show (32 * ρ + i) % 32 = i by omega]]
    cases (T.cells ρ)[i]? <;> rfl
  rw [rowX, if_pos p, this, inF_map, den_sumL]
  exact congrArg _ (List.map_congr_left fun c _ => den_cellX hM hk hr B href c)

theorem den_rowX (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Steps (T.rm β bm s) t b π) (B : Basic (T.rm β bm s) t b π sem) {ref : ℕ → X}
    (href : ∀ ρ, den (Tables.val sem) (ref ρ) = (T.rm β bm s).value b π ρ) {ρ : ℕ} (h1 : ρ ≠ T.one)
    (h2 : 1792 ≤ ρ) (h3 : ρ < 2 ^ T.lr) :
    den (Tables.val sem) (T.rowX ref ρ) = (T.rm β bm s).value b π ρ := by
  by_cases p : (T.cells ρ).length ≤ 32
  · rw [den_lt hM hk hr.2 B href p, hr.1 ρ h3 h2, if_neg (show ρ ≠ (T.rm β bm s).one from h1),
      add_zero]
  · rw [rowX, if_neg p, den_v, B.row]

theorem den_refX (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Steps (T.rm β bm s) t b π) (B : Basic (T.rm β bm s) t b π sem)
    {lab : ℕ → Option (ℕ × ℕ × ℕ × ℕ)} {repl : ℕ → ℕ → ℕ → X} {r : ℕ}
    (ih : ∀ ρ L, ρ ≠ T.one → 1792 ≤ ρ → ρ < 2 ^ T.lr → lab ρ = some L → L.2.2.2 < r →
      den (Tables.val sem) (repl L.1 L.2.1 L.2.2.1) = (T.rm β bm s).value b π ρ) :
    ∀ fuel ρ, den (Tables.val sem) (T.refX lab repl r fuel ρ) = (T.rm β bm s).value b π ρ
  | 0, ρ => by rw [refX, den_v, B.row]
  | fuel + 1, ρ => by
    rw [refX, strict_eq]
    split_ifs with c1 c2
    · have h := hr.1 _ hM.blocks.2.2.2.2.2 hM.bare.1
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

theorem labelled (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Steps (T.rm β bm s) t b π) (B : Basic (T.rm β bm s) t b π sem)
    {lab : ℕ → Option (ℕ × ℕ × ℕ × ℕ)} {repl defn : ℕ → ℕ → ℕ → X} {valid : ℕ → ℕ → ℕ → Bool}
    (hd : ∀ tag i j, valid tag i j = true →
      den (Tables.val sem) (defn tag i j) = den (Tables.val sem) (repl tag i j))
    (hc : ∀ ρ < 2 ^ T.lr, T.RowGood π lab repl defn valid ρ) (r : ℕ) :
    ∀ ρ L, ρ ≠ T.one → 1792 ≤ ρ → ρ < 2 ^ T.lr → lab ρ = some L → L.2.2.2 < r →
      den (Tables.val sem) (repl L.1 L.2.1 L.2.2.1) = (T.rm β bm s).value b π ρ := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro ρ L h1 h2 h3 hL hlt
    have h := hc ρ h3 L hL
    rw [← hd _ _ _ h.1, ← h.2]
    exact den_rowX hM hk hr B (den_refX hM hk hr B (ih _ hlt) 128) h1 h2 h3

end Tabs

end Aggregate.Iop.Mod.Tables

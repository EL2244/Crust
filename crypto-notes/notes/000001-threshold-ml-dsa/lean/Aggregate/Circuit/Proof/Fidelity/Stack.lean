import Aggregate.Circuit.Proof.Fidelity.TieTab
import Aggregate.Circuit.Statement.Fidelity.StackMeaning
open Aggregate.Circuit.Rounds Aggregate.Iop.ClaimFold Aggregate.Iop.Inner.Tables

open Finset

namespace Aggregate.Iop.Fidelity.Stack

open Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Inner Aggregate.Iop.Fields
open Aggregate.Circuit.Rounds.Circ.Slot.Each (eachCirc)

noncomputable def ones (l : List ℕ) (y : ℕ) : E4 := (l.map fun c => if c = y then (1 : E4) else 0).sum

theorem emb_valQ (v : Limbs) : emb (valQ v) = val4 v := emb_of4 _ _ _ _

theorem rows_are {es : List (Tie.Entry Q)} {f : ℕ → List ℕ} (h : rowsAre es (cache f) = true) {j x : ℕ}
    (hj : j < 4) (y : ℕ) :
    ent emb es j x y = if x < 2 ^ 18 then ones (f (4 * x + j)) y else 0 := by
  simp only [rowsAre, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  split_ifs with hx
  · have hp : 4 * x + j < 4 * 2 ^ 18 := by omega
    have a := same_tot emb emb_add (h.2 _ hp) y
    rw [tot_foldl emb es _ hj (by simpa using hp)] at a
    have z : (Array.replicate (4 * 2 ^ 18) ([] : List (ℕ × Q))).getD (4 * x + j) [] = [] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, if_pos hp]; rfl
    have w : (cache f).getD (4 * x + j) [] = f (4 * x + j) := by
      rw [cache, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos hp]; rfl
    rw [z, w] at a
    simpa [tot, ones, emb_one, List.map_map, Function.comp_def] using a
  · refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
    exact if_neg fun (c : e.sel = j ∧ e.row = x ∧ e.col = y) => hx (c.2.1 ▸ (h.1 e he).2)

theorem key_sum (L : Terms) {ty : ℕ} (hty : ty < 16) (sel x y : ℕ) :
    (((keyOf L).filter fun a => a.ty = ty ∧ a.sel = sel ∧ a.x = x ∧ a.y = y).map (·.e)).sum =
      ent emb (L.entries valQ ty) sel x y := by
  rw [Tie.sum_filter, keyOf, List.map_flatMap, sum_flat, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, sum_eq_single ty (fun t _ ht => ?_) (fun h => absurd (mem_range.2 hty) h)]
  · rw [entries_map emb emb_mul valQ emb_valQ]
    simp [ent, List.map_map, Function.comp_def]
  · simp [List.map_map, Function.comp_def, ht]

theorem ent_turn {es : List (Tie.Entry Q)} (h : ∀ e ∈ es, e.sel < 4) {sel : ℕ} (hs : sel < 4) (x y : ℕ) :
    ent emb (es.map turn) 0 y (4 * x + sel) = ent emb es sel x y := by
  simp only [ent, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have := h e he
  refine if_congr ?_ rfl rfl
  simp only [turn, true_and]; omega

theorem ones_opt (o : Option ℕ) (n y : ℕ) :
    ones (o.filter (· < 2 ^ n)).toList y = if y < 2 ^ n ∧ o = some y then 1 else 0 := by
  cases o with
  | none => simp [ones]
  | some c =>
    by_cases h : c < 2 ^ n <;> by_cases e : c = y <;> simp [ones, Option.filter, h, e]
    all_goals (subst e; simp [h])

theorem ones_map (l : List ℕ) (g : ℕ → ℕ) (y c : ℕ) (h : ∀ a, g a = y ↔ a = c) :
    ones (l.map g) y = ones l c := by
  simp only [ones, List.map_map, Function.comp_def, h]

theorem source_iff {b' : ℕ} (hb : b' < 64) (t : Circ.Term) (y : ℕ) :
    source b' t = some y ↔ puts t (y / 64) (y % 64) b' := by
  cases t with
  | rot w m r =>
    simp only [source, puts]
    constructor
    · intro h
      split_ifs at h with c
      obtain rfl := Option.some.inj h
      have e : (64 * w + (b' + 64 - r % 64) % 64) % 64 = (b' + 64 - r % 64) % 64 := by omega
      rw [e]; exact ⟨by omega, c, by omega⟩
    · rintro ⟨rfl, c, e⟩
      have e' : (b' + 64 - r % 64) % 64 = y % 64 := by omega
      rw [e', if_pos c]; congr 1; omega
  | spread w s m =>
    simp only [source, puts]
    constructor
    · intro h
      split_ifs at h with c
      obtain rfl := Option.some.inj h
      exact ⟨by omega, by omega, c.2⟩
    · rintro ⟨rfl, rfl, c⟩
      rw [if_pos ⟨by omega, c⟩]; congr 1; omega

open Classical in
theorem ones_source {b' : ℕ} (hb : b' < 64) (l : List Circ.Term) (y : ℕ) :
    ones ((l.filterMap (source b')).filter (· < 2 ^ 19)) y = if y < 2 ^ 19 then
      (l.map fun t => if puts t (y / 64) (y % 64) b' then (1 : E4) else 0).sum else 0 := by
  induction l with
  | nil => simp [ones]
  | cons t l ih =>
    have s := source_iff hb t y
    unfold ones at ih ⊢
    cases e : source b' t with
    | none =>
      rw [e] at s
      have : ¬ puts t (y / 64) (y % 64) b' := fun c => by simpa using s.2 c
      rw [List.filterMap_cons_none e, ih]; simp [this]
    | some c =>
      rw [e] at s
      rw [List.filterMap_cons_some e, List.filter_cons, List.map_cons, List.sum_cons]
      simp only [← s, Option.some.injEq, decide_eq_true_eq]
      by_cases h : c < 2 ^ 19
      · rw [if_pos h, List.map_cons, List.sum_cons, ih]
        by_cases q : c = y
        · subst q; simp only [if_pos h]
        · simp only [if_neg q, zero_add]
      · rw [if_neg h, ih]
        by_cases q : c = y
        · subst q; simp only [if_neg h]
        · simp only [if_neg q, zero_add]

theorem key_stmt : KeyStmt := by
  intro bytes L S P h hM hs hl
  have hin := inside bytes L
  let w (ty j x y : ℕ) : E4 := eqv S.lty (drop (S.MU + S.M + 2) P) ty * eqv 2 (drop (S.MU + S.M) P) j *
    eqv S.M (drop S.MU P) x * eqv S.MU P y
  have step : ∀ ty, ∑ j : Fin 4, ∑ x ∈ range (2 ^ S.M), ∑ y ∈ range (2 ^ S.MU), w ty j x y * S.Ms ty j x y =
      ((L.entries val4 ty).map fun e => w ty e.sel e.row e.col * e.e).sum := fun ty => by
    rw [← sum_places _ (w ty) (X := 2 ^ S.M) (Y := 2 ^ S.MU) fun e he => ?_]
    · simp only [hM, mats, Tie.sum_filter, decide_eq_true_eq]
    · obtain ⟨d, _, a, b, c, m1, m2⟩ := hin ty h e he
      rw [hs] at m1 m2
      exact ⟨a, b.trans_le (Nat.pow_le_pow_right two_pos m1), c.trans_le (Nat.pow_le_pow_right two_pos m2)⟩
  rw [Sys.tab, sum_congr rfl fun ty _ => step ty, entrySum, keyOf, List.map_flatMap, sum_flat,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, hl]
  refine sum_congr rfl fun ty _ => ?_
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  simp only [Function.comp, w, hl]
  congr 1
  let g (k : ℕ) : Bool := if k < S.MU then e.col.testBit k else if k < S.MU + S.M then e.row.testBit (k - S.MU)
    else if k < S.MU + S.M + 2 then e.sel.testBit (k - (S.MU + S.M)) else ty.testBit (k - (S.MU + S.M + 2))
  have one (p : E4) (b : Bool) : 1 + p + ClaimFold.bit b = if b then p else 1 + p := by
    cases b
    · simp [ClaimFold.bit]
    · simp only [ClaimFold.bit, if_true]; linear_combination (CharTwo.two_eq_zero : (2 : E4) = 0)
  have : eqOn univ (fun i : Fin (S.MU + S.M + 6) => P i)
      (fun k => ClaimFold.bit (place S.MU S.M ⟨ty, e.sel, e.row, e.col, e.e⟩ k)) =
      ∏ k ∈ range (S.MU + S.M + 2 + 4), if g k then P k else 1 + P k := by
    rw [eqOn, ← Fin.prod_univ_eq_prod_range (fun k => if g k then P k else 1 + P k) (S.MU + S.M + 6)]
    exact prod_congr rfl fun k _ => one _ _
  rw [this, prod_range_add, prod_range_add, prod_range_add]
  have a : ∏ k ∈ range S.MU, (if g k then P k else 1 + P k) = eqv S.MU P e.col :=
    prod_congr rfl fun k hk => by simp only [g, if_pos (mem_range.1 hk)]
  have b : ∏ k ∈ range S.M, (if g (S.MU + k) then P (S.MU + k) else 1 + P (S.MU + k)) =
      eqv S.M (drop S.MU P) e.row := prod_congr rfl fun k hk => by
    have := mem_range.1 hk
    simp only [g, drop, if_neg (show ¬ S.MU + k < S.MU by omega), if_pos (show S.MU + k < S.MU + S.M by omega),
      Nat.add_sub_cancel_left]
  have c : ∏ k ∈ range 2, (if g (S.MU + S.M + k) then P (S.MU + S.M + k) else 1 + P (S.MU + S.M + k)) =
      eqv 2 (drop (S.MU + S.M) P) e.sel := prod_congr rfl fun k hk => by
    have := mem_range.1 hk
    simp only [g, drop, if_neg (show ¬ S.MU + S.M + k < S.MU by omega),
      if_neg (show ¬ S.MU + S.M + k < S.MU + S.M by omega),
      if_pos (show S.MU + S.M + k < S.MU + S.M + 2 by omega), Nat.add_sub_cancel_left]
  have d : ∏ k ∈ range 4, (if g (S.MU + S.M + 2 + k) then P (S.MU + S.M + 2 + k) else 1 + P (S.MU + S.M + 2 + k)) =
      eqv 4 (drop (S.MU + S.M + 2) P) ty := prod_congr rfl fun k _ => by
    simp only [g, drop, if_neg (show ¬ S.MU + S.M + 2 + k < S.MU by omega),
      if_neg (show ¬ S.MU + S.M + 2 + k < S.MU + S.M by omega),
      if_neg (show ¬ S.MU + S.M + 2 + k < S.MU + S.M + 2 by omega), Nat.add_sub_cancel_left]
  rw [a, b, c, d]; ring

theorem swap {m : ℕ} (h : m = 9 ∨ m = 10) (y a : ℕ) :
    a / 2 ^ m % 8 + 8 * (a % 2 ^ m) + 2 ^ (m + 3) * (a / 2 ^ (m + 3)) = y ↔
      a = y / 8 % 2 ^ m + 2 ^ m * (y % 8) + 2 ^ (m + 3) * (y / 2 ^ (m + 3)) := by
  have parts (u v w : ℕ) (hu : u < 2 ^ m) (hv : v < 8) :
      let a := u + 2 ^ m * v + 2 ^ (m + 3) * w
      let y := v + 8 * u + 2 ^ (m + 3) * w
      (a / 2 ^ m % 8 = v ∧ a % 2 ^ m = u ∧ a / 2 ^ (m + 3) = w) ∧
        y / 8 % 2 ^ m = u ∧ y % 8 = v ∧ y / 2 ^ (m + 3) = w := by
    rcases h with rfl | rfl <;> norm_num at hu ⊢ <;> refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega
  have hm : ∀ z, z % 2 ^ m < 2 ^ m := fun z => Nat.mod_lt _ (by positivity)
  constructor
  · rintro rfl
    obtain ⟨_, b, c, d⟩ := parts _ _ (a / 2 ^ (m + 3)) (hm a) (Nat.mod_lt (a / 2 ^ m) (by norm_num))
    rw [b, c, d]
    rcases h with rfl | rfl <;> norm_num <;> omega
  · rintro rfl
    obtain ⟨⟨b, c, d⟩, _⟩ := parts _ _ (y / 2 ^ (m + 3)) (hm (y / 8)) (Nat.mod_lt y (by norm_num))
    rw [b, c, d]
    rcases h with rfl | rfl <;> norm_num <;> omega

section Moved
variable (T : Tabs) (Z : Statement) {bm : Finset ℕ} {s : ℕ} (hZ : Z.M = T.rm β bm s) {sel : ℕ}
  (hs : sel < 4) (x y : ℕ)
include hs

theorem place_mod : (4 * x + sel) % 4 = sel := by omega
theorem place_div : (4 * x + sel) / 4 = x := by omega

omit hs in
theorem moved_lo {ty c : ℕ} (h : ty < 10) (hc : y + 2 ^ 19 * (ty - 8) = c) : Top.moved Z ty sel x y =
    if y < 2 ^ 19 then if x % 16 + 16 * sel + 64 * (x / 16) < 2 ^ 20 ∧ c < 2 ^ 20 then
      slotTable E4 eachCirc (x % 16 + 16 * sel + 64 * (x / 16)) c else 0 else 0 := by
  subst hc; unfold Top.moved; exact if_pos h

omit hs in
include hZ in
theorem moved_hi {ty : ℕ} (h : ¬ ty < 10) : Top.moved Z ty sel x y =
    let r := x % 16 + 16 * sel + 64 * (x / 32)
    let cell := r / 16 + 2 ^ T.lc * (r % 16)
    let i := 16 * (cell % 2 ^ T.lc) + cell / 2 ^ T.lc
    let j := 32 * (T.mc + y % 2 ^ T.lmc) + y / 2 ^ T.lmc
    let c := y / 8 % 2 ^ T.lm + 2 ^ T.lm * (y % 8) + 2 ^ (T.lm + 3) * (y / 2 ^ (T.lm + 3))
    if x.testBit 4 then 0
    else if ty = 10 then if y < 2 ^ (T.lmc + 5) ∧ r < 2 ^ T.lc then
      if (T.cells (j / 32))[j % 32]? = some r then 1 else 0 else 0
    else if ty = 13 then if r < 2 ^ 11 ∧ y < 2 ^ 9 then if omegaAt r = some y then 1 else 0 else 0
    else if 2 ^ (T.lc + 4) ≤ r then 0
    else if ty = 11 then
      if cell < 2 ^ (T.lc + 4) ∧ c < 2 ^ (T.lm + Nat.clog 2 (2 ^ (T.lr - T.lm + 1) + 8)) then
        if T.beta (T.cell (i / 16)) (i % 16) = some c then 1 else 0 else 0
    else if cell < 2 ^ (T.lc + 4) ∧ y < 2 ^ (3 + T.le + 2 + 1) then
      if Tabs.alpha (T.cell (i / 16)) (i % 16) = some y then 1 else 0 else 0 := by
  obtain ⟨_, M, _, _, _⟩ := Z
  obtain rfl : M = T.rm β bm s := hZ
  unfold Top.moved; exact if_neg h

theorem enc_iff (a : ℕ) : 4 * (a % 16 + 32 * (a / 64)) + a / 16 % 4 = 4 * x + sel ↔
    ¬ x / 2 ^ 4 % 2 = 1 ∧ a = x % 16 + 16 * sel + 64 * (x / 32) := by
  have e : a = a % 16 + 16 * (a / 16 % 4) + 64 * (a / 64) := by omega
  have hu : a % 16 < 16 := by omega
  have hv : a / 16 % 4 < 4 := by omega
  generalize a % 16 = u at *
  generalize a / 16 % 4 = v at *
  generalize a / 64 = w at *
  subst e
  constructor
  · intro h
    obtain rfl : x = u + 32 * w := by omega
    obtain rfl : v = sel := by omega
    have : (u + 32 * w) / 32 = w ∧ (u + 32 * w) % 16 = u := by omega
    exact ⟨by omega, by rw [this.1, this.2]⟩
  · rintro ⟨h1, h2⟩
    have : x = x % 16 + 32 * (x / 32) := by omega
    have : x % 16 < 16 := by omega
    generalize x % 16 = u' at *
    generalize x / 32 = w' at *
    omega

theorem moved_8 : Top.moved Z 8 sel x y = if x < 2 ^ 18 then ones (want T 8 (4 * x + sel)) y else 0 := by
  rw [moved_lo Z x y (c := y) (by norm_num) (by omega)]
  simp only [want, place_mod hs, place_div hs, if_true]
  rw [ones_source (Nat.mod_lt _ (by norm_num))]
  generalize eachCirc = c
  by_cases hy : y < 2 ^ 19
  · simp only [if_pos hy, slotTable]
    exact if_congr (by omega) rfl rfl
  · simp only [if_neg hy, ite_self]

theorem moved_9 : Top.moved Z 9 sel x y = if x < 2 ^ 18 then ones (want T 9 (4 * x + sel)) y else 0 := by
  obtain ⟨z, hz⟩ : ∃ z, y + 2 ^ 19 * (9 - 8) = z := ⟨_, rfl⟩
  rw [moved_lo Z x y (by norm_num) hz]
  simp only [want, place_mod hs, place_div hs, if_true, Nat.reduceEqDiff, if_false, kcCirc]
  generalize eachCirc = c
  simp only [slotTable, if_neg (show ¬ z < 2 ^ 19 by omega), show z = 2 ^ 19 ↔ y = 0 by omega]
  generalize (exprAt _ _ _).konst.getLsbD _ = b
  by_cases hy : y = 0
  · subst hy
    rw [if_pos (by norm_num)]
    refine if_congr (by omega) ?_ rfl
    cases b <;> simp [ones]
  · cases b <;> simp [ones, hy, Ne.symm hy]

include hZ

theorem moved_13 : Top.moved Z 13 sel x y =
    if x < 2 ^ 18 then ones (want T 13 (4 * x + sel)) y else 0 := by
  rw [moved_hi T Z hZ x y (by norm_num)]
  simp only [want, place_mod hs, place_div hs, if_true, Nat.reduceEqDiff, if_false]
  by_cases hb : x.testBit 4
  · simp only [if_pos hb, ones, List.map_nil, List.sum_nil, ite_self]
  rw [if_neg hb, if_neg hb]
  generalize hr : x % 16 + 16 * sel + 64 * (x / 32) = r
  by_cases h : r < 2 ^ 11
  · rw [if_pos h, if_pos (show x < 2 ^ 18 by omega), ones_opt, ← ite_and]
    exact if_congr ⟨fun h => ⟨h.1.2, h.2⟩, fun g => ⟨⟨h, g.1⟩, g.2⟩⟩ rfl rfl
  · rw [if_neg h, if_neg fun (c : r < 2 ^ 11 ∧ _) => h c.1]
    simp only [ones, List.map_nil, List.sum_nil, ite_self]

theorem moved_10 (h1 : T.lmc + 5 ≤ 18) : Top.moved Z 10 sel x y =
    if y < 2 ^ 18 then ones (want T 10 (4 * y + 0)) (4 * x + sel) else 0 := by
  rw [moved_hi T Z hZ x y (by norm_num)]
  simp only [want, place_mod (show 0 < 4 by norm_num), place_div (show 0 < 4 by norm_num), if_true,
    Nat.reduceEqDiff, if_false, true_and]
  have p : 2 ^ (T.lmc + 5) ≤ 2 ^ 18 := Nat.pow_le_pow_right two_pos h1
  by_cases hy : y < 2 ^ (T.lmc + 5)
  · rw [if_pos (hy.trans_le p), if_pos hy]
    by_cases hb : x.testBit 4
    · rw [if_pos hb]
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
      refine (List.sum_eq_zero fun v hv => ?_).symm
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc
      exact if_neg fun c => ((enc_iff hs x a).1 c).1 hb
    · rw [if_neg hb]
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
      rw [ones_map _ _ _ (x % 16 + 16 * sel + 64 * (x / 32)) fun a => (enc_iff hs x a).trans (and_iff_right hb),
        ones_opt, ← ite_and]
      exact if_congr ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hy, h.1⟩, h.2⟩⟩ rfl rfl
  · rw [if_neg hy, if_neg fun (c : y < 2 ^ (T.lmc + 5) ∧ _) => hy c.1]
    simp only [ones, List.map_nil, List.sum_nil, ite_self]

theorem moved_cell (h2 : T.lc ≤ 15) (h3 : T.lm = 9 ∨ T.lm = 10) {ty : ℕ} (hty : ty = 11 ∨ ty = 12) :
    Top.moved Z ty sel x y = if x < 2 ^ 18 then ones (want T ty (4 * x + sel)) y else 0 := by
  have p : 2 ^ (T.lc + 4) ≤ 2 ^ 19 := Nat.pow_le_pow_right two_pos (by omega)
  rcases hty with rfl | rfl
  all_goals
    rw [moved_hi T Z hZ x y (by norm_num)]
    simp only [want, place_mod hs, place_div hs, if_true, Nat.reduceEqDiff, if_false]
    by_cases hb : x.testBit 4
    · simp only [if_pos hb, ones, List.map_nil, List.sum_nil, ite_self]
    rw [if_neg hb, if_neg hb]
    generalize hr : x % 16 + 16 * sel + 64 * (x / 32) = r
    by_cases h : 2 ^ (T.lc + 4) ≤ r
    · rw [if_pos h, if_pos (Or.inl h)]
      simp only [ones, List.map_nil, List.sum_nil, ite_self]
    rw [if_neg h, if_pos (show x < 2 ^ 18 by omega)]
    by_cases hc : 2 ^ (T.lc + 4) ≤ r / 16 + 2 ^ T.lc * (r % 16)
    · rw [if_pos (Or.inr hc), if_neg fun (c : _ < 2 ^ (T.lc + 4) ∧ _) => absurd hc (not_le.2 c.1)]
      simp only [ones, List.map_nil, List.sum_nil]
    rw [if_neg (not_or.2 ⟨h, hc⟩)]
  · rw [ones_map _ _ _ (y / 8 % 2 ^ T.lm + 2 ^ T.lm * (y % 8) + 2 ^ (T.lm + 3) * (y / 2 ^ (T.lm + 3)))
      (swap h3 y), ones_opt, ← ite_and]
    exact if_congr ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨not_le.1 hc, h.1⟩, h.2⟩⟩ rfl rfl
  · rw [ones_opt, ← ite_and]
    exact if_congr ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨not_le.1 hc, h.1⟩, h.2⟩⟩ rfl rfl

end Moved

theorem sizes : ∀ c ∈ pinnedClasses, let T := c.2
    T.lmc + 5 ≤ 18 ∧ 6 ≤ T.lc ∧ T.lc ≤ 15 ∧ (T.lm = 9 ∨ T.lm = 10) ∧
    3 ≤ Nat.clog 2 (2 ^ (T.lr - T.lm + 1) + 8) ∧ T.lm + Nat.clog 2 (2 ^ (T.lr - T.lm + 1) + 8) ≤ 19 ∧
    3 + T.le + 2 + 1 ≤ max 19 (c.1.n + 9) := by
  intro c hc
  simp only [pinnedClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide +kernel

theorem pick {α : Type} (g : ℕ → α) (d : α) {ty : ℕ} (h : 8 ≤ ty) (h' : ty ≤ 13) :
    ([8, 9, 10, 11, 12, 13].map g).getD (ty - 8) d = g ty := by
  interval_cases ty <;> rfl

theorem code_eq {bytes : List UInt8} {L : Terms} (er : Tie.read bytes = some L) {T : Tabs} {Z : Statement}
    {bm : Finset ℕ} {s : ℕ} (hZ : Z.M = T.rm β bm s) (s1 : T.lmc + 5 ≤ 18) (s3 : T.lc ≤ 15)
    (s4 : T.lm = 9 ∨ T.lm = 10) {ty : ℕ} (t1 : 8 ≤ ty) (t2 : ty ≤ 13) (co : codeOk L (wants T) ty = true)
    {sel : ℕ} (hs : sel < 4) (x y : ℕ) : ent emb (L.entries valQ ty) sel x y = Top.moved Z ty sel x y := by
  rw [codeOk, wants, pick _ _ t1 t2] at co
  by_cases e : ty = 10
  · rw [if_pos e] at co
    have h4 : ∀ e ∈ L.entries valQ ty, e.sel < 4 := fun e he => by
      obtain ⟨_, _, a, _⟩ := inside bytes L ty er ⟨e.sel, e.row, e.col, emb e.e⟩ (by
        rw [entries_map emb emb_mul valQ emb_valQ]; exact List.mem_map.2 ⟨e, he, rfl⟩)
      exact a
    rw [← ent_turn h4 hs, rows_are co (by norm_num), e, moved_10 T Z hZ hs _ _ s1]
  · rw [if_neg e] at co
    rw [rows_are co hs]
    obtain e | e | e | e : ty = 8 ∨ ty = 9 ∨ ty = 13 ∨ (ty = 11 ∨ ty = 12) := by omega
    · rw [e, moved_8 T Z hs]
    · rw [e, moved_9 T Z hs]
    · rw [e, moved_13 T Z hZ hs]
    · rw [moved_cell T Z hZ hs _ _ s3 s4 e]

theorem stack_sound : StackStmt := by
  intro c hc byte bytes h
  unfold test at h
  split at h
  swap
  · cases h
  rename_i ly each x L el ex er
  simp only [listOk, unusedOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hn, hmu⟩, hm⟩, ⟨⟨⟨hst, hcz⟩, h18⟩, codes⟩, ⟨k1, k2⟩, k3⟩ := h
  have mem : (byte, ly) ∈ lays := by
    obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.1 el
    simp [e]
  have hl := lays_pins.2 0 (mats L) []
  refine ⟨L, x, each, er, ex, hn, ?_, fun p hp hb => ?_⟩
  · rw [hl] at mem
    obtain ⟨p, hp, e⟩ := List.mem_map.1 mem
    exact ⟨p, hp, (Prod.mk.inj e).1⟩
  have m2 : (byte, layOf (p.sys 0 (mats L) [])) ∈ lays := by
    rw [hl]; exact List.mem_map.2 ⟨p, hp, by rw [hb]⟩
  obtain rfl : ly = layOf (p.sys 0 (mats L) []) :=
    (Prod.mk.inj (List.inj_on_of_nodup_map lays_pins.1 mem m2 rfl)).2
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sizes c hc
  have cz : x.cz = max 19 (c.1.n + 9) := by rw [All.Circuit.cz, hn]
  have ins : ∀ a ∈ keyOf L, a.ty < 16 ∧ a.sel < 4 ∧ a.x < 2 ^ p.M ∧ a.y < 2 ^ p.MU ∧
      ∃ e ∈ L.entries valQ a.ty, e.col = a.y := fun a ha => by
    obtain ⟨ty, ht, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨d, _, a, b, c, m1, m2⟩ := inside bytes L ty er e he
    rw [hst] at m1 m2
    refine ⟨List.mem_range.1 ht, a, b.trans_le (Nat.pow_le_pow_right two_pos m1),
      c.trans_le (Nat.pow_le_pow_right two_pos m2), ?_⟩
    rw [entries_map emb emb_mul valQ emb_valQ] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact ⟨e', he', rfl⟩
  refine ⟨hmu, hm, fun Z bm s hZ => ⟨?_, fun a ha => ?_, fun ty hty sel hs x' _ y _ => ?_⟩,
    ⟨k1, k2, fun a ha => ⟨(ins a ha).1, fun e => ?_⟩⟩, fun gm st P => key_stmt bytes L _ P er rfl hst
      ((by decide : ∀ q ∈ lays, q.2.lty = 4) _ m2)⟩
  · have d : Z.data.rb 1 = c.2.lmc + 5 ∧ Z.data.cb 1 = c.2.lc ∧ Z.data.rb 2 = c.2.lc + 4 ∧
        Z.data.rb 3 = c.2.lc + 4 ∧ Z.data.cb 2 = Z.M.lv1 ∧ Z.data.cb 3 = 3 + c.2.le + 2 + 1 ∧ Z.M.lm = c.2.lm ∧
        Z.M.lv1 = c.2.lm + Nat.clog 2 (2 ^ (c.2.lr - c.2.lm + 1) + 8) := by
      simp only [Statement.data, Matrix.cons_val, hZ]
      exact ⟨rfl, rfl, rfl, rfl, trivial, rfl, rfl, rfl⟩
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := d
    have e4 : Z.data.cb 4 = 9 ∧ Z.data.rb 4 = 11 := ⟨rfl, rfl⟩
    refine ⟨by omega, hcz, h18, by omega, by omega, by omega, by omega, fun k hk => ?_⟩
    obtain rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    all_goals constructor <;> omega
  · exact ⟨(ins a ha).1, (ins a ha).2.1, (ins a ha).2.2.1, (ins a ha).2.2.2.1⟩
  · obtain ⟨t1, t2⟩ := mem_Icc.1 hty
    rw [key_sum L (by omega)]
    exact code_eq er hZ s1 s3 s4 t1 t2
      (codes ty (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) hs _ _
  · obtain ⟨e', he', q⟩ := (ins a ha).2.2.2.2
    rw [e] at he'
    exact q ▸ k3 e' he'

end Aggregate.Iop.Fidelity.Stack

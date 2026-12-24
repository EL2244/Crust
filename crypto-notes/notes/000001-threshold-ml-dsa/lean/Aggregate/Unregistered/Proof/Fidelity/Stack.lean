import Aggregate.Circuit.Proof.Fidelity.Stack
import Aggregate.Unregistered.Proof.Fidelity.Tie
import Aggregate.Unregistered.Statement.Fidelity.Stack
open Aggregate.Iop.Inner.Any

open Finset

namespace Aggregate.Iop.Fidelity.Stack.Any

open Aggregate.Iop.Fields
open Aggregate.Iop.Fidelity.Tie (read mats Terms valQ ent inside entries_map layOf)
open Aggregate.Iop.Inner (exprAt)
open Aggregate.Iop.Inner.Any (pinnedClasses omegaAt wideTable tOf kOf)
open Aggregate.Iop.Inner.Any.Pin (Tabs)
open Aggregate.Circuit.Unregistered (sigCirc blockCirc)
open Aggregate.Circuit.Rounds.Circ (CCirc)

theorem ones_append (a b : List ℕ) (y : ℕ) : ones (a ++ b) y = ones a y + ones b y := by
  simp only [ones, List.map_append, List.sum_append]

theorem ones_of (c : CCirc) (ρ y : ℕ) : ones (onesOf c ρ) y = if y < 2 ^ 19 then tOf E4 c ρ y else 0 :=
  ones_source (Nat.mod_lt _ (by norm_num)) _ y

theorem ones_up (l : List ℕ) (y : ℕ) :
    ones (l.map (· + 2 ^ 19)) y = if 2 ^ 19 ≤ y then ones l (y - 2 ^ 19) else 0 := by
  split_ifs with h
  · exact ones_map _ _ _ _ fun a => by omega
  · refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc
    exact if_neg (by omega)

theorem ones_const (c : CCirc) (ρ z y : ℕ) : ones (constOf c ρ z) y = if z = y then kOf E4 c ρ else 0 := by
  unfold constOf kOf
  split_ifs <;> simp [ones, *]

section Moved
variable (T : Tabs) (Z : Digested) {s : ℕ} (hZ : Z.M = T.rm β s) {sel : ℕ} (hs : sel < 4) (x y : ℕ)
include hs

omit hs in
theorem moved_lo {ty c : ℕ} (h : ty < 10) (hc : y + 2 ^ 20 * (ty - 8) = c) : Top.Any.moved Z ty sel x y =
    if y < 2 ^ 20 then if x % 16 + 16 * sel + 64 * (x / 16) < 2 ^ 20 ∧ c < 2 ^ 21 then
      wideTable E4 (x % 16 + 16 * sel + 64 * (x / 16)) c else 0 else 0 := by
  subst hc; unfold Top.Any.moved; exact if_pos h

omit hs in
include hZ in
theorem moved_hi {ty : ℕ} (h : ¬ ty < 10) : Top.Any.moved Z ty sel x y =
    let r := x % 16 + 16 * sel + 64 * (x / 32)
    let cell := r / 16 + 2 ^ T.lc * (r % 16)
    let i := 16 * (cell % 2 ^ T.lc) + cell / 2 ^ T.lc
    let j := 32 * (T.mc + y % 2 ^ T.lmc) + y / 2 ^ T.lmc
    let c := y / 8 % 2 ^ T.lm + 2 ^ T.lm * (y % 8) + 2 ^ (T.lm + 3) * (y / 2 ^ (T.lm + 3))
    if x.testBit 4 then 0
    else if ty = 10 then if y < 2 ^ (T.lmc + 5) ∧ r < 2 ^ T.lc then
      if (T.cells (j / 32))[j % 32]? = some r then 1 else 0 else 0
    else if ty = 13 then if r < 2 ^ 12 ∧ y < 2 ^ 10 then if omegaAt r = some y then 1 else 0 else 0
    else if 2 ^ (T.lc + 4) ≤ r then 0
    else if ty = 11 then
      if cell < 2 ^ (T.lc + 4) ∧ c < 2 ^ (T.lm + Nat.clog 2 (2 ^ (T.lr - T.lm + 1) + 8)) then
        if T.beta (T.cell (i / 16)) (i % 16) = some c then 1 else 0 else 0
    else if cell < 2 ^ (T.lc + 4) ∧ y < 2 ^ (3 + T.le + 2 + 1) then
      if Tabs.alpha (T.cell (i / 16)) (i % 16) = some y then 1 else 0 else 0 := by
  obtain ⟨_, M, _, _⟩ := Z
  obtain rfl : M = T.rm β s := hZ
  unfold Top.Any.moved; exact if_neg h

theorem moved_8 : Top.Any.moved Z 8 sel x y = if x < 2 ^ 18 then ones (want T 8 (4 * x + sel)) y else 0 := by
  rw [moved_lo Z x y (c := y) (by norm_num) (by omega)]
  simp only [want, place_mod hs, place_div hs, if_true]
  rw [ones_append, ones_up, ones_of, ones_of, wideTable]
  generalize tOf E4 sigCirc _ _ = a
  generalize tOf E4 blockCirc _ _ = b
  split_ifs <;> first | rfl | omega | simp

theorem moved_9 : Top.Any.moved Z 9 sel x y = if x < 2 ^ 18 then ones (want T 9 (4 * x + sel)) y else 0 := by
  obtain ⟨z, hz⟩ : ∃ z, y + 2 ^ 20 * (9 - 8) = z := ⟨_, rfl⟩
  rw [moved_lo Z x y (by norm_num) hz]
  simp only [want, place_mod hs, place_div hs, if_true, Nat.reduceEqDiff, if_false]
  rw [ones_append, ones_const, ones_const, wideTable]
  generalize kOf E4 sigCirc _ = a
  generalize kOf E4 blockCirc _ = b
  generalize tOf E4 sigCirc _ _ = a'
  generalize tOf E4 blockCirc _ _ = b'
  split_ifs <;> first | rfl | omega | simp

include hZ

theorem moved_13 : Top.Any.moved Z 13 sel x y =
    if x < 2 ^ 18 then ones (want T 13 (4 * x + sel)) y else 0 := by
  rw [moved_hi T Z hZ x y (by norm_num)]
  simp only [want, place_mod hs, place_div hs, if_true, Nat.reduceEqDiff, if_false]
  by_cases hb : x.testBit 4
  · simp only [if_pos hb, ones, List.map_nil, List.sum_nil, ite_self]
  rw [if_neg hb, if_neg hb]
  generalize hr : x % 16 + 16 * sel + 64 * (x / 32) = r
  by_cases h : r < 2 ^ 12
  · rw [if_pos h, if_pos (show x < 2 ^ 18 by omega), ones_opt, ← ite_and]
    exact if_congr ⟨fun h => ⟨h.1.2, h.2⟩, fun g => ⟨⟨h, g.1⟩, g.2⟩⟩ rfl rfl
  · rw [if_neg h, if_neg fun (c : r < 2 ^ 12 ∧ _) => h c.1]
    simp only [ones, List.map_nil, List.sum_nil, ite_self]

theorem moved_10 (h1 : T.lmc + 5 ≤ 18) : Top.Any.moved Z 10 sel x y =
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
    Top.Any.moved Z ty sel x y = if x < 2 ^ 18 then ones (want T ty (4 * x + sel)) y else 0 := by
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
    3 + T.le + 2 + 1 ≤ if 8 < c.1.n then 21 else 20 := by
  intro c hc
  simp only [pinnedClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide +kernel

theorem code_eq {bytes : List UInt8} {L : Terms} (er : Tie.read bytes = some L) {T : Tabs} {Z : Digested}
    {s : ℕ} (hZ : Z.M = T.rm β s) (s1 : T.lmc + 5 ≤ 18) (s3 : T.lc ≤ 15)
    (s4 : T.lm = 9 ∨ T.lm = 10) {ty : ℕ} (t1 : 8 ≤ ty) (t2 : ty ≤ 13) (co : codeOk L (wants T) ty = true)
    {sel : ℕ} (hs : sel < 4) (x y : ℕ) : ent emb (L.entries valQ ty) sel x y = Top.Any.moved Z ty sel x y := by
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
  rename_i ly x L el ex er
  simp only [listOk, unusedOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hn, hmu⟩, hm⟩, ⟨⟨⟨hst, hcz⟩, h18⟩, codes⟩, ⟨k1, k2⟩, k3⟩ := h
  have mem : (byte, ly) ∈ Tie.Any.lays := by
    obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.1 el
    simp [e]
  have hl := Tie.Any.lays_pins.2 0 (mats L) []
  refine ⟨L, x, er, ex, hn, ?_, fun p hp hb => ?_⟩
  · rw [hl] at mem
    obtain ⟨p, hp, e⟩ := List.mem_map.1 mem
    exact ⟨p, hp, (Prod.mk.inj e).1⟩
  have m2 : (byte, layOf (p.sys 0 (mats L) [])) ∈ Tie.Any.lays := by
    rw [hl]; exact List.mem_map.2 ⟨p, hp, by rw [hb]⟩
  obtain rfl : ly = layOf (p.sys 0 (mats L) []) :=
    (Prod.mk.inj (List.inj_on_of_nodup_map Tie.Any.lays_pins.1 mem m2 rfl)).2
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sizes c hc
  have cz : x.cz = if 8 < c.1.n then 21 else 20 := by rw [All.Any.Circuit.cz, hn]
  have c20 : 20 ≤ x.cz := by rw [cz]; split_ifs <;> omega
  rw [← cz] at s7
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
  refine ⟨hmu, hm, fun Z s hZ => ⟨?_, fun a ha => ?_, fun ty hty sel hs x' _ y _ => ?_⟩,
    ⟨k1, k2, fun a ha => ⟨(ins a ha).1, fun e => ?_⟩⟩, fun gm st P => key_stmt bytes L _ P er rfl hst
      ((by decide : ∀ q ∈ Tie.Any.lays, q.2.lty = 4) _ m2)⟩
  · have d : Z.data.rb 1 = c.2.lmc + 5 ∧ Z.data.cb 1 = c.2.lc ∧ Z.data.rb 2 = c.2.lc + 4 ∧
        Z.data.rb 3 = c.2.lc + 4 ∧ Z.data.cb 2 = Z.M.lv1 ∧ Z.data.cb 3 = 3 + c.2.le + 2 + 1 ∧ Z.M.lm = c.2.lm ∧
        Z.M.lv1 = c.2.lm + Nat.clog 2 (2 ^ (c.2.lr - c.2.lm + 1) + 8) := by
      simp only [Digested.data, Matrix.cons_val, hZ]
      exact ⟨rfl, rfl, rfl, rfl, trivial, rfl, rfl, rfl⟩
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := d
    have e4 : Z.data.cb 4 = 10 ∧ Z.data.rb 4 = 12 := ⟨rfl, rfl⟩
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

end Aggregate.Iop.Fidelity.Stack.Any

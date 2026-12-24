import RobustTables.Proof.Rate.BeneathRead

/-! # On a sound end the counts lie under the sum of the gauge -/
noncomputable section
namespace RobustTables.Rate
namespace Values
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm
open MoulinCores (Chal bits)
open scoped ENNReal
variable {p : Profile} {H : Bytes → Out} {key : Key} {V : Vault p} {G : Toss × Listing p × ℕ → Plus} {C : Finset p.Party} {l : Listing p}

/-! ## One list -/
theorem pk_of (g : Ext V G) {i x y} (hy : V.shift l i = some y) :
    pk H key V G l i x = (firstRank (chalAt H key l x y)).map (chalAt H key l x y) := by
  rw [pk, g _ _ hy, firstAdmitted, firstRank, List.find?_map]; rfl
theorem refusals (g : Ext V G) {r : ℕ} (h : ∀ k < r, Refused H key V l k) :
    ∀ k < r, ∀ x ∈ l.positions[k]?, ∃ c, pk H key V G l (0 + k) x = some c ∧ ¬ V.Passes key x c := fun k hk x hx => by
  obtain ⟨x', y, j, ⟨a, b, c⟩, n⟩ := h k hk
  obtain rfl : x' = x := Option.some.inj (a.symm.trans hx)
  exact ⟨_, by rw [zero_add, pk_of g b, c]; rfl, n⟩
/-- The list ended with an event. -/
def Struck : Ending p → Bool | .event .. => true | _ => false
/-- The attempts that an event spends. -/
def lost (n : ℕ) (r : Ending p) : ℕ := if Struck r then n else 0
theorem spent_eq {e} {r : Ending p} (h : r.Sound C H key V l e) (n : ℕ) : r.spent n = r.tested n + r.skipped n + lost n r := by
  cases r with
  | stalled => exact h.elim
  | unpicked r i => simp only [Ending.spent, Ending.tested, Ending.skipped, lost, Struck]; simp; omega
  | _ => simp [Ending.spent, Ending.tested, Ending.skipped, lost, Struck]
theorem first_le (g : Ext V G) (hw : ∀ x, worth p key.2 x ≤ 1) {e i σ} (h : First H key V l e i σ) :
    ((min (i + 1) l.positions.length : ℕ) : ℝ≥0∞) + 1 ≤
      costs key V (l.positions.take (min (i + 1) l.positions.length)) + wv H key V G l l.positions 0 + (1 : ℕ) := by
  obtain ⟨a, x, y, j, ⟨b, c, d⟩, ps, -⟩ := h
  rw [min_eq_left (List.getElem?_eq_some_iff.1 b).1, Nat.cast_succ, Nat.cast_one]
  exact add_le_add_left (after_pass hw b (by rw [zero_add, pk_of g c, d]; rfl) ps (refusals g a)) _
theorem one_list (g : Ext V G) (hw : ∀ x, worth p key.2 x ≤ 1) {e} {r : Ending p} (h : r.Sound C H key V l e) : let n := l.positions.length
    (r.tested n : ℝ≥0∞) + 1 ≤ costs key V (l.positions.take (r.spent n)) + wv H key V G l l.positions 0 + (r.passed n : ℕ) := by
  intro n
  have all {r : ℕ} (hr : r ≤ n) (h : ∀ k < r, Refused H key V l k) :
      (r : ℝ≥0∞) + 1 ≤ costs key V (l.positions.take n) + wv H key V G l l.positions 0 + (0 : ℕ) := by
    rw [List.take_length, Nat.cast_zero, add_zero]; exact after_refusals hw hr (refusals g h)
  cases r with
  | signed i m σ => obtain ⟨-, σ', h⟩ := h; exact first_le g hw h
  | missed i m => obtain ⟨σ', h, -⟩ := h; exact first_le g hw h
  | refused => exact all le_rfl h
  | unpicked r i => exact all (min_le_right r n) fun k hk => h.1 k (hk.trans_le (min_le_left ..))
  | stalled => exact h.elim
  | event x m => exact all (Nat.zero_le n) nofun
theorem one_gap (g : Ext V G) {e} {r : Ending p} (h : r.Sound C H key V l e) (n : ℕ) : (r.blank n : ℝ≥0∞) ≤ gv H key V G l l.positions 0 := by
  cases r with
  | unpicked r i =>
    obtain ⟨-, -, x, hx, y, hy, no⟩ := h
    rw [gap_one hx (by rw [zero_add, pk_of g hy, no]; rfl)]; exact Nat.cast_one.le
  | _ => exact Nat.cast_zero.le.trans zero_le
theorem struck_none {r : Ending p} (h : Struck r) (n : ℕ) : r.tested n = 0 ∧ r.blank n = 0 := by cases r <;> first | exact ⟨rfl, rfl⟩ | cases h

/-! ## All lists -/
variable {Q β n₁ : ℕ} {B : Books p} {K : Book p}
theorem cast_count (c : ℕ → Ending p → ℕ) : (B.count c : ℝ≥0∞) = (B.lists.map fun y => (c y.1.positions.length y.2.2 : ℝ≥0∞)).sum := by
  rw [Books.count, Nat.cast_list_sum, List.map_map]; rfl
theorem length_taken {y : Listing p × (Name → Vec 5 Fq) × Ending p} : (taken y).length = y.2.2.spent y.1.positions.length := by
  rw [taken, List.length_map, List.length_take, min_eq_left]
  cases y.2.2 <;> first | exact min_le_right .. | exact le_rfl
theorem length_given (t : Tidy Q β n₁ B) : B.given.length = B.count Ending.spent + B.attempts.length := by
  have := t.split.length_eq
  rwa [List.length_map, List.length_append, List.length_map, List.length_flatMap, funext fun y => length_taken (y := y)] at this
theorem lists_le (t : Tidy Q β n₁ B) : B.lists.length ≤ Q := by
  have : (B.lists.map fun _ => 1).sum ≤ B.count Ending.spent := List.sum_le_sum fun y hy => by
    have := (t.sizes y hy).1
    cases y.2.2 <;> simp only [Ending.spent] <;> omega
  have a := length_given t; have b := t.cap
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
  omega
theorem lost_le (t : Tidy Q β n₁ B) : B.count lost ≤ n₁ * struck B := by
  have (L : List (Listing p × (Name → Vec 5 Fq) × Ending p)) (h : ∀ y ∈ L, y.1.positions.length ≤ n₁) :
      (L.map fun y => lost y.1.positions.length y.2.2).sum ≤ n₁ * L.countP fun y => Struck y.2.2 := by
    induction L with
    | nil => exact Nat.zero_le _
    | cons y L ih =>
      have a := ih fun z hz => h z (List.mem_cons_of_mem _ hz); have b := h y List.mem_cons_self
      rw [List.map_cons, List.sum_cons, List.countP_cons, mul_add, lost]
      split_ifs <;> omega
  exact this _ fun y hy => (t.sizes y hy).2.1.trans (min_le_left ..)
/-- The committed attempts and the complete lists as finite sets. -/
theorem finite (t : Tidy Q β n₁ B) (d : Ledger C Q β B K) : ∃ (S : Finset Name) (L : Finset (Listing p)), K.committed = S ∧ complete C K.called = L ∧
    #S ≤ Q ∧ #L ≤ B.lists.length ∧ #S ≤ B.given.length + β * failed B ∧
    ∀ f : Listing p → ℝ≥0∞, ∑ l ∈ L, f l = (B.lists.map fun y => if y.1 ∈ L then f y.1 else 0).sum := by
  obtain ⟨D, hD, sub⟩ := d.dropped
  have s₁ : K.committed ⊆ ↑((B.given.map (·.attempt)).toFinset ∪ D) := fun a ha =>
    mem_coe.2 (mem_union.2 ((sub a ha).imp_left List.mem_toFinset.2))
  have s₂ : complete C K.called ⊆ ↑(B.lists.map (·.1)).toFinset := fun l hl => mem_coe.2 (List.mem_toFinset.2 (d.lists l hl))
  obtain ⟨S, hS⟩ := (Finset.finite_toSet _).subset s₁ |>.exists_finset_coe
  obtain ⟨L, hL⟩ := (Finset.finite_toSet _).subset s₂ |>.exists_finset_coe
  rw [← hS, coe_subset] at s₁; rw [← hL, coe_subset] at s₂
  have nd : (B.lists.map (·.1)).Nodup := List.Nodup.of_map (·.coin) (by rw [List.map_map]; exact t.coins)
  refine ⟨S, L, hS.symm, hL.symm, by simpa [← hS] using d.cap, (card_le_card s₂).trans ((List.toFinset_card_le _).trans (List.length_map _).le),
    (card_le_card s₁).trans ((card_union_le ..).trans (add_le_add ((List.toFinset_card_le _).trans (List.length_map _).le) hD)), fun f => ?_⟩
  rw [← inter_eq_right.2 s₂, ← sum_ite_mem, List.sum_toFinset _ nd, List.map_map, inter_eq_right.2 s₂]; rfl
theorem costs_le (t : Tidy Q β n₁ B) (d : Ledger C Q β B K) {S : Finset Name} (hS : K.committed = S) :
    (B.lists.map fun y => costs key V (y.1.positions.take (y.2.2.spent y.1.positions.length))).sum ≤ ∑ a ∈ S, (1 - worth p key.2 (V.nonces a).x) := by
  have nd : (B.lists.flatMap taken).Nodup := (t.split.nodup_iff.1 t.nodup).of_append_left
  have sub : (B.lists.flatMap taken).toFinset ⊆ S := fun a ha => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (t.split.mem_iff.2 (List.mem_append_left _ (List.mem_toFinset.1 ha)))
    exact mem_coe.1 (hS ▸ d.given y hy)
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset sub)
  rw [List.sum_toFinset _ nd]
  induction B.lists with
  | nil => rfl
  | cons y L ih => rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih, taken, List.map_map]; rfl
variable (t : Tidy Q β n₁ B) (d : Ledger C Q β B K) (s : ∀ y ∈ B.lists, y.2.2.Sound C H key V y.1 y.2.1)
include t d s
/-- The sum of the gauge for the rate, against the counts. -/
theorem core (hw : ∀ x, worth p key.2 x ≤ 1) {N u} (h : u ∈ (rateGauge p key N).values C Q H K V) :
    B.count Ending.tested + ENNReal.ofReal 1.44 * Q ≤
      u + B.count Ending.passed + ENNReal.ofReal 0.44 * (B.count Ending.spent + B.attempts.length + β * failed B : ℕ) := by
  obtain ⟨S, L, hS, hL, c₁, c₂, c₃, sum⟩ := finite t d
  have c₂ := c₂.trans (lists_le t)
  obtain ⟨G, g, h⟩ := of_reads h
  rw [hS, hL] at h
  have e := mem_total c₁ c₂ (f := fun l => wv H key V G l l.positions 0) (fun l t ht => mem_walk (mem_onList ht)) h
  have lists : (B.count Ending.tested : ℝ≥0∞) + #L ≤ ∑ a ∈ S, (1 - worth p key.2 (V.nonces a).x) + ∑ l ∈ L, wv H key V G l l.positions 0 + B.count Ending.passed := by
    have card : (#L : ℝ≥0∞) = ∑ _l ∈ L, 1 := by simp
    refine le_trans ?_ (add_le_add_left (add_le_add_left (costs_le t d hS) _) _)
    rw [card, sum, sum, cast_count, cast_count, ← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]
    refine List.sum_le_sum fun y hy => ?_
    split_ifs with m
    · exact one_list g hw (s y hy)
    · have : Struck y.2.2 := by_contra fun n => m (mem_coe.1 (hL ▸ d.complete y hy fun a b c => n (by rw [c]; rfl)))
      rw [(struck_none this _).1, Nat.cast_zero, add_zero]; exact zero_le
  rw [length_given t] at c₃
  have split : ENNReal.ofReal 1.44 = ENNReal.ofReal 0.44 + 1 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have q₁ : (Q : ℝ≥0∞) = (Q - #S : ℕ) + (#S : ℕ) := by rw [← Nat.cast_add, Nat.sub_add_cancel c₁]
  have q₂ : (Q : ℝ≥0∞) = (Q - #L : ℕ) + (#L : ℕ) := by rw [← Nat.cast_add, Nat.sub_add_cancel c₂]
  calc _ = (B.count Ending.tested + (#L : ℕ)) + ENNReal.ofReal 0.44 * (Q - #S : ℕ) + 1 * ((Q - #L : ℕ) : ℝ≥0∞) + ENNReal.ofReal 0.44 * (#S : ℕ) := by
        rw [split, add_mul, one_mul, one_mul]; nth_rw 1 [q₁]; nth_rw 1 [q₂]; ring
    _ ≤ (∑ a ∈ S, (1 - worth p key.2 (V.nonces a).x) + ∑ l ∈ L, wv H key V G l l.positions 0 + B.count Ending.passed) + ENNReal.ofReal 0.44 * (Q - #S : ℕ) +
        (1 + stale N) * ((Q - #L : ℕ) : ℝ≥0∞) + ENNReal.ofReal 0.44 * (B.count Ending.spent + B.attempts.length + β * failed B : ℕ) := by
        gcongr; exact le_self_add
    _ = _ := by rw [e]; simp only [rateGauge]; ring
omit t d in
theorem count_spent : B.count Ending.spent = B.count Ending.tested + B.count Ending.skipped + B.count lost := by
  simp only [Books.count, ← List.sum_map_add]
  exact congrArg _ (List.map_congr_left fun y hy => spent_eq (s y hy) _)
theorem blanks {N u} (h : u ∈ (blankGauge p key n₁ N).values C Q H K V) {b : ℝ≥0∞} (hb : b ≤ (blankGauge p key n₁ N).b) :
    B.count Ending.blank + b * Q ≤ u + b * B.lists.length := by
  obtain ⟨S, L, hS, hL, c₁, c₂, -, sum⟩ := finite t d
  have c₃ := c₂.trans (lists_le t)
  obtain ⟨G, g, h⟩ := of_reads h
  rw [hS, hL] at h
  have e := mem_total c₁ c₃ (f := fun l => if l.positions.length ≤ n₁ then gv H key V G l l.positions 0 else 0) (fun l t ht => by
    simp only [blankGauge] at ht
    split_ifs at ht ⊢
    exacts [mem_gap (mem_onList ht), mem_fixed_pure.1 ht]) h
  have lists : (B.count Ending.blank : ℝ≥0∞) ≤ ∑ l ∈ L, if l.positions.length ≤ n₁ then gv H key V G l l.positions 0 else 0 := by
    rw [sum, cast_count]
    refine List.sum_le_sum fun y hy => ?_
    rw [if_pos ((t.sizes y hy).2.1.trans (min_le_left ..))]
    split_ifs with m
    · exact one_gap g (s y hy) _
    · have : Struck y.2.2 := by_contra fun n => m (mem_coe.1 (hL ▸ d.complete y hy fun a b c => n (by rw [c]; rfl)))
      rw [(struck_none this _).2, Nat.cast_zero]
  have q₂ : (Q : ℝ≥0∞) = (Q - #L : ℕ) + (#L : ℕ) := by rw [← Nat.cast_add, Nat.sub_add_cancel c₃]
  calc _ = B.count Ending.blank + b * (Q - #L : ℕ) + b * (#L : ℕ) := by nth_rw 1 [q₂]; ring
    _ ≤ (∑ l ∈ L, if l.positions.length ≤ n₁ then gv H key V G l l.positions 0 else 0) + (blankGauge p key n₁ N).b * (Q - #L : ℕ) + b * B.lists.length := by gcongr
    _ ≤ _ := by rw [e]; gcongr; exact le_add_self
end Values
open Values Common Finset Firm
open scoped ENNReal

theorem beneath : Beneath := fun p C Q β n₁ N H key B K V t d s ev => by
  refine ⟨fun hw u hu => ?_, fun u hu => blanks t d s hu le_self_add⟩
  have c := core t d s hw hu
  have sp := count_spent s
  have lo := lost_le t
  rw [t.events] at ev
  have one : ENNReal.ofReal 0.56 + ENNReal.ofReal 0.44 = 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have fin (n : ℕ) : ENNReal.ofReal 0.44 * n ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top n)
  have whole (n : ℕ) : ENNReal.ofReal 0.56 * n + ENNReal.ofReal 1.44 * Q + ENNReal.ofReal 0.44 * n = n + ENNReal.ofReal 1.44 * Q := by
    rw [add_right_comm, ← add_mul, one, one_mul]
  constructor
  · have most : B.count lost + β * failed B ≤ p.f * max β n₁ := by
      have a := Nat.mul_le_mul_right (struck B) (le_max_right β n₁); have b := Nat.mul_le_mul_right (failed B) (le_max_left β n₁)
      have := Nat.mul_le_mul_left (max β n₁) ev
      rw [mul_add] at this; rw [mul_comm p.f]; omega
    refine ENNReal.le_of_add_le_add_right (fin (B.count Ending.tested)) ((whole _).le.trans (c.trans ?_))
    have : B.count Ending.spent + B.attempts.length + β * failed B ≤ p.f * max β n₁ + B.attempts.length + B.count Ending.skipped + B.count Ending.tested := by omega
    refine (add_le_add_right (mul_le_mul_right (Nat.cast_le.2 this) _) _).trans (le_of_eq ?_)
    push_cast; ring
  · have most : (B.count lost : ℝ≥0∞) + ENNReal.ofReal 0.44 * (β * failed B : ℕ) ≤ .ofReal (p.f * max (0.44 * β : ℝ) n₁) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have a : (B.count lost : ℝ) ≤ n₁ * struck B := by exact_mod_cast lo
      have b : (failed B : ℝ) + struck B ≤ p.f := by exact_mod_cast ev
      have m₁ := le_max_left (0.44 * β : ℝ) n₁; have m₂ := le_max_right (0.44 * β : ℝ) n₁
      have z : (0 : ℝ) ≤ max (0.44 * β : ℝ) n₁ := le_trans (Nat.cast_nonneg _) m₂
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right m₁ (Nat.cast_nonneg (α := ℝ) (failed B)), mul_le_mul_of_nonneg_right m₂ (Nat.cast_nonneg (α := ℝ) (struck B)),
        mul_le_mul_of_nonneg_right b z]
    refine ENNReal.le_of_add_le_add_right (fin (B.count Ending.spent)) ((whole _).le.trans ?_)
    calc _ = B.count Ending.tested + ENNReal.ofReal 1.44 * Q + (B.count Ending.skipped + B.count lost) := by rw [sp]; push_cast; ring
      _ ≤ _ := add_le_add_left c _
      _ = u + (B.count Ending.passed + ENNReal.ofReal 0.44 * B.attempts.length + (B.count lost + ENNReal.ofReal 0.44 * (β * failed B : ℕ)) +
          B.count Ending.skipped) + ENNReal.ofReal 0.44 * B.count Ending.spent := by push_cast; ring
      _ ≤ _ := by gcongr

end RobustTables.Rate

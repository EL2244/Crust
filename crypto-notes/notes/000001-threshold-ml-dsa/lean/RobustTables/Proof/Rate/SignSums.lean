import RobustTables.Proof.Rate.PlanSigns
import RobustTables.Proof.Rate.Beneath
import RobustTables.Proof.Rate.Worth

/-! # On a sound end the counts lie under the sum of the second gauge -/
noncomputable section
namespace RobustTables.Rate
namespace SignSums
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm Values
open MoulinCores (Chal bits)
open scoped ENNReal
variable {p : Profile} {H : Bytes → Out} {key : Key} {V : Vault p} {G : Toss × Listing p × ℕ → Plus} {C : Finset p.Party} {l : Listing p}

theorem worth_le (x : Pair) : worth' p key x ≤ 1 := mean_le_one _ fun _ => mul_le_one' (Worth.gain_le ..) (ind_le_one _)
theorem rate_le : rate key ≤ 1 := ENNReal.ofReal_le_one.2 (by have : 0 ≤ lowMiss key := ENNReal.toReal_nonneg; linarith)

/-! ## The walk -/
variable (H key V G l) in
def wv : List Position → ℕ → ℝ≥0∞
  | [], _ => 1
  | x :: rest, i => (pk H key V G l i x).elim 1 fun c =>
      if V.Passes key x c then worth' p key (V.nonces x.attempt).x + ind (¬ NearLow key (V.nonces x.attempt).x c)
      else worth' p key (V.nonces x.attempt).x + wv rest (i + 1)
theorem mem_walk {xs i t} (h : t ∈ (fixed (ev H V G) (walk' key l (V.coins l.coin) (mu H key l) xs i)).support) : t = wv H key V G l xs i := by
  induction xs generalizing i t with
  | nil => exact mem_fixed_pure.1 h
  | cons x rest ih =>
    rw [walk'] at h
    obtain ⟨n, hn, h⟩ := mem_fixed_bind.1 h
    obtain rfl : n = V.nonces x.attempt := mem_see.1 hn
    obtain ⟨c, hc, h⟩ := mem_fixed_bind.1 h
    rw [wv, ← mem_pick hc]
    cases c with
    | none => exact mem_fixed_pure.1 h
    | some c =>
      simp only [Option.elim] at h ⊢
      obtain ⟨φ, hφ, h⟩ := mem_fixed_bind.1 h
      obtain rfl : φ = V.kits x.kit := mem_see.1 hφ
      by_cases e : V.Passes key x c
      · rw [if_pos e]; erw [if_pos e] at h; exact mem_fixed_pure.1 h
      · rw [if_neg e]; erw [if_neg e] at h
        obtain ⟨u, hu, rfl⟩ := mem_fixed_map.1 h
        rw [ih hu]
/-- The costs of the attempts at some positions. -/
def costs (key : Key) (V : Vault p) (xs : List Position) : ℝ≥0∞ := (xs.map fun x => 1 - worth' p key (V.nonces x.attempt).x).sum
theorem after_refusals {xs : List Position} {i r : ℕ} (hr : r ≤ xs.length)
    (h : ∀ k < r, ∀ x ∈ xs[k]?, ∃ c, pk H key V G l (i + k) x = some c ∧ ¬ V.Passes key x c) : (r : ℝ≥0∞) + 1 ≤ costs key V xs + wv H key V G l xs i := by
  induction xs generalizing i r with
  | nil => obtain rfl : r = 0 := by simpa using hr
           simp [costs, wv]
  | cons x rest ih =>
    have one := tsub_add_cancel_of_le (worth_le (p := p) (key := key) (V.nonces x.attempt).x)
    simp only [costs, List.map_cons, List.sum_cons, wv]
    cases r with
    | zero =>
      rw [Nat.cast_zero, zero_add]
      cases pk H key V G l i x with
      | none => exact le_add_self
      | some c =>
        simp only [Option.elim]
        split_ifs <;> (rw [add_add_add_comm, one]; exact le_self_add)
    | succ r =>
      obtain ⟨c, e, n⟩ := h 0 (Nat.succ_pos _) x rfl
      rw [add_zero] at e
      have := ih (i := i + 1) (r := r) (by simpa using hr) fun k hk y hy => by
        simpa only [add_assoc, add_comm 1 k] using h (k + 1) (Nat.succ_lt_succ hk) y hy
      simp only [e, Option.elim, if_neg n]
      rw [add_add_add_comm, one, Nat.cast_succ, add_comm _ (1 : ℝ≥0∞)]
      exact add_le_add_right this _
theorem after_pass {xs : List Position} {i r : ℕ} {x c} (hx : xs[r]? = some x) (hc : pk H key V G l (i + r) x = some c) (hp : V.Passes key x c)
    (h : ∀ k < r, ∀ x ∈ xs[k]?, ∃ c, pk H key V G l (i + k) x = some c ∧ ¬ V.Passes key x c) :
    (r : ℝ≥0∞) + 1 + ind (¬ NearLow key (V.nonces x.attempt).x c) ≤ costs key V (xs.take (r + 1)) + wv H key V G l xs i := by
  induction xs generalizing i r with
  | nil => cases hx
  | cons y rest ih =>
    have one := tsub_add_cancel_of_le (worth_le (p := p) (key := key) (V.nonces y.attempt).x)
    simp only [costs, List.take_succ_cons, List.map_cons, List.sum_cons, wv]
    cases r with
    | zero =>
      cases hx
      rw [add_zero] at hc
      simp only [hc, Option.elim, if_pos hp, List.take_zero, List.map_nil, List.sum_nil, add_zero, ← add_assoc, one, Nat.cast_zero, zero_add, le_refl]
    | succ r =>
      obtain ⟨d, e, n⟩ := h 0 (Nat.succ_pos _) y rfl
      rw [add_zero] at e
      have := ih (i := i + 1) (r := r) hx (by simpa only [add_assoc, add_comm 1 r] using hc) fun k hk y hy => by
        simpa only [add_assoc, add_comm 1 k] using h (k + 1) (Nat.succ_lt_succ hk) y hy
      simp only [e, Option.elim, if_neg n]
      rw [add_add_add_comm, one, Nat.cast_succ]
      exact le_of_eq_of_le (by ring) (add_le_add_right this 1)

/-! ## One list -/
variable (H key V) in
/-- The list passed with no event, near the nonce. -/
def Near (y : Listing p × (Name → Vec 5 Fq) × Ending p) : Prop := ∃ i,
  ((∃ k σ, y.2.2 = .signed i k σ) ∨ ∃ k, y.2.2 = .missed i k) ∧ ∃ x z j, Picked H key V y.1 i x z j ∧ NearLow key (V.nonces x.attempt).x (chalAt H key y.1 x z j)
theorem cast_near (B : Books p) : (nearPassed H key V B : ℝ≥0∞) = (B.lists.map fun y => ind (Near H key V y)).sum := by
  rw [nearPassed]
  induction B.lists with
  | nil => simp
  | cons y L ih =>
    rw [List.countP_cons, Nat.cast_add, ih, List.map_cons, List.sum_cons, add_comm]
    congr 1
    by_cases e : Near H key V y
    · rw [ind_pos e]; unfold Near at e; rw [if_pos (decide_eq_true e), Nat.cast_one]
    · rw [ind_neg e]; unfold Near at e; rw [if_neg fun d => e (of_decide_eq_true d), Nat.cast_zero]
theorem first_le (g : Ext V G) {e i σ} {r : Ending p} (h : First H key V l e i σ) (hr : (∃ k σ, r = .signed i k σ) ∨ ∃ k, r = .missed i k) :
    ((min (i + 1) l.positions.length : ℕ) : ℝ≥0∞) + 1 ≤
      costs key V (l.positions.take (min (i + 1) l.positions.length)) + wv H key V G l l.positions 0 + ind (Near H key V (l, e, r)) := by
  obtain ⟨a, x, y, j, ⟨b, c, d⟩, ps, -⟩ := h
  rw [min_eq_left (List.getElem?_eq_some_iff.1 b).1, Nat.cast_succ]
  have := after_pass b (by rw [zero_add, pk_of g c, d]; rfl) ps (refusals g a)
  by_cases n : NearLow key (V.nonces x.attempt).x (chalAt H key l x y j)
  · rw [ind_pos (show Near H key V (l, e, r) from ⟨i, hr, x, y, j, ⟨b, c, d⟩, n⟩)]
    exact add_le_add_left (le_self_add.trans this) _
  · rw [ind_pos n] at this
    exact this.trans le_self_add
theorem one_list (g : Ext V G) {e} {r : Ending p} (h : r.Sound C H key V l e) : let n := l.positions.length
    (r.tested n : ℝ≥0∞) + 1 ≤ costs key V (l.positions.take (r.spent n)) + wv H key V G l l.positions 0 + ind (Near H key V (l, e, r)) := by
  intro n
  have all {k : ℕ} (hr : k ≤ n) (h : ∀ i < k, Refused H key V l i) (u : ℝ≥0∞) :
      (k : ℝ≥0∞) + 1 ≤ costs key V (l.positions.take n) + wv H key V G l l.positions 0 + u := by
    rw [List.take_length]; exact (after_refusals hr (refusals g h)).trans le_self_add
  cases r with
  | signed i m σ => obtain ⟨-, σ', h⟩ := h; exact first_le g h (.inl ⟨_, _, rfl⟩)
  | missed i m => obtain ⟨σ', h, -⟩ := h; exact first_le g h (.inr ⟨_, rfl⟩)
  | refused => exact all le_rfl h _
  | unpicked r i => exact all (min_le_right r n) (fun k hk => h.1 k (hk.trans_le (min_le_left ..))) _
  | stalled => exact h.elim
  | event x m => exact all (Nat.zero_le n) nofun _

/-! ## All lists -/
variable {Q β n₁ : ℕ} {B : Books p} {K : Book p}
theorem costs_le (t : Tidy Q β n₁ B) (d : Ledger C Q β B K) {S : Finset Name} (hS : K.committed = S) :
    (B.lists.map fun y => costs key V (y.1.positions.take (y.2.2.spent y.1.positions.length))).sum ≤ ∑ a ∈ S, (1 - worth' p key (V.nonces a).x) := by
  have nd : (B.lists.flatMap taken).Nodup := (t.split.nodup_iff.1 t.nodup).of_append_left
  have sub : (B.lists.flatMap taken).toFinset ⊆ S := fun a ha => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (t.split.mem_iff.2 (List.mem_append_left _ (List.mem_toFinset.1 ha)))
    exact mem_coe.1 (hS ▸ d.given y hy)
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset sub)
  rw [List.sum_toFinset _ nd]
  induction B.lists with
  | nil => rfl
  | cons y L ih => rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih, taken, List.map_map]; rfl
/-- The sum of the gauge against the counts. -/
theorem core (t : Tidy Q β n₁ B) (d : Ledger C Q β B K) (s : ∀ y ∈ B.lists, y.2.2.Sound C H key V y.1 y.2.1) {N u}
    (h : u ∈ (signGauge p key N).values C Q H K V) : B.count Ending.tested + (1 - rate key + 1) * Q ≤
      u + nearPassed H key V B + (1 - rate key) * (B.count Ending.spent + B.attempts.length + β * failed B : ℕ) := by
  obtain ⟨S, L, hS, hL, c₁, c₂, c₃, sum⟩ := Values.finite t d
  have c₂ := c₂.trans (lists_le t)
  obtain ⟨G, g, h⟩ := of_reads h
  rw [hS, hL] at h
  have e := mem_total c₁ c₂ (f := fun l => wv H key V G l l.positions 0) (fun l t ht => mem_walk (mem_onList ht)) h
  have lists : (B.count Ending.tested : ℝ≥0∞) + #L ≤ ∑ a ∈ S, (1 - worth' p key (V.nonces a).x) + ∑ l ∈ L, wv H key V G l l.positions 0 + nearPassed H key V B := by
    have card : (#L : ℝ≥0∞) = ∑ _l ∈ L, 1 := by simp
    refine le_trans ?_ (add_le_add_left (add_le_add_left (costs_le t d hS) _) _)
    rw [card, sum, sum, cast_count, cast_near, ← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]
    refine List.sum_le_sum fun y hy => ?_
    split_ifs with m
    · exact one_list g (s y hy)
    · have : Struck y.2.2 := by_contra fun n => m (mem_coe.1 (hL ▸ d.complete y hy fun a b c => n (by rw [c]; rfl)))
      rw [(struck_none this _).1, Nat.cast_zero, add_zero]; exact zero_le
  rw [length_given t] at c₃
  have q₁ : (Q : ℝ≥0∞) = (Q - #S : ℕ) + (#S : ℕ) := by rw [← Nat.cast_add, Nat.sub_add_cancel c₁]
  have q₂ : (Q : ℝ≥0∞) = (Q - #L : ℕ) + (#L : ℕ) := by rw [← Nat.cast_add, Nat.sub_add_cancel c₂]
  simp only [signGauge] at e
  generalize 1 - rate key = a at e ⊢
  calc _ = (B.count Ending.tested + (#L : ℕ)) + a * (Q - #S : ℕ) + 1 * ((Q - #L : ℕ) : ℝ≥0∞) + a * (#S : ℕ) := by
        rw [add_mul, one_mul, one_mul]; nth_rw 1 [q₁]; nth_rw 1 [q₂]; ring
    _ ≤ (∑ a ∈ S, (1 - worth' p key (V.nonces a).x) + ∑ l ∈ L, wv H key V G l l.positions 0 + nearPassed H key V B) + a * (Q - #S : ℕ) +
        (1 + stale N) * ((Q - #L : ℕ) : ℝ≥0∞) + a * (B.count Ending.spent + B.attempts.length + β * failed B : ℕ) := by
        gcongr; exact le_self_add
    _ = _ := by rw [e]; ring
end SignSums
open SignSums Values Common Finset Firm
open scoped ENNReal

theorem beneathSigns : BeneathSigns := fun p C Q β n₁ N H key B K V t d s ev u hu => by
  intro r
  have c := SignSums.core t d s hu
  have sp := count_spent s
  have lo := lost_le t
  rw [t.events] at ev
  have one : r + (1 - r) = 1 := add_tsub_cancel_of_le rate_le
  have top : 1 - r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  change _ + (1 - r + 1) * _ ≤ _ + (1 - r) * _ at c
  generalize 1 - r = a at c one top ⊢
  have fin (n : ℕ) : a * n ≠ ⊤ := ENNReal.mul_ne_top top (ENNReal.natCast_ne_top n)
  have whole (n : ℕ) : r * n + (a + 1) * Q + a * n = n + (a + 1) * Q := by rw [add_right_comm, ← add_mul, one, one_mul]
  constructor
  · have most : B.count lost + β * failed B ≤ p.f * max β n₁ := by
      have a := Nat.mul_le_mul_right (struck B) (le_max_right β n₁); have b := Nat.mul_le_mul_right (failed B) (le_max_left β n₁)
      have := Nat.mul_le_mul_left (max β n₁) ev
      rw [mul_add] at this; rw [mul_comm p.f]; omega
    refine ENNReal.le_of_add_le_add_right (fin (B.count Ending.tested)) ((whole _).le.trans (c.trans ?_))
    have : B.count Ending.spent + B.attempts.length + β * failed B ≤ p.f * max β n₁ + B.attempts.length + B.count Ending.skipped + B.count Ending.tested := by omega
    refine (add_le_add_right (mul_le_mul_right (Nat.cast_le.2 this) _) _).trans (le_of_eq ?_)
    push_cast; ring
  · have most : (B.count lost : ℝ≥0∞) + a * (β * failed B : ℕ) ≤ p.f * max (a * β) n₁ := by
      have x : (B.count lost : ℝ≥0∞) ≤ n₁ * struck B := by exact_mod_cast lo
      have y : (failed B : ℝ≥0∞) + struck B ≤ p.f := by exact_mod_cast ev
      calc _ ≤ max (a * β) n₁ * struck B + max (a * β) n₁ * failed B := by
            refine add_le_add (x.trans (mul_le_mul_left (le_max_right ..) _)) ?_
            rw [Nat.cast_mul, ← mul_assoc]; exact mul_le_mul_left (le_max_left ..) _
        _ = (failed B + struck B) * max (a * β) n₁ := by ring
        _ ≤ _ := mul_le_mul_left y _
    refine ENNReal.le_of_add_le_add_right (fin (B.count Ending.spent)) ((whole _).le.trans ?_)
    calc _ = B.count Ending.tested + (a + 1) * Q + (B.count Ending.skipped + B.count lost) := by rw [sp]; push_cast; ring
      _ ≤ _ := add_le_add_left c _
      _ = u + (nearPassed H key V B + a * B.attempts.length + (B.count lost + a * (β * failed B : ℕ)) + B.count Ending.skipped) + a * B.count Ending.spent := by
          push_cast; ring
      _ ≤ _ := by gcongr

end RobustTables.Rate

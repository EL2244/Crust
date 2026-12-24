import RobustTables.Statement.Chosen
import RobustTables.Proof.CountsMisses
import Common.Tools.Law

/-! # The count of attempts, when cheaters see what each attempt is worth

A potential weighs spent attempts, missing signatures, the events that are left, the stock and the free room for stock. A clean attempt weighs what its worth lacks to
the largest worth. Each place of free room weighs the most that this can be in the mean, so a batch pays for its clean attempts with the room that they fill. No move raises the
potential in the mean. -/
noncomputable section
namespace RobustTables
open Common Finset Function Classical
open scoped ENNReal NNReal
namespace Rest

/-- The weights of a missing signature, of a free place and of an event that is left, and the largest worth. -/
structure Scale where (signed room events most : ℝ≥0∞)
variable (w : Scale) (r : Rates) (β spare : ℕ)
/-- The weight of an attempt in stock. -/
def Scale.item (x : Bool × ℝ≥0) : ℝ≥0∞ := if x.1 then w.signed * (w.most - x.2) else 1 + w.room
/-- The potential. Its last term is zero while the newest batch has at most `β` attempts. -/
def Scale.at (s : Shelf) : ℝ≥0∞ := s.spent + w.signed * (r.n - s.signed : ℕ) + w.events * (r.f - s.events : ℕ) + (s.stock.map w.item).sum +
  w.room * (spare + β - s.stock.length : ℕ) + w.room * (s.fresh - β : ℕ)
/-- What the weights must meet. -/
structure Scale.Fit : Prop where
  most : w.most = .ofReal r.pass
  room : w.signed * w.most = 1 + w.room
  clean : 1 ≤ w.signed * .ofReal (r.pass * r.accept)
  batch : .ofReal r.ρ ≤ w.events
  strike : w.signed + r.longest + w.room * (β + r.longest : ℕ) ≤ w.events

/-- A count that is left falls by one. -/
theorem cast_succ {n k : ℕ} (h : k < n) : ((n - k : ℕ) : ℝ≥0∞) = (n - (k + 1) : ℕ) + 1 := by
  rw [show n - k = n - (k + 1) + 1 by omega]; push_cast; rfl
/-- A part of the stock weighs no more than the stock. -/
theorem sum_sub {l l' : List (Bool × ℝ≥0)} (h : l'.Sublist l) : (l'.map w.item).sum ≤ (l.map w.item).sum :=
  (h.map _).sum_le_sum fun _ _ => zero_le

variable {w r β spare}
/-- In the mean a clean attempt weighs at most one free place. -/
theorem item_mean (hw : w.Fit r β) {v : PMF (ℕ → ℝ≥0)} {i : ℕ} (hm : .ofReal (r.pass * r.accept) ≤ mean v (· i))
    (hp : ∀ y ∈ v.support, (y i : ℝ) ≤ r.pass) : mean v (fun y => w.item (true, y i)) ≤ w.room := by
  refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 ?_
  calc _ ≤ mean v (fun y => w.item (true, y i)) + w.signed * mean v (· i) := add_le_add le_rfl (hw.clean.trans (mul_le_mul' le_rfl hm))
    _ = mean v fun y => w.signed * (w.most - y i) + w.signed * y i := by rw [← mean_mul, ← mean_add]; rfl
    _ ≤ w.room + 1 := mean_le _ fun y hy => by
      have : (y i : ℝ≥0∞) ≤ w.most := hw.most ▸ ENNReal.ofReal_coe_nnreal.ge.trans (ENNReal.ofReal_le_ofReal (hp y hy))
      rw [← mul_add, tsub_add_cancel_of_le this, hw.room, add_comm]

/-- A batch that joins the stock raises the potential by at most the number of attempts that are not clean. -/
theorem joins_le (hw : w.Fit r β) {A U K : Finset ℕ} {v : PMF (ℕ → ℝ≥0)} {s : Shelf} (hβ : #(A \ K) ≤ β) (hs : s.stock.length ≤ spare)
    (hm : ∀ i ∈ A \ U, .ofReal (r.pass * r.accept) ≤ mean v (· i)) (hp : ∀ y ∈ v.support, ∀ i, (y i : ℝ) ≤ r.pass) :
    mean v (fun y => w.at r β spare { s with stock := s.stock ++ (A \ K).toList.map fun i => (decide (i ∉ U), y i), fresh := #(A \ K) }) ≤
      w.at r β spare s + #U := by
  have items : ∑ i ∈ A \ K, mean v (fun y => w.item (decide (i ∉ U), y i)) ≤ w.room * #(A \ K) + #U := by
    calc _ ≤ ∑ i ∈ A \ K, (w.room + if i ∈ U then 1 else 0) := sum_le_sum fun i hi => by
          by_cases u : i ∈ U
          · simp [u, Scale.item, add_comm]
          · simp only [u, not_false_eq_true, decide_true, if_false, add_zero]
            exact item_mean hw (hm i (mem_sdiff.2 ⟨(mem_sdiff.1 hi).1, u⟩)) fun y hy => hp y hy i
      _ ≤ _ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm, sum_boole]
          exact add_le_add le_rfl (by exact_mod_cast card_le_card fun i hi => (mem_filter.1 hi).2)
  have free : ((spare + β - s.stock.length : ℕ) : ℝ≥0∞) = (spare + β - (s.stock.length + #(A \ K)) : ℕ) + #(A \ K) := by
    exact_mod_cast (by omega)
  set b := s.spent + w.signed * (r.n - s.signed : ℕ) + w.events * (r.f - s.events : ℕ) + (s.stock.map w.item).sum +
    w.room * (spare + β - (s.stock.length + #(A \ K)) : ℕ) with hb
  calc _ = mean v fun y => b + ∑ i ∈ A \ K, w.item (decide (i ∉ U), y i) := mean_congr _ fun y _ => by
        simp only [Scale.at, hb, List.map_append, List.sum_append, List.map_map, List.length_append, List.length_map, length_toList,
          Nat.sub_eq_zero_of_le hβ, Nat.cast_zero, mul_zero, add_zero, sum_map_toList, comp_apply]
        ring
    _ ≤ b + (w.room * #(A \ K) + #U) := by rw [mean_add, mean_const, mean_sum]; exact add_le_add le_rfl items
    _ ≤ _ := by
        rw [← add_assoc]
        refine add_le_add (le_add_right (le_of_eq ?_)) le_rfl
        rw [free, hb]; ring

/-- A batch does not raise the potential in the mean: an audit that hits pays for the attempts that a miss lets through. -/
theorem batch_le (hw : w.Fit r β) (hρ : 0 ≤ r.ρ) (A U : Finset ℕ) (a : ℕ) (v : PMF (ℕ → ℝ≥0)) (s : Shelf) :
    mean (r.choice β spare (.batch A U a v) s) (fun y => w.at r β spare y.2) ≤ w.at r β spare s := by
  rw [Rates.choice]
  split_ifs with h
  swap
  · exact (mean_pure _ _).le
  obtain ⟨hU, h1, ha, hr, hβ, he, hs, hm, hp⟩ := h
  have size (K) (hK : K ∈ (subsets A a).support) : #(A \ K) ≤ β := by
    obtain ⟨u, c⟩ := Luck.mem_subsets ha hK
    rw [card_sdiff_of_subset u]; omega
  simp only [mean_bind', mean_pure']
  rcases he with rfl | he
  · refine mean_le _ fun K hK => ?_
    simpa only [if_pos (disjoint_empty_right K), card_empty, Nat.cast_zero, add_zero] using joins_le (U := ∅) hw (size K hK) hs hm hp
  set b := w.at r β spare { s with events := s.events + 1 } with hb
  have e0 : w.at r β spare s = b + w.events := by simp only [hb, Scale.at, cast_succ he]; ring
  refine (mean_mono _ (g' := fun K => b + (w.events * ind (Disjoint K U) + #U * ind (Disjoint K U))) fun K hK => ?_).trans ?_
  · by_cases hd : Disjoint K U
    · simp only [if_pos hd, ind_pos hd, mul_one, ← add_assoc, ← e0]
      exact joins_le hw (size K hK) hs hm hp
    · simp only [if_neg hd, mean_const]
      refine le_add_right ?_
      simp only [hb, Scale.at, Nat.zero_sub, Nat.cast_zero, mul_zero, add_zero]
      exact le_self_add
  · rw [mean_add, mean_const, mean_add, mean_mul, mean_mul, e0]
    refine add_le_add le_rfl ?_
    calc _ ≤ w.events * mean (subsets A a) (fun K => ind (Disjoint K U)) + w.events * mean (subsets A a) (fun K => ind (¬ Disjoint K U)) :=
          add_le_add le_rfl ((Luck.misses_mean hU h1 ha hρ hr).trans (mul_le_mul' hw.batch le_rfl))
      _ = _ := by rw [← mul_add, mean_ind_add_not, mul_one]

/-- The event pays for the spent attempts, for one signature, and for the places that a dropped batch and a struck list free. -/
theorem strike_le (hw : w.Fit r β) (drop : Bool) (lost : ℕ) (undo : Bool) (s : Shelf) :
    mean (r.choice β spare (.strike drop lost undo) s) (fun y => w.at r β spare y.2) ≤ w.at r β spare s := by
  rw [Rates.choice]
  refine (mean_pure _ _).le.trans ?_
  by_cases h : lost ≤ r.longest ∧ s.events < r.f
  swap
  · simp only [if_neg h]; rfl
  simp only [if_pos h]
  generalize hk : (if drop then s.stock.take (s.stock.length - s.fresh) else s.stock) = kept
  generalize hg : (if drop then 0 else s.fresh) = g
  have sub : kept.Sublist s.stock := by
    rw [← hk]; split_ifs
    exacts [List.take_sublist _ _, .refl _]
  have h0 := sum_sub w ((List.drop_sublist lost kept).trans sub)
  have h1 : ((r.n - (s.signed - if undo then 1 else 0) : ℕ) : ℝ≥0∞) ≤ (r.n - s.signed : ℕ) + 1 := by
    exact_mod_cast (by split_ifs <;> omega)
  have h2 : ((s.spent + min lost kept.length : ℕ) : ℝ≥0∞) ≤ s.spent + r.longest := by exact_mod_cast (by omega)
  have h3 : ((spare + β - (kept.length - lost) : ℕ) : ℝ≥0∞) + (g - β : ℕ) ≤ (spare + β - s.stock.length : ℕ) + (s.fresh - β : ℕ) + (β + r.longest : ℕ) := by
    have : spare + β - (kept.length - lost) + (g - β) ≤ spare + β - s.stock.length + (s.fresh - β) + (β + r.longest) := by
      rw [← hk, ← hg]; split_ifs
      · rw [List.length_take]; omega
      · omega
    exact_mod_cast this
  simp only [Scale.at, cast_succ h.2, List.length_drop]
  rw [add_assoc _ (w.room * _), ← mul_add]
  calc _ ≤ s.spent + r.longest + w.signed * ((r.n - s.signed : ℕ) + 1) + w.events * (r.f - (s.events + 1) : ℕ) + (s.stock.map w.item).sum +
        w.room * ((spare + β - s.stock.length : ℕ) + (s.fresh - β : ℕ) + (β + r.longest : ℕ)) := by gcongr
    _ = s.spent + w.signed * (r.n - s.signed : ℕ) + w.events * (r.f - (s.events + 1) : ℕ) + (s.stock.map w.item).sum +
        w.room * (spare + β - s.stock.length : ℕ) + w.room * (s.fresh - β : ℕ) + (w.signed + r.longest + w.room * (β + r.longest : ℕ)) := by ring
    _ ≤ _ := (add_le_add le_rfl hw.strike).trans (le_of_eq (by ring))

/-- The weight of the tested attempt and its chance to sign pay for the attempt and for its place. -/
theorem test_le (hw : w.Fit r β) (o : PMF (Bool × Bool)) (s : Shelf) :
    mean (r.choice β spare (.test o) s) (fun y => w.at r β spare y.2) ≤ w.at r β spare s := by
  obtain ⟨signed, events, spent, _ | ⟨x, rest⟩, fresh⟩ := s
  · exact (mean_pure _ _).le
  simp only [Rates.choice]
  split_ifs with h
  swap
  · exact (mean_pure _ _).le
  obtain ⟨hn, hx⟩ := h
  set b := spent + w.signed * (r.n - (signed + 1) : ℕ) + w.events * (r.f - events : ℕ) + (rest.map w.item).sum +
    w.room * (spare + β - (rest.length + 1) : ℕ) + w.room * (fresh - β : ℕ) with hb
  have free : ((spare + β - rest.length : ℕ) : ℝ≥0∞) ≤ (spare + β - (rest.length + 1) : ℕ) + 1 := by exact_mod_cast (by omega)
  have pay : 1 + w.room ≤ w.item x + w.signed * mean o fun y => ind (y = (true, true)) := by
    rw [Scale.item, mean_ind_eq]
    split_ifs with c
    · rw [← hw.room, ← mul_add]
      exact mul_le_mul' le_rfl (le_tsub_add.trans (add_le_add le_rfl (hx c)))
    · exact le_self_add
  rw [mean_map']
  refine (mean_mono _ (g' := fun y => b + (w.signed * ind (¬ y = (true, true)) + (1 + w.room))) fun y _ => ?_).trans ?_
  · have e : ((r.n - (signed + if y.1 ∧ y.2 then 1 else 0) : ℕ) : ℝ≥0∞) = (r.n - (signed + 1) : ℕ) + ind (¬ y = (true, true)) := by
      rcases y with ⟨_ | _, _ | _⟩ <;> simp [ind, cast_succ hn]
    simp only [Scale.at, e, Nat.cast_add, Nat.cast_one]
    exact (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl free)) le_rfl).trans (le_of_eq (by rw [hb]; ring))
  · rw [mean_add, mean_const, mean_add_const, mean_mul]
    calc _ ≤ b + (w.signed * mean o (fun y => ind (¬ y = (true, true))) + (w.item x + w.signed * mean o fun y => ind (y = (true, true)))) := by gcongr
      _ = b + w.item x + w.signed * (mean o (fun y => ind (y = (true, true))) + mean o fun y => ind (¬ y = (true, true))) := by ring
      _ ≤ _ := by
        rw [mean_ind_add_not]
        refine le_of_eq ?_
        simp only [Scale.at, hb, List.map_cons, List.sum_cons, List.length_cons, cast_succ hn]
        ring

/-- The mean number of spent attempts is at most the potential at the start. -/
theorem run_le (hw : w.Fit r β) (hρ : 0 ≤ r.ρ) (A : Prog Choice Choice.Reply Unit) :
    mean (lawWith (r.choice β spare) A {}) (·.2.spent) ≤ w.signed * r.n + w.events * r.f + w.room * (spare + β : ℕ) := by
  refine le_trans (mean_mono _ fun y _ => ?_) ((mean_lawWith_le_potential (Ψ := w.at r β spare) (fun x s => ?_) A {}).trans (le_of_eq (by simp [Scale.at])))
  · simp only [Scale.at, add_assoc]; exact le_self_add
  · cases x with
    | batch A U a v => exact batch_le hw hρ A U a v s
    | test o => exact test_le hw o s
    | strike drop lost undo => exact strike_le hw drop lost undo s

/-- The bound for each real weight `E` of an event that pays for an audit that hits, and for a dropped batch together with a struck list. -/
theorem spent_le (hρ : 0 ≤ r.ρ) (hp : 0 < r.pass) (ha : 0 < r.accept) (h1 : r.accept ≤ 1) {E : ℝ} (e₁ : r.ρ ≤ E)
    (e₂ : 1 / (r.pass * r.accept) + r.longest + (1 - r.accept) / r.accept * (β + r.longest : ℕ) ≤ E) (A : Prog Choice Choice.Reply Unit) :
    mean (lawWith (r.choice β spare) A {}) (·.2.spent) ≤ .ofReal (r.n / (r.pass * r.accept) + r.f * E + (spare + β) * (1 - r.accept) / r.accept) := by
  have q0 : 0 ≤ 1 / (r.pass * r.accept) := by positivity
  have q1 : 0 ≤ (1 - r.accept) / r.accept := div_nonneg (sub_nonneg.2 h1) ha.le
  have q2 : 0 ≤ E := hρ.trans e₁
  let w : Scale := ⟨.ofReal (1 / (r.pass * r.accept)), .ofReal ((1 - r.accept) / r.accept), .ofReal E, .ofReal r.pass⟩
  have hw : w.Fit r β := by
    refine ⟨rfl, ?_, ?_, ENNReal.ofReal_le_ofReal e₁, ?_⟩ <;> simp only [w]
    · rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one q1]
      congr 1; field_simp; ring
    · rw [← ENNReal.ofReal_mul q0, one_div_mul_cancel (mul_pos hp ha).ne', ENNReal.ofReal_one]
    · rw [← ENNReal.ofReal_natCast r.longest, ← ENNReal.ofReal_natCast (β + r.longest), ← ENNReal.ofReal_mul q1, ← ENNReal.ofReal_add q0 (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal e₂
  refine (run_le hw hρ A).trans (le_of_eq ?_)
  simp only [w]
  rw [← ENNReal.ofReal_natCast r.n, ← ENNReal.ofReal_natCast r.f, ← ENNReal.ofReal_natCast (spare + β), ← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_mul q1,
    ← ENNReal.ofReal_mul q2, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; push_cast; ring
end Rest

/-- The count of spent attempts, when cheaters see the worth of each attempt and choose the batches and lists that they end. -/
theorem chosen : Chosen := fun r β spare A hρ hp ha h1 => by
  have q0 : 0 ≤ 1 / (r.pass * r.accept) := by positivity
  have q1 : 0 ≤ (1 - r.accept) / r.accept := div_nonneg (sub_nonneg.2 h1) ha.le
  have q2 : r.ρ ≤ r.ρ / r.accept := by rw [le_div_iff₀ ha]; exact mul_le_of_le_one_right hρ h1
  have q3 : 0 ≤ (1 - r.accept) / r.accept * β := by positivity
  have q4 : 0 ≤ r.longest / r.accept := by positivity
  have q5 : r.longest + (1 - r.accept) / r.accept * (β + r.longest : ℕ) = r.longest / r.accept + (1 - r.accept) / r.accept * β := by
    push_cast; field_simp; ring
  refine (Rest.spent_le (E := 1 / (r.pass * r.accept) + r.ρ / r.accept + r.longest / r.accept + (1 - r.accept) / r.accept * β) hρ hp ha h1
    (by linarith) (by linarith) A).trans (le_of_eq ?_)
  congr 1; field_simp; ring

end RobustTables

import MoulinHelped.Adaptive.Proof.LiesPlan
/-! # What the runs after the commit point may still cost -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {β : Type} (g : Oracles)

/-- The price of both steps of one attempt. -/
def rate : ℝ≥0∞ := 2 * rateQ + 2 * (rateP + 2 * rateQ)
/-- The most that the steps of a session of four rounds cost. -/
def debt : PostCommit G Unit → ℝ≥0∞
  | .send f k => price f.step + ⨆ r, debt (k r 0)
  | .ask x k => debt (k (x.ans g))
  | _ => 0
/-- The most that the attempts of a batch cost, if the steps end with a batch that is ready. -/
def hope : PostCommit G (Option ReadyBatch) → ℝ≥0∞
  | .send _ k => ⨆ r, ⨆ l, hope (k r l)
  | .ask x k => hope (k (x.ans g))
  | .done b => b.elim 0 fun _ => 32 * rate
  | .fail => 0
def unspent (p : ReadyBatch) : ℝ≥0∞ := #{τ ∈ range 32 | p.image τ ≠ none} * rate
def stock (a : OnlineRun G) : ℝ≥0∞ := a.wait.elim 0 (fun k => ⨆ r, ⨆ l, hope g (k r l)) + a.result.join.elim 0 unspent
def above (s : State G) : ℝ≥0∞ := (s.runs.map (stock g)).sum + (s.fast.waits.map fun y => ⨆ r, debt g (y.2 r 0)).sum
variable {g}

theorem debt_head (p : PostCommit G Unit) : debt g (p.head g) = debt g p := by
  induction p with
  | ask x k ih => exact ih _
  | _ => rfl
theorem hope_head (p : PostCommit G (Option ReadyBatch)) : hope g (p.head g) = hope g p := by
  induction p with
  | ask x k ih => exact ih _
  | _ => rfl
theorem hope_le (p : PostCommit G (Option ReadyBatch)) : hope g p ≤ 32 * rate := by
  induction p with
  | ask x k ih => exact ih _
  | send f k ih => exact iSup₂_le ih
  | done b => cases b; exacts [zero_le, le_rfl]
  | fail => exact zero_le
theorem hope_none (p : PostCommit G β) : hope g ((fun _ => none) <$> p) = 0 := by
  induction p with
  | ask x k ih => exact ih _
  | send f k ih => exact le_antisymm (iSup₂_le fun r l => (ih r l).le) zero_le
  | done b => rfl
  | fail => rfl
theorem unspent_le (p : ReadyBatch) : unspent p ≤ 32 * rate := by
  refine mul_le_mul_left ?_ _
  exact_mod_cast (card_filter_le _ _).trans_eq (card_range 32)
theorem served_le {live ts : List ℕ} (h : live ⊆ ts) (v : Vals) : served (gvOf live v) ≤ #{τ ∈ range 32 | τ ∈ ts} := by
  let _ : Bad := ⟨fun _ => False⟩
  exact card_le_card fun τ m => mem_filter.2 ⟨(mem_filter.1 m).1, h (Gap.gvOf_ne.1 (mem_filter.1 m).2)⟩
theorem debt_short (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) :
    debt g (fastSigning t i p ts m) ≤ #{τ ∈ range 32 | τ ∈ ts} * rate := by
  let _ : Bad := ⟨fun _ => False⟩
  rw [short_eq]
  refine (zero_add _).trans_le (iSup_le fun r => ?_)
  unfold shortGv
  simp only [debt]
  split_ifs
  swap
  · exact zero_le
  refine (zero_add _).trans_le (iSup_le fun r' => ?_)
  have e := fun v => (Nat.cast_le (α := ℝ≥0∞)).2 (served_le (List.filter_sublist (l := ts) (p := fun τ => decide
    ((((Ask.offsets t.row p.A ((Ask.spend p.key p.A m).ans g) (tildes p ts r.sum)).ans g) τ).map (·.c) ≠ none))).subset v)
  rw [rate, mul_add]
  refine add_le_add (mul_le_mul_left (e _) _) (iSup_le fun r'' => ?_)
  exact (add_le_add (mul_le_mul_left (e _) _) (iSup_le fun _ => le_rfl)).trans_eq (add_zero _)

theorem sum_set_le {f : β → ℝ≥0∞} {a a' : β} {x y : ℝ≥0∞} (e : f a' + x ≤ f a + y) : ∀ {l : List β} {c : ℕ}, l[c]? = some a →
    ((l.set c a').map f).sum + x ≤ (l.map f).sum + y
  | b :: l, 0, h => by
    obtain rfl : b = a := Option.some.inj h
    simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
    rw [add_right_comm, add_right_comm (f b)]
    exact add_le_add_left e _
  | b :: l, c + 1, h => by
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, add_assoc]
    exact add_le_add_right (sum_set_le e (l := l) (c := c) h) _
theorem sum_filter_le (f : β → ℝ≥0∞) (p : β → Bool) (l : List β) : ((l.filter p).map f).sum ≤ (l.map f).sum :=
  (List.filter_sublist.map f).sum_le_sum fun _ _ => zero_le
theorem sum_drop_le (f : β → ℝ≥0∞) {p : β → Bool} {b : β} (hb : p b = false) : ∀ {l : List β}, b ∈ l → ((l.filter p).map f).sum + f b ≤ (l.map f).sum
  | a :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · rw [List.filter_cons_of_neg (by simp [hb]), List.map_cons, List.sum_cons, add_comm]
      exact add_le_add_right (sum_filter_le f p l) _
    · have := sum_drop_le f hb h
      rw [List.map_cons, List.sum_cons, List.filter_cons]
      split_ifs
      · rw [List.map_cons, List.sum_cons, add_assoc]; exact add_le_add_right this _
      · exact this.trans le_add_self

variable {s s' : State G} {c : ℕ} {a a' : OnlineRun G} {x y : ℝ≥0∞}
theorem above_set (h : s.runs[c]? = some a) (e : stock g a' + x ≤ stock g a + y) (r : s'.runs = s.runs.set c a')
    (w : s'.fast.waits = s.fast.waits) : above g s' + x ≤ above g s + y := by
  rw [above, above, r, w, add_right_comm, add_right_comm _ _ y]
  exact add_le_add_left (sum_set_le e h) _
theorem above_add (h : a.wait = none ∧ a.result = none) (r : s'.runs = s.runs ++ [a]) (w : s'.fast.waits = s.fast.waits) :
    above g s' = above g s := by
  simp [above, r, w, stock, h.1, h.2]
theorem above_called (p : PostCommit G β) : above g (s.called g a p) = above g s := by
  let _ : Bad := ⟨fun _ => False⟩
  rw [above, called_runs, Apart.called_side]; rfl
theorem above_ends (h : s.runs[c]? = some a) (idle : a.wait = none) (p : PostCommit G (Option ReadyBatch)) :
    above g (s.ends g c a p).2 ≤ above g s + hope g p := by
  let _ : Bad := ⟨fun _ => False⟩
  have h' : (s.called g a p).runs[c]? = some a := called_runs g s a p ▸ h
  rw [← above_called (s := s) (a := a) p, ← hope_head, ← add_zero (above g (s.ends g c a p).2)]
  unfold State.ends; dsimp only; split
  · rename_i f k e
    rw [e]
    refine above_set h' ?_ rfl rfl
    simp only [stock, Run.send, idle, Option.elim, hope, add_zero, zero_add]
    exact (add_comm ..).le
  · rename_i b e
    rw [e]
    refine above_set (a' := a.ready b) h' ?_ (by rw [List.modify_eq_set_getElem?, h']; rfl) rfl
    refine le_trans ?_ le_add_self
    cases b
    · simp [stock, OnlineRun.ready, idle]
    · simpa [stock, OnlineRun.ready, idle, hope] using unspent_le _
  · exact (add_zero _).trans_le le_self_add
theorem above_briefly {p : PostCommit G Unit} {v} (h : s.runs[c]? = some a) (hv : s.Briefly g c a p v) :
    above g v.2 + (match p.head g with | .send f _ => price f.step | _ => 0) ≤ above g s + debt g p := by
  let _ : Bad := ⟨fun _ => False⟩
  have h' : (s.called g a p).runs[c]? = some a := called_runs g s a p ▸ h
  rw [← above_called (s := s) (a := a) p, ← debt_head]
  unfold State.Briefly at hv
  generalize p.head g = q at hv
  cases q with
  | send f k =>
    obtain ⟨u, _, ⟨pads, notes, extra, m, -, rfl⟩, rfl⟩ := hv
    have := sum_set_le (f := stock g) (a := a) (a' := { a with log := (f, { sum := u }) :: a.log }) (x := 0) (y := 0) le_rfl h'
    rw [add_zero, add_zero] at this
    simp only [above, State.flew, List.map_cons, List.sum_cons, debt]
    calc _ ≤ _ := add_le_add_left (add_le_add_left this _) _
      _ = _ := by ring
  | ask x k => subst hv; exact add_le_add_right zero_le _
  | _ => subst hv; exact le_rfl
theorem left_le {pool : ReadyBatch} {ts : List ℕ} (e : a.result = some (some pool)) (h : ∀ τ ∈ ts, pool.image τ ≠ none) :
    stock g (a.left pool ts) + #{τ ∈ range 32 | τ ∈ ts} * rate ≤ stock g a + 0 := by
  simp only [stock, OnlineRun.left, e, Option.join, Option.bind, id, Option.elim, unspent, add_zero, add_assoc]
  refine add_le_add_right ?_ _
  rw [← add_mul, ← Nat.cast_add, ← card_union_of_disjoint (disjoint_filter.2 fun τ _ m m' => m (if_pos m'))]
  refine mul_le_mul_left (Nat.cast_le.2 (card_le_card fun τ m => ?_)) _
  rcases mem_union.1 m with m | m <;> obtain ⟨m1, m2⟩ := mem_filter.1 m
  · exact mem_filter.2 ⟨m1, fun z => m2 (by split_ifs; exacts [rfl, z])⟩
  · exact mem_filter.2 ⟨m1, h τ m2⟩
end MoulinHelped.Adaptive.Liar

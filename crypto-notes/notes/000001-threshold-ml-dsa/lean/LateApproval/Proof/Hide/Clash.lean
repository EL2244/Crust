import LateApproval.Proof.Hide.Run

/-! # Two opened positions seldom share a candidate -/
noncomputable section
namespace LateApproval.Hide
open Common Common.KeyOnly Finset Function Classical MoulinTables
open MoulinCores (bits)
open scoped ENNReal
variable {F : Form} {p : Profile} {ball : Seed → Out} {k : Public} {A : Mat}

/-- No two opened positions share a candidate. -/
def Apart (pts : List (Name × Bytes × List High)) : Prop := pts.Pairwise fun y y' => ∀ w ∈ y.2.2, w ∉ y'.2.2

/-- A fresh shift meets one of the given values with a chance of at most `2^-500` for each value. -/
theorem meets_le (hA : Spread A) (c : Moulin.Digits) (ws : List High) :
    mean (unif Plus) (fun y => ind (∃ w ∈ ws, ∃ j, p.candidate A c y j = w)) ≤ ws.length * .ofReal (bits 500) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (mean_ind_or_le _ _ _).trans ((add_le_add ?_ ih).trans_eq (add_comm _ _))
    exact le_trans (mean_mono _ fun y _ => ind_mono fun ⟨j, e⟩ => ⟨_, e⟩) ((mean_ind _ _).le.trans ((hA c).1 w))
theorem length_flat {pts : List (Name × Bytes × List High)} (h : ∀ y ∈ pts, y.2.2.length ≤ 16) :
    (pts.flatMap (·.2.2)).length ≤ 16 * pts.length := by
  induction pts with
  | nil => simp
  | cons y pts ih =>
    have := h y (by simp); have := ih fun z m => h z (by simp [m])
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
/-- The entry of the log for an opened position. -/
abbrev point (x : Position) (w : Bytes × Opened) : Name × Bytes × List High := (x.attempt, w.1, w.2.map (·.1))
/-- Each position of a complete list adds at most `16 M 2^-500`, for at most `M` points in all. -/
theorem open_le (hA : Spread A) (l : Listing p) (M : ℕ) (xs : List Position) (pts : List (Name × Bytes × List High))
    (h : ∀ y ∈ pts, y.2.2.length ≤ 16) (hM : pts.length + xs.length ≤ M) :
    mean (openAll ball A l xs) (fun w => ind (¬ Apart (pts ++ List.zipWith point xs w.1))) ≤
      ind (¬ Apart pts) + xs.length * (16 * M * .ofReal (bits 500)) := by
  induction xs generalizing pts with
  | nil => simp [openAll]
  | cons x xs ih =>
    simp only [openAll, mean_bind', mean_pure', List.zipWith_cons_cons]
    have one (y : Plus) (o : Fin 16 → Out) : ind (¬ Apart (pts ++ [point x (opened A l x y o)])) ≤
        ind (¬ Apart pts) + ind (∃ w ∈ pts.flatMap (·.2.2), ∃ j, p.candidate A x.commit y j = w) := by
      refine le_trans (ind_mono fun n => ?_) (ind_or_le _ _)
      by_contra c
      obtain ⟨a, b⟩ := not_or.1 c
      refine n (List.pairwise_append.2 ⟨not_not.1 a, List.pairwise_singleton .., fun z m z' m' w hw hw' => b ⟨w, List.mem_flatMap.2 ⟨z, m, hw⟩, ?_⟩⟩)
      rw [List.mem_singleton.1 m'] at hw'
      simpa [opened, List.mem_ofFn, -List.ofFn_succ] using hw'
    have len : pts.length ≤ M := le_trans (Nat.le_add_right ..) hM
    calc _ ≤ mean (unif Plus) fun y => ind (¬ Apart pts) + ind (∃ w ∈ pts.flatMap (·.2.2), ∃ j, p.candidate A x.commit y j = w) +
          xs.length * (16 * M * .ofReal (bits 500)) := by
          refine mean_mono _ fun y _ => mean_le _ fun o _ => ?_
          rw [funext fun w : Writes × Drawn => congrArg (fun z => ind (¬ Apart z)) (List.append_cons pts _ (List.zipWith point xs w.1))]
          refine (ih _ (fun z m => ?_) (by simp at hM ⊢; omega)).trans (add_le_add_left (one y o) _)
          rcases List.mem_append.1 m with m | m
          · exact h z m
          · rw [List.mem_singleton.1 m]; simp [opened, -List.ofFn_succ]
      _ ≤ ind (¬ Apart pts) + 16 * M * .ofReal (bits 500) + xs.length * (16 * M * .ofReal (bits 500)) := by
          rw [mean_add_const, mean_add, mean_const]
          gcongr
          refine (meets_le hA _ _).trans ?_
          gcongr
          exact_mod_cast (length_flat h).trans (Nat.mul_le_mul_left _ len)
      _ = _ := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
theorem open_short (l : Listing p) (xs : List Position) : ∀ w ∈ (openAll ball A l xs).support, ∀ e ∈ w.1, e.1 = l.msg ∧ e.2.length = 16 := by
  induction xs with
  | nil => intro w hw; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hw; simp
  | cons x xs ih =>
    intro w hw
    simp only [openAll, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hw
    obtain ⟨_, -, _, -, w', m, rfl⟩ := hw
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨rfl, List.length_ofFn ..⟩
    · exact ih w' m e he
theorem mem_zipWith {α β γ : Type} {f : α → β → γ} {l : List α} {l' : List β} {z} (h : z ∈ List.zipWith f l l') : ∃ a ∈ l, ∃ b ∈ l', z = f a b := by
  obtain ⟨i, h⟩ := List.mem_iff_getElem?.1 h
  obtain ⟨a, b, ha, hb, e⟩ := List.getElem?_zipWith_eq_some.1 h
  exact ⟨a, List.mem_of_getElem? ha, b, List.mem_of_getElem? hb, e.symm⟩

variable {test : Test F} {N : Counts} {flag : F.Cover → Bool}
theorem late_calls (x : Use F p) (s : Seen F p) : ∀ r ∈ (lateAnswer ball k test x s).support, ∀ t ∈ r.2, t.calls = s.calls + 1 := by
  intro r hr t ht
  cases x with
  | complete l =>
    simp only [lateAnswer, bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨κ, -, hr⟩ := hr
    split_ifs at hr
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; cases ht
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; cases ht; rfl
  | _ => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; cases ht; rfl
theorem points_note (x : Use F p) (r : x.Shown) (L : Log) (no : ∀ l, x ≠ .complete l) : (Log.note flag x r L).points = L.points := by
  cases x with
  | complete l => exact absurd rfl (no l)
  | verdict => simp only [Log.note]; split_ifs <;> rfl
  | _ => rfl
theorem complete_or (x : Use F p) : (∃ l, x = .complete l) ∨ ∀ l, x ≠ .complete l := by
  cases x with
  | complete l => exact .inl ⟨l, rfl⟩
  | _ => exact .inr nofun
/-- At most 16 points for each call, with at most 16 candidates each. -/
def Few (u : Seen F p × Log) : Prop := u.2.points.length ≤ 16 * u.1.calls ∧ ∀ y ∈ u.2.points, y.2.2.length ≤ 16
theorem Few.keeps (x : Use F p) (u : Seen F p × Log) (h : Few u) (hx : u.1.Allows N x) :
    ∀ r ∈ (left ball k test x u).support, ∀ t ∈ r.2, Few t := by
  intro r h₀ t ht
  obtain ⟨⟨r, _ | s⟩, hr, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h₀ <;> clear h₀ <;> subst e
  · cases ht
  obtain rfl := Option.some.inj ht
  have c := late_calls x u.1 (r, some s) hr s rfl
  rcases complete_or x with ⟨l, rfl⟩ | no
  · simp only [id, lateAnswer, bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨κ, -, hr⟩ := hr
    split_ifs at hr
    · cases (PMF.mem_support_pure_iff _ _).1 hr
    obtain ⟨w, hw, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain rfl := (Prod.mk.inj e).1
    have len : l.positions.length ≤ 16 := hx.1.2.2.1
    refine ⟨?_, fun y m => (List.mem_append.1 m).elim (h.2 y) fun m => ?_⟩
    · have := h.1
      simp only [id, Log.note, List.length_append, List.length_zipWith, c]; omega
    · obtain ⟨x, -, b, hb, rfl⟩ := mem_zipWith m
      simp [(open_short l _ w hw b hb).2]
  · exact ⟨by simp only [id, points_note x r _ no, c]; have := h.1; omega, by simp only [id, points_note x r _ no]; exact h.2⟩
/-- One call adds at most `2^12 n 2^-500`, for at most `n` calls. -/
theorem call_le (hA : Spread k.1.2) (x : Use F p) (u : Seen F p × Log) (h : Few u) (hx : u.1.Allows N x) :
    mean (lateAnswer ball k test x u.1) (fun r => r.2.elim 0 fun _ => ind (¬ Apart (Log.note flag x r.1 u.2).points)) ≤
      ind (¬ Apart u.2.points) + 16 * (16 * (16 * N.calls : ℕ) * .ofReal (bits 500)) := by
  rcases complete_or x with ⟨l, rfl⟩ | no
  · have len : l.positions.length ≤ 16 := hx.1.2.2.1
    simp only [lateAnswer, mean_bind']
    refine mean_le _ fun κ _ => ?_
    split_ifs
    · simp
    simp only [Common.mean_map', Option.elim_some]
    refine (open_le hA l (16 * N.calls) l.positions u.2.points h.2 (by have := h.1; have := hx.2; omega)).trans ?_
    gcongr
    exact_mod_cast len
  · refine mean_le _ fun r _ => ?_
    obtain ⟨r, _ | t⟩ := r
    · exact zero_le
    · simp only [Option.elim_some, points_note x r _ no]; exact le_self_add

/-- **The chance of a clash** on a run that is not lost. -/
theorem clash_le {α : Type} (N : Counts) (ball : Seed → Out) (k : Public) (hA : Spread k.1.2) (test : Test F) (D : Prog (Use F p) Use.Shown α) :
    worth (fun x u => u.1.Allows N x) (left ball k test) (fun _ u => ind (¬ Apart u.2.points)) D ({}, {}) ≤
      .ofReal (2 ^ 12 * N.calls ^ 2 * bits 500) := by
  let δ : ℝ≥0∞ := 16 * (16 * (16 * N.calls : ℕ) * .ofReal (bits 500))
  refine (worth_le Few (fun u => ind (¬ Apart u.2.points) + (N.calls - u.1.calls : ℕ) * δ) (fun _ _ _ => le_self_add)
    (fun x u h hx => Few.keeps x u h hx) (fun x u h hx => ?_) D ({}, {}) ⟨le_rfl, nofun⟩).trans ?_
  · have c : u.1.calls < N.calls := hx.2
    rw [left, noted, Common.mean_map]
    calc _ ≤ mean (lateAnswer ball k test x u.1) fun r => (r.2.elim 0 fun _ => ind (¬ Apart (Log.note (fun _ => false) x r.1 u.2).points)) +
          (N.calls - (u.1.calls + 1) : ℕ) * δ := by
          refine mean_mono _ fun r hr => ?_
          obtain ⟨r, _ | t⟩ := r
          · exact zero_le
          · simp only [Option.map_some, Option.elim_some, late_calls x u.1 _ hr t rfl, id, le_refl]
      _ ≤ ind (¬ Apart u.2.points) + δ + (N.calls - (u.1.calls + 1) : ℕ) * δ := by
          rw [mean_add_const]; exact add_le_add_left (call_le hA x u h hx) _
      _ = _ := by
          rw [show N.calls - u.1.calls = N.calls - (u.1.calls + 1) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
  · show ind (¬ Apart []) + (N.calls : ℝ≥0∞) * δ ≤ _
    rw [ind_neg (p := ¬ Apart []) (not_not.2 List.Pairwise.nil), zero_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    refine le_of_eq ?_
    simp only [δ, Nat.cast_mul, Nat.cast_ofNat]; ring

end LateApproval.Hide

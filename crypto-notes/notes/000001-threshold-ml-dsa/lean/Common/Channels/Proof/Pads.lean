import Common.Channels.Statement.Pads
import Common.Channels.Proof.PadsLaw
import Common.Channels.Proof.Par
/-! # The proof for pads

Both hosts are compared with one that holds all zero-shares from the start. -/
noncomputable section
namespace Common.Channels.Pads
open Classical Finset Function
open scoped ENNReal
variable {Id M α : Type} [LinearOrder Id] [AddCommGroup M] [Fintype M] (H : Finset Id)

/-- The host that holds the zero-shares `z` and the fixed values. -/
def eager : Call Id M → (Id → M) × (Id → Option M) → PMF (M × (Id → M) × (Id → Option M))
  | .fix i x, s => .pure (0, s.1, if i ∈ H ∧ s.2 i = none then update s.2 i (some x) else s.2)
  | .reveal i, s => .pure ((s.2 i).elim 0 (· + s.1 i), s)
def fill (T : Id × Id → Option M) (u : Id × Id → M) (e : Id × Id) : M := (T e).getD (u e)
theorem share_fill {i : Id} (hi : i ∈ H) : ∀ (l : List Id) (_ : ∀ j ∈ l, j ∈ H) (T : Id × Id → Option M)
    (G : M → (Id × Id → M) → ℝ≥0∞), mean (unifOn (H ×ˢ H)) (fun u => G (l.map fun j =>
      if i < j then fill T u (min i j, max i j) else -fill T u (min i j, max i j)).sum (fill T u)) =
      mean (share i l T) fun r => mean (unifOn (H ×ˢ H)) fun u => G r.1 (fill r.2 u)
  | [], _, T, G => by simp [share, mean_pure]
  | j :: l, hl, T, G => by
    have hj := hl j List.mem_cons_self
    have he : (min i j, max i j) ∈ H ×ˢ H := by rcases le_total i j with h | h <;> simp [h, hi, hj]
    have step (y) := share_fill hi l (fun k hk => hl k (List.mem_cons_of_mem _ hk)) (update T (min i j, max i j) (some y))
      fun m => G ((if i < j then y else -y) + m)
    simp only [share, mean_bind, mean_map, Prod.map, id, ← step, List.map_cons, List.sum_cons]
    cases hT : T (min i j, max i j) with
    | some y => simp only [mean_pure, ← hT, update_eq_self]; simp only [fill, hT, Option.getD_some]
    | none =>
      rw [mean_update he]
      refine mean_congr _ fun y _ => mean_congr _ fun u _ => ?_
      have e : fill T (update u (min i j, max i j) y) = fill (update T (min i j, max i j) (some y)) u := by
        funext x
        by_cases c : x = (min i j, max i j)
        · subst c; simp [fill, hT]
        · simp [fill, update_of_ne c]
      rw [e, show fill (update T (min i j, max i j) (some y)) u (min i j, max i j) = y by simp [fill]]
def fromReal (s : (Id × Id → Option M) × (Id → Option M)) : PMF ((Id → M) × (Id → Option M)) :=
  (unifOn (H ×ˢ H)).map fun u => (zs H (fill s.1 u), fun k => (s.2 k).map (· - zs H (fill s.1 u) k))
theorem real_eager (A : Prog (Call Id M) (fun _ => M) α) (F : α → ℝ≥0∞) (s) :
    mean (fromReal H s) (fun a => mean (lawWith (eager H) A a) fun r => F r.1) = mean (lawWith (real H) A s) fun r => F r.1 := by
  refine kernel_eq (eager H) (real H) (fromReal H) (fun _ => True) (fun x t _ => ⟨fun F => ?_, fun _ _ => trivial⟩) A F trivial
  cases x with
  | fix i x =>
    simp only [fromReal, mean_map, eager, real, mean_pure, Option.map_eq_none_iff]
    split_ifs with c
    · have := share_fill H c.1 ((H.erase i).sort (· ≤ ·)) (fun j hj => mem_of_mem_erase ((mem_sort _).1 hj)) t.1
        fun m y => F (0, zs H y, fun k => (update t.2 i (some (x + m)) k).map (· - zs H y k))
      rw [mean_map, ← this]
      refine mean_congr _ fun u _ => congrArg (fun g => F (0, _, g)) (funext fun k => ?_)
      by_cases e : k = i
      · subst e
        rw [update_self, update_self, ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset, Option.map_some]
        exact congrArg some (add_sub_cancel_right ..).symm
      · rw [update_of_ne e, update_of_ne e]
    · rw [mean_pure]
  | reveal i =>
    simp only [fromReal, mean_map, eager, real, mean_pure]
    exact mean_congr _ fun u _ => congrArg (fun m => F (m, _)) (by cases t.2 i <;> simp)

/-- The shares of the parties that have shown are fixed by their messages. -/
def pin (s : (Id → Option M) × (Id → Option M)) (u : Id → M) (k : Id) : M := (s.2 k).elim (u k) (· - (s.1 k).getD 0)
theorem pin_update (s : (Id → Option M) × (Id → Option M)) {i : Id} (h : s.2 i = none) (u : Id → M) (v : M) :
    pin s (update u i v) = update (pin s u) i v := by
  funext k
  by_cases e : k = i
  · subst e; simp [pin, h]
  · simp [pin, update_of_ne e]
def fromIdeal (s : (Id → Option M) × (Id → Option M)) : PMF ((Id → M) × (Id → Option M)) :=
  (unifOn H).map fun u => (if h : ∃ j ∈ H, s.2 j = none then close H h.choose (pin s u) else pin s u, s.1)
theorem mean_fromIdeal {s : (Id → Option M) × (Id → Option M)} {j : Id} (hj : j ∈ H) (h : s.2 j = none) (F) :
    mean (fromIdeal H s) F = mean (unifOn H) fun u => F (close H j (pin s u), s.1) := by
  have ex : ∃ j ∈ H, s.2 j = none := ⟨j, hj, h⟩
  simp only [fromIdeal, mean_map, dif_pos ex]
  exact close_indep hj ex.choose_spec.1 (pin s) (pin_update s h) (pin_update s ex.choose_spec.2) fun z => F (z, s.1)
theorem ideal_eager (A : Prog (Call Id M) (fun _ => M) α) (F : α → ℝ≥0∞) {s} (hs : ∀ k, ((s.2 k).isSome → (s.1 k).isSome) ∧
    ((s.1 k).isSome → k ∈ H)) : mean (fromIdeal H s) (fun a => mean (lawWith (eager H) A a) fun r => F r.1) =
      mean (lawWith (ideal H) A s) fun r => F r.1 := by
  refine kernel_eq (eager H) (ideal H) (fromIdeal H) (fun s => ∀ k, ((s.2 k).isSome → (s.1 k).isSome) ∧
    ((s.1 k).isSome → k ∈ H)) (fun x t ht => ?_) A F hs
  cases x with
  | fix i x =>
    simp only [ideal, eager, mean_pure, PMF.support_pure, Set.mem_singleton_iff, forall_eq]
    split_ifs with c
    swap
    · exact ⟨fun F => by simp only [fromIdeal, mean_map, if_neg c], ht⟩
    have n : t.2 i = none := by_contra fun h => by simpa [c.2] using (ht i).1 (Option.isSome_iff_ne_none.2 h)
    have e : pin (update t.1 i (some x), t.2) = pin t := by
      funext u k
      by_cases e : k = i
      · subst e; simp [pin, n]
      · simp [pin, update_of_ne e]
    refine ⟨fun F => by simp only [fromIdeal, mean_map, if_pos c, e], fun k => ?_⟩
    by_cases e : k = i
    · subst e; simp [c.1]
    · simpa [update_of_ne e] using ht k
  | reveal i =>
    simp only [ideal, eager, mean_pure]
    split_ifs with c last
    · refine ⟨fun F => ?_, by simpa using ht⟩
      simp only [mean_pure, fromIdeal, mean_map]
      refine mean_congr _ fun u _ => congrArg (fun m => F (m, _)) ?_
      cases h2 : t.2 i with
      | none => simp [c.resolve_right (by simp [h2])]
      | some m =>
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((ht i).1 (by simp [h2]))
        split_ifs with ex
        · rw [close, update_of_ne fun e => by simpa [← e, h2] using ex.choose_spec.2]; simp [pin, h2, hx]
        · simp [pin, h2, hx]
    all_goals
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (not_or.1 c).1
      have n : t.2 i = none := by simpa using (not_or.1 c).2
      have hi : i ∈ H := (ht i).2 (by simp [hx])
      have e (m u) : pin (t.1, update t.2 i (some m)) u = update (pin t u) i (m - x) := by
        funext k
        by_cases e : k = i
        · subst e; simp [pin, hx]
        · simp [pin, update_of_ne e]
      refine ⟨fun F => ?_, fun r hr k => ?_⟩
      swap
      · obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        by_cases e : k = i
        · subst e; simp [hx, hi]
        · simpa [update_of_ne e] using ht k
    · have no (m) : ¬ ∃ j ∈ H, update t.2 i (some m) j = none := fun ⟨j, hj, h⟩ => by
        by_cases e : j = i
        · subst e; simp at h
        · rw [update_of_ne e] at h
          simpa [h] using last j (mem_erase.2 ⟨e, hj⟩)
      rw [mean_fromIdeal H hi n, PMF.pure_map, mean_pure]
      simp only [fromIdeal, mean_map, dif_neg (no _), e, hx, Option.elim]
      refine mean_congr _ fun u _ => ?_
      have s : -∑ k ∈ H.erase i, pin t u k = ∑ j ∈ H, (t.1 j).getD 0 - ∑ j ∈ H.erase i, (t.2 j).getD 0 - x := by
        rw [← add_sum_erase _ _ hi, hx, sum_congr rfl fun k hk => show pin t u k = (t.2 k).getD 0 - (t.1 k).getD 0 by
          obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (last k hk); simp [pin, hm], sum_sub_distrib]
        simp only [Option.getD_some]; abel
      rw [close, update_self, s, add_sub_cancel]
    · obtain ⟨j, hj, hn⟩ : ∃ j ∈ H.erase i, t.2 j = none := by simpa [and_assoc] using last
      obtain ⟨ne, hj⟩ := mem_erase.1 hj
      rw [mean_fromIdeal H hj hn, mean_update hi, mean_map, ← mean_unif_equiv (Equiv.subRight x)]
      refine mean_congr _ fun m _ => ?_
      rw [mean_fromIdeal H (s := (t.1, update t.2 i (some m))) hj (by simpa [update_of_ne ne] using hn)]
      refine mean_congr _ fun u _ => ?_
      simp only [pin_update t n, e, hx, Option.elim, Equiv.subRight_apply]
      rw [close, update_of_ne ne.symm, update_self, add_sub_cancel]
theorem starts : fromReal H ((fun _ => none, fun _ => none) : (Id × Id → Option M) × _) =
    fromIdeal H (fun _ => none, fun _ => none) := ext_mean fun F => by
  rcases H.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp only [fromReal, fromIdeal, unifOn, mean_map]
    refine ((mean_congr _ fun _ _ => ?_).trans (mean_const _ (F (0, fun _ => none)))).trans
      ((mean_congr _ fun _ _ => ?_).trans (mean_const _ _)).symm
    · congr 2
    · rw [dif_neg (by simp)]; congr 2
  · rw [mean_fromIdeal H hj rfl, fromReal, mean_map]
    exact mean_zs hj fun z => F (z, fun _ => none)
theorem claim : Claim := fun Id M α _ _ _ H A => ext_mean fun F => by
  rw [mean_map, mean_map, ← real_eager, starts, ideal_eager H A F (by simp)]
end Common.Channels.Pads

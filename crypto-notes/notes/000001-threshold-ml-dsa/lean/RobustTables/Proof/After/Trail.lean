import RobustTables.Proof.After.Values

/-! # After the message: the labels of a list, and the views of its bodies -/
noncomputable section
namespace RobustTables.After
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Ends (Names Steps)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party}

theorem mem_trail {v : View p} {l : Label p} : l ∈ trail v ↔ l = .list v.list ∨ ∃ n, 1 ≤ n ∧ n ≤ v.steps.length ∧ l = .step (upTo v n) := by
  simp only [trail, List.mem_cons, List.mem_map, List.mem_range'_1]
  refine or_congr Iff.rfl ⟨fun ⟨n, h, e⟩ => ⟨n, h.1, by omega, e.symm⟩, fun ⟨n, a, b, e⟩ => ⟨n, ⟨a, by omega⟩, e.symm⟩⟩
theorem upTo_list (v : View p) (n : ℕ) : (upTo v n).list = v.list := rfl
theorem upTo_total (v : View p) (n : ℕ) : (upTo v n).total ≤ v.total :=
  ((List.take_sublist n v.steps).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem trail_base (l : Listing p) : trail ({ list := l } : View p) = [.list l] := rfl
theorem upTo_next (o : Open p) (toss reply more) {n : ℕ} (a : 1 ≤ n) (b : n ≤ o.view.steps.length) :
    upTo (Book.next o toss reply more) n = upTo o.view n := by
  have ne : o.view.steps ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp only [upTo, if_neg ne, List.take_append_of_le_length b]
theorem upTo_all (v : View p) : upTo v v.steps.length = v := by simp only [upTo, List.take_length]
theorem trail_next (o : Open p) (toss reply more) : trail (Book.next o toss reply more) = trail o.view ++ [.step (Book.next o toss reply more)] := by
  have len : (Book.next o toss reply more).steps.length = o.view.steps.length + 1 := by simp
  have last : upTo (Book.next o toss reply more) (1 + o.view.steps.length) = Book.next o toss reply more := by
    rw [add_comm, ← len, upTo_all]
  rw [trail, trail, len, List.range'_concat, List.map_append, List.cons_append, one_mul, List.map_singleton, last]
  refine congrArg (fun L => Label.list o.view.list :: (L ++ _)) (List.map_congr_left fun n hn => ?_)
  rw [List.mem_range'_1] at hn
  rw [upTo_next o toss reply more hn.1 (by omega)]
theorem next_not_mem (o : Open p) (toss reply more) : Label.step (Book.next o toss reply more) ∉ trail o.view := by
  rw [mem_trail]
  rintro (e | ⟨n, -, b, e⟩)
  · cases e
  · have := congrArg (fun v : View p => v.steps.length) (Label.step.inj e)
    simp only [upTo, List.length_append, List.length_singleton, List.length_take] at this
    omega
theorem bodyView_list (v : View p) (i : ℕ) : (bodyView v i).list = v.list := by
  unfold bodyView
  cases e : ((List.range' 1 v.steps.length).map (upTo v)).find? fun u => decide (Released u i) with
  | none => rfl
  | some u =>
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
    rfl
theorem secs_list (γ : Wires X) {u v : View p} (h : u.list = v.list) : secs γ u = secs γ v := by
  obtain ⟨l, _, _⟩ := u; obtain ⟨l', _, _⟩ := v
  obtain rfl : l = l' := h
  rfl

/-- The number of positions that the first `n` later requests mask. -/
def upon (v : View p) (n : ℕ) : ℕ := ((v.steps.take n).map (·.2)).sum
theorem upon_mono (v : View p) {m n : ℕ} (h : m ≤ n) : upon v m ≤ upon v n :=
  ((List.take_sublist_take_left h).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem dropLast_take {β : Type} (l : List β) {n : ℕ} (h : n ≤ l.length) : (l.take n).dropLast = l.take (n - 1) := by
  rw [List.dropLast_eq_take, List.length_take, min_eq_left h, List.take_take, min_eq_left (Nat.sub_le _ _)]
theorem done_upTo (v : View p) {n : ℕ} (h : n ≤ v.steps.length) : done (upTo v n) = upon v (n - 1) := by
  simp only [done, upTo, upon, dropLast_take _ h]
theorem sent_upTo (v : View p) {n : ℕ} (h : n ≤ v.steps.length) : sent (upTo v n) = upon v (n - 1 - 1) := by
  simp only [sent, upTo, upon, dropLast_take _ h, dropLast_take v.steps (show n - 1 ≤ v.steps.length by omega)]
theorem done_eq (v : View p) : done v = upon v (v.steps.length - 1) := by rw [← done_upTo v le_rfl, upTo_all]
/-- The body of a position below `done` was sent in one view. -/
theorem bodyView_released {v : View p} {i : ℕ} (h : i < done v) : ∃ n, 1 ≤ n ∧ n ≤ v.steps.length ∧ bodyView v i = upTo v n ∧ Released (upTo v n) i ∧
    ∀ m, 1 ≤ m → m ≤ v.steps.length → Released (upTo v m) i → m = n := by
  rw [done_eq] at h
  have ex : ∃ k, i < upon v k := ⟨_, h⟩
  have hk : i < upon v (Nat.find ex) := Nat.find_spec ex
  have le : Nat.find ex ≤ v.steps.length - 1 := Nat.find_min' ex h
  have low (m) (hm : m < Nat.find ex) : upon v m ≤ i := not_lt.1 (Nat.find_min ex hm)
  generalize Nat.find ex = k at hk le low
  have pos : 1 ≤ k := by
    by_contra z
    obtain rfl : k = 0 := by omega
    simp [upon] at hk
  have len : k + 1 ≤ v.steps.length := by omega
  have rel : Released (upTo v (k + 1)) i := by
    rw [Wire.Released, done_upTo v len, sent_upTo v len]
    exact ⟨low _ (by omega), hk⟩
  have one (m) (a : 1 ≤ m) (b : m ≤ v.steps.length) (r : Released (upTo v m) i) : m = k + 1 := by
    rw [Wire.Released, done_upTo v b, sent_upTo v b] at r
    have x : ¬ m - 1 < k := fun z => absurd r.2 (not_lt.2 (low _ z))
    have y : ¬ k ≤ m - 1 - 1 := fun z => absurd hk (not_lt.2 ((upon_mono v z).trans r.1))
    omega
  refine ⟨k + 1, by omega, len, ?_, rel, one⟩
  unfold bodyView
  cases e : ((List.range' 1 v.steps.length).map (upTo v)).find? fun u => decide (Released u i) with
  | none =>
    exact absurd (decide_eq_true rel) (List.find?_eq_none.1 e _ (List.mem_map.2 ⟨k + 1, List.mem_range'_1.2 ⟨by omega, by omega⟩, rfl⟩))
  | some u =>
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
    rw [List.mem_range'_1] at hn
    have r : Released (upTo v n) i := by simpa using List.find?_some e
    rw [one n hn.1 (by omega) r]
    rfl
theorem starts_append (l l' : List ℕ) (s : ℕ) : starts s (l ++ l') = starts s l ++ starts (s + l.sum) l' := by
  induction l generalizing s with
  | nil => simp [starts]
  | cons a l ih => simp only [List.cons_append, starts, ih, List.sum_cons, List.append_assoc, add_assoc]
/-- The chain at a position gives the chains at the earlier ones. -/
theorem earlier_chain (σ : Setting X.R) (s : Secrets X.R) (j : p.Party) {v : View p} {i k : Fin 16} (h : i ≤ k) (hk : k.val < done v) :
    earlier (bodyView v i) i (σ.chain C' (bodyView v k) s k j) = σ.chain C' (bodyView v i) s i j := by
  have h' : i.val ≤ k.val := h
  obtain ⟨n, a, b, e, r, -⟩ := bodyView_released (h'.trans_lt hk)
  obtain ⟨n', a', b', e', r', -⟩ := bodyView_released hk
  rw [Wire.Released, done_upTo v b, sent_upTo v b] at r
  rw [Wire.Released, done_upTo v b', sent_upTo v b'] at r'
  have le : n - 1 ≤ n' - 1 := by
    by_contra z
    have := upon_mono v (show n' - 1 ≤ n - 1 - 1 by omega)
    omega
  obtain ⟨rest, pre⟩ : v.steps.take (n - 1) <+: v.steps.take (n' - 1) := List.take_prefix_take_left le
  rw [e, e']
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [earlier, Setting.chain, upTo, dropLast_take _ b, dropLast_take _ b', ← pre, List.map_append, starts_append]
    split_ifs
    · rw [List.take_left' (by simp)]
      rfl
    · exact List.take_nil
  · simp only [earlier, Setting.chain]
    rw [← List.map_take, List.take_range, min_eq_left h']
    rfl

theorem sum_last {β : Type} (L : List β) (F : β → Fin 16 → p.Party → X.R.K) :
    (L.map fun n => ((0, 0, 0, 0, F n) : X.Opens)).sum = (0, 0, 0, 0, fun i g => (L.map fun n => F n i g).sum) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [Prod.mk_add_mk, add_zero, List.map_cons, List.sum_cons]
    rfl
theorem spread_stream (γ : Wires X) (σ : Setting X.R) (j : p.Party) (u : View p) : spread (.step u) (streamOf C' γ σ j (.step u)).1 =
    ((0, 0, 0, 0, fun i g => if Released u i ∧ g ∈ u.list.signers then (bodyOf C' γ σ j u i).1 g else 0) : X.Opens) := by
  simp only [spread, streamOf, Label.gather, Pi.zero_apply, ite_self]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)))
  exact ite_self _
/-- The streams over the bodies below the height. -/
theorem streams_below (γ : Wires X) (σ : Setting X.R) (j : p.Party) {v : View p} {h : ℕ} (hh : h ≤ done v) :
    below h ((trail v).map fun l => spread l (streamOf C' γ σ j l).1).sum =
      below h ((0, 0, 0, 0, fun i g => if g ∈ v.list.signers then
        (γ (.hash (.body (bodyView v i) i j (σ.chain C' (bodyView v i) (secs γ v) i j)))).1 g else 0) : X.Opens) := by
  have first : spread (.list v.list) (streamOf C' γ σ j (.list v.list)).1 = 0 := spread_zero _
  rw [trail, List.map_cons, List.sum_cons, first, zero_add, List.map_map]
  simp only [comp_def, spread_stream]
  rw [sum_last]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))))
  simp only [below]
  refine if_ctx_congr Iff.rfl (fun hi => funext fun g => ?_) fun _ => rfl
  obtain ⟨n, a, b, e, r, one⟩ := bodyView_released (hi.trans_le hh)
  rw [← List.sum_toFinset _ List.nodup_range', sum_eq_single_of_mem n (List.mem_toFinset.2 (List.mem_range'_1.2 ⟨a, by omega⟩)) fun m hm ne => ?_]
  · rw [e]
    simp only [r, true_and, bodyOf, if_true, upTo_list]
    rfl
  · rw [List.mem_toFinset, List.mem_range'_1] at hm
    exact if_neg fun z => ne (one m hm.1 (by omega) z.1)
/-- The messages on a list are its terms, its pads and its streams. -/
theorem mail_sum (γ : Wires X) (α : Lates X) (W : Desk X.R) (o : Values X.R) (j : p.Party) (v : View p) (chals : List Chal) :
    ((trail v).map fun l => spread l (mailOf C C' γ α (W.setting chals) o j l)).sum =
      terms C' W o (secs γ v) v chals j + ∑ l ∈ v.list.signers.erase j, signed j l (padSum C γ α v s(j, l)) +
        ((trail v).map fun l => spread l (streamOf C' γ (W.setting chals) j l).1).sum := by
  simp only [mailOf, spread_add]
  rw [List.sum_map_add]
  refine congrArg (· + _) ?_
  refine (gathered_add j v (fun l O => term C' (W.setting chals) o 0 (secsOf γ l) j l O)
    fun l O => ∑ i ∈ O.erase j, signed j i (pad C γ α l s(j, i))).trans (congrArg₂ _ (gathered_congr j v fun l hl => ?_) ?_)
  · rcases mem_trail.1 hl with rfl | ⟨n, -, -, rfl⟩ <;> rfl
  · rw [gathered_pads j v (pad C γ α)]
    exact sum_congr rfl fun l _ => by rw [padSum_eq]

end RobustTables.After

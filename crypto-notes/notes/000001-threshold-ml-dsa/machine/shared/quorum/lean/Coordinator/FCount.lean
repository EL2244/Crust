import Coordinator.Count
/-! A phase with its disputes is a fair step of the count. -/
namespace Threshold.Count

/-- The called holders; those that are named, that the report counts as late, or neither (Z); those of Z without a key that returns nonces; the
claims (owner, sender, kind); whether a claim can be made, was asked for, was made, or was heard to the end as made; names and those left out
as late in each dispute. -/
structure Phase where
  (called named late Z lost : List Nat)
  done : Bool
  claims : List (Nat × Nat × Nat)
  (can asked made heard : Nat × Nat × Nat → Bool)
  (names leftOut : Nat × Nat × Nat → List Nat)
variable (p : Phase) (f : Nat) (bad faulty : List Nat) (wide : List Nat → Prop)
namespace Phase
/-- The rule of the calling program: i lacks a claim on a view tag or term, or 2f claims on echo tags of one kind. -/
def owes (i : Nat) : Bool := p.claims.any fun x => x.1 == i && (p.asked x && !p.made x) &&
  (![1, 2].contains x.2.2 || 2 * f ≤ p.claims.countP fun y => y.1 == i && y.2.2 == x.2.2 && (p.asked y && !p.made y))
def blamed : List Nat := p.named ++ p.claims.flatMap p.names
/-- The calling program may spare a holder that is late or owes a claim, and may leave out more parties as late. -/
def leftOutList (spared : Nat → Bool) (more : List Nat) : List Nat :=
  p.called.filter (fun i => !spared i && (p.late.contains i || p.owes f i)) ++ (p.claims.flatMap p.leftOut ++ more)
/-- The conclusions of finishes, finds and settles at the end of the phase, on their premises, read by hand: lists have no repeats; faulty holds
all that are corrupt, late, cut, unready, decline or lack the stored share, in the phase or a dispute; the others are the good ones, more than 2f;
fingerprints are true at honest ends (tables); asked means two deadlines, heard four after made; named also holds names on rows (judges)
and pairs. Stores are not cloned. -/
structure Known : Prop where
  finishes : p.named ⊆ bad ∧ ∀ i ∈ p.late, i ∈ p.called → i ∈ faulty
  claims : ∀ i ∈ p.called, i ∉ faulty → ∀ k, p.claims.countP (fun y => y.1 == i && y.2.2 == k && !p.can y) < 2 * f
  finds : 2 * f < (p.called.filter (· ∉ faulty)).length → wide p.Z → (∃ x ∈ p.claims, x.1 ∉ faulty ∧ x.2.1 ∈ p.Z ∧ x.2.2 = 0) ∨
    p.done = true ∧ ∀ i ∈ p.lost, (∃ x ∈ p.claims, x.1 = i ∧ x.2.1 ∈ p.Z ∧ x.2.2 ∉ [1, 2]) ∨
      ∃ k, 2 * f ≤ p.claims.countP fun y => y.1 == i && y.2.2 == k && p.called.contains y.2.1
  settles : ∀ x ∈ p.claims, p.names x ⊆ bad ∧ p.leftOut x ⊆ faulty ∧
    (x.1 ∉ faulty → x.2.2 ∉ [1, 2] ∨ p.can x → p.asked x → p.made x) ∧ (p.heard x → x.1 ∈ p.names x ∨ x.2.1 ∈ p.names x ∨ x.2.1 ∈ p.leftOut x)
/-- The called holders are wide, more than 2f of them are good, holders that were not called count as late or named (brands), nobody is
spared (so none has declined the request in time), and each claim on a called holder is asked for and, if made, heard. -/
def Strict (spared : Nat → Bool) : Prop := (∀ L, p.called ⊆ L → wide L) ∧ 2 * f < (p.called.filter (· ∉ faulty)).length ∧
  (∀ i, i ∈ p.Z ↔ i ∈ p.called ∧ i ∉ p.named ∧ i ∉ p.late) ∧ p.lost ⊆ p.Z ∧ (∀ i, spared i = false) ∧
  ∀ x ∈ p.claims, x.2.1 ∈ p.called → p.asked x ∧ (p.made x → p.heard x)
end Phase
/-- **The join.** A failure lacks the outcome or a key, its called holders were not out, and it is strict unless one of them goes out. -/
def Feeds : Prop := ∀ (p : Phase) N f bad faulty (wide : List Nat → Prop) (b : Ledger) spared more failed r, 0 < f → bad ⊆ faulty → more ⊆ faulty →
  p.Known f bad faulty wide → (failed = true → (p.done = false ∨ p.lost ≠ []) ∧ (∀ i ∈ p.called, i < N ∧ b.out i = false) ∧
    ((∃ i ∈ p.called, i ∈ p.blamed ++ p.leftOutList f spared more) ∨ p.Strict f faulty wide spared)) →
  b.fair N bad faulty (.run failed p.blamed (p.leftOutList f spared more) r) = true
/-- **Names from pairs.** If each pair holds a corrupt party, one with more than f distinct partners is corrupt. tables gives the premise for unequal rows, and
pairs for claims on a view tag or a term in one phase; both are joined by hand. -/
def PairsName : Prop := ∀ (pairs : List (Nat × Nat)) (bad L : List Nat) f i, (∀ x ∈ pairs, x.1 ∈ bad ∨ x.2 ∈ bad) → bad.length ≤ f →
  L.Nodup → f < L.length → (∀ j ∈ L, (i, j) ∈ pairs ∨ (j, i) ∈ pairs) → i ∈ bad

theorem feeds : Feeds := by
  intro p N f bad faulty wide b spared more failed r f0 sub mo ⟨⟨f1, f2⟩, d2, d3, j⟩ st
  have a : ∀ i ∈ p.blamed, i ∈ bad := fun i m => (List.mem_append.1 m).elim (f1 ·) fun m =>
    let ⟨x, u, v⟩ := List.mem_flatMap.1 m; (j x u).1 v
  have c : ∀ i ∈ p.leftOutList f spared more, i ∈ faulty := fun i m => Classical.byContradiction fun n => by
    rcases List.mem_append.1 m with m | m
    · obtain ⟨m, v⟩ := List.mem_filter.1 m
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, Phase.owes, List.any_eq_true, beq_iff_eq, Bool.not_eq_true',
        decide_eq_true_eq] at v
      obtain ⟨-, v | ⟨x, u, ⟨rfl, v⟩, y⟩⟩ := v
      · exact n (f2 i v m)
      rcases y with y | y
      · rw [(j x u).2.2.1 n (.inl fun e => by rw [List.contains_iff_mem.2 e] at y; cases y) v.1] at v; cases v.2
      · refine absurd (Nat.le_trans y (List.countP_mono_left fun y m e => ?_)) (Nat.not_le_of_lt (d2 _ m n x.2.2))
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at e ⊢
        exact ⟨e.1, Bool.eq_false_iff.2 fun k => by rw [(j y m).2.2.1 (e.1.1 ▸ n) (.inr k) e.2.1] at e; cases e.2.2⟩
    · obtain ⟨x, u, v⟩ := List.mem_flatMap.1 ((List.mem_append.1 m).resolve_right fun m => n (mo m))
      exact n ((j x u).2.1 v)
  simp only [Ledger.fair, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨⟨a, c⟩, Classical.or_iff_not_imp_left.2 fun n => ?_⟩
  obtain ⟨why, cl, st⟩ := st (Bool.of_not_eq_false n)
  suffices ∃ i ∈ p.called, i ∈ p.blamed ++ p.leftOutList f spared more from let ⟨i, u, v⟩ := this; ⟨i, v, cl i u⟩
  refine Classical.byContradiction fun no => ?_
  obtain ⟨wd, big, z, lz, sp, sch⟩ := st.resolve_left no
  have kept : ∀ i ∈ p.called, ¬ (p.late.contains i || p.owes f i) = true := fun i m y =>
    no ⟨i, m, List.mem_append_right _ (List.mem_append_left _ (List.mem_filter.2 ⟨m, by rw [sp, y]; rfl⟩))⟩
  have idle : ∀ x ∈ p.claims, x.1 ∈ p.called ∨ x.1 ∉ faulty → x.2.1 ∈ p.called → p.asked x = true ∧ p.made x = false := fun x u v y =>
    ⟨(sch x u y).1, Bool.eq_false_iff.2 fun k => by
      have in1 : ∀ i ∈ p.names x, i ∈ p.blamed := fun i m => List.mem_append_right _ (List.mem_flatMap.2 ⟨x, u, m⟩)
      rcases (j x u).2.2.2 ((sch x u y).2 k) with h | h | h
      · exact v.elim (fun v => no ⟨_, v, List.mem_append_left _ (in1 _ h)⟩) fun v => v (sub (a _ (in1 _ h)))
      · exact no ⟨_, y, List.mem_append_left _ (in1 _ h)⟩
      · exact no ⟨_, y, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨x, u, h⟩)))⟩⟩
  rcases d3 big (wd _ fun i m => (z i).2 ⟨m, fun y => no ⟨i, m, List.mem_append_left _ (List.mem_append_left _ y)⟩,
    fun y => kept i m (by simp [y])⟩) with ⟨x, u, g, y, k⟩ | ⟨dn, h⟩
  · have v := idle x u (.inr g) ((z _).1 y).1
    rw [(j x u).2.2.1 g (.inl (by rw [k]; decide)) v.1] at v; cases v.2
  obtain ⟨i, m⟩ := List.exists_mem_of_ne_nil _ (why.resolve_left (by rw [dn]; nofun))
  have ci := ((z i).1 (lz m)).1
  refine kept i ci (Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ?_)))
  rcases h i m with ⟨x, u, rfl, y, k⟩ | ⟨k, y⟩
  · exact ⟨x, u, by simpa [idle x u (.inl ci) ((z _).1 y).1] using .inl (by simpa using k)⟩
  · have w : ∀ x ∈ p.claims, (x.1 == i && x.2.2 == k && p.called.contains x.2.1) = true →
        (x.1 == i && x.2.2 == k && (p.asked x && !p.made x)) = true := fun x u e => by
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at e
      simp [e.1, idle x u (.inl (e.1.1 ▸ ci)) e.2]
    have y := Nat.le_trans y (List.countP_mono_left w)
    obtain ⟨x, u, e⟩ := List.countP_pos_iff.1 (Nat.lt_of_lt_of_le (by omega : 0 < 2 * f) y)
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    exact ⟨x, u, by simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]; exact ⟨⟨e.1.1, e.2⟩, .inr (e.1.2 ▸ y)⟩⟩
/-- The premises are met by a phase that fails: of four holders, 3 sends a false tag, 0 claims it, and 3 is left out as late. -/
theorem feeds_met : let p : Phase := ⟨[0, 1, 2, 3], [], [], [0, 1, 2, 3], [], false, [(0, 3, 0)], fun _ => true, fun _ => true,
      fun _ => true, fun _ => true, fun _ => [], fun _ => [3]⟩
    p.Known 1 [3] [3] ([0, 1, 2, 3] ⊆ ·) ∧ p.Strict 1 [3] ([0, 1, 2, 3] ⊆ ·) (fun _ => false) ∧ p.blamed ++ p.leftOutList 1 (fun _ => false) [] = [3] :=
  ⟨⟨by decide, fun _ _ _ _ => by simp, fun _ _ => .inl ⟨_, List.mem_cons_self, by decide⟩, by decide⟩,
    ⟨fun _ => id, by decide, by simp, by decide, fun _ => rfl, by decide⟩, by decide⟩
theorem pairs_name : PairsName := fun _ _ _ _ _ h l nd big p => Classical.byContradiction fun n =>
  Nat.not_le_of_lt big (Nat.le_trans (nd.length_le_of_subset fun j m => (p j m).elim (fun e => (h _ e).resolve_left n) fun e => (h _ e).resolve_right n) l)
end Threshold.Count

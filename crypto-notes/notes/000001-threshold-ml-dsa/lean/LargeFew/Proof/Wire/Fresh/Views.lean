import LargeFew.Proof.Wire.Fresh.Rows

/-! # Views, and what the record of the board keeps -/
noncomputable section
namespace LargeFew.Wire.Fresh
open Common Finset Function Classical
open MoulinTables (Name Position)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {v v' : View p} {i : ℕ}

theorem last_step (h : v.steps ≠ []) : ∃ y, v.steps = (before v).steps ++ [y] := ⟨_, (List.dropLast_append_getLast h).symm⟩
theorem told_eq {y} (e : v.steps = (before v).steps ++ [y]) : v.told = (before v).told ++ y.numbers := by simp only [View.told, e, List.flatMap_append]; simp
theorem picks_eq {y} (e : v.steps = (before v).steps ++ [y]) : v.picks = (before v).picks ++ y.picks := by simp only [View.picks, e, List.flatMap_append]; simp
theorem answered_eq : v.answered = (before v).told.length := rfl
theorem answered_le (v : View p) : v.answered ≤ v.told.length := by
  by_cases h : v.steps = []
  · simp [View.answered, h]
  · obtain ⟨y, e⟩ := last_step h; rw [told_eq e, answered_eq, List.length_append]; omega
theorem sound_last (h : Sound R v) : ∃ y, v.steps = (before v).steps ++ [y] ∧ y.numbers = numbers R (before v) y.said ∧ said R v = R.form y.said ∧
    (before v).told.length + y.numbers.length = (before v).picks.length := by
  obtain ⟨y, e⟩ := last_step h.steps
  have u : upTo v (before v).steps.length = before v := by simp only [upTo, before, List.dropLast_eq_take, List.length_take]; congr 2; omega
  have := h.told (before v).steps.length y (by rw [e]; simp)
  rw [u] at this
  exact ⟨y, e, this.1, by rw [said, e]; simp, this.2.2⟩
theorem told_len (h : Sound R v) : v.told.length = (before v).picks.length := by
  obtain ⟨y, e, -, -, l⟩ := sound_last h; rw [told_eq e, List.length_append, l]
theorem picks_le (v : View p) : (before v).picks.length ≤ v.picks.length := by
  by_cases h : v.steps = []
  · simp [View.picks, before, h]
  · obtain ⟨y, e⟩ := last_step h; rw [picks_eq e, List.length_append]; omega
theorem short16 (h : Sound R v) : v.list.positions.length ≤ 16 := h.short.2.trans (by unfold Profile.longest; split_ifs <;> omega)
theorem opens_iff (h : Sound R v) : Opens v i ↔ Masks (before v) i := by rw [Opens, Masks, told_len h, answered_eq]
theorem answers_iff : Answers v i ↔ Opens (before v) i := Iff.rfl
theorem before_steps (h : i < (before v).picks.length ∨ i < (before v).told.length) : (before v).steps ≠ [] := fun e => by
  simp [View.picks, View.told, e] at h
theorem lt_picks (h : Sound R v) (c : Masks v i ∨ Opens v i ∨ Answers v i) : i < v.picks.length := by
  have := told_len h; have := picks_le v; have := answered_le v
  rcases c with c | c | c <;> have := c.2 <;> omega
theorem lt_positions (h : Sound R v) (c : Masks v i ∨ Opens v i ∨ Answers v i) : i < v.list.positions.length := (lt_picks h c).trans_le h.short.1
theorem chal_before (h : i < (before v).picks.length) : chal (before v) i = chal v i := by
  obtain ⟨y, e⟩ := last_step (v := v) fun e => by simp [View.picks, before, e] at h
  simp only [chal, picks_eq e, List.getElem?_append_left h]
theorem told_before (h : i < (before v).told.length) : (before v).told.getD i 0 = v.told.getD i 0 := by
  obtain ⟨y, e⟩ := last_step (v := v) fun e => by simp [View.told, before, e] at h
  simp only [told_eq e, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem told_number (h : Sound R v) {i : Fin 16} (o : Opens v i) : v.told.getD i 0 = R.wide.number ((said R v).1 i) := by
  obtain ⟨y, e, n, s, l⟩ := sound_last h
  obtain ⟨a, b⟩ := o
  rw [answered_eq] at a; rw [told_len h] at b
  rw [told_eq e, List.getD_eq_getElem?_getD, List.getElem?_append_right a, n, s, numbers, List.getElem?_map, List.getElem?_range' (by omega)]
  simp [Nat.add_sub_cancel' a]
theorem at_mem (h : i < v.list.positions.length) : v.list.at i ∈ v.list.positions := by
  rw [Listing.at, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem kit_inj (h : Sound R v) {i i' : ℕ} (a : i < v.list.positions.length) (b : i' < v.list.positions.length) (e : (v.list.at i).kit = (v.list.at i').kit) :
    i = i' := by
  have n : (v.list.positions.map (·.kit)).Nodup := by
    have := h.items.1
    unfold Listing.items at this
    generalize v.list.positions = l at this
    induction l with
    | nil => simp
    | cons y l ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_flatMap] at this
      refine List.nodup_cons.2 ⟨fun m => ?_, ih this.2.2⟩
      obtain ⟨z, hz, e⟩ := List.mem_map.1 m
      exact this.2.1 ⟨z, hz, .inr (.inl (congrArg _ e.symm))⟩
  rw [Listing.at, Listing.at, List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b] at e
  exact (List.Nodup.getElem_inj_iff n (hi := by simpa using a) (hj := by simpa using b)).1 (by simpa using e)
/-- The group, the wire and the slot of a position. -/
theorem place (ok : Fine R C Cs C') (h : Sound R v) (fit : Fits v.list.coin.1) (hi : i < v.list.positions.length) :
    ∃ (g o : Fin p.most) (s : Slot R), (g, o) ∈ v.list.coin.1.pairs ∧ g ∈ v.list.coin.1.groups ∧ o ∈ v.list.coin.1.wires ∧ s.val < v.list.coin.1.slots ∧
      (v.list.at i).attempt = nameOf v.list.coin.1.attempts g s ∧ (v.list.at i).kit = nameOf v.list.coin.1.kits o s ∧
      ∀ (A : Type) [Zero A] (σ : Slot R → Rows R) (f : Rows R → Fin p.most → Fin p.most → Slot R → A), atPlace σ v.list i f = f (σ s) g o s := by
  obtain ⟨⟨g, o⟩, hz, s, hs, a, b⟩ := h.items.2 _ (at_mem hi)
  have k := (ok.rings.slots _ _ fit.1.2).2
  obtain ⟨c, d⟩ := mem_product.1 (fit.2.2.2 hz)
  refine ⟨g, o, ⟨s, hs.trans_le k⟩, hz, c, d, hs, a, b, fun A _ σ f => ?_⟩
  simp only [atPlace, a, b, Nat.unpair_pair]
  exact dif_pos ⟨g.2, o.2, hs.trans_le k⟩

variable (Cs) in
/-- The honest signers of a view. -/
abbrev hon (v : View p) : Finset p.Signer := v.list.signers \ Cs
variable (Cs) in
/-- All honest signers have sent on the view. -/
def Done (B : Sum.Rec R) (v : View p) : Prop := hon Cs v ⊆ B.who v ∧ (B.who v).Nonempty
variable (C Cs) in
structure Good (B : Sum.Rec R) : Prop where
  jobs : ∀ x, ∀ J ∈ B.jobs x, Fits x ∧ J.Ok C x
  handed : ∀ a x, (a, x) ∈ B.handed → a ∉ C ∧ B.jobs x ≠ none
  who : ∀ v, ∀ j ∈ B.who v, j ∈ hon Cs v ∧ Sound R v ∧ ((before v).steps ≠ [] → j ∈ B.who (before v)) ∧ B.jobs v.list.coin.1 ≠ none
  chain : ∀ v v', ∀ j ∈ B.who v, j ∈ B.who v' → v'.list.coin = v.list.coin → (∃ t, v' = upTo v t) ∨ ∃ t, v = upTo v' t
  kits : ∀ v, Done Cs B v → Sum.maskedKits v ⊆ B.kits
  uniq : ∀ v v' (i i' : Fin 16), Done Cs B v → Done Cs B v' → Masks v i → Masks v' i' → (v.list.at i).kit = (v'.list.at i').kit → v = v'
variable {B : Sum.Rec R} {k : ℕ}
theorem good_init : Good C Cs ({} : Sum.Rec R) :=
  ⟨nofun, nofun, by simp, by simp, fun _ h => by simpa using h.2, fun _ _ _ _ h => by simpa using h.2⟩
theorem done_step {j y d r} (a : B.Allows C Cs k (.step j v y d)) : Done Cs (B.after (.step j v y d) r) v' ↔ Done Cs B v' ∨ v' = v ∧ d ≠ none := by
  obtain ⟨a₁, a₂, -, -, -, a₆, -⟩ := a
  by_cases e : v' = v
  · subst e
    simp only [Done, Sum.Rec.after, update_self, insert_nonempty, and_true, true_and, a₆, subset_insert_iff]
    exact ⟨.inr, fun h => h.elim (fun h => (a₂ (h.1 a₁)).elim) id⟩
  · simp only [Done, Sum.Rec.after, update_of_ne e, e, false_and, or_false]
theorem not_done {j y d} (a : B.Allows C Cs k (.step j v y d)) : ¬ Done Cs B v := fun h => a.2.1 (h.1 a.1)
theorem mem_masked {i : Fin 16} (h : Masks v i) : (v.list.at i).kit ∈ Sum.maskedKits v := mem_image.2 ⟨i, by simp; exact ⟨i, h, rfl⟩, rfl⟩
theorem good_after (g : Good C Cs B) {x} (a : B.Allows C Cs k x) (r) : Good C Cs (B.after x r) := by
  cases x with
  | hand a' x J Ω done =>
    obtain ⟨a₁, -, a₃, a₄, -⟩ := a
    have up (y) (h : B.jobs y ≠ none) : update B.jobs x ((B.jobs x).or (some J)) y ≠ none := by
      by_cases e : y = x
      · subst e; simp
      · rwa [update_of_ne e]
    refine ⟨fun y J' h => ?_, fun b y h => ?_, fun v j h => ?_, g.chain, g.kits, g.uniq⟩
    · by_cases e : y = x
      · subst e
        simp only [Sum.Rec.after, update_self] at h
        cases q : B.jobs y with
        | none => rw [q] at h; cases h; exact ⟨a₃, a₄⟩
        | some J₀ => rw [q] at h; cases h; exact g.jobs _ _ q
      · exact g.jobs y J' (by simpa only [Sum.Rec.after, update_of_ne e] using h)
    · rcases h with h | h
      · cases h; exact ⟨a₁, by simp [Sum.Rec.after]⟩
      · exact ⟨(g.handed _ _ h).1, up _ (g.handed _ _ h).2⟩
    · exact ⟨(g.who v j h).1, (g.who v j h).2.1, (g.who v j h).2.2.1, up _ (g.who v j h).2.2.2⟩
  | step j v y d =>
    have dn {v'} := done_step (v' := v') (r := r) a
    obtain ⟨a₁, a₂, a₃, a₄, a₅, -, ⟨J, hJ, -⟩, a₈⟩ := id a
    have mem {u l} : l ∈ (B.after (.step j v y d) r).who u ↔ l ∈ B.who u ∨ u = v ∧ l = j := by
      by_cases e : u = v
      · subst e; simp [Sum.Rec.after, or_comm]
      · simp [Sum.Rec.after, e]
    have new (h : d ≠ none) : Disjoint (Sum.maskedKits v) B.kits := by obtain ⟨d', rfl⟩ := Option.ne_none_iff_exists'.1 h; exact (a₈ d' rfl).1
    refine ⟨g.jobs, g.handed, fun u l h => ?_, fun u u' l h h' e => ?_, fun u h => ?_, fun u u' i i' h h' m m' e => ?_⟩
    · rcases mem.1 h with h | ⟨rfl, rfl⟩
      · exact ⟨(g.who u l h).1, (g.who u l h).2.1, fun c => mem.2 (.inl ((g.who u l h).2.2.1 c)), (g.who u l h).2.2.2⟩
      · exact ⟨a₁, a₃, fun c => mem.2 (.inl (a₄ c)), by simp [Sum.Rec.after, show B.jobs _ = _ from hJ]⟩
    · rcases mem.1 h with c | ⟨c, c'⟩ <;> rcases mem.1 h' with b | ⟨b, b'⟩
      · exact g.chain u u' l c b e
      · exact .inr (b ▸ a₅ u (b' ▸ c) (b ▸ e.symm))
      · exact .inl (c ▸ a₅ u' (c' ▸ b) (c ▸ e))
      · exact .inl ⟨u.steps.length, by simp [upTo, b, c]⟩
    · simp only [Sum.Rec.after]
      rcases dn.1 h with c | ⟨c, c'⟩
      · split_ifs; exacts [g.kits u c, (g.kits u c).trans subset_union_left]
      · rw [if_neg c', c]; exact subset_union_right
    · rcases dn.1 h with a | ⟨a, c⟩ <;> rcases dn.1 h' with b | ⟨b, c'⟩
      · exact g.uniq u u' i i' a b m m' e
      · exact (disjoint_left.1 (b ▸ new c') (mem_masked m') (e ▸ g.kits u a (mem_masked m))).elim
      · exact (disjoint_left.1 (a ▸ new c) (mem_masked m) (e ▸ g.kits u' b (mem_masked m'))).elim
      · exact a.trans b.symm
  | _ => exact g
theorem Done.sound (g : Good C Cs B) (h : Done Cs B v) : Sound R v := let ⟨j, hj⟩ := h.2; (g.who v j hj).2.1
theorem Done.before (g : Good C Cs B) (h : Done Cs B v) (c : (before v).steps ≠ []) : Done Cs B (before v) :=
  ⟨fun j hj => (g.who v j (h.1 hj)).2.2.1 c, let ⟨j, hj⟩ := h.2; ⟨j, (g.who v j hj).2.2.1 c⟩⟩
theorem eq_of_before (g : Good C Cs B) (h : Done Cs B v) (h' : Done Cs B v') (e : before v = before v') : v = v' := by
  obtain ⟨j, hj⟩ := h.2
  have l : v.list = v'.list := (congrArg (fun u : View p => u.list) e :)
  have n : v.steps.length = v'.steps.length := by
    have := congrArg (·.steps.length) e
    have a := List.length_pos_iff.2 (Done.sound g h).steps; have b := List.length_pos_iff.2 (Done.sound g h').steps
    simp only [Wire.before, List.length_dropLast] at this; omega
  have full {u u' : View p} {t} (q : u' = upTo u t) (n : u.steps.length = u'.steps.length) : u = u' := by
    have : u.steps.take t = u.steps := List.take_of_length_le (by rw [q] at n; simp only [upTo, List.length_take] at n; omega)
    rw [q, upTo, this]
  rcases g.chain v v' j hj (h'.1 (by rw [hon, ← l]; exact (g.who v j hj).1)) (by rw [l]) with ⟨t, q⟩ | ⟨t, q⟩
  exacts [full q n, (full q n.symm).symm]
theorem uniq_opens (g : Good C Cs B) {i i' : Fin 16} (h : Done Cs B v) (h' : Done Cs B v') (o : Opens v i) (o' : Opens v' i')
    (e : (v.list.at i).kit = (v'.list.at i').kit) : v = v' := by
  have m := (opens_iff (Done.sound g h)).1 o; have m' := (opens_iff (Done.sound g h')).1 o'
  exact eq_of_before g h h' (g.uniq _ _ i i' (h.before g (before_steps (.inl m.2))) (h'.before g (before_steps (.inl m'.2))) m m' e)
theorem uniq_answers (g : Good C Cs B) {i i' : Fin 16} (h : Done Cs B v) (h' : Done Cs B v') (o : Answers v i) (o' : Answers v' i')
    (e : (v.list.at i).kit = (v'.list.at i').kit) : v = v' :=
  eq_of_before g h h' (uniq_opens g (h.before g (before_steps (.inr o.2))) (h'.before g (before_steps (.inr o'.2))) o o' e)

end LargeFew.Wire.Fresh

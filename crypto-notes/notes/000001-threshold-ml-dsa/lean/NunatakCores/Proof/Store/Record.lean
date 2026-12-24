import NunatakCores.Proof.Store.Code
/-! # What a call changes in the record, and which cells it touches -/
noncomputable section
namespace NunatakCores.Store
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Q : ℕ} {s : Seen p} {x : Ask p} {mode : ℕ → Mode}

/-- The items whose state a call sets. -/
def Marks (s : Seen p) : Ask p → Item p → Prop
  | .key, _ | .settle .., _ | .release _, _ => False
  | .nonce n .., y | .showNonce n, y => y = .nonce n
  | .block b _, y | .showBlock b, y => y = .block b
  | .enter _ π _, y => π.Names y
  | .spoil a, y => (s.tries a).plan.Names y
  | .low a b _, y => y = .block ((s.tries a).plan.block b)
  | .resp a _, y => y = .nonce (s.tries a).plan.nonce
/-- The state that it sets. -/
def newHold : Ask p → Hold
  | .enter a .. => .held a
  | .showNonce _ | .showBlock _ => .shown
  | .spoil a => .spoiled a
  | .low a _ c | .resp a c => .read a c
  | _ => .free
theorem hold_note (s : Seen p) (x : Ask p) (r : x.Shows) (y : Item p) :
    (s.note x r).hold y = if Marks s x y then newHold x else s.hold y := by
  cases x <;> simp only [Seen.note, Seen.mark, Marks, newHold] <;> first | exact (if_neg id).symm | congr
/-- The attempt on which a call after the entry acts. -/
def about : Ask p → Option Name
  | .spoil a | .settle a .. | .low a .. | .resp a _ | .release a => some a
  | _ => none
theorem entered (w : s.Wf Q) (h : s.Allows Q x) {a : Name} (e : about x = some a) : (s.tries a).number ≠ none := by
  have blank (f : (s.tries a).chal ≠ none) : (s.tries a).number ≠ none := fun n => f (by rw [w.blank a n])
  cases x <;> cases e
  · exact (w.held _ _ (h.2 _ (.inl rfl))).1
  · exact fun n => h.1 (by rw [w.blank a n])
  · exact blank h.1
  · exact blank h.1
  · obtain ⟨c, e, -⟩ := h; exact blank (by rw [e]; nofun)
theorem lawOf_note (h : s.Allows Q x) (r : x.Shows) {y : Item p} (hy : s.hold y ≠ .unborn) : lawOf (s.note x r) y = lawOf s y := by
  cases x with
  | nonce n v rest =>
    cases y with
    | nonce n' => simp only [lawOf, Seen.note]; rw [update_of_ne fun e : n' = n => hy (e ▸ h)]
    | block b => rfl
  | block b v =>
    cases y with
    | nonce n' => rfl
    | block b' => simp only [lawOf, Seen.note]; rw [update_of_ne fun e : b' = b => hy (e ▸ h)]
  | _ => cases y <;> rfl
theorem count_note (s : Seen p) (x : Ask p) (r : x.Shows) :
    (s.note x r).count = s.count ∨ (∃ a π R, x = .enter a π R) ∧ (s.note x r).count = s.count + 1 := by
  cases x
  case enter a π R => exact .inr ⟨⟨a, π, R, rfl⟩, rfl⟩
  all_goals exact .inl rfl
theorem count_le (s : Seen p) (x : Ask p) (r : x.Shows) : s.count ≤ (s.note x r).count := by
  rcases count_note s x r with e | ⟨-, e⟩ <;> omega
/-- Number and plan of an attempt that was entered stay. -/
theorem try_note (h : s.Allows Q x) (r : x.Shows) {a : Name} (ha : (s.tries a).number ≠ none) :
    ((s.note x r).tries a).number = (s.tries a).number ∧ ((s.note x r).tries a).plan = (s.tries a).plan := by
  cases x with
  | enter a' π R => simp only [Seen.note]; rw [update_of_ne fun e : a = a' => ha (e ▸ h.1)]; exact ⟨rfl, rfl⟩
  | settle a' msg ρ =>
    simp only [Seen.note]
    by_cases e : a = a'
    · subst e; rw [update_self]; exact ⟨rfl, rfl⟩
    · rw [update_of_ne e]; exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

/-- An item that nobody has read or shown. -/
def Live (s : Seen p) (y : Item p) : Prop := s.hold y = .free ∨ ∃ a, s.hold y = .held a
theorem Live.born {y : Item p} (h : Live s y) : s.hold y ≠ .unborn := by rcases h with e | ⟨a, e⟩ <;> rw [e] <;> nofun
theorem live_of_takes {y : Item p} (h : s.Takes y) : Live s y := h.imp id fun ⟨a, e, _⟩ => ⟨a, e⟩

/-- A call after the entry touches the cells of its attempt alone. -/
theorem touched_about {a : Name} (e : about x = some a) {i : Cell p} (t : Touched mode s x i) :
    (∃ o, i = home mode s a o) ∨ i = .dither a := by
  cases x <;> cases e
  exacts [t, t, .inl ⟨_, t⟩, .inl ⟨_, t⟩, t]
/-- The originals that such a call touches are held or read by its attempt. -/
theorem touched_own (h : s.Allows Q x) {a : Name} (e : about x = some a) {y : Item p} (t : Touched mode s x (.item y)) :
    ¬ Copied mode s a ∧ (s.hold y = .held a ∨ ∃ c, s.hold y = .read a c) := by
  have one {o} (t : Cell.item y = home mode s a o) : ¬ Copied mode s a ∧ y = itemAt (s.tries a).plan o := by
    unfold home at t
    split_ifs at t with c
    exact ⟨c, Cell.item.inj t⟩
  have all (t : (∃ o, Cell.item y = home mode s a o) ∨ Cell.item y = .dither a) : ¬ Copied mode s a ∧ (s.tries a).plan.Names y := by
    rcases t with ⟨o, t⟩ | t
    · exact ⟨(one t).1, (one t).2 ▸ names_at _ o⟩
    · cases t
  cases x <;> cases e
  · exact ⟨(all t).1, .inl (h.2 y (all t).2)⟩
  · exact ⟨(all t).1, .inl (h.2.2.1 y (all t).2)⟩
  · exact ⟨(one t).1, .inl ((one t).2 ▸ h.2)⟩
  · exact ⟨(one t).1, .inl ((one t).2 ▸ h.2)⟩
  · obtain ⟨c, -, h⟩ := h; exact ⟨(all t).1, .inr ⟨c, h y (all t).2⟩⟩
/-- The originals that another call touches are those whose state it sets, and an entry on copies touches none. -/
theorem touched_other (e : about x = none) {y : Item p} (t : Touched mode s x (.item y)) :
    Marks s x y ∧ ∀ a π R, x = .enter a π R → ¬ (mode s.count).Copies := by
  cases x with
  | key => exact t.elim
  | nonce => exact ⟨Cell.item.inj t, nofun⟩
  | block => exact ⟨Cell.item.inj t, nofun⟩
  | showNonce => exact ⟨Cell.item.inj t, nofun⟩
  | showBlock => exact ⟨Cell.item.inj t, nofun⟩
  | enter a π R =>
    rcases t with ⟨o, t⟩ | t
    · unfold Mode.target at t
      split_ifs at t with c
      exact ⟨(Cell.item.inj t : y = _) ▸ names_at π o, fun _ _ _ _ => c⟩
    · cases t
  | _ => cases e

theorem frame {ι β α : Type} {late S : ι → Prop} {D : Code ι β α} (h : Within S D) (c : ι → PMF β) :
    ∀ r ∈ (lawWith (store late) D c).support, ∀ i, ¬ S i → r.2 i = c i := by
  intro r hr i hi
  by_contra ne
  have := h.agree late (c := c) (c' := c) (fun _ _ => rfl) (fun r => ind (r.2 i ≠ c i)) (fun _ => 0) (fun _ => ind_le_one _)
    fun a b t => (ind_neg fun e => e (t.2.2 i hi).1).le
  rw [mean_const, mul_zero, add_zero, nonpos_iff_eq_zero, mean_ind_eq_zero] at this
  exact this r hr ne

/-! ## Before attempt `k` starts, unread items are not yet drawn -/
variable (g : Bytes → Out) (key : Key) (flat : ℕ → Prop)
/-- The cell of each unread item holds its distribution. -/
def Unread (s : Seen p) (c : Cells p) : Prop := ∀ y, Live s y → c (.item y) = lawOf s y
theorem unread_first : Unread ({} : Seen p) first.2 := fun _ h => (h.born rfl).elim
theorem law_nonce (n v rest) (m) (c : Cells p) : lawWith (store fun _ => True) (code g key mode flat (.nonce n v rest) s m) c =
    (unif (Vec 5 (ZMod 8))).map fun r => ((r, m), update c (.item (.nonce n)) ((Birth.again ⟨v, rest, r⟩).map asN)) := by
  simp only [code, lawWith_seq, lawWith_sample, PMF.bind_map, comp_def, law_put_late (fun _ => True) trivial, PMF.pure_bind,
    lawWith_pure]
  rfl
theorem law_block (b v) (m) (c : Cells p) : lawWith (store fun _ => True) (code g key mode flat (.block b v) s m) c =
    .pure (((), m), update c (.item (.block b)) ((newCore v).map asC)) := by
  simp only [code, lawWith_seq, law_put_late (fun _ => True) trivial, PMF.pure_bind, lawWith_pure]
/-- A new item gets its distribution. -/
theorem born_law (hx : newHold x = .free) (m) (c : Cells p) :
    ∀ r ∈ (lawWith (store fun _ => True) (code g key mode flat x s m) c).support, ∀ y, Marks s x y →
      r.2 (.item y) = lawOf (s.note x r.1.1) y := by
  intro r hr y hy
  cases x with
  | nonce n v rest =>
    rw [law_nonce] at hr
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    cases (hy : y = _)
    simp only [update_self, lawOf, Seen.note]
  | block b v =>
    rw [law_block] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    cases (hy : y = _)
    simp only [update_self, lawOf, Seen.note]
  | key => exact hy.elim
  | settle => exact hy.elim
  | release => exact hy.elim
  | _ => cases hx
theorem Unread.step {k : ℕ} (hm : ∀ j < k, (mode j).Copies) (w : s.Wf Q) (h : s.Allows Q x) {c : Cells p} (u : Unread s c) (m) :
    ∀ r ∈ (lawWith (store fun _ => True) (code g key mode flat x s m) c).support, (s.note x r.1.1).count ≤ k →
      Unread (s.note x r.1.1) r.2 := by
  intro r hr hk y hy
  have keep (l : Live s y) (t : ¬ Touched mode s x (.item y)) : r.2 (.item y) = lawOf (s.note x r.1.1) y := by
    rw [frame (within_code g key mode flat x s m) c r hr _ t, lawOf_note h _ l.born, u y l]
  have hy' := hy
  unfold Live at hy'
  rw [hold_note] at hy'
  cases e : about x with
  | some a =>
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (entered w h e)
    have cp : Copied mode s a := ⟨j, hj, hm j ((w.below a j hj).trans_le ((count_le s x _).trans hk))⟩
    refine keep ?_ fun t => (touched_own h e t).1 cp
    split_ifs at hy' with mk
    · cases x <;> cases e <;> first | exact mk.elim | (rcases hy' with e | ⟨_, e⟩ <;> cases e)
    · exact hy'
  | none =>
    by_cases mk : Marks s x y
    · rw [if_pos mk] at hy'
      rcases hy' with f | ⟨a, f⟩
      · exact born_law g key flat f m c r hr y mk
      · cases x <;> cases f
        exact keep (live_of_takes (h.2.2 y mk)) fun t => (touched_other e t).2 _ _ _ rfl (hm _ hk)
    · rw [if_neg mk] at hy'
      exact keep hy' fun t => mk (touched_other e t).1
end NunatakCores.Store

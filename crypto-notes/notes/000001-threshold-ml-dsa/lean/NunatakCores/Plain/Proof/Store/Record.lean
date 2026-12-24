import NunatakCores.Plain.Proof.Store.Code
import NunatakCores.Proof.Store.Record
/-! # What a call changes in the record, and which cells it touches -/
noncomputable section
namespace NunatakCores.Plain.Store
open Classical Function Common Common.KeyOnly
open NunatakCores.Store hiding lawOf laws laws_setting Mode modes mix_eq Copied home putItems getDraw reading entering lowOf code Touched
  within_putItems within_getDraw within_reading target_real target_copy target_redraw target_false target_true within_code worth worth_late
  Link Flat Apart stepBlind_of value_image each_laws law_putItems law_reading
  Marks newHold hold_note about entered lawOf_note count_note count_le try_note Live live_of_takes touched_about touched_own touched_other
  Unread unread_first law_nonce law_block born_law
open scoped ENNReal
variable {p : Profile} {ω : Widths} {Q : ℕ} {s : Seen p} {x : Ask p} {mode : ℕ → Mode}

/-- The items whose state a call sets. -/
def Marks (s : Seen p) : Ask p → Item p → Prop
  | .arc .., _ | .settle .., _ | .release _, _ => False
  | .nonce n .., y | .early n _, y | .showNonce n, y => y = .nonce n
  | .block b _, y | .showBlock b, y => y = .block b
  | .enter _ π, y => π.Names y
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
def about (s : Seen p) : Ask p → Option Name
  | .arc n .. => some (s.holder n)
  | .spoil a | .settle a .. | .low a .. | .resp a _ | .release a => some a
  | _ => none
theorem entered (w : s.Wf ω Q) (h : s.Allows ω Q x) {a : Name} (e : about s x = some a) : (s.tries a).number ≠ none := by
  have blank (f : (s.tries a).chal ≠ none) : (s.tries a).number ≠ none := fun n => f (by rw [w.blank a n])
  cases x <;> cases e
  · obtain ⟨a, e⟩ := h.1; rw [Seen.holder_eq e]; exact (w.holder e).1
  · exact (w.held _ _ (h.2 _ (.inl rfl))).1
  · exact (w.held _ _ (h.2.1 _ (.inl rfl))).1
  · exact blank h.1
  · exact blank h.1
  · obtain ⟨c, e, -⟩ := h; exact blank (by rw [e]; nofun)
theorem lawOf_note (h : s.Allows ω Q x) (r : x.Shows) {y : Item p} (hy : s.hold y ≠ .unborn)
    (hx : ∀ n v U, x = .arc n v U → y ≠ .nonce n) : lawOf (s.note x r) y = lawOf s y := by
  cases x with
  | nonce n =>
    cases y with
    | nonce n' => simp only [lawOf, Seen.note]; rw [update_of_ne fun e : n' = n => hy (e ▸ h.1)]
    | block b => rfl
  | early n =>
    cases y with
    | nonce n' => simp only [lawOf, Seen.note]; rw [update_of_ne fun e : n' = n => hy (e ▸ h)]
    | block b => rfl
  | arc n v U =>
    cases y with
    | nonce n' => simp only [lawOf, Seen.note]; rw [update_of_ne fun e : n' = n => hx n v U rfl (e ▸ rfl)]
    | block b => rfl
  | block b v =>
    cases y with
    | nonce n' => rfl
    | block b' => simp only [lawOf, Seen.note]; rw [update_of_ne fun e : b' = b => hy (e ▸ h)]
  | _ => cases y <;> rfl
theorem count_note (s : Seen p) (x : Ask p) (r : x.Shows) :
    (s.note x r).count = s.count ∨ (∃ a π, x = .enter a π) ∧ (s.note x r).count = s.count + 1 := by
  cases x
  case enter a π => exact .inr ⟨⟨a, π, rfl⟩, rfl⟩
  all_goals exact .inl rfl
theorem count_le (s : Seen p) (x : Ask p) (r : x.Shows) : s.count ≤ (s.note x r).count := by
  rcases count_note s x r with e | ⟨-, e⟩ <;> omega
/-- Number and plan of an attempt that was entered stay. -/
theorem try_note (h : s.Allows ω Q x) (r : x.Shows) {a : Name} (ha : (s.tries a).number ≠ none) :
    ((s.note x r).tries a).number = (s.tries a).number ∧ ((s.note x r).tries a).plan = (s.tries a).plan := by
  cases x with
  | enter a' π => simp only [Seen.note]; rw [update_of_ne fun e : a = a' => ha (e ▸ h.1)]; exact ⟨rfl, rfl⟩
  | settle a' msg ρ =>
    simp only [Seen.note]
    by_cases e : a = a'
    · subst e; rw [update_self]; exact ⟨rfl, rfl⟩
    · rw [update_of_ne e]; exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

/-- An item that nobody has read or shown. -/
def Live (s : Seen p) (y : Item p) : Prop := s.hold y = .free ∨ ∃ a, s.hold y = .held a
theorem Live.born {y : Item p} (h : Live s y) : s.hold y ≠ .unborn := by rcases h with e | ⟨a, e⟩ <;> rw [e] <;> nofun
theorem live_of_takes {y : Item p} (h : s.Takes y) : Live s y := h

/-- A call after the entry touches the cells of its attempt alone. -/
theorem touched_about {a : Name} (e : about s x = some a) {i : Cell p} (t : Touched mode s x i) :
    ((∃ o, i = home mode s a o) ∨ i = .dither a) ∨ ∃ y, i = .item y := by
  cases x <;> cases e
  exacts [t.imp (fun t => .inl ⟨_, t⟩) fun t => ⟨_, t⟩, .inl t, .inl t, .inl (.inl ⟨_, t⟩), .inl (.inl ⟨_, t⟩), .inl t]
/-- The originals that such a call touches are held or read by its attempt. -/
theorem touched_own (w : s.Wf ω Q) (h : s.Allows ω Q x) {a : Name} (e : about s x = some a) {y : Item p} (t : Touched mode s x (.item y)) :
    (¬ Copied mode s a ∨ ∃ n v U, x = .arc n v U ∧ y = .nonce n) ∧ (s.hold y = .held a ∨ ∃ c, s.hold y = .read a c) := by
  have one {o} (t : Cell.item y = home mode s a o) : ¬ Copied mode s a ∧ y = itemAt (s.tries a).plan o := by
    unfold home at t
    split_ifs at t with c
    exact ⟨c, Cell.item.inj t⟩
  have all (t : (∃ o, Cell.item y = home mode s a o) ∨ Cell.item y = .dither a) : ¬ Copied mode s a ∧ (s.tries a).plan.Names y := by
    rcases t with ⟨o, t⟩ | t
    · exact ⟨(one t).1, (one t).2 ▸ names_at _ o⟩
    · cases t
  cases x <;> cases e
  · rename_i n v U
    obtain ⟨a, e⟩ := h.1
    have : y = .nonce n := t.elim (fun t => (one t).2.trans (by rw [Seen.holder_eq e, itemAt_zero, (w.holder e).2])) Cell.item.inj
    exact ⟨.inr ⟨n, v, U, rfl, this⟩, .inl (by rw [this, Seen.holder_eq e, e])⟩
  · exact ⟨.inl (all t).1, .inl (h.2 y (all t).2)⟩
  · exact ⟨.inl (all t).1, .inl (h.2.1 y (all t).2)⟩
  · exact ⟨.inl (one t).1, .inl ((one t).2 ▸ h.2)⟩
  · exact ⟨.inl (one t).1, .inl ((one t).2 ▸ h.2)⟩
  · obtain ⟨c, -, h⟩ := h; exact ⟨.inl (all t).1, .inr ⟨c, h y (all t).2⟩⟩
/-- The originals that another call touches are those whose state it sets, and an entry on copies touches none. -/
theorem touched_other (e : about s x = none) {y : Item p} (t : Touched mode s x (.item y)) :
    Marks s x y ∧ ∀ a π, x = .enter a π → ¬ (mode s.count).Copies := by
  cases x with
  | nonce => exact ⟨Cell.item.inj t, nofun⟩
  | early => exact ⟨Cell.item.inj t, nofun⟩
  | block => exact ⟨Cell.item.inj t, nofun⟩
  | showNonce => exact ⟨Cell.item.inj t, nofun⟩
  | showBlock => exact ⟨Cell.item.inj t, nofun⟩
  | enter a π =>
    rcases t with ⟨o, t⟩ | t
    · unfold Mode.target at t
      split_ifs at t with c
      exact ⟨(Cell.item.inj t : y = _) ▸ names_at π o, fun _ _ _ => c⟩
    · cases t
  | _ => cases e

/-! ## Before attempt `k` starts, unread items are not yet drawn -/
variable (g : Bytes → Out) (key : Key) (flat : ℕ → Prop) (turn : Option ℕ → Turn)
/-- The cell of each unread item holds its distribution. -/
def Unread (s : Seen p) (c : Cells p) : Prop := ∀ y, Live s y → c (.item y) = lawOf s y
theorem unread_first : Unread ({} : Seen p) first.2 := fun _ h => (h.born rfl).elim
theorem law_nonce (n v v' U) (m) (c : Cells p) : lawWith (store fun _ => True) (code ω g key mode flat turn (.nonce n v v' U) s m) c =
    (unif (Vec 5 (ZMod 8))).map fun r => ((r, m), update c (.item (.nonce n)) ((turned v v' U r).map asN)) := by
  simp only [code, arcing, lawWith_map, PMF.map_bind, PMF.pure_map, lawWith_seq, lawWith_sample, PMF.bind_map, comp_def, law_put_late (fun _ => True) trivial, PMF.pure_bind,
    lawWith_pure]
  rfl
theorem law_early (n v) (m) (c : Cells p) : lawWith (store fun _ => True) (code ω g key mode flat turn (.early n v) s m) c =
    .pure (((), m), update c (.item (.nonce n)) ((newNonce v).map asN)) := by
  simp only [code, lawWith_seq, law_put_late (fun _ => True) trivial, PMF.pure_bind, lawWith_pure]
/-- After `g` shows on a copy, the original holds its new distribution. -/
theorem arc_law {n v U} (cp : Copied mode s (s.holder n)) (m) (c : Cells p) :
    ∀ r ∈ (lawWith (store fun _ => True) (code ω g key mode flat turn (.arc n v U) s m) c).support,
      r.2 (.item (.nonce n)) = lawOf (s.note (.arc n v U) r.1.1) (.nonce n) := by
  intro r hr
  simp only [code, if_pos cp, mem_lawWith_seq, mem_lawWith_map, law_put_late (fun _ => True) trivial, PMF.mem_support_pure_iff] at hr
  obtain ⟨z, -, _, rfl, rfl⟩ := hr
  simp only [update_self, lawOf, Seen.note, turned]
theorem law_block (b v) (m) (c : Cells p) : lawWith (store fun _ => True) (code ω g key mode flat turn (.block b v) s m) c =
    .pure (((), m), update c (.item (.block b)) ((newCore v).map asC)) := by
  simp only [code, lawWith_seq, law_put_late (fun _ => True) trivial, PMF.pure_bind, lawWith_pure]
/-- A new item gets its distribution. -/
theorem born_law (hx : newHold x = .free) (m) (c : Cells p) :
    ∀ r ∈ (lawWith (store fun _ => True) (code ω g key mode flat turn x s m) c).support, ∀ y, Marks s x y →
      r.2 (.item y) = lawOf (s.note x r.1.1) y := by
  intro r hr y hy
  cases x with
  | early n v =>
    rw [law_early] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    cases (hy : y = _)
    simp only [update_self, lawOf, Seen.note]
    rfl
  | nonce n v v' U =>
    rw [law_nonce] at hr
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    cases (hy : y = _)
    simp only [update_self, lawOf, Seen.note, turned]
  | block b v =>
    rw [law_block] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    cases (hy : y = _)
    simp only [update_self, lawOf, Seen.note]
  | arc => exact hy.elim
  | settle => exact hy.elim
  | release => exact hy.elim
  | _ => cases hx
theorem Unread.step {k : ℕ} (hm : ∀ j < k, (mode j).Copies) (w : s.Wf ω Q) (h : s.Allows ω Q x) {c : Cells p} (u : Unread s c) (m) :
    ∀ r ∈ (lawWith (store fun _ => True) (code ω g key mode flat turn x s m) c).support, (s.note x r.1.1).count ≤ k →
      Unread (s.note x r.1.1) r.2 := by
  intro r hr hk y hy
  have keep (l : Live s y) (t : ¬ Touched mode s x (.item y)) : r.2 (.item y) = lawOf (s.note x r.1.1) y := by
    rw [frame (within_code ω g key mode flat turn x s m) c r hr _ t, lawOf_note h _ l.born (by rintro n v U rfl rfl; exact t (.inr rfl)), u y l]
  have hy' := hy
  unfold Live at hy'
  rw [hold_note] at hy'
  cases e : about s x with
  | some a =>
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (entered w h e)
    have cp : Copied mode s a := ⟨j, hj, hm j ((w.below a j hj).trans_le ((count_le s x _).trans hk))⟩
    by_cases t : Touched mode s x (.item y)
    · obtain ⟨n, v, U, rfl, rfl⟩ := (touched_own w h e t).1.resolve_left (not_not.2 cp)
      cases e
      exact arc_law g key flat turn cp m c r hr
    refine keep ?_ t
    split_ifs at hy' with mk
    · cases x <;> cases e <;> first | exact mk.elim | (rcases hy' with e | ⟨_, e⟩ <;> cases e)
    · exact hy'
  | none =>
    by_cases mk : Marks s x y
    · rw [if_pos mk] at hy'
      rcases hy' with f | ⟨a, f⟩
      · exact born_law g key flat turn f m c r hr y mk
      · cases x <;> cases f
        exact keep (live_of_takes (h.2.2 y mk)) fun t => (touched_other e t).2 _ _ rfl (hm _ hk)
    · rw [if_neg mk] at hy'
      exact keep hy' fun t => mk (touched_other e t).1
end NunatakCores.Plain.Store

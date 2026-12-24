import OutsideTables.Proof.Wire.Ties.Calls

/-! # Messages that complete no label, and the last messages of List, Mask and Open -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Fp)
open MoulinTables.Wire.Locks (each_held)
open Screens (Done Next)
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {B B' : Board R} {K : Coarse R} {S : Side R} {F : Cells R}
  {j : p.Holder}

theorem send_first {l : Label R} (hj : j ∉ B.who l) : (lockForm C Cs False).send j l B =
    sample (unif (Seeds p)) >>= fun e₀ => sample (unif l.Msg) >>= lockBy C Cs j l B e₀ := by
  cases l <;> (simp only [lockForm, fake_eq, if_neg hj, bind_assoc]; rfl)
theorem send_again {l : Label R} (hj : j ∈ B.who l) : ∃ s : Seeds p → _, (lockForm C Cs False).send j l B =
    sample (unif (Seeds p)) >>= fun e₀ => pure (B.sent l j, { B with settled := s e₀ }) := by
  cases l <;> (simp only [lockForm, fake_eq, if_pos hj, pure_bind]; exact ⟨_, rfl⟩)
theorem lockBy_early {l : Label R} (h : ¬ (l.listing.signers \ Cs).erase j ⊆ B.who l) (e₀ u) :
    ∃ s, lockBy C Cs j l B e₀ u = pure (u, { B.note j l u with settled := s }) := by
  simp only [lockBy, fakeWith, if_neg h, pure_bind]; exact ⟨_, rfl⟩
/-- A first message that sets nothing. -/
theorem Rel.quiet (h : Rel C Cs cap B K B' S F) {l : Label R} (a : B.Allows C Cs cap (.send j l)) (hj : j ∉ B.who l) {m B₂'}
    (e : B.note j l m = strip B₂') (s : B₂'.set = B'.set) : Rel C Cs cap (B.note j l m) K B₂' S F :=
  h.frame (Screens.next_note hj m) (h.tidy.note a m) e s
theorem who_eq (h : Rel C Cs cap B K B' S F) : B'.who = B.who ∧ B'.sent = B.sent ∧ B'.desk = B.desk := by rw [h.board]; exact ⟨rfl, rfl, rfl⟩
theorem last_iff (h : Rel C Cs cap B K B' S F) {l : Label R} : Last C Cs cap B' j l ↔ Last C Cs cap B j l := by rw [h.board, last_strip]

theorem swapEarly : SwapEarly := fun p R C Cs cap j l _ B K B' S F h _ n => by
  have n' : ¬ Last C Cs cap B' j l := fun c => n ((last_iff h).1 c)
  refine agree_plain (first_quiet (if_neg n) ?_) ((second_quiet (x := .send j l) (if_neg n')).trans ?_) h fun a r _ => ?_
  · cases l <;> first | rfl | exact if_neg n
  · cases l <;> first | rfl | exact if_neg n'
  simp only [lock, board, if_pos a, if_pos (allowed h a)]
  obtain ⟨w, s, -⟩ := who_eq h
  by_cases hj : j ∈ B.who l
  · obtain ⟨t, e⟩ := send_again (C := C) (Cs := Cs) (w ▸ hj : j ∈ B'.who l)
    have := r.tidy.congr (B' := B) rfl rfl rfl rfl rfl subset_rfl
    simp only [e, screenForm, sendBy, if_pos hj, up_bind, up_sample, up_pure]
    exact Until.draw_right _ fun e₀ => .pure ⟨by rw [s], r.frame this.2 this.1 (by rw [h.board]; rfl) rfl⟩
  · have o : ¬ (l.listing.signers \ Cs).erase j ⊆ B.who l := fun c => n ⟨a, hj, c⟩
    simp only [send_first (w ▸ hj : j ∉ B'.who l), screenForm, sendBy, if_neg hj, if_neg o, up_bind, up_sample, pure_bind]
    refine Until.draw_right _ fun e₀ => Until.draw _ fun u => ?_
    obtain ⟨t, e⟩ := lockBy_early (C := C) (w ▸ o : ¬ _ ⊆ B'.who l) e₀ u
    rw [e]
    exact .pure ⟨rfl, r.quiet a hj (by rw [h.board]; rfl) rfl⟩

/-! ## Mask and Open -/
theorem swap_mask {l i π} : Agree (R := R) C Cs cap (.send j (.mask l i π)) (Last C Cs cap · j (.mask l i π)) := fun B K B' S F h _ n => by
  have n' := (last_iff h).2 n
  refine agree_plain (first_quiet (if_pos n) rfl) (second_quiet (if_pos n')) h fun a r nb => ?_
  obtain rfl := h.board
  simp only [lock, board, if_pos a, if_pos n'.1, send_first n'.2.1, screenForm, sendBy, if_neg n.2.1, if_pos n.2.2, up_bind, up_sample, lockBy, fakeWith,
    if_pos n'.2.2, map_eq_pure_bind, bind_assoc, pure_bind, up_pure]
  refine Until.draw_right _ fun e₀ => Until.draw _ fun u => (read_rest r nb B'.desk (.mask l i π)).bind ?_
  rintro x K₁ _ F₁ - ⟨rfl, q⟩
  exact .pure ⟨rfl, q.1.quiet a n.2.1 rfl rfl⟩
theorem swap_open {l i π v} : Agree (R := R) C Cs cap (.send j (.open l i π v)) (Last C Cs cap · j (.open l i π v)) := fun B K B' S F h _ n => by
  have n' := (last_iff h).2 n
  refine agree_plain (first_quiet (if_pos n) rfl) (second_quiet (if_pos n')) h fun a r nb => ?_
  obtain rfl := h.board
  simp only [lock, board, if_pos a, if_pos n'.1, send_first n'.2.1, screenForm, sendBy, if_neg n.2.1, if_pos n.2.2, up_bind, up_sample, lockBy, fakeWith,
    if_pos n'.2.2, map_eq_pure_bind, bind_assoc, pure_bind, up_pure]
  exact Until.draw_right _ fun e₀ => Until.draw _ fun u => .pure ⟨rfl, r.quiet a n.2.1 rfl rfl⟩

/-! ## List -/
/-- Values that are set in a row, each to what the first board holds. -/
theorem fold_put {ι : Type} (z : ι → Oracle R) (v : (t : ι) → (z t).Val) (L : List ι) (M : Notes R) (h : ∀ t ∈ L, K (gc (z t)) = some (v t)) :
    let M' := L.foldl (fun M t => M.put (z t) (v t)) M
    M' = { M with set := M'.set } ∧ (∀ y w, M'.set y = some w → M.set y = some w ∨ K (gc y) = some w ∧ ∃ t ∈ L, y = z t) ∧
      ∀ y, M'.set y = none → M.set y = none ∧ ∀ t ∈ L, y ≠ z t := by
  induction L generalizing M with
  | nil => exact ⟨rfl, fun _ _ => .inl, fun _ e => ⟨e, nofun⟩⟩
  | cons t L ih =>
    obtain ⟨a, b, c⟩ := ih (M.put (z t) (v t)) fun s m => h s (List.mem_cons_of_mem _ m)
    refine ⟨a, fun y w e => ?_, fun y e => ?_⟩
    · rcases b y w e with k | ⟨k, s, m, q⟩
      · by_cases q : y = z t
        · subst q
          have : v t = w := Option.some.inj ((update_here M.set _ _).symm.trans k)
          exact .inr ⟨this ▸ h t List.mem_cons_self, t, List.mem_cons_self, rfl⟩
        · exact .inl ((update_off q _).symm.trans k)
      · exact .inr ⟨k, s, List.mem_cons_of_mem _ m, q⟩
    · have q : y ≠ z t := fun q => by subst q; cases (update_here M.set _ _).symm.trans (c _ e).1
      exact ⟨(update_off q _).symm.trans (c y e).1, List.forall_mem_cons.2 ⟨q, (c y e).2⟩⟩
/-- The seeds of the honest keepers show. -/
theorem Rel.sown (h : Rel C Cs cap B K B' S F) {n : Name} {k : p.Helper → Word} (hk : ∀ a, F (.inl (.seed n a)) = some (k a))
    {s : (z : Oracle R) → Option z.Val} (a : ∀ y w, s y = some w → B'.set y = some w ∨ K (gc y) = some w ∧
      ∃ t, p.keeper (.coin n) t ∉ C ∧ y = .commit n (p.keeper (.coin n) t) (k (p.keeper (.coin n) t)))
    (b : ∀ y, s y = none → B'.set y = none ∧ ∀ t, p.keeper (.coin n) t ∉ C → y ≠ .commit n (p.keeper (.coin n) t) (k (p.keeper (.coin n) t))) :
    Rel C Cs cap B K { B' with set := s } (S.opens (named C (.coin n) (.seed n))) F := by
  refine ⟨h.board, h.tidy, h.rows, h.macs, h.attempt, h.coin, fun y q => ?_, fun y q => ?_, fun y q => (h.asked y q).imp_right .inl, fun c q => ?_,
    fun y r o => h.hidden y r fun c => o (.inl c), fun m q => (h.ahead m q).imp_left fun ⟨x, c⟩ => ⟨x, .inl c⟩, fun m x q => h.released m x ?_⟩
  · rcases e : s y with _ | w
    · have : ¬ Real F y ∨ (guess y).1 ∈ S.opened := by
        rcases q with q | q | ⟨t, ht, q⟩
        exacts [.inl q, .inr q, .inl fun r => by
          cases y <;> cases q
          exact (b _ e).2 t ht (by rw [Option.some.inj (r.symm.trans (hk _))])]
      rw [h.agree y this]
      simp only [view, e, (b y e).1]
    · have : K (gc y) = some w := (a y w e).elim (fun k => by
        have := h.set y (by rw [k]; nofun)
        rw [h.agree y (.inr this.2), view, k]; rfl) (·.1)
      simp only [view, e, this]; rfl
  · obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 q
    rcases a y w e with k | ⟨-, t, ht, rfl⟩
    exacts [(h.set y (by rw [k]; nofun)).imp_right .inl, ⟨hk _, .inr ⟨t, ht, rfl⟩⟩]
  · rcases q with q | ⟨t, -, rfl⟩
    exacts [h.opened c q, ⟨by rw [hk]; nofun, trivial⟩]
  · rcases q with q | ⟨t, -, q⟩
    exacts [q, nomatch q]
theorem swap_list (T : Touch) {l} : Agree (R := R) C Cs cap (.send j (.list l)) (Last C Cs cap · j (.list l)) := fun B K B' S F h _ n => by
  have n' := (last_iff h).2 n
  obtain rfl := h.board
  have job : (strip B').jobs (batch (.coin l.coin)) ≠ none := by obtain ⟨J, e, -⟩ := n.1.2.2.1; rw [e]; nofun
  simp only [first, second, touched, if_pos n, if_pos n', if_pos n.1, if_pos n'.1, List.forM, bind_assoc, pure_bind, after, bind_pure,
    rowed, mid, naming]
  refine (T p R C Cs cap _ K B' S F _ h job).bind ?_
  rintro - K - F - ⟨h, ⟨e, c, -, he, hc, hs⟩, -⟩
  let k (a) := e a + (B'.desk.naming l.coin.unpair.1).seed l.coin a
  have ks : right (keys C (.coin l.coin) fun a => key (.seed l.coin a)) F =
      .pure (fun t => if p.keeper (.coin l.coin) t ∉ C then k (p.keeper (.coin l.coin) t) else 0, F) := each_held fun t => by
    split_ifs
    exacts [rfl, right_drawn (hs _).1]
  simp only [board, if_pos n.1, screenForm, sendBy, if_neg n.2.1, if_pos n.2.2, lists, lockBy, fakeWith, if_pos n'.2.2, map_eq_pure_bind, bind_assoc,
    pure_bind, up_bind, up_pure, up_own]
  refine Until.draw_left _ fun _ => Until.skip_left (left_drawn he) (Until.skip_right ks (Until.skip_right (right_drawn hc) ?_))
  have mix (t) (ht : p.keeper (.coin l.coin) t ∉ C) : l.mix C (B'.found C l)
      (fun t => if p.keeper (.coin l.coin) t ∉ C then k (p.keeper (.coin l.coin) t) else 0) t = k (p.keeper (.coin l.coin) t) := by
    simp only [Listing.mix, if_neg ht, if_pos ht]
  obtain ⟨a₁, a₂, a₃⟩ := fold_put (K := K) (fun t => .commit l.coin (p.keeper (.coin l.coin) t) (l.mix C (B'.found C l)
      (fun t => if p.keeper (.coin l.coin) t ∉ C then k (p.keeper (.coin l.coin) t) else 0) t)) (fun t => c (p.keeper (.coin l.coin) t))
    (univ.filter (p.keeper (.coin l.coin) · ∉ C)).toList B'.toNotes fun t ht => by rw [mix t (by simpa using ht)]; exact (hs _).2
  have r := h.sown (k := k) (fun a => (hs a).1) (fun y x q => (a₂ y x q).imp_right fun ⟨q, t, ht, q'⟩ =>
      ⟨q, t, by simpa using ht, by rw [q', mix t (by simpa using ht)]⟩)
    fun y q => ⟨(a₃ y q).1, fun t ht => by rw [← mix t ht]; exact (a₃ y q).2 t (by simpa using ht)⟩
  have hm : honest C (.coin l.coin) e = fun t => if t ∈ univ.filter (p.keeper (.coin l.coin) · ∉ C) then l.mix C (B'.found C l)
      (fun t => if p.keeper (.coin l.coin) t ∉ C then k (p.keeper (.coin l.coin) t) else 0) t -
        (B'.desk.naming l.coin.unpair.1).seed l.coin (p.keeper (.coin l.coin) t) else 0 := funext fun t => by
    by_cases ht : p.keeper (.coin l.coin) t ∈ C <;> simp [honest, ht, Listing.mix, k]
  rw [hm]
  refine .pure ⟨rfl, rfl, r.quiet n.1 n.2.1 ?_ rfl⟩
  dsimp only [Label.listing]
  rw [a₁]; rfl

theorem swapQuiet (T : Touch) : SwapQuiet := fun p R C Cs cap j l _ hl => by
  cases l
  exacts [swap_list T, swap_mask, swap_open, hl.elim, hl.elim]

end OutsideTables.Wire.Ties

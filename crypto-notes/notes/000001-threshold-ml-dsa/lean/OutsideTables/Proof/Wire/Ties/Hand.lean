import OutsideTables.Proof.Wire.Ties.Touch

/-! # The hand-off on the first board and on the middle board -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Fp)
open Screens (Done Next)
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ}
  {B' : Board R} {K : Coarse R} {S : Side R} {F : Cells R} {a : p.Helper} {b : Name}

theorem strip_job (J : Job R) : (strip B').withJob b J = strip (B'.withJob b J) := by
  unfold Board.withJob
  by_cases h : B'.jobs b = none
  · rw [if_pos h, if_pos (show (strip B').jobs b = none from h)]; rfl
  · rw [if_neg h, if_neg (show ¬ (strip B').jobs b = none from h)]
theorem job_set {B : Board R} {J : Job R} : (B.withJob b J).jobs b ≠ none := by
  unfold Board.withJob
  split_ifs with h
  · simp
  · exact h
theorem Alike.touched {B : Board R} {K₁ F₁ y} (k : Alike C Cs cap B B' S K F K₁ F₁) (t : Touched B K F y) : Touched B K₁ F₁ y := t.grows k.2.1 k.2.2.1
/-- Parts on both sides with related values. -/
theorem alike_each {α β : Type} {B : Board R} (h : Rel C Cs cap B K B' S F) (nb : ¬ Bad S.log F) {n : ℕ} {f : Fin n → Work R α} {f' : Fin n → Work R β}
    {V : Fin n → α → β → Prop} (k : ∀ i K₁ F₁, Alike C Cs cap B B' S K F K₁ F₁ →
      Until S.log (f i) K₁ (up (f' i)) F₁ fun a K₂ b F₂ => V i a b ∧ Alike C Cs cap B B' S K₁ F₁ K₂ F₂) :
    Until S.log (each n f) K (up (each n f')) F fun a K₁ b F₁ => (∀ i, V i (a i) (b i)) ∧ Alike C Cs cap B B' S K F K₁ F₁ := by
  rw [up_each]
  exact Until.each (I := Alike C Cs cap B B' S K F) (fun i K₁ F₁ _ a => (k i K₁ F₁ a).mono fun _ _ _ _ _ e => ⟨e.1, a.trans e.2⟩) nb h.alike

/-- The messages agree, and the tables stay alike. -/
theorem hand_alike (J : Job R) (h : Rel C Cs cap (strip B') K B' S F) (nb : ¬ Bad S.log F)
    (att : ∀ i < J.order.attempts, Touched (strip B') K F (.attempt (nameOf b i))) (coin : ∀ i < J.order.coins, Touched (strip B') K F (.coin (nameOf b i))) :
    Until S.log (partHand C Cs a b J (strip B')) K (up (handing C Cs B'.desk B'.toNotes a b J.order)) F fun r K₁ r' F₁ => r.1 = r'.1 ∧
      Rel C Cs cap (strip B') K₁ B' S F₁ ∧ ∃ t, r.2 = { strip B' with terms := t } ∧
        r'.2 = { B'.toNotes with terms := t, given := update B'.given b (update (B'.given b) a (some r'.1.sealed)) } := by
  unfold partHand handBy handing
  rw [up_bind]
  refine (alike_each (V := fun i g g' => g.1 = g'.1 ∧ ((∃ t, p.keeper (.attempt (nameOf b i)) t = a) → g.2 = g'.2)) h nb fun i K₁ F₁ k => ?_).bind
    fun g K₁ g' F₁ nb₁ k₁ => ?_
  · dsimp only
    by_cases c : i.val < J.order.attempts
    swap
    · rw [if_neg c, if_neg c]; exact Until.pure ⟨⟨rfl, fun _ => rfl⟩, k.1.alike⟩
    rw [if_pos c, if_pos c, bind_assoc, up_bind]
    refine (read_rows k.1 _ a).bind fun r K₂ _ F₂ _ ⟨e, k₂⟩ => ?_
    subst e
    obtain ⟨y, y', κ, -, e₁, e₂, e₃, e₄⟩ := k₂.touched (k.touched (att i c))
    rw [bind_assoc, up_bind]
    refine Until.skip_left (left_drawn e₁) (Until.skip_right ((congrArg (right · F₂) (up_own _)).trans (right_drawn e₃)) ?_)
    rw [up_bind, up_sample]
    by_cases q : ∃ t, p.keeper (.attempt (nameOf b i)) t = a
    · simp only [if_pos q, bind_assoc, pure_bind]
      have tk : left ((strip B').tokens (nameOf b i)) K₂ = .pure (κ + ((strip B').desk.naming (nameOf b i).unpair.1).token (nameOf b i), K₂) := by
        rw [Board.tokens, left, lawWith_map, show lawWith _ (hidden _) K₂ = _ from left_drawn e₂, PMF.pure_map]
      refine Until.skip_left tk (Until.skip_left (left_drawn ((e₄ a).2.2.2 false).2) (Until.skip_left (left_drawn ((e₄ a).2.2.2 true).2) ?_))
      refine Until.draw _ fun u => Until.pure ⟨⟨?_, fun _ => funext fun x => by cases x <;> rfl⟩, k₂⟩
      rw [(e₄ a).1, (e₄ a).2.1]; rfl
    · simp only [if_neg q, pure_bind]
      refine Until.draw _ fun u => Until.pure ⟨⟨?_, fun x => (q x).elim⟩, k₂⟩
      rw [(e₄ a).1]; rfl
  rw [up_bind]
  refine (read_each k₁.2.1 nb₁ fun t K₂ F₂ _ k₂ => ?_).bind fun w K₂ _ F₂ nb₂ ⟨e, k₂⟩ => ?_
  · split_ifs
    exacts [read_rows k₂.1 _ a, Until.pure ⟨rfl, k₂.1.alike⟩]
  subst e
  rw [up_bind]
  refine (alike_each (V := fun i c c' => (∃ t, p.keeper (.coin (nameOf b i)) t = a) → c = c') k₂.1 nb₂ fun i K₃ F₃ k => ?_).bind
    fun c K₃ c' F₃ nb₃ k₃ => ?_
  · by_cases c : i.val < J.order.coins
    swap
    · rw [if_neg c, if_neg c]; exact Until.pure ⟨fun _ => rfl, k.1.alike⟩
    obtain ⟨e, s, -, e₁, e₂, e₃⟩ := k.touched (k₂.touched (k₁.2.touched (coin i c)))
    have r : right (up ((· a) <$> mine (.seals (nameOf b i)) : Work R Long)) F₃ = .pure (s a, F₃) := by
      rw [up_map, up_own, right, lawWith_map, show lawWith _ _ F₃ = _ from right_drawn e₂, PMF.pure_map]
    rw [if_pos c, if_pos c]
    unfold Until
    rw [r]
    beta_reduce
    by_cases q : ∃ t, p.keeper (.coin (nameOf b i)) t = a
    · have x := (e₃ a).2
      rw [Nat.unpair_pair] at x
      rw [if_pos q, left, lawWith_seq, show lawWith _ (hidden _) K₃ = _ from left_drawn e₁, PMF.pure_bind]
      exact (congrArg (Coupled _ 1 0 · _) (left_drawn x)).mpr (Coupled.pure (.inr ⟨fun _ => rfl, k.1.alike⟩))
    · rw [if_neg q]; exact Coupled.pure (.inr ⟨fun x => (q x).elim, k.1.alike⟩)
  have g₁ : (g · |>.1) = (g' · |>.1) := funext fun i => (k₁.1 i).1
  have s : own (fun i _ => beyond (g · |>.2) i, fun i _ => beyond c i) b J.order a = own (fun i _ => beyond (g' · |>.2) i, fun i _ => beyond c' i) b J.order a := by
    refine Prod.ext (funext fun i => funext fun t => ?_) (funext fun i => funext fun t => ?_) <;> simp only [own, beyond] <;> split_ifs with x y <;> try rfl
    exacts [(k₁.1 ⟨i, y⟩).2 ⟨t, x.2⟩, k₃.1 ⟨i, y⟩ ⟨t, x.2⟩]
  have g₂ : (g · |>.1.2.1) = (g' · |>.1.2.1) := funext fun i => congrArg (·.2.1) (k₁.1 i).1
  dsimp only
  rw [up_bind, s, g₁, g₂]
  refine (read_each k₃.2.1 nb₃ fun j K₄ F₄ _ k₄ => ?_).bind fun m K₄ _ F₄ _ ⟨e, k₄⟩ => ?_
  · split_ifs
    exacts [(read_own k₄.1 (z := .mac ..) trivial).mono fun _ _ _ _ _ e => ⟨e.1, e.2.2⟩, Until.pure ⟨rfl, k₄.1.alike⟩]
  subst e
  exact Until.pure ⟨rfl, k₄.1, _, rfl, rfl⟩

theorem swapHand (t : Touch) : SwapHand := fun p R C Cs cap x _ hx => by
  cases x <;> try exact hx.elim
  rename_i a b J
  intro B K B' S F h nb _
  obtain rfl := h.board
  show Until S.log _ K _ F _
  unfold first second
  dsimp only
  by_cases al : B'.Allows C Cs cap (.hand a b J)
  swap
  · have al' := mt (allows_strip _).1 al
    rw [if_neg al, if_neg al']
    simp only [rowed, mid, plain, lock, board, if_neg al, if_neg al', pure_bind, after, up_pure, map_pure]
    exact Until.pure ⟨rfl, rfl, h⟩
  have al' := (allows_strip _).2 al
  have n₁ := Screens.next_job (strip B') b J
  have w : ((strip B').withJob b J).who = (strip B').who := by unfold Board.withJob; split_ifs <;> rfl
  have h₁ : Rel C Cs cap (strip (B'.withJob b J)) K (B'.withJob b J) S F := by
    rw [← strip_job]
    exact h.frame n₁ (h.tidy.same n₁ w (h.tidy.inv.jobs.job al')) (strip_job J) (by unfold Board.withJob; split_ifs <;> rfl)
  rw [if_pos al, if_pos al', show naming (strip B') (.hand a b J) = _ from strip_job J]
  refine (touch_list t _ h₁ fun y hy => ?_).bind fun _ K₁ _ F₁ nb₁ k => ?_
  · have : batch y = b := by
      simp only [touched, List.mem_append, List.mem_map] at hy
      rcases hy with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> simp [batch, OutsideTables.named]
    rw [this, ← strip_job]; exact job_set
  simp only [rowed, mid, plain, lock, board, if_pos al, if_pos al', after, pure_bind, bind_pure, screenForm, lockForm, up_map, Functor.map_map, strip_job]
  refine Until.map ((hand_alike J k.1 nb₁ (fun i hi => k.2.1 _ ?_) fun i hi => k.2.1 _ ?_).mono ?_)
  · simp only [touched, List.mem_append, List.mem_map, List.mem_range]; exact .inl ⟨i, hi, rfl⟩
  · simp only [touched, List.mem_append, List.mem_map, List.mem_range]; exact .inr ⟨i, hi, rfl⟩
  rintro ⟨u, _⟩ K₂ ⟨_, _⟩ F₂ - ⟨e₁, r, τ, e₂, e₃⟩
  dsimp only at e₁ e₂ e₃
  subst e₁ e₂ e₃
  obtain ⟨t₂, n₂⟩ := r.tidy.congr (B' := { strip (B'.withJob b J) with
    terms := τ, handed := insert (a, b) (B'.withJob b J).handed
    given := update (B'.withJob b J).given b (update ((B'.withJob b J).given b) a (some u.sealed)) }) rfl rfl rfl rfl rfl (Set.subset_insert _ _)
  refine ⟨rfl, rfl, r.frame n₂ t₂ ?_ rfl⟩
  simp only [strip, update_self, update_idem]

end OutsideTables.Wire.Ties

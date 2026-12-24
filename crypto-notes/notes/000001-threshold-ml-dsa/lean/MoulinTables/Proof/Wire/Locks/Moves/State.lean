import MoulinTables.Proof.Wire.Locks.Moves.Closing
import MoulinTables.Proof.Wire.Sums

/-! # The relation after a message -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ} {B B' : Board R} {U : Set (Key p)} {K K' K₂ K₂' : Cells R}
  {I I₂ : View p → Option (Inner R)} {S : Side R} {v : View p} {s : Secrets R} {j g : p.Party} {J : Job R}

def padNotes (M : Notes R) (j : p.Party) (l : Label p) (m : l.Msg R) : Notes R :=
  { M with who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m) }
theorem note_notes (B : Board R) (M j l J) : (B.note M j l J).toNotes = M := by cases l <;> rfl
theorem notes_rest (J : Job R) (M : Notes R) (l : Label p) :
    (J.notes C M l).points = M.points ∧ (J.notes C M l).set = M.set ∧ (J.notes C M l).passed = M.passed := by cases l <;> exact ⟨rfl, rfl, rfl⟩
theorem Apart.honest (F : Fine (R := R) C C' ε) {T : Finset p.Party} (h : Apart C' T g) : g ∈ T \ C ∧ g ∉ C' :=
  ⟨mem_sdiff.2 ⟨keepers_sub (mem_sdiff.1 h.1).1, fun c => (mem_sdiff.1 h.1).2 (F.sub c)⟩, (mem_sdiff.1 h.1).2⟩
theorem Apart.unique {T : Finset p.Party} {g' : p.Party} (h : Apart C' T g) (h' : Apart C' T g') : g = g' := le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)
theorem response_shift (σ : Setting R) (o : Values R) (i : ℕ) :
    σ.response C' v { μ := fun _ => o.μ (position v i).attempt + scale (σ.chals.getD i 0) o.s₁ } i j = σ.response C' v o i j := by
  funext t
  simp only [Setting.response, response]
  refine sum_congr rfl fun u _ => congrArg _ (sum_congr rfl fun k _ => ?_)
  have e (x : Vec 5 Fq) : (fun l => R.ptsQ.fill (R.lanes.x u) C' (x l) (σ.key.s₁ u · l) j) = R.ptsQ.phi (R.lanes.x u) C' (R.ptsQ.x j) • x +
      fun l => R.ptsQ.fill (R.lanes.x u) C' 0 (σ.key.s₁ u · l) j := funext fun l => by simp [SeedEngine.Points.fill, mul_comm]
  rw [e o.s₁, scale_add, scale_smul]
  simp only [SeedEngine.Points.fill, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  ring
theorem subset_after (l : Label p) : U ⊆ after C B U j J l := by
  cases l with
  | step v => simp only [after]; split_ifs; exacts [Set.subset_union_left, subset_rfl]
  | _ => exact subset_rfl

theorem Tied.next (h : Tied C C' B B' U K K' I) {l : Label p} (a : B.Allows C (.send j l J)) {m m' : l.Msg R} {z : Fin 16 → Vec 5 Fq} {N : Notes R}
    (x : Extends (Good C' (after C B U j J l) K₂) (noted (J.notes C B'.toNotes l) j l m' z) N)
    (pl : ∀ c, c.Plain → K₂ c = K₂' c) (g : Widens K K₂) (g' : Widens K' K₂')
    (sp : ∀ y, (K₂ (.spot y) = K (.spot y) ∧ K₂' (.spot y) = K' (.spot y)) ∨ ∃ v i, l = .step v ∧
      ((y = .body v i j ∧ (¬ (Apart C' v.list.signers j ∧ Released v i) → K₂ (.spot y) = K₂' (.spot y))) ∨
        (y = .lock v i j ∧ (¬ (j ∉ C' ∧ Released v i) → K₂ (.spot y) = K₂' (.spot y)))))
    (hm : (∀ v, l = .step v → ¬ Apart C' v.list.signers j) → m' = m)
    (hI : ∀ v, l ≠ .step v → I₂ v = I v)
    (hv : ∀ v (e : l = .step v), let m : Terms R := (e ▸ m : (Label.step v).Msg R); let m' : Terms R := (e ▸ m' : (Label.step v).Msg R)
      (∃ x, m' = (m.1, m.2.1, m.2.2.1, x)) ∧
      (j ∉ C' → ∀ i : Fin 16, Released v i → K₂ (.spot (.lock v i j)) = some (z i - J.setting.response C' v J.values i j)) ∧
      (Apart C' v.list.signers j → ∀ i : Fin 16, Released v i → ∃ b b', K₂ (.spot (.body v i j)) = some b ∧ K₂' (.spot (.body v i j)) = some b' ∧
        b'.2 = b.2 ∧ ∀ k, b.1 k = if k ∈ v.list.signers then bodyOf m' i k - bodyOf m i k else b'.1 k) ∧
      (∀ g, Apart C' v.list.signers g → (g ∉ insert j (B.who (.step v)) → I₂ v = none) ∧ (g ∈ insert j (B.who (.step v)) →
        ¬ v.list.signers \ C ⊆ insert j (B.who (.step v)) → ∃ ι, I₂ v = some ι ∧
          ∀ (i : Fin 16) k, Released v i → k ∈ v.list.signers → bodyOf (update (B.sent (.step v)) j m g) i k = ι i k)) ∧
      (v.list.signers \ C ⊆ insert j (B.who (.step v)) → ∀ i : Fin 16, Released v i → J.Live v i → ∃ s, Has K₂ v s ∧
        (∀ g, Apart C' v.list.signers g → N.set ((Spot.body v i g).point s) ≠ none) ∧
        (J.Passes v i → (v.list, i.val) ∈ N.passed ∧ ∀ j ∈ v.list.signers \ C', N.set ((Spot.lock v i j).point s) ≠ none))) :
    Tied C C' (B.note (padNotes B.toNotes j l m) j l J) (B'.note N j l J) (after C B U j J l) K₂ K₂' I₂ := by
  obtain ⟨n₁, n₂, n₃⟩ := notes_rest (C := C) J B'.toNotes l
  have W : (B.note (padNotes B.toNotes j l m) j l J).who = update B.who l (insert j (B.who l)) := note_who ..
  have T : (B.note (padNotes B.toNotes j l m) j l J).sent = update B.sent l (update (B.sent l) j m) := by cases l <;> rfl
  have T' : (B'.note N j l J).sent = update B'.sent l (update (B'.sent l) j m') := by
    have := x.sent
    simp only [noted, notes_sent] at this
    rw [← this]; cases l <;> rfl
  have P' : (B'.note N j l J).points = update B'.points l (update (B'.points l) j z) := by
    have := x.points
    simp only [noted, n₁] at this
    rw [← this]; cases l <;> rfl
  have up {l' i} (e : i ∈ B.who l') : i ∈ update B.who l (insert j (B.who l)) l' := by
    by_cases c : l' = l
    · subst c; rw [update_self]; exact mem_insert_of_mem e
    · rwa [update_of_ne c]
  have down {l' i} (e : i ∈ update B.who l (insert j (B.who l)) l') : i ∈ B.who l' ∨ (l' = l ∧ i = j) := by
    by_cases c : l' = l
    · subst c; rw [update_self] at e; exact (mem_insert.1 e).elim (fun e => .inr ⟨rfl, e⟩) .inl
    · exact .inl (by rwa [update_of_ne c] at e)
  have old {l' i} (e : i ∈ B.who l') : ¬ (l' = l ∧ i = j) := fun c => a.2.1 (c.1 ▸ c.2 ▸ e)
  have keep {β : Label p → Type} (f : ∀ l, p.Party → β l) (y : β l) {l' i} (e : ¬ (l' = l ∧ i = j)) : update f l (update (f l) j y) l' i = f l' i := by
    by_cases c : l' = l
    · subst c; rw [update_self, update_of_ne fun n => e ⟨rfl, n⟩]
    · rw [update_of_ne c]
  have job {v i J'} (e : i ∈ B.who (.step v)) (e' : update B.jobs l (some J) (.step v) = some J') : B.jobs (.step v) = some J' := by
    by_cases c : Label.step v = l
    · subst c
      obtain ⟨J₀, -, y⟩ := h.inv.at e
      rw [update_self] at e'
      exact a.2.2.1.elim (fun n => nomatch y.symm.trans n) (·.trans e')
    · rwa [update_of_ne c] at e'
  have set : (B'.note N j l J).set = N.set := by cases l <;> rfl
  have passed : (B'.note N j l J).passed = N.passed := by cases l <;> rfl
  refine ⟨h.inv.send a rfl, ?_, ?_, ?_, ?_, ?_, fun y => ?_, pl, fun y n => ?_, fun y n => ?_, fun l' i n => ?_, fun v i => ?_,
    fun v i k J' c e => ?_, fun v i k c => ?_, fun v k c => ?_, ?_, fun v J' i c r lv => ?_⟩
  · rw [W, note_who, x.who]; simp only [noted, who_notes, h.who]
  · rw [note_jobs, note_jobs, h.jobs]
  · cases l <;> simp only [Board.note, h.bases]
  · cases l <;> simp only [Board.note, h.last]
  · cases l <;> simp only [Board.note, h.masked]
  · cases l <;> exact h.unset y
  · rcases sp y with e | ⟨v, i, rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩
    · refine e.1.trans ((h.spots y fun c => n ?_).trans e.2.symm)
      cases y <;> exact ⟨c.1, W ▸ up c.2.1, c.2.2⟩
    · exact e fun c => n ⟨c.1, by rw [W, update_self]; exact mem_insert_self .., c.2⟩
    · exact e fun c => n ⟨c.1, by rw [W, update_self]; exact mem_insert_self .., c.2⟩
  · rcases sp y with e | ⟨v, i, rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · have := h.reached y (e.1 ▸ n)
      cases y with
      | body v i k => exact this.imp (W ▸ up) (·.trans (subset_after l))
      | lock v i k => exact this.imp (W ▸ up) (subset_after l ·)
    · exact .inl (by rw [W, update_self]; exact mem_insert_self ..)
    · exact .inl (by rw [W, update_self]; exact mem_insert_self ..)
  · rw [T, T']
    by_cases c : l' = l ∧ i = j
    · obtain ⟨rfl, rfl⟩ := c; simp only [update_self, hm n]
    · rw [keep _ _ c, keep _ _ c, h.sent l' i n]
  · rw [T, T']
    by_cases c : Label.step v = l ∧ i = j
    · obtain ⟨rfl, rfl⟩ := c; simp only [update_self]; exact (hv v rfl).1
    · rw [keep _ _ c, keep _ _ c]; exact h.clear v i
  · rw [P']; rw [note_jobs] at e
    rcases down (W ▸ c.2.1) with w | ⟨rfl, rfl⟩
    · rw [keep (β := fun _ => Fin 16 → Vec 5 Fq) _ _ (old w)]; exact g _ _ (h.locks v i k J' ⟨c.1, w, c.2.2⟩ (job w e))
    · rw [update_self] at e; cases e; simp only [update_self]; exact (hv v rfl).2.1 c.1 i c.2.2
  · rw [T, T']
    rcases down (W ▸ c.2.1) with w | ⟨rfl, rfl⟩
    · rw [keep _ _ (old w), keep _ _ (old w)]
      obtain ⟨b, b', x, y, z⟩ := h.bodies v i k ⟨c.1, w, c.2.2⟩
      exact ⟨b, b', g _ _ x, g' _ _ y, z⟩
    · simp only [update_self]; exact (hv v rfl).2.2.1 c.1 i c.2.2
  · rw [W, T]
    by_cases e : l = .step v
    · subst e; simp only [update_self]; exact (hv v rfl).2.2.2.1 k c
    · rw [update_of_ne (Ne.symm e), update_of_ne (Ne.symm e), hI v e]; exact h.inner v k c
  · rw [set]
    exact x.good fun y w e => (h.good y w (by simpa only [noted, n₂] using e)).mono (subset_after l) g
  · rw [set, passed]
    by_cases e : l = .step v
    · subst e
      have c₁ := c.1; have c₂ := c.2
      rw [note_jobs, update_self] at c₁; cases c₁
      rw [W, update_self] at c₂
      exact (hv v rfl).2.2.2.2 c₂ i r lv
    · have c₁ := c.1; have c₂ := c.2
      rw [note_jobs, update_of_ne (Ne.symm e)] at c₁; rw [W, update_of_ne (Ne.symm e)] at c₂
      obtain ⟨s, y₁, y₂, y₃⟩ := h.done v J' i ⟨c₁, c₂⟩ r lv
      have k (z) (n : B'.set z ≠ none) : N.set z ≠ none := x.keeps z (by simpa only [noted, n₂] using n)
      exact ⟨s, y₁.mono fun c _ => g c, fun g a => k _ (y₂ g a), fun ps => ⟨x.passed (by simpa only [noted, n₃] using (y₃ ps).1),
        fun j hj => k _ ((y₃ ps).2 j hj)⟩⟩

end MoulinTables.Wire.Locks

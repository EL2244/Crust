import Refine.Frazil.Proof.Party.Rules.Close
/-! # Spend, entries and their runs -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.stock (Held Ready Mark)
open Common (Bytes)
variable {p : Profile} {j : ℕ} {m : Memory}

theorem held_change_cases (s : Store) (g : Bytes) {g' : Bytes} (hg' : g'.length = 64) {f : Held → Held} (hf : ∀ h, (f h).digest = h.digest) :
    (s.change g f).held g' = s.held g' ∨ (g <+: g' ∧ (s.change g f).held g' = (s.held g').map f) := by
  induction s with
  | nil => exact .inl rfl
  | cons h s ih =>
    by_cases c : g <+: bytes h.digest.val <;> by_cases c' : g' <+: bytes h.digest.val
    · exact .inr ⟨whole_eq hg' c' ▸ c, by simp [change_cons, held_cons, c, c', hf]⟩
    · exact .inl (by simp [change_cons, held_cons, c, c', hf])
    · exact .inl (by simp [change_cons, held_cons, c, c'])
    · simpa [change_cons, held_cons, c, c'] using ih
/-- The memory without the batch that these bytes name. -/
def dropped (s : Store) (g : Bytes) : Store := (s.batch g).elim s s.eraseIdx
theorem dropped_cons (h : Held) (s : Store) (g : Bytes) : dropped (h :: s) g = if g <+: bytes h.digest.val then s else h :: dropped s g := by
  unfold dropped Store.batch
  rw [List.findIdx?_cons]
  by_cases c : g <+: bytes h.digest.val
  · simp [c]
  · simp only [c, decide_false, Bool.false_eq_true, if_false]
    cases List.findIdx? (fun h : Held => decide (g <+: bytes h.digest.val)) s <;> simp
theorem held_dropped (s : Store) {g g' : Bytes} (hg' : g'.length = 64) (n : ¬ g <+: g') : (dropped s g).held g' = s.held g' := by
  induction s with
  | nil => rfl
  | cons h s ih =>
    by_cases c : g <+: bytes h.digest.val
    · have c' : ¬ g' <+: bytes h.digest.val := fun c' => n (whole_eq hg' c' ▸ c)
      simp [dropped_cons, held_cons, c, c']
    · simp [dropped_cons, held_cons, c, ih]
/-- The memory after the item of a Spend is erased. -/
def hit (s : Store) (x : Ident) (kind : ℕ) : Store := (s.batch x.1).elim s (s.spend · kind x.2)
theorem fol_hit {A K} (s : Store) (x : Ident) (kind : ℕ) : Fol A K s (hit s x kind) := by
  unfold hit
  rcases s.batch x.1 with _ | b
  · exact .refl _
  · exact fol_spend s b kind x.2
theorem attemptMark_hit (s : Store) (x : Ident) {kind : ℕ} (hk : kind ≤ 3) {y : Ident} (hy : y.1.length = 64)
    (n : ¬ (x.1 <+: y.1 ∧ (kind = 3 ∨ kind = 0 ∧ y.2 = x.2))) : (hit s x kind).attemptMark y = s.attemptMark y := by
  interval_cases kind
  · rw [show hit s x 0 = s.change x.1 (attemptTo none x.2) from rfl, attemptMark_eq, attemptMark_eq]
    rcases held_change_cases s x.1 hy (f := attemptTo none x.2) (fun _ => rfl) with e | ⟨c, e⟩ <;> rw [e]
    have : x.2 ≠ y.2 := fun d => n ⟨c, .inr ⟨rfl, d.symm⟩⟩
    cases s.held y.1 <;> simp [attemptTo, this]
  · exact attemptMark_markKit s x y none
  · exact attemptMark_coin s _ _ y
  · rw [show hit s x 3 = dropped s x.1 from rfl, attemptMark_eq, attemptMark_eq, held_dropped s hy fun c => n ⟨c, .inl rfl⟩]
theorem kitMark_hit (s : Store) (x : Ident) {kind : ℕ} (hk : kind ≤ 3) {y : Ident} (hy : y.1.length = 64)
    (n : ¬ (x.1 <+: y.1 ∧ (kind = 3 ∨ kind = 1 ∧ y.2 = x.2))) : (hit s x kind).kitMark y = s.kitMark y := by
  interval_cases kind
  · exact kitMark_markAttempt s x y none
  · rw [show hit s x 1 = s.change x.1 (kitTo none x.2) from rfl, kitMark_eq, kitMark_eq]
    rcases held_change_cases s x.1 hy (f := kitTo none x.2) (fun _ => rfl) with e | ⟨c, e⟩ <;> rw [e]
    have : x.2 ≠ y.2 := fun d => n ⟨c, .inr ⟨rfl, d.symm⟩⟩
    cases s.held y.1 <;> simp [kitTo, this]
  · exact kitMark_coin s _ _ y
  · rw [show hit s x 3 = dropped s x.1 from rfl, kitMark_eq, kitMark_eq, held_dropped s hy fun c => n ⟨c, .inl rfl⟩]

theorem spend_step (h : FitMemory p j m) (x : Ident) {kind : ℕ} (hk : kind ≤ 3) :
    Fol Never Never m.store (m.spend p x kind).store ∧ FitMemory p j (m.spend p x kind) := by
  obtain ⟨a, f⟩ := closeAll_step h (Named p x kind)
  have n : ∀ o ∈ (m.closeAll p (Named p x kind)).lists, ¬ Named p x kind o := fun o ho => by simpa using List.of_mem_filter ho
  have b : Fol Never Never m.store (hit (m.closeAll p (Named p x kind)).store x kind).sweep :=
    (a.trans comp_never comp_never (fol_hit _ x kind)).trans comp_never comp_never (fol_sweep _)
  refine ⟨b, b.fit (by simp) h.store, f.lists, f.owned.names, ⟨f.owned.attempts.1, fun o ho y hy => attemptMark_sweep ?_⟩,
    fun t => ⟨(f.owned.kits t).1, fun o ho y hy => kitMark_sweep ?_⟩⟩
  · exact (attemptMark_hit _ x hk (f.owned.names o ho y hy).1 fun c => n o ho (.inr ⟨y, hy, .inl c⟩)).trans (f.owned.attempts.2 o ho y hy)
  · exact (kitMark_hit _ x hk (f.owned.names o ho _ (mem_zip hy).1).2 fun c => n o ho (.inr ⟨_, (mem_zip hy).1, .inr ⟨t, c⟩⟩)).trans
      ((f.owned.kits t).2 o ho y hy)

theorem entry_step (h : FitMemory p j m) (b : Bytes) :
    Fol (move (m.Shows p b) .Listed .Free) (move (m.Shows p b) .Listed .Free) m.store (m.entry p b).2.store ∧ FitMemory p j (m.entry p b).2 := by
  unfold Memory.entry
  dsimp only
  by_cases c : 4 < byteAt b 0 ∨ b.length < (if byteAt b 0 = 2 then 12 + keyBytes p else if byteAt b 0 = 4 then 12 else 11) ∨
      byteAt b 0 = 4 ∧ 3 < byteAt b 11
  · rw [if_pos c]; exact ⟨.refl _, h⟩
  rw [if_neg c]
  by_cases d : byteAt b 0 = 4
  · rw [if_pos d]
    have := spend_step h (shortName (b.drop 1)) (kind := byteAt b 11) (by by_contra e; exact c (.inr (.inr ⟨d, by omega⟩)))
    exact ⟨this.1.any, this.2⟩
  rw [if_neg d]
  rcases m.find (shortName (b.drop 1)) with _ | i
  · exact ⟨.refl _, h⟩
  · simp only [Option.elim]
    split <;> rename_i s
    · exact close_step h i _ fun _ => s
    · exact close_step h i 16 (by omega)

/-- What a whole message may do to the marks of attempts and of kits. -/
abbrev Loose : Rel := fun a a' => a ≠ .Sent ∧ a' ≠ .Sent
abbrev Unmasked : Rel := fun k _ => k ≠ .Masked
theorem comp_loose : Comp Loose Loose Loose := by
  rintro a b c (rfl | x) (rfl | y)
  exacts [.inl rfl, .inr y, .inr x, .inr ⟨x.1, y.2⟩]
theorem comp_unmasked : Comp Unmasked Unmasked Unmasked := by
  rintro a b c (rfl | x) (rfl | y)
  exacts [.inl rfl, .inr y, .inr x, .inr x]
theorem settle_step (n : ℕ) (h : FitMemory p j m) (b : Bytes) :
    Fol Loose Unmasked m.store (m.settle p n b).2.store ∧ FitMemory p j (m.settle p n b).2 := by
  induction n generalizing m b with
  | zero => exact ⟨.refl _, h⟩
  | succ n ih =>
    obtain ⟨a, f⟩ := entry_step h b
    have a : Fol Loose Unmasked m.store (m.entry p b).2.store := a.mono free_sent (by rintro _ _ ⟨-, rfl, -⟩; simp)
    rw [Memory.settle]
    split
    · exact ⟨.refl _, h⟩
    · split <;> rename_i e <;> rw [e] at a f
      · exact ⟨a.trans comp_loose comp_unmasked (ih f _).1, (ih f _).2⟩
      · exact ⟨a, f⟩

end Refine.Frazil.Holder

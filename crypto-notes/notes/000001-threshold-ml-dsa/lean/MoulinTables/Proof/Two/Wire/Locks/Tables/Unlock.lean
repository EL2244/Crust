import MoulinTables.Proof.Two.Wire.Locks.Tables.Dress

/-! # The points that an answer sets -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Tables
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ω : Kept R} {β : Type} {S : Side R} {K K' : Cells R}
  {Φ : Name → Option (Fixed R)} {ε : ℝ}

/-- The notes with other set values. -/
def withSet (M : Notes R) (σ : Sets R) : Notes R := { M with set := σ }
/-- New set values meet `G`, and set points stay set. -/
structure Grows (G : (z : Hash R) → z.Val → Prop) (M M' : Notes R) : Prop where
  rest : M' = withSet M M'.set
  new : ∀ z, ∀ y ∈ M'.set z, y ∈ M.set z ∨ G z y
  stay : ∀ z, M.set z ≠ none → M'.set z ≠ none
variable {G : (z : Hash R) → z.Val → Prop} {M M' M'' : Notes R}
theorem Grows.refl (M : Notes R) : Grows G M M := ⟨rfl, fun _ _ => .inl, fun _ => id⟩
theorem Grows.trans (h : Grows G M M') (h' : Grows G M' M'') : Grows G M M'' :=
  ⟨h'.rest.trans (by rw [h.rest]; rfl), fun z y e => (h'.new z y e).elim (h.new z y) .inr, fun z e => h'.stay z (h.stay z e)⟩
theorem Grows.put (M : Notes R) {z y} (h : G z y) : Grows G M (M.put z y) ∧ (M.put z y).set z ≠ none := by
  refine ⟨⟨rfl, fun x v e => ?_, fun x e => ?_⟩, by simp [Notes.put]⟩ <;> by_cases c : x = z
  · subst c; obtain rfl : y = v := by simpa [Notes.put] using e
    exact .inr h
  · exact .inl (by simpa [Notes.put, update_of_ne c] using e)
  · subst c; simp [Notes.put]
  · simpa [Notes.put, update_of_ne c] using e
theorem Grows.foldl {f : Notes R → β → Notes R} {P : β → Set (Hash R)} (l : List β)
    (h : ∀ b ∈ l, ∀ M, Grows G M (f M b) ∧ ∀ z ∈ P b, (f M b).set z ≠ none) (M : Notes R) :
    Grows G M (l.foldl f M) ∧ ∀ b ∈ l, ∀ z ∈ P b, (l.foldl f M).set z ≠ none := by
  induction l generalizing M with
  | nil => exact ⟨.refl M, nofun⟩
  | cons b l ih =>
    obtain ⟨x, y⟩ := ih (fun c m => h c (List.mem_cons_of_mem _ m)) (f M b)
    refine ⟨(h b List.mem_cons_self M).1.trans x, fun c m z hz => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    exacts [x.stay z ((h c List.mem_cons_self M).2 z hz), y c m z hz]

variable (C C' ω K) in
/-- A true point with the value of its spot, whose key meets `U`. -/
def Good (U : Key p → Prop) (z : Hash R) (y : z.Val) : Prop :=
  (Settable R C' (spotOf z) ∧ pt C C' ω (spotOf z) = z ∧ ∃ s ∈ K (.spot (spotOf z)), uncast z s = y) ∧ U (keyOf (spotOf z))
theorem path_grows {a : Name} {w : Whole a} (L : ∀ i, K (place a i) = some (w i)) (m : Named R) (x : Residues p) (b : Bool) {g : p.Party}
    (hg : g ∈ R.garblers a \ C') (M : Notes R) :
    Grows (Good C C' ω K (Key.Shown (R := R) a x b)) M (M.path C C' m (hid ω a) a x b g (plainOf C C' ω m a g + garbledOf w g)) ∧
    ∀ z ∈ {z | ∃ y, z = pt C C' ω y ∧ Key.Shown (R := R) a x b (keyOf y) ∧ ((∃ i x, y = .first a g i x) ∨ (∃ d, y = .last a g d) ∨ ∃ b, y = .bundle a g b)},
      (M.path C C' m (hid ω a) a x b g (plainOf C C' ω m a g + garbledOf w g)).set z ≠ none := by
  have n := (mem_sdiff.1 hg).2
  have e₁ (i) : pt C C' ω (.first a g i (x i)) = .first a g i (x i) (m.labelAt C' (hid ω a) g x i) :=
    congrArg (Hash.first a g i (x i)) (funext fun e => by simp only [Named.labelAt, Named.labels, if_neg n]; rfl)
  have e₂ : pt C C' ω (.bundle a g b) = .bundle a g b (m.seedAt C' (hid ω a) g b) :=
    congrArg (Hash.bundle a g b) (by simp only [Named.seedAt, Named.seeds, if_neg n]; rfl)
  obtain ⟨x₁, y₁⟩ := Grows.foldl (G := Good C C' ω K (Key.Shown (R := R) a x b)) (P := fun i => {pt C C' ω (.first a g i (x i))})
    (f := fun M i => M.put (.first a g i (x i) (m.labelAt C' (hid ω a) g x i))
      ((plainOf C C' ω m a g + garbledOf w g).1 i (x i) - ((hid ω a).1 g).2.2.2.step i (x i))) (List.finRange 5) (fun i _ M =>
      have := Grows.put (G := Good C C' ω K (Key.Shown (R := R) a x b)) M (z := .first a g i (x i) (m.labelAt C' (hid ω a) g x i))
        ⟨⟨hg, e₁ i, _, L (g, .first i (x i)), (add_sub_cancel_left _ _).symm⟩, rfl, rfl⟩
      ⟨this.1, fun _ e => by rw [e, e₁]; exact this.2⟩) M
  have H₂ (M₁) := Grows.put (G := Good C C' ω K (Key.Shown (R := R) a x b)) M₁
    (z := .last a g (∑ i, stride R i (x i)) (((hid ω a).1 g).2.2.2.exit (∑ i, stride R i (x i))))
    (y := (plainOf C C' ω m a g + garbledOf w g).2.1 (∑ i, stride R i (x i)) - ((hid ω a).1 g).2.2.2.2.2 (cellAt R (∑ i, stride R i (x i))))
    ⟨⟨hg, rfl, _, L (g, .last _), (add_sub_cancel_left _ _).symm⟩, rfl, rfl⟩
  have H₃ (M₂) := Grows.put (G := Good C C' ω K (Key.Shown (R := R) a x b)) M₂ (z := .bundle a g b (m.seedAt C' (hid ω a) g b))
    (y := (plainOf C C' ω m a g + garbledOf w g).2.2 b - fun l => m.rho C C' (hid ω a) g l b)
    ⟨⟨hg, e₂, _, L (g, .bundle b), (add_sub_cancel_left _ _).symm⟩, rfl, rfl⟩
  refine ⟨x₁.trans ((H₂ _).1.trans (H₃ _).1), ?_⟩
  rintro _ ⟨y, rfl, s, ⟨i, x', rfl⟩ | ⟨d, rfl⟩ | ⟨b', rfl⟩⟩
  · obtain rfl : x' = x i := s.2
    exact (H₃ _).1.stay _ ((H₂ _).1.stay _ (y₁ i (List.mem_finRange i) _ rfl))
  · obtain rfl : d = ∑ i, stride R i (x i) := s.2
    exact (H₃ _).1.stay _ (H₂ _).2
  · obtain rfl : b' = b := s.2
    rw [e₂]; exact (H₃ _).2

/-- The notes after an answer, where nothing is set. -/
def passing (a : Name) (z : Option (Vec 5 Fq)) (M : Notes R) : Notes R := z.elim M fun _ => { M with passed := insert a M.passed }
theorem unlock_before (τ : Setting R) (v i x z) (M : Notes R) : Gives ω S K (unlockO C C' before' τ v i x z M) (passing (attemptAt v i) z M) := by
  simp only [Gives, unlockO, via_bind, still_secrets, pure_bind, Bool.false_eq_true, if_false, via_pure]; rfl
theorem unlock_after (F : Fine (R := R) C C' ε) {σ} (h : Pair C C' ω Φ σ K K') (J : Job R) (v : View p) (i : Fin 16)
    (hF : Φ (attemptAt v i) = some (J.fixes (attemptAt v i))) (M : Notes R) : let U := Key.Shown (R := R) (attemptAt v i) (residues (J.number v i)) (J.answer v i).isSome
    ∃ M', Gives ω S K' (unlockO C C' after' J.setting v i (J.number v i) (J.answer v i) M) (passing (attemptAt v i) (J.answer v i) M') ∧
      Grows (Good C C' ω K U) M M' ∧ ∀ y, Settable R C' y → U (keyOf y) → M'.set (pt C C' ω y) ≠ none := by
  intro U
  obtain ⟨w, hw⟩ := h.tied _ _ hF
  have pass : (J.answer v i).isSome = decide (J.values.bit (attemptAt v i) (cellAt R (∑ n, stride R n (residues (J.number v i) n))) = 1) := by
    unfold Job.answer Job.Passes; split_ifs with c <;> simp [c]
  simp only [U, Gives, unlockO, via_bind, still_secrets, pure_bind, Bool.false_eq_true, if_false, if_true, via_pure, secs, Setting.attempt]
  generalize attemptAt v i = a at *
  generalize residues (J.number v i) = x at *
  generalize J.answer v i = z at *
  let m := J.setting.named (.attempt a); let t := cellAt R (∑ n, stride R n (x n))
  have L (i) := (hw i).1
  let Y (n : p.Party) : Rows R := fun t k => if k ∈ R.garblers a then restOf C C' ω (J.fixes a) a n t k + rowOf w n t k else rowsOf w n t k
  have Tr (n) : K' (.rows a n) = some (Y n) := (hw (n, .rows)).2
  have Tt (n) : K' (.tables a n) = some (plainOf C C' ω m a n + garbledOf w n) := (hw (n, .tables)).2
  have g₁ : Gives ω S K' (every fun n => toOp C' (.rows a n)) fun n => (if Apart C' (R.garblers a) n then Y n else ω (.rows a n) : Rows R) :=
    gives_every fun n => gives_rows (Tr n)
  have g₂ : Gives ω S K' (every fun n => op (.tables a n)) fun n => plainOf C C' ω m a n + garbledOf w n := gives_every fun n => gives_tables (Tt n)
  obtain ⟨x₁, y₁⟩ := Grows.foldl (R.garblers a \ C').toList (fun g hg M => path_grows (C := C) (ω := ω) L m x z.isSome (mem_toList.1 hg) M) M
  obtain ⟨x₂, y₂⟩ := Grows.foldl (G := Good C C' ω K (Key.Shown (R := R) a x z.isSome)) (P := fun y => {pt C C' ω (.row a y.1 t y.2)})
    (f := fun (M : Notes R) (g, k) => M.put (.row a g t k (((hid ω a).1 g).2.2.2.2.2 t))
      (∑ n ∈ R.panel a \ C, (if Apart C' (R.garblers a) n then Y n else ω (.rows a n) : Rows R) t k + knownOf C C' ω m a t k -
        m.seedAt C' (hid ω a) k z.isSome))
    ({g ∈ R.garblers a | Apart C' (R.garblers a) g} ×ˢ R.garblers a).toList (fun ⟨g, k⟩ hg M => by
      obtain ⟨n, c⟩ := mem_product.1 (mem_toList.1 hg)
      have n := (mem_filter.1 n).2
      have o : g ∈ R.panel a \ C := mem_sdiff.2 ⟨(F.rings.roles a).2.1 (mem_sdiff.1 n.1).1, fun e => (mem_sdiff.1 n.1).2 (F.sub e)⟩
      refine (Grows.put (z := .row a g t k (((hid ω a).1 g).2.2.2.2.2 t)) M ⟨⟨⟨n, c⟩, rfl, _, L (g, .row t k), ?_⟩, rfl, rfl⟩).imp_right
        fun e _ e' => e' ▸ e
      show rowOf w g t k = _
      rw [← add_sum_erase _ _ o, if_pos n, sum_congr rfl fun l hl => by rw [if_neg fun y => (mem_erase.1 hl).1 (apart_unique y n)]]
      simp only [Y, if_pos c, restOf, pass]
      show _ = m.seedAt C' (hid ω a) k (decide (J.values.bit a t = 1)) - knownOf C C' ω m a t k - _ + _ + _ + _ -
        m.seedAt C' (hid ω a) k (decide (J.values.bit a t = 1))
      abel) _
  refine ⟨_, ?_, x₁.trans x₂, fun y s u => ?_⟩
  · simp only [lawWith_seq, known_eq]
    rw [g₁, PMF.pure_bind, g₂, PMF.pure_bind, lawWith_pure, PMF.pure_bind]
    simp only [passing, lawWith_pure]
    erw [known_eq C C' ω J.setting a]
  · cases y with
    | body | lock => exact s.elim
    | first b g n y => obtain rfl : b = a := u.1; exact x₂.stay _ (y₁ g (mem_toList.2 s) _ ⟨_, rfl, u, .inl ⟨_, _, rfl⟩⟩)
    | last b g d => obtain rfl : b = a := u.1; exact x₂.stay _ (y₁ g (mem_toList.2 s) _ ⟨_, rfl, u, .inr (.inl ⟨_, rfl⟩)⟩)
    | bundle b g d => obtain rfl : b = a := u.1; exact x₂.stay _ (y₁ g (mem_toList.2 s) _ ⟨_, rfl, u, .inr (.inr ⟨_, rfl⟩)⟩)
    | row b g n k =>
      obtain rfl : b = a := u.1
      obtain rfl : n = t := u.2
      exact y₂ (g, k) (mem_toList.2 (mem_product.2 ⟨mem_filter.2 ⟨(mem_sdiff.1 s.1.1).1, s.1⟩, s.2⟩)) _ rfl

end MoulinTables.Two.Wire.Locks.Tables

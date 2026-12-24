import OutsideTables.Proof.Wire.Ties.Rel

/-! # Reads that both boards make alike -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_maps coupled_binds coupled_left coupled_right)
open MoulinTables (Name Item Fp)
open Screens (Done Next)
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {B B' : Board R} {K K₁ : Coarse R} {S : Side R}
  {F F₁ : Cells R} {log : List (Guess R)} {α β γ : Type}

/-! ## Code on both sides -/
theorem up_bind (q : Work R α) (f : α → Work R β) : up (q >>= f) = up q >>= fun a => up (f a) := via_bind _ _ _
theorem up_map (f : α → β) (q : Work R α) : up (f <$> q) = f <$> up q := via_map _ _ _
theorem up_pure (a : α) : up (pure a : Work R α) = pure a := rfl
theorem up_sample (μ : PMF α) : up (sample μ : Work R α) = sample μ := rfl
theorem up_each {n : ℕ} (f : Fin n → Work R α) : up (each n f) = each n fun i => up (f i) := via_each _ _
theorem up_own (z : Own R) : up (mine z : Work R z.Val) = call (R := Fine.Val R) (.inr (.inr z)) := via_call _ (Sum.inr z : Cell R)
theorem left_sample (μ : PMF α) (f : α → Work R β) : left (sample μ >>= f) K = μ.bind fun a => left (f a) K := rfl
theorem right_sample (μ : PMF α) (f : α → Code R β) : right (sample μ >>= f) F = μ.bind fun a => right (f a) F := rfl
section Draws
variable {P : β → Coarse R → γ → Cells R → Prop}
/-- One draw on both sides. -/
theorem Until.draw (μ : PMF α) {f : α → Work R β} {g : α → Code R γ} (h : ∀ a, Until log (f a) K (g a) F P) :
    Until log (sample μ >>= f) K (sample μ >>= g) F P := coupled_binds μ fun a _ => h a
/-- A draw on the left alone. -/
theorem Until.draw_left (μ : PMF α) {f : α → Work R β} {g : Code R γ} (h : ∀ a, Until log (f a) K g F P) : Until log (sample μ >>= f) K g F P :=
  coupled_left μ fun a _ => h a
/-- A draw on the right alone. -/
theorem Until.draw_right (μ : PMF α) {f : Work R β} {g : α → Code R γ} (h : ∀ a, Until log f K (g a) F P) : Until log f K (sample μ >>= g) F P :=
  coupled_right μ fun a _ => h a
/-- Code on the left that has run, and is pure on the table. -/
theorem Until.skip_left {q : Work R α} {a : α} (e : left q K = .pure (a, K)) {f : α → Work R β} {g : Code R γ} (h : Until log (f a) K g F P) :
    Until log (q >>= f) K g F P := by
  unfold Until at h ⊢
  rwa [show left (q >>= f) K = left (f a) K by rw [left, lawWith_seq, show lawWith _ q K = _ from e, PMF.pure_bind]]
theorem Until.skip_right {q : Code R α} {a : α} (e : right q F = .pure (a, F)) {f : Work R β} {g : α → Code R γ} (h : Until log f K (g a) F P) :
    Until log f K (q >>= g) F P := by
  unfold Until at h ⊢
  rwa [show right (q >>= g) F = right (g a) F by rw [right, lawWith_seq, show lawWith _ q F = _ from e, PMF.pure_bind]]
end Draws
theorem left_drawn {c : Cell R} {y} (h : K c = some y) : left (call (R := Cell.Val R) c) K = .pure (y, K) := (lawWith_call _ _ _).trans (ro_some _ h)
theorem right_drawn {c : Fine R} {y} (h : F c = some y) : right (call (R := Fine.Val R) c) F = .pure (y, F) := (lawWith_call _ _ _).trans (ro_some _ h)
theorem grows_update {Z : Type} {V : Z → Type} {T : Tab V} {z : Z} (h : T z = none) (y) : Grows T (update T z y) := fun x w e => by
  rwa [update_of_ne fun c : x = z => by subst c; rw [h] at e; cases e]
theorem update_off {Z : Type} {V : Z → Type} {T : Tab V} {z x : Z} (h : x ≠ z) (y) : update T z y x = T x := update_of_ne h _ _
theorem update_here {Z : Type} {V : Z → Type} (T : Tab V) (z : Z) (y) : update T z y z = y := update_self ..
/-- A cell that both tables hold alike. -/
theorem read_same (c : Cell R) (e : K c = F (.inr c)) :
    Until log (call (R := Cell.Val R) c) K (call (R := Fine.Val R) (.inr c)) F fun a K₁ b F₁ => a = b ∧ K₁ c = some a ∧ F₁ (.inr c) = some a ∧
      Grows K K₁ ∧ Grows F F₁ ∧ (∀ x, x ≠ c → K₁ x = K x) ∧ ∀ x, x ≠ .inr c → F₁ x = F x := by
  unfold Until left right
  rw [lawWith_call, lawWith_call]
  rcases d : K c with _ | y
  · rw [ro_none _ d, ro_none _ (e.symm.trans d)]
    exact coupled_maps _ fun y _ => .inr ⟨rfl, update_here K c _, update_here F (.inr c) _, grows_update d _,
      grows_update (e.symm.trans d) _, fun x h => update_off h _, fun x h => update_off h _⟩
  · rw [ro_some _ d, ro_some _ (e.symm.trans d)]
    exact Coupled.pure (.inr ⟨rfl, d, e.symm.trans d, fun _ _ => id, fun _ _ => id, fun _ _ => rfl, fun _ _ => rfl⟩)

/-! ## The relation under such reads -/
theorem Touched.grow (a : Grows K K₁) (b : Grows F F₁) {y} (h : Touched B K F y) : Touched B K₁ F₁ y := by
  cases y with
  | attempt n =>
    obtain ⟨y, y', κ, j, h₁, h₂, h₃, h₄⟩ := h
    exact ⟨y, y', κ, j, a _ _ h₁, a _ _ h₂, b _ _ h₃, fun x => ⟨(h₄ x).1, (h₄ x).2.1, b _ _ (h₄ x).2.2.1,
      fun c => ⟨b _ _ ((h₄ x).2.2.2 c).1, a _ _ ((h₄ x).2.2.2 c).2⟩⟩⟩
  | coin n =>
    obtain ⟨e, c, j, h₁, h₂, h₃⟩ := h
    exact ⟨e, c, j, a _ _ h₁, b _ _ h₂, fun x => ⟨b _ _ (h₃ x).1, a _ _ (h₃ x).2⟩⟩
  | kit => trivial
theorem real_congr (e : ∀ c, F₁ (.inl c) = F (.inl c)) (z : Oracle R) : Real F₁ z ↔ Real F z := by cases z <;> simp only [Real, e]
/-- The cell may be read on both sides. -/
def Free (B' : Board R) (S : Side R) (F : Cells R) : Own R → Prop
  | .rows _ | .mac .. => True
  | .oracle z => B'.set z = none ∧ (¬ Real F z ∨ (guess z).1 ∈ S.opened) ∧ (guess z ∈ S.log ∨ (guess z).1 ∈ S.opened)
  | _ => False
theorem Rel.same (h : Rel C Cs cap B K B' S F) {z : Own R} (f : Free B' S F z) : K (.inr z) = F (.inr (.inr z)) := by
  cases z with
  | rows z => exact h.rows z
  | mac => exact h.macs ..
  | oracle z => exact (h.agree z f.2.1).trans (by rw [view, f.1]; rfl)
  | _ => exact f.elim
theorem Rel.read (h : Rel C Cs cap B K B' S F) {z : Own R} (f : Free B' S F z) (e : K₁ (.inr z) = F₁ (.inr (.inr z))) (a : Grows K K₁) (b : Grows F F₁)
    (k : ∀ x, x ≠ .inr z → K₁ x = K x) (k' : ∀ x, x ≠ .inr (.inr z) → F₁ x = F x) : Rel C Cs cap B K₁ B' S F₁ := by
  have key (c) : F₁ (.inl c) = F (.inl c) := k' _ nofun
  have own (y : Own R) (n : y ≠ z) : K₁ (.inr y) = K (.inr y) ∧ F₁ (.inr (.inr y)) = F (.inr (.inr y)) :=
    ⟨k _ fun c => n (Sum.inr.inj c), k' _ fun c => n (Sum.inr.inj (Sum.inr.inj c))⟩
  have both (y : Own R) (q : K (.inr y) = F (.inr (.inr y))) : K₁ (.inr y) = F₁ (.inr (.inr y)) := by
    by_cases n : y = z
    · subst n; exact e
    · rw [(own y n).1, (own y n).2, q]
  have other (y : Own R) (q : ¬ Free B' S F y) := own y fun c => q (c ▸ f)
  refine ⟨h.board, h.tidy, fun y => both _ (h.rows y), fun _ _ _ _ => both _ (h.macs ..), fun n => ?_, fun n => ?_, fun y q => ?_, fun y q => ?_,
    fun y q => ?_, fun c q => ?_, fun y r o q => ?_, fun n q => ?_, fun n x q => ?_⟩
  · refine (h.attempt n).imp (·.grow a b) fun t => ?_
    simp only [key, k (.inl (.inl (.tokens n))) nofun, other (.gifts n) id]; exact t
  · refine (h.coin n).imp (·.grow a b) fun t => ?_
    simp only [key, k (.inl (.inl (.seeds n))) nofun, other (.seals n) id]; exact t
  · rw [real_congr key] at q
    by_cases n : Own.oracle y = z
    · subst n; rw [view, f.1]; exact e
    · rw [view, (own _ n).2]; exact (own _ n).1.trans (h.agree y q)
  · rw [real_congr key]; exact h.set y q
  · by_cases n : Own.oracle y = z
    · subst n; exact f.2.2
    · exact h.asked y (by rwa [← (own _ n).2])
  · rw [key]; exact h.opened c q
  · rw [real_congr key] at r
    by_cases n : Own.oracle y = z
    · subst n; exact (f.2.1.elim (· r) o).elim
    · exact h.hidden y r o (by rwa [← (own _ n).1])
  · exact h.ahead n (by rwa [← (other (.ahead n) id).2])
  · obtain ⟨l, i, π, v, y, T, a₁, a₂, a₃, a₄⟩ := h.released n x q
    exact ⟨l, i, π, v, y, T, a₁, a₂, b _ _ a₃, fun B₂ K₂ n g => a₄ B₂ K₂ n fun z w c => g _ _ (a _ _ c)⟩
/-- What a read that both sides make alike leaves. -/
def Alike (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (B B' : Board R) (S : Side R) (K : Coarse R) (F : Cells R) (K₁ : Coarse R)
    (F₁ : Cells R) : Prop := Rel C Cs cap B K₁ B' S F₁ ∧ Grows K K₁ ∧ Grows F F₁ ∧ ∀ c, F₁ (.inl c) = F (.inl c)
theorem Rel.alike (h : Rel C Cs cap B K B' S F) : Alike C Cs cap B B' S K F K F := ⟨h, fun _ _ => id, fun _ _ => id, fun _ => rfl⟩
theorem Alike.trans {K₂ F₂} (a : Alike C Cs cap B B' S K F K₁ F₁) (b : Alike C Cs cap B B' S K₁ F₁ K₂ F₂) : Alike C Cs cap B B' S K F K₂ F₂ :=
  ⟨b.1, fun _ _ e => b.2.1 _ _ (a.2.1 _ _ e), fun _ _ e => b.2.2.1 _ _ (a.2.2.1 _ _ e), fun c => (b.2.2.2 c).trans (a.2.2.2 c)⟩
/-- One read of rows, of a MAC or of `G`. -/
theorem read_own (h : Rel C Cs cap B K B' S F) {z : Own R} (f : Free B' S F z) :
    Until log (mine z) K (up (mine z)) F fun a K₁ b F₁ => a = b ∧ K₁ (.inr z) = some a ∧ Alike C Cs cap B B' S K F K₁ F₁ := by
  rw [up_own]
  exact (read_same (.inr z) (h.same f)).mono fun a K₁ b F₁ _ ⟨e, e₁, e₂, g, g', k, k'⟩ =>
    ⟨e, e₁, h.read f (e₁.trans e₂.symm) g g' k k', g, g', fun c => k' _ nofun⟩
/-- Several such reads. -/
theorem read_each (h : Rel C Cs cap B K B' S F) (nb : ¬ Bad log F) {n : ℕ} {f f' : Fin n → Work R α}
    (k : ∀ i K₁ F₁, ¬ Bad log F₁ → Alike C Cs cap B B' S K F K₁ F₁ →
      Until log (f i) K₁ (up (f' i)) F₁ fun a K₂ b F₂ => a = b ∧ Alike C Cs cap B B' S K₁ F₁ K₂ F₂) :
    Until log (each n f) K (up (each n f')) F fun a K₁ b F₁ => a = b ∧ Alike C Cs cap B B' S K F K₁ F₁ := by
  rw [up_each]
  exact (Until.each (I := Alike C Cs cap B B' S K F) (V := fun _ => Eq) (fun i K₁ F₁ n a => (k i K₁ F₁ n a).mono fun _ _ _ _ _ e =>
    ⟨e.1, a.trans e.2⟩) nb h.alike).mono fun _ _ _ _ _ e => ⟨funext e.1, e.2⟩
theorem read_rows (h : Rel C Cs cap B K B' S F) (z : Home p) (a : p.Helper) :
    Until log (rowsOf z a) K (up (rowsOf z a)) F fun a K₁ b F₁ => a = b ∧ Alike C Cs cap B B' S K F K₁ F₁ := by
  rw [rowsOf, up_map]
  exact Until.map ((read_own h (z := .rows z) trivial).mono fun _ _ _ _ _ e => ⟨by rw [e.1], e.2.2⟩)
theorem read_rest (h : Rel C Cs cap B K B' S F) (nb : ¬ Bad log F) (W : Desk R) (l : Label R) :
    Until log (rest C W l) K (up (rest C W l)) F fun a K₁ b F₁ => a = b ∧ Alike C Cs cap B B' S K F K₁ F₁ := by
  rw [Screens.rest_eq, up_map]
  generalize homes (R := R) l.listing.signers l.position = z
  refine Until.map ((read_each (α := p.Helper → Rows R) (f := fun g => mine (.rows (z g))) (f' := fun g => mine (.rows (z g))) h nb
    fun i K₁ F₁ _ a => ?_).mono fun _ _ _ _ _ e => ⟨by rw [e.1], e.2⟩)
  exact (read_own a.1 (z := .rows (z i)) trivial).mono fun _ _ _ _ _ e => ⟨e.1, e.2.2⟩
/-- A read of `G` with the values that were set, at a point that is not true or whose key has shown. -/
theorem read_oracle (h : Rel C Cs cap B K B' S F) {z : Oracle R} (r : ¬ Real F z ∨ (guess z).1 ∈ S.opened)
    (a : guess z ∈ S.log ∨ (guess z).1 ∈ S.opened) : Until log (mine (.oracle z)) K (up (B'.read z)) F fun a K₁ b F₁ =>
      a = b ∧ K₁ (gc z) = some a ∧ Alike C Cs cap B B' S K F K₁ F₁ := by
  unfold Notes.read
  rcases d : B'.set z with _ | y
  · exact read_own h (z := .oracle z) ⟨d, r, a⟩
  · have e : K (gc z) = some y := (h.agree z r).trans (by rw [view, d]; rfl)
    unfold Until
    rw [show left (mine (.oracle z)) K = _ from left_drawn e]
    exact Coupled.pure (.inr ⟨rfl, e, h.alike⟩)
/-- A read of `G` on a told value, which the log holds unless its key has shown. -/
theorem read_told (h : Rel C Cs cap B K B' S F) (nb : ¬ Bad S.log F) {z : Oracle R} (a : guess z ∈ S.log ∨ (guess z).1 ∈ S.opened) :
    Until S.log (B.read z) K (up (B'.read z)) F fun a K₁ b F₁ => a = b ∧ Alike C Cs cap B B' S K F K₁ F₁ := by
  have e : (B.read z : Work R z.Val) = mine (.oracle z) := by rw [h.board]; rfl
  rw [e]
  refine (read_oracle h ?_ a).mono fun _ _ _ _ _ e => ⟨e.1, e.2.2⟩
  refine a.elim (fun m => .inl fun r => nb ⟨_, m, ?_⟩) .inr
  cases z
  exacts [r, r, r, r.2]

/-! ## The log -/
theorem heard_opened (z : Oracle R) : (S.hear z).opened = S.opened := by unfold Side.hear; split_ifs <;> rfl
theorem heard_log (z : Oracle R) {g} (h : g ∈ S.log) : g ∈ (S.hear z).log := by
  unfold Side.hear; split_ifs
  exacts [h, List.mem_cons_of_mem _ h]
theorem hears (L : List (Oracle R)) : (L.foldl Side.hear S).opened = S.opened ∧ (∀ g ∈ S.log, g ∈ (L.foldl Side.hear S).log) ∧
    ∀ z ∈ L, guess z ∈ (L.foldl Side.hear S).log ∨ (guess z).1 ∈ S.opened := by
  induction L generalizing S with
  | nil => exact ⟨rfl, fun _ => id, nofun⟩
  | cons z L ih =>
    obtain ⟨a, b, c⟩ := ih (S := S.hear z)
    refine ⟨a.trans (heard_opened z), fun g m => b g (heard_log z m), fun y m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · by_cases o : (guess y).1 ∈ S.opened
      exacts [.inr o, .inl (b _ (by rw [Side.hear, if_neg o]; exact List.mem_cons_self))]
    · exact heard_opened (S := S) z ▸ c y m
theorem Rel.hears (h : Rel C Cs cap B K B' S F) (L : List (Oracle R)) : Rel C Cs cap B K B' (L.foldl Side.hear S) F := by
  obtain ⟨a, b, -⟩ := Ties.hears (S := S) L
  exact ⟨h.board, h.tidy, h.rows, h.macs, h.attempt, h.coin, a ▸ h.agree, a ▸ h.set, fun z q => a ▸ (h.asked z q).imp_left (b _), a ▸ h.opened,
    a ▸ h.hidden, a ▸ h.ahead, a ▸ h.released⟩

end OutsideTables.Wire.Ties

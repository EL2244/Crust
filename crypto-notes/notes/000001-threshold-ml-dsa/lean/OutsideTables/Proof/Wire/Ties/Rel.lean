import OutsideTables.Proof.Wire.Ties.Facts

/-! # The relation between the first board and the middle board -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_seq)
open MoulinTables (Name Item Fp)
open MoulinTables.Wire.Locks (keeps_drawn)
open Screens (Done Next)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)

/-! ## Equal until a guess is true -/
/-- The later table keeps what was drawn. -/
def Grows {Z : Type} {V : Z → Type} (T T' : Tab V) : Prop := ∀ z y, T z = some y → T' z = some y
def Bad (log : List (Guess R)) (F : Cells R) : Prop := ∃ g ∈ log, F (.inl g.1) = some g.2
abbrev left {α : Type} (q : Work R α) (K : Coarse R) := lawWith (ro (Cell.law R)) q K
abbrev right {α : Type} (q : Code R α) (F : Cells R) := lawWith (ro (Fine.law R)) q F
/-- The two programs end in related values and tables, unless a guess in `log` is true. -/
def Until {α β : Type} (log : List (Guess R)) (q : Work R α) (K : Coarse R) (q' : Code R β) (F : Cells R) (P : α → Coarse R → β → Cells R → Prop) : Prop :=
  Coupled (fun r r' => Bad log r'.2 ∨ P r.1 r.2 r'.1 r'.2) 1 0 (left q K) (right q' F)
namespace Until
variable {α β γ δ : Type} {log : List (Guess R)} {q : Work R α} {K : Coarse R} {q' : Code R β} {F : Cells R} {P P' : α → Coarse R → β → Cells R → Prop}
theorem of_bad (b : Bad log F) : Until log q K q' F P :=
  Coupled.of_forall _ fun _ hr _ => .inl (b.imp fun _ g => ⟨g.1, keeps_drawn hr g.2⟩)
theorem pure {a : α} {b : β} (h : P a K b F) : Until log (Pure.pure a) K (Pure.pure b) F P := Coupled.pure (.inr h)
theorem mono (h : Until log q K q' F P) (m : ∀ a K b F, ¬ Bad log F → P a K b F → P' a K b F) : Until log q K q' F P' :=
  Coupled.mono h (fun _ r' k => (Classical.em (Bad log r'.2)).imp_right fun n => m _ _ _ _ n (k.resolve_left n)) le_rfl le_rfl
theorem bind {f : α → Work R γ} {g : β → Code R δ} {Q : γ → Coarse R → δ → Cells R → Prop} (h : Until log q K q' F P)
    (k : ∀ a K b F, ¬ Bad log F → P a K b F → Until log (f a) K (g b) F Q) : Until log (q >>= f) K (q' >>= g) F Q := by
  unfold Until left right
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq h fun r r' e => ?_
  by_cases b : Bad log r'.2
  exacts [of_bad b, k _ _ _ _ b (e.resolve_left b)]
theorem map {f : α → γ} {g : β → δ} {Q : γ → Coarse R → δ → Cells R → Prop} (h : Until log q K q' F fun a K b F => Q (f a) K (g b) F) :
    Until log (f <$> q) K (g <$> q') F Q := by
  unfold Until left right
  rw [lawWith_map, lawWith_map]; exact Coupled.map h
/-- Parts that keep an invariant and give related values. -/
theorem each {n : ℕ} {f : Fin n → Work R α} {g : Fin n → Code R β} {I : Coarse R → Cells R → Prop} {V : Fin n → α → β → Prop}
    (h : ∀ i K F, ¬ Bad log F → I K F → Until log (f i) K (g i) F fun a K b F => V i a b ∧ I K F) (n₀ : ¬ Bad log F) (s : I K F) :
    Until log (Common.each n f) K (Common.each n g) F fun a K b F => (∀ i, V i (a i) (b i)) ∧ I K F := by
  induction n generalizing K F with
  | zero => exact pure ⟨fun i => i.elim0, s⟩
  | succ n ih =>
    refine (h 0 K F n₀ s).bind fun a K b F n₁ k => (ih (V := fun i => V i.succ) (fun i => h i.succ) n₁ k.2).bind fun _ _ _ _ _ k' => pure ⟨fun i => ?_, k'.2⟩
    cases i using Fin.cases
    exacts [k.1, k'.1 _]
end Until

/-! ## The relation -/
abbrev gc (z : Oracle R) : Cell R := .inr (.oracle z)
/-- The call holds the values of its keys. -/
def Real (F : Cells R) : Oracle R → Prop
  | .commit n a e => F (.inl (.seed n a)) = some e
  | .show n a b x => F (.inl (.two n a b)) = some x
  | .wrap n a x => F (.inl (.tok n a)) = some x
  | .cover n a x x' => F (.inl (.tok n a)) = some x ∧ F (.inl (.two n a true)) = some x'
/-- What the middle board holds at a point of `G`. -/
def view (B' : Board R) (F : Cells R) (z : Oracle R) : Option z.Val := (B'.set z).or (F (.inr (gc z)))
/-- The secrets of an attempt are drawn on both sides. -/
def Drawn (B : Board R) (K : Coarse R) (F : Cells R) (n : Name) (y y' : p.Helper → Vec 5 Fq × Wrap R × (Bool → Word))
    (κ : p.Helper → R.Tok × (Bool → R.K)) : Prop :=
  B.jobs n.unpair.1 ≠ none ∧ K (.inr (.gifts n)) = some y ∧ K (.inl (.inl (.tokens n))) = some κ ∧ F (.inr (.inr (.gifts n))) = some y' ∧
    ∀ a, let k := κ a + (B.desk.naming n.unpair.1).token n a
      (y' a).1 = (y a).1 ∧ (y' a).2.1 = (y a).2.1 ∧ F (.inl (.tok n a)) = some k.1 ∧
        ∀ b, F (.inl (.two n a b)) = some (k.2 b) ∧ K (gc (.show n a b (k.2 b))) = some ((y' a).2.2 b)
/-- The seeds of a coin are drawn on both sides. -/
def Sown (B : Board R) (K : Coarse R) (F : Cells R) (n : Name) (e : p.Helper → Word) (c : p.Helper → Long) : Prop :=
  B.jobs n.unpair.1 ≠ none ∧ K (.inl (.inl (.seeds n))) = some e ∧ F (.inr (.inr (.seals n))) = some c ∧
    ∀ a, let k := e a + (B.desk.naming n.unpair.1).seed n a; F (.inl (.seed n a)) = some k ∧ K (gc (.commit n a k)) = some (c a)
/-- The item has been touched. -/
def Touched (B : Board R) (K : Coarse R) (F : Cells R) : Item → Prop
  | .attempt n => ∃ y y' κ, Drawn B K F n y y' κ | .coin n => ∃ e c, Sown B K F n e c | .kit _ => True
/-- The board without what only the middle board keeps. -/
def strip (B' : Board R) : Board R := { B' with set := fun _ => none, settled := fun _ => none, released := ∅ }
structure Rel (B : Board R) (K : Coarse R) (B' : Board R) (S : Side R) (F : Cells R) : Prop where
  board : B = strip B'
  tidy : Tidy C Cs cap B
  rows : ∀ z, K (.inr (.rows z)) = F (.inr (.inr (.rows z)))
  macs : ∀ b a j s, K (.inr (.mac b a j s)) = F (.inr (.inr (.mac b a j s)))
  attempt : ∀ n, Touched B K F (.attempt n) ∨ K (.inr (.gifts n)) = none ∧ K (.inl (.inl (.tokens n))) = none ∧ F (.inr (.inr (.gifts n))) = none ∧
    ∀ a, F (.inl (.tok n a)) = none ∧ ∀ b, F (.inl (.two n a b)) = none
  coin : ∀ n, Touched B K F (.coin n) ∨ K (.inl (.inl (.seeds n))) = none ∧ F (.inr (.inr (.seals n))) = none ∧ ∀ a, F (.inl (.seed n a)) = none
  /-- `G` agrees off the true points, and where the key has shown. -/
  agree : ∀ z, ¬ Real F z ∨ (guess z).1 ∈ S.opened → K (gc z) = view B' F z
  set : ∀ z, B'.set z ≠ none → Real F z ∧ (guess z).1 ∈ S.opened
  asked : ∀ z, F (.inr (gc z)) ≠ none → guess z ∈ S.log ∨ (guess z).1 ∈ S.opened
  opened : ∀ c ∈ S.opened, F (.inl c) ≠ none ∧ match c with | .tok n _ | .two n .. => Answered Cs B n | .seed .. => True
  /-- The first board reads a hidden wrap at a complete Answer, and a hidden stream for `y` at a complete Respond. -/
  hidden : ∀ z, Real F z → (guess z).1 ∉ S.opened → K (gc z) ≠ none →
    match z with | .wrap n .. => Answered Cs B n | .cover n .. => Responded Cs B n | _ => True
  ahead : ∀ n, F (.inr (.inr (.ahead n))) ≠ none → (∃ a, .two n a true ∈ S.opened) ∨ Responded Cs B n
  /-- After a release the sum of Respond is fixed on both sides. -/
  released : ∀ n a, .two n a true ∈ S.opened → ∃ l i π v e T, (l.at i).attempt = n ∧ Done Cs B (.answer l i π v e) ∧
    F (.inr (.inr (.ahead n))) = some T ∧ ∀ B₂ K₂, Next B B₂ → Grows K K₂ → left (B₂.responded C l i π v) K₂ = .pure (T, K₂)

/-- On the post `x`, at boards that meet `H`, the two sides give equal replies and related states, unless a guess is true. -/
def Agree (x : Post R) (H : Board R → Prop) : Prop := ∀ B K B' S F, Rel C Cs cap B K B' S F → ¬ Bad S.log F → H B →
  Until ((asked x).foldl Side.hear S).log (first C Cs cap x B) K (second C Cs cap x (B', S)) F fun r K r' F =>
    r.1 = r'.1 ∧ r'.2.2.log = ((asked x).foldl Side.hear S).log ∧ Rel C Cs cap r.2 K r'.2.1 r'.2.2 F
def AgreeOn (P : ∀ {p : Profile} {R : Rings p}, Post R → Prop) : Prop :=
  ∀ (p : Profile) (R : Rings p) (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (x : Post R), Given C Cs → P x → Agree C Cs cap x fun _ => True
/-- The last message under a label of this kind. -/
def AgreeLast (P : ∀ {p : Profile} {R : Rings p}, Label R → Prop) : Prop :=
  ∀ (p : Profile) (R : Rings p) (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (j : p.Holder) (l : Label R), Given C Cs → P l →
    Agree C Cs cap (.send j l) (Last C Cs cap · j l)
def SwapCalls : Prop := AgreeOn fun | .hand .. | .send .. => False | _ => True
def SwapHand : Prop := AgreeOn fun | .hand .. => True | _ => False
def SwapEarly : Prop := ∀ (p : Profile) (R : Rings p) (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (j : p.Holder) (l : Label R), Given C Cs →
  Agree C Cs cap (.send j l) (¬ Last C Cs cap · j l)
def SwapQuiet : Prop := AgreeLast fun | .list _ | .mask .. | .open .. => True | _ => False
def SwapAnswer : Prop := AgreeLast fun | .answer .. => True | _ => False
def SwapRespond : Prop := AgreeLast fun | .respond .. => True | _ => False
/-- The ignored reads of one item. -/
def Touch : Prop := ∀ (p : Profile) (R : Rings p) (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (B : Board R) K B' S F (y : Item),
  Rel C Cs cap B K B' S F → B.jobs (batch y) ≠ none →
  Until S.log (touch B y) K (touch' y) F fun _ K₁ _ F₁ => Rel C Cs cap B K₁ B' S F₁ ∧ Touched B K₁ F₁ y ∧ ∀ y', Touched B K F y' → Touched B K₁ F₁ y'

/-! ## Later boards -/
variable {C Cs cap} {B B₂ B' B₂' : Board R} {K : Coarse R} {S : Side R} {F : Cells R}
theorem naming_next (n : Next B B₂) {b} (h : B.jobs b ≠ none) :
    (B₂.desk.naming b).token = (B.desk.naming b).token ∧ (B₂.desk.naming b).seed = (B.desk.naming b).seed := by
  obtain ⟨J, h⟩ := Option.ne_none_iff_exists'.1 h
  simp [Desk.naming, Board.desk, h, n.jobs _ _ h]
theorem jobs_next (n : Next B B₂) {b} (h : B.jobs b ≠ none) : B₂.jobs b ≠ none := by
  obtain ⟨J, h⟩ := Option.ne_none_iff_exists'.1 h
  rw [n.jobs _ _ h]; nofun
theorem Touched.next (n : Next B B₂) {y} (h : Touched B K F y) : Touched B₂ K F y := by
  cases y with
  | attempt m => obtain ⟨y, y', κ, a, b⟩ := h; exact ⟨y, y', κ, jobs_next n a, by rw [(naming_next n a).1]; exact b⟩
  | coin m => obtain ⟨e, c, a, b⟩ := h; exact ⟨e, c, jobs_next n a, by rw [(naming_next n a).2]; exact b⟩
  | kit => trivial
/-- A change of the boards that sets nothing. -/
theorem Rel.frame (h : Rel C Cs cap B K B' S F) (n : Next B B₂) (t : Tidy C Cs cap B₂) (e : B₂ = strip B₂') (s : B₂'.set = B'.set) :
    Rel C Cs cap B₂ K B₂' S F where
  board := e
  tidy := t
  rows := h.rows
  macs := h.macs
  attempt m := (h.attempt m).imp_left (·.next n)
  coin m := (h.coin m).imp_left (·.next n)
  agree z k := by rw [h.agree z k, view, view, s]
  set z k := h.set z (s ▸ k)
  asked := h.asked
  opened c k := ⟨(h.opened c k).1, by have := (h.opened c k).2; cases c <;> first | exact this.next n | trivial⟩
  hidden z a b c := by have := h.hidden z a b c; cases z <;> first | exact this.next n | trivial
  ahead m k := (h.ahead m k).imp_right (·.next n)
  released m a k := let ⟨l, i, π, v, e, T, a, b, c, d⟩ := h.released m a k
    ⟨l, i, π, v, e, T, a, n.done b, c, fun B₃ K₂ n' => d B₃ K₂ (next_trans n n')⟩
theorem rel_start : Rel C Cs cap ({} : Board R) (fun _ => none) {} {} fun _ => none :=
  ⟨rfl, tidy_start, fun _ => rfl, fun _ _ _ _ => rfl, fun _ => .inr ⟨rfl, rfl, rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩, fun _ => .inr ⟨rfl, rfl, fun _ => rfl⟩,
    fun _ _ => rfl, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, nofun, fun _ _ _ h => (h rfl).elim, fun _ h => (h rfl).elim, nofun⟩
/-- The two boards allow the same posts. -/
theorem allows_strip (x : Post R) : (strip B').Allows C Cs cap x ↔ B'.Allows C Cs cap x := by
  rcases x with _ | _ | _ | _ | _ | ⟨j, _ | _ | _ | _ | _⟩ | _ | _ <;> rfl
theorem last_strip (j l) : Last C Cs cap (strip B') j l ↔ Last C Cs cap B' j l := and_congr (allows_strip _) Iff.rfl

end OutsideTables.Wire.Ties

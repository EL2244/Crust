import ExactSeeds.SlotBatch.Proof.Joined.MissDefs
/-! # Steps compose, and walks along digests are unique -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Miss
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Adv Both Hash known user)
open LowerBounds.Exact (law)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

theorem Grows.refl (l : Low J h) : Grows l l :=
  ⟨fun _ _ e => e, fun _ B e => ⟨B, e, rfl, fun _ x => x⟩, fun _ e => e, fun _ y e => ⟨y, e, rfl, rfl, rfl⟩, rfl, rfl⟩
theorem Grows.trans {l l' l'' : Low J h} (a : Grows l l') (b : Grows l' l'') : Grows l l'' where
  table z v e := b.table z v (a.table z v e)
  records rid B e := by
    obtain ⟨B', e', r', p'⟩ := a.records rid B e
    obtain ⟨B'', e'', r'', p''⟩ := b.records rid B' e'
    exact ⟨B'', e'', r''.trans r', fun j x => p'' j (p' j x)⟩
  known k e := b.known k (a.known k e)
  pages rid y e := by
    obtain ⟨y', e', o', ε', r'⟩ := a.pages rid y e
    obtain ⟨y'', e'', o'', ε'', r''⟩ := b.pages rid y' e'
    exact ⟨y'', e'', o''.trans o', ε''.trans ε', r''.trans r'⟩
  guessed := b.guessed.trans a.guessed
  tested := b.tested.trans a.tested
theorem Grows.page_none {l l' : Low J h} (a : Grows l l') {rid : J.E.Dg} (e : l'.pages rid = none) : l.pages rid = none := by
  cases e' : l.pages rid with
  | none => rfl
  | some y => obtain ⟨y', e'', -⟩ := a.pages rid y e'; rw [e] at e''; cases e''

theorem Moves.refl (l₀ l : Low J h) : Moves l₀ l l :=
  ⟨.refl l, fun _ e => e, fun _ _ _ e e' _ x => by rw [e] at e'; cases e'; exact x, fun _ _ _ e => e,
    fun _ _ _ r e => .inr ⟨r, e⟩, fun _ _ _ u => .inl u⟩
theorem Moves.trans {l₀ l l' l'' : Low J h} (a : Moves l₀ l l') (b : Moves l₀ l' l'') : Moves l₀ l l'' where
  toGrows := a.toGrows.trans b.toGrows
  same rid e := b.same rid (a.same rid e)
  priv rid B B'' e e'' j x := by
    obtain ⟨B', e', -⟩ := a.records rid B e
    exact a.priv rid B B' e e' j (b.priv rid B' B'' e' e'' j x)
  joined i n rid e := a.joined i n rid (b.joined i n rid e)
  stays i n rid r e := by
    rcases b.stays i n rid r e with e' | ⟨r', e'⟩
    exacts [.inl (a.joined i n rid e'), a.stays i n rid r' e']
  offered rid ms g u := (b.offered rid ms g u).elim (a.offered rid ms g) .inr
theorem Soft.refl (l₀ l : Low J h) : Soft l₀ l l := ⟨.refl l₀ l, fun _ => rfl⟩
theorem Soft.trans {l₀ l l' l'' : Low J h} (a : Soft l₀ l l') (b : Soft l₀ l' l'') : Soft l₀ l l'' :=
  ⟨a.toMoves.trans b.toMoves, fun rid => (b.seen rid).trans (a.seen rid)⟩
theorem Fine.next {l₀ l l' : Low J h} (a : Fine l₀ l) (ok : LowOk l') (g : Grows l l') : Fine l₀ l' :=
  ⟨a.start, ok, a.grows.trans g⟩
theorem Fine.refl {l : Low J h} (ok : LowOk l) : Fine l l := ⟨ok, ok, .refl l⟩

/-! ## Walks -/

theorem leads_mono {T T' : J.Table} (sub : ∀ z a, T z = some a → T' z = some a) {P : J.E.Program} {rid : J.E.Dg}
    {ms : List J.E.Msg} {g : J.E.Dg} (w : J.Leads T P rid ms g) : J.Leads T' P rid ms g := by
  induction w with
  | name => exact .name
  | step _ r t ih => exact .step ih r (sub _ _ t)
/-- The last step of a walk. -/
theorem leads_cases {T : J.Table} {P : J.E.Program} {rid : J.E.Dg} {ms : List J.E.Msg} {g : J.E.Dg}
    (w : J.Leads T P rid ms g) : (ms = [] ∧ g = rid) ∨ ∃ ms₀ g₀ e m y, J.Leads T P rid ms₀ g₀ ∧
      J.X.read P (ms₀.length + 1) e = some m ∧ T (.chain (ms₀.length + 1) g₀ e) = some y ∧
      ms = ms₀ ++ [P.keep (ms₀.length + 1) m] ∧ g = y.1 := by
  cases w with
  | name => exact .inl ⟨rfl, rfl⟩
  | step w r t => exact .inr ⟨_, _, _, _, _, w, r, t, rfl, rfl⟩
/-- The end of a walk from the name of a record is an answer of the oracle. -/
theorem leads_out {l : Low J h} (ok : LowOk l) {rid : J.E.Dg} {B : J.E.Record} (e : l.s.records rid = some B)
    {P : J.E.Program} {ms : List J.E.Msg} {g : J.E.Dg} (w : J.Leads l.T P rid ms g) :
    ∃ z a, l.T z = some a ∧ outOf z a = some g := by
  rcases leads_cases w with ⟨-, rfl⟩ | ⟨_, _, _, _, y, -, -, t, -, rfl⟩
  exacts [⟨_, _, (ok.named _ B e).1, rfl⟩, ⟨_, _, t, rfl⟩]

theorem oneWalk : OneWalk J h := by
  intro l ok rid rid' B B' ms ms' g e e' w w'
  induction w generalizing ms' with
  | name =>
    rcases leads_cases w' with ⟨rfl, rfl⟩ | ⟨_, _, _, _, y, -, -, t, -, hg⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd (ok.inj _ _ _ _ rid (ok.named _ B e).1 t rfl (congrArg some hg.symm)) (by simp)
  | @step ms g₀ s m y w r t ih =>
    rcases leads_cases w' with ⟨rfl, hg⟩ | ⟨ms₁, g₁, s₁, m₁, y₁, w₁, r₁, t₁, rfl, hg⟩
    · exact absurd (ok.inj _ _ _ _ rid' t (ok.named _ B' e').1 (congrArg some hg) rfl) (by simp)
    · have := ok.inj _ _ _ _ y.1 t t₁ rfl (congrArg some hg.symm)
      obtain ⟨hl, rfl, rfl⟩ := Hash.chain.inj this
      obtain ⟨rfl, rfl⟩ := ih ms₁ w₁
      rw [e] at e'; cases e'
      rw [r] at r₁; cases r₁
      exact ⟨rfl, rfl⟩
end ExactSeeds.SlotBatch.Joined.Proof.Miss

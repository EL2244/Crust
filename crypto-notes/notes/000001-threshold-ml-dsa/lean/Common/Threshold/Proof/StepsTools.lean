import Common.Threshold.Statement.Steps
import Common.Threshold.Proof.Schnorr
/-! # Tools: the chance of a written play is the verdict on its log -/
noncomputable section
namespace Common.Threshold.Steps
open Classical Finset Function Common Witness

/-- The log after one move. -/
def after (M : Model puppet) (w : Log puppet) : Move puppet → Log puppet
  | .step i run x => if ¬ w.Corrupt i ∧ M.allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then
      w.add (.step i run x () x.getRight?.toList) else w
  | .corrupt i => if M.corruptible w i ∧ ¬ w.Corrupt i then w.add (.corrupt i) else w
  | _ => w
theorem answer_log (M : Model puppet) (x : Move puppet) (g : Config puppet) :
    Leaves (fun r => r.2.log = after M g.log x) (M.answer x g) := by
  cases x with
  | oracle x => exact x.elim
  | ideal c x => exact x.elim
  | corrupt i => simp only [Model.answer, after]; split_ifs <;> rfl
  | step i run x =>
    simp only [Model.answer, after]; split_ifs
    · exact fun _ => rfl
    · rfl
theorem serve_log {α : Type} (M : Model puppet) (a : α) : ∀ (l : List (Move puppet)) (g : Config puppet),
    Leaves (fun r => r.1 = a ∧ r.2.log = l.foldl (after M) g.log)
      ((l.foldr (fun x k => Prog.ask x fun _ => k) (Prog.ret a : Prog (Move puppet) Move.Reply α)).serve M.answer g)
  | [], _ => ⟨rfl, rfl⟩
  | x :: l, g => leaves_bind _ _ (leaves_mono _ (answer_log M x g) fun r hr => by
      have := serve_log M a l r.2
      rw [hr] at this
      exact this)
theorem pr_zero {O : Type} {RO : O → Type} (E : Env O RO) (p : Prog O RO Prop) (h : Leaves (fun v => ¬ v) p) : E.Pr p = 0 := by
  have := pr_one E (Not <$> p) (leaves_map _ _ h)
  rw [Env.pr_not] at this
  linarith
/-- The last log of the play. -/
def last (M : Model puppet) (C : Finset ℕ) (l : List (Move puppet)) : Log puppet :=
  l.foldl (after M) ⟨(), C.toList.map .corrupt⟩
theorem chance_eq {α : Type} (M : Model puppet) (win : Goal puppet α) (l : List (Move puppet)) (a : α) (C : Finset ℕ)
    (Q : Log puppet → Prop) (h : ∀ g, win a g = .ret (Q g.log)) : chance M win l a C = if Q (last M C l) then 1 else 0 := by
  have key : ∀ P : Prop → Prop, P (Q (last M C l)) → Leaves P (M.game C win (script l a)) := fun P hP =>
    leaves_bind _ _ (leaves_mono _ (serve_log M a l _) fun r hr => by
      show Leaves P (win r.1 r.2)
      rw [hr.1, h, hr.2]
      exact hP)
  split_ifs with q
  · exact pr_one _ _ (key _ q)
  · exact pr_zero _ _ (key _ q)
theorem forged_eq (M : Model puppet) (level : Fin 5) (P : Log puppet → Forgery toy → Prop) (l) (f : Forgery toy) (C) :
    chance M (M.forged level P) l f C =
      if M.Protects (last M C l) (strictAt level) f.origin ∧ P (last M C l) f then 1 else 0 := by
  rw [chance_eq M _ l f C (fun w => (True ∧ M.Protects w (strictAt level) f.origin) ∧ P w f) fun _ => rfl]
  simp only [true_and]

theorem party (w : Log puppet) (c : ℕ) (P : ℕ → Prop) : w.Party c P ↔ (c = 1 ∧ P 0) ∨ (c ≠ 0 ∧ P c) := by
  constructor
  · rintro ⟨i, rfl, h⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact .inl ⟨rfl, h⟩
    · have : max i 1 = i := max_eq_left hi
      exact .inr ⟨by show max i 1 ≠ 0; rw [this]; exact hi.ne', by show P (max i 1); rwa [this]⟩
  · rintro (⟨rfl, h⟩ | ⟨hc, h⟩)
    · exact ⟨0, rfl, h⟩
    · exact ⟨c, max_eq_left (Nat.pos_of_ne_zero hc), h⟩
section
variable (M : Model puppet) (w : Log puppet) (d : ℕ → Request toy → Prop) (x : Bool) (h : Holding toy) (m : ℕ)
theorem triv0 : M.Trivial w d x h m 0 ↔ ∃ r, (r.share = h ∧ r.msg = m) ∧ ∃ c ∈ h.com.parties, d c r := Iff.rfl
theorem triv1 : M.Trivial w d x h m 1 ↔ M.Enough w h fun c => ∃ r, (r.share = h ∧ r.msg = m) ∧ d c r := Iff.rfl
theorem triv2 : M.Trivial w d x h m 2 ↔ ∃ r, (r.share = h ∧ r.msg = m) ∧ M.Enough w h (d · r) := Iff.rfl
theorem triv3 : M.Trivial w d x h m 3 ↔ ∃ r, (r.share = h ∧ r.msg = m) ∧ M.Enough w h (d · r) ∧
    (∀ c ∈ r.signers, M.Honest w h c → w.Echoed c r → d c r) ∧
    (x = true → ∀ c, M.Honest w h c → w.Answered c r → c ∈ r.signers ∧ (true = true → w.Echoed c r)) := Iff.rfl
theorem triv4 : M.Trivial w d x h m 4 ↔ ∃ r, (r.share = h ∧ r.msg = m) ∧ M.Enough w h (d · r) ∧
    (∀ c ∈ r.signers, M.Honest w h c → d c r) ∧
    (x = true → ∀ c, M.Honest w h c → w.Answered c r → c ∈ r.signers ∧ (false = true → w.Echoed c r)) := Iff.rfl
end
/-- With no command to move a fit, born key, a goal on forgery reads the first holding alone. -/
theorem still (M : Model puppet) (hM : ∀ c B, M.tolerates c B → #B < c.T) {w : Log puppet} {h : Holding toy} (hb : w.Born h)
    (fit : M.Fit w h) (hw : ∀ i run new aux, ¬ w.Started i run (.reshare h new aux)) (s : Bool) :
    M.Protects w s h ∧ ∀ h', M.Line w s h h' ↔ h' = h :=
  have hA := not_agreed_of_fit M w hM fit hw s
  ⟨protects_of M w hb fit hA, fun _ => ⟨line_eq M w hA, fun e => e ▸ .first⟩⟩
/-- The count of `Enough` on the dealt holding, with party 5 alone corrupt. -/
theorem enough_home {w : Log puppet} (hc : ∀ i, w.Corrupt i ↔ i = 5) (P : ℕ → Prop) : static.Enough w home P ↔
    P 1 ∧ P 2 ∨ P 1 ∧ P 3 ∨ P 1 ∧ P 4 ∨ P 2 ∧ P 3 ∨ P 2 ∧ P 4 ∨ P 3 ∧ P 4 := by
  simp only [Model.Enough, home, Model.Honest, party, hc, Model.static, filter_insert, filter_singleton]
  by_cases P 1 <;> by_cases P 2 <;> by_cases P 3 <;> by_cases P 4 <;> simp [*]
theorem honest_static {w : Log puppet} (hc : ∀ i, w.Corrupt i ↔ i = 5) (h c) : static.Honest w h c ↔ c ≠ 0 ∧ c ≠ 5 := by
  simp only [Model.Honest, party, hc, Model.static]
  constructor
  · rintro ⟨a, b⟩; constructor <;> rintro rfl <;> simp at a b
  · rintro ⟨a, b⟩; simp [a, b]
theorem fit_home {w : Log puppet} (hc : ∀ i, w.Corrupt i ↔ i = 5) : static.Fit w home := by
  simp only [Model.Fit, honest_static hc]
  simp [home, Model.static, filter_insert, filter_singleton]
/-- What the log shows after the moves `l`, if the game let each of them run. -/
structure Shows (w : Log puppet) (C : Finset ℕ) (l : List (Move puppet)) : Prop where
  started : ∀ i run t, w.Started i run t ↔ tell i run t ∈ l
  noted : ∀ i run y, w.Noted i run y ↔ note i run y ∈ l
  corrupt : ∀ i, w.Corrupt i ↔ i ∈ C ∨ .corrupt i ∈ l
/-- The game lets each move of the second list run, after those of the first. -/
def Runs (falls : Prop) (C : Finset ℕ) : List (Move puppet) → List (Move puppet) → Prop
  | _, [] => True
  | d, .step i run x :: l => (i ∉ C ∧ .corrupt i ∉ d ∧ (x.isLeft → ∀ t, tell i run t ∉ d)) ∧ Runs falls C (d ++ [.step i run x]) l
  | d, .corrupt i :: l => (falls ∧ i ∉ C ∧ .corrupt i ∉ d) ∧ Runs falls C (d ++ [.corrupt i]) l
  | _, _ => False
theorem shows_fold (M : Model puppet) (falls : Prop) (ha : ∀ w i run x, M.allows w i run x) (hc : falls → ∀ w i, M.corruptible w i)
    (C : Finset ℕ) : ∀ (l d : List (Move puppet)) (w : Log puppet), Shows w C d → Runs falls C d l →
    Shows (l.foldl (after M) w) C (d ++ l)
  | [], d, w, s, _ => by simpa using s
  | .oracle x :: _, _, _, _, _ => x.elim
  | .ideal _ x :: _, _, _, _, _ => x.elim
  | .step i run x :: l, d, w, s, ⟨⟨a, b, c⟩, r⟩ => by
    have := shows_fold M falls ha hc C l _ (w.add (.step i run x () x.getRight?.toList)) ?_ r
    · rw [List.foldl_cons, after, if_pos ⟨by simp [s.corrupt, a, b], ha .., fun h t => by simpa [s.started] using c h t⟩]
      simpa using this
    · refine ⟨fun j n t => ?_, fun j n y => ?_, fun j => ?_⟩
      · rw [List.mem_append, ← s.started]
        simp only [Log.Started, Log.add, List.mem_cons, Event.step.injEq, tell, Move.step.injEq, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨o, n', ⟨h1, h2, h3, -⟩ | h⟩
          · exact .inr ⟨h1, h2, h3⟩
          · exact .inl ⟨o, n', h⟩
        · rintro (⟨o, n', h⟩ | ⟨h1, h2, h3⟩)
          · exact ⟨o, n', .inr h⟩
          · exact ⟨(), _, .inl ⟨h1, h2, h3, trivial, rfl⟩⟩
      · rw [List.mem_append, ← s.noted]
        simp only [Log.Noted, Log.add, List.mem_cons, Event.step.injEq, note, Move.step.injEq, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨z, o, n', ⟨h1, h2, h3, -, h5⟩ | h, hy⟩
          · subst h5
            cases x with
            | inl t => simp at hy
            | inr v => exact .inr ⟨h1, h2, by simpa using hy⟩
          · exact .inl ⟨z, o, n', h, hy⟩
        · rintro (⟨z, o, n', h, hy⟩ | ⟨h1, h2, h3⟩)
          · exact ⟨z, o, n', .inr h, hy⟩
          · exact ⟨x, (), _, .inl ⟨h1, h2, rfl, trivial, rfl⟩, by simp [← h3]⟩
      · have := s.corrupt j
        simp only [Log.Corrupt] at this
        simp [Log.Corrupt, Log.add, this]
  | .corrupt i :: l, d, w, s, ⟨⟨f, a, b⟩, r⟩ => by
    have := shows_fold M falls ha hc C l _ (w.add (.corrupt i)) ?_ r
    · rw [List.foldl_cons, after, if_pos ⟨hc f .., by simp [s.corrupt, a, b]⟩]
      simpa using this
    · refine ⟨fun j n t => ?_, fun j n y => ?_, fun j => ?_⟩
      · have := s.started j n t
        simp only [Log.Started] at this
        simpa [Log.Started, Log.add, tell, - exists_and_right] using this
      · have := s.noted j n y
        simp only [Log.Noted] at this
        simpa [Log.Noted, Log.add, note] using this
      · have := s.corrupt j
        simp only [Log.Corrupt] at this
        simp [Log.Corrupt, Log.add, this, or_comm, or_left_comm]
theorem shows (M : Model puppet) (falls : Prop) (ha : ∀ w i run x, M.allows w i run x) (hc : falls → ∀ w i, M.corruptible w i)
    (C : Finset ℕ) (l : List (Move puppet)) (r : Runs falls C [] l) : Shows (last M C l) C l := by
  simpa [last] using shows_fold M falls ha hc C l [] ⟨(), C.toList.map .corrupt⟩
    ⟨by simp [Log.Started], by simp [Log.Noted], by simp [Log.Corrupt]⟩ r
theorem shows_static (C : Finset ℕ) (l : List (Move puppet)) (r : Runs False C [] l) : Shows (last static C l) C l :=
  shows static False (fun _ _ _ _ => trivial) nofun C l r
/-- The verdict of each way of counting on a play with party 5 corrupt and no command to move the key. -/
theorem plain {l : List (Move puppet)} (hc : ∀ i, (last static {5} l).Corrupt i ↔ i = 5)
    (hw : ∀ i run new aux, ¬ (last static {5} l).Started i run (.reshare home new aux)) (level : Fin 5) (s : ℕ) :
    let w := last static {5} l
    (chance static (static.unapproved level) l (forgery s) = if static.Trivial w w.Approved false home 0 level then 0 else 1) ∧
    (chance static (static.unanswered level) l (forgery s) = if static.Trivial w w.Answered true home 0 level then 0 else 1) ∧
    chance static (static.unreleased level) l (forgery s) =
      if ∃ y, static.Trivial w (w.Released y) true home 0 level then 0 else 1 := by
  have := still static (fun _ _ h => h.1) (h := home) (.inl rfl) (fit_home hc) hw (strictAt level)
  refine ⟨?_, ?_, ?_⟩
  · rw [Model.unapproved, forged_eq]; simp [forgery, Model.New, this.1, this.2]
  · rw [Model.unanswered, forged_eq]; simp [forgery, Model.New, this.1, this.2]
  · rw [Model.unreleased, forged_eq]; simp only [forgery, Model.New, this.1, this.2, forall_eq, true_and]
    simp only [← not_exists, ite_not]
end Common.Threshold.Steps

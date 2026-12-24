import Refine.Glaze.Proof.Pairs.Step
/-! # The notes follow the ledgers -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common (Leaves)
variable {Y : Setup} {α β σ Q Q' : Type} {A : Q → Type} {A' : Q' → Type}

theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q A α} {f : α → Prog Q A β} (h : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_all (p : Prog Q A α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_next {P' : β → Prop} (p : Prog Q A α) {f : α → Prog Q A β} (hf : ∀ a, Leaves P' (f a)) : Leaves P' (p >>= f) :=
  leaves_bind (leaves_all p) fun a _ => hf a
theorem leaves_map {P : α → Prop} {P' : β → Prop} {p : Prog Q A α} {f : α → β} (h : Leaves P p) (hf : ∀ a, P a → P' (f a)) : Leaves P' (f <$> p) :=
  leaves_bind h hf
theorem leaves_mono {P P' : α → Prop} (p : Prog Q A α) (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_serve {P : α → Prop} (h : (x : Q) → σ → Prog Q' A' (A x × σ)) (p : Prog Q A α) : ∀ s, Leaves P p → Leaves (P ·.1) (p.serve h s) := by
  induction p with
  | ret a => exact fun _ c => c
  | draw l k ih => exact fun s c b => ih b s (c b)
  | ask x k ih => exact fun s c => leaves_next (h x s) fun r => ih r.1 r.2 (c r.1)
theorem leaves_feed {P : α → Prop} {γ : Type} (v : ℕ → γ) (p : Prog Q A α) : ∀ n, Leaves P p → Leaves P (feed v p n) := by
  induction p with
  | ret a => exact fun _ c => c
  | draw l k ih =>
    intro n c
    rw [feed]; split
    · exact ih _ _ (c _)
    · exact fun b => ih b _ (c b)
  | ask x k ih => exact fun n c r => ih r _ (c r)
theorem leaves_fixed {P : α → Prop} (g : (x : Q) → A x) (p : Prog Q A α) (c : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; rw [(PMF.mem_support_pure_iff _ _).1 hb]; exact c
  | draw l k ih => intro b hb; obtain ⟨v, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih v (c v) b hb
  | ask x k ih => exact ih _ (c _)

/-- The notes hold the set of each pool of party i, and content and attempt of each proved block. -/
def Marked (t : Marks Y) (i : Party Y.ρ) (l : Ledger Y.G) : Prop := ∀ id, ∀ p ∈ l.pools id, t.1 i id = p.set ∧
  ∀ b ct k c os, p.stage b = .proved ct k c os → t.2 i id b = (ct, Glaze.Game.number b k)
def Kept₇ (l l' : Ledger Y.G) : Prop :=
  ∀ id, ∀ p' ∈ l'.pools id, ∃ p ∈ l.pools id, p'.set = p.set ∧ ∀ b ct k c os, p'.stage b = .proved ct k c os → p.stage b = .proved ct k c os
/-- What a step over the check does to sets and proved blocks. -/
def Moved (l : Ledger Y.G) (x : Command (types Y.G) ⊕ In Y.G) (r : Said Y.G × Ledger Y.G) : Prop := match x, r.1 with
  | .inr (.join id S B), .done => r.2.pools = update l.pools id (some { set := S, blocks := B })
  | .inr (.prove id b k os), .proved ct .. => ∃ p ∈ l.pools id, ∃ c, r.2 = l.staged id p b (.proved ct k c os)
  | .inr (.answer id b), .response _ => provedAt l id b ≠ none ∧ Kept₇ l r.2
  | _, _ => Kept₇ l r.2
theorem Kept₇.refl (l : Ledger Y.G) : Kept₇ l l := fun _ p h => ⟨p, h, rfl, fun _ _ _ _ _ e => e⟩
theorem Kept₇.put {l : Ledger Y.G} {id p p'} (h : l.pools id = some p) (a) (e : p'.set = p.set)
    (e' : ∀ b ct k c os, p'.stage b = .proved ct k c os → p.stage b = .proved ct k c os) : Kept₇ l ⟨a, update l.pools id (some p')⟩ := fun id' q hq => by
  by_cases c : id' = id
  · subst c; simp only [update_self, Option.mem_def, Option.some.injEq] at hq; subst hq; exact ⟨p, h, e, e'⟩
  · exact ⟨q, by simpa only [update_of_ne c] using hq, rfl, fun _ _ _ _ _ e => e⟩
theorem Kept₇.staged {l : Ledger Y.G} {id p} (h : l.pools id = some p) (b) {s : Stage Y.G} (n : ∀ ct k c os, s ≠ .proved ct k c os) :
    Kept₇ l (l.staged id p b s) := .put h _ rfl fun b' ct k c os e => by
  by_cases x : b' = b
  · subst x; exact (n _ _ _ _ (by simpa using e)).elim
  · simpa only [update_of_ne x] using e
theorem control_moved (k i run x l) : Leaves (Moved l x) (Glaze.Game.control (Γ := Y.G) k i run x l) := by
  rcases x with (_ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _)
  all_goals simp only [Glaze.Game.control]
  all_goals repeat' first
    | exact Kept₇.refl l | exact rfl | exact Kept₇.staged ‹_› _ nofun | (refine Kept₇.put ‹_› _ ?_ ?_; rfl; exact fun _ _ _ _ _ e => e)
    | exact ⟨by simp [provedAt, *], Kept₇.staged ‹_› _ nofun⟩
    | exact ⟨_, ‹_›, _, rfl⟩ | (with_reducible refine leaves_next _ fun _ => ?_) | split | (show Moved _ _ _; split)
theorem Marked.kept {t : Marks Y} {i l l'} (h : Marked t i l) (k : Kept₇ l l') : Marked t i l' := fun id p' hp => by
  obtain ⟨p, m, e, e'⟩ := k id p' hp
  exact ⟨(h id p m).1.trans e.symm, fun b ct k c os s => (h id p m).2 b ct k c os (e' b ct k c os s)⟩
theorem next_other (t : Marks Y) {i j} (n : j ≠ i) (x y) : (t.next i x y).1 j = t.1 j ∧ (t.next i x y).2 j = t.2 j := by
  unfold Marks.next; split <;> simp [n]
/-- The notes after a command or an input. -/
def Marks.after (t : Marks Y) (i : Party Y.ρ) (x : Command (types Y.G) ⊕ In₂ Y.G) (y : Said₂ Y.G) : Marks Y := x.elim (fun _ => t) fun x => t.next i x y
theorem step₂_marked (u : Streams.Supply (Γ := Y.G) Y.N) (i run x) (s : State₂ Y.G) (w) {t : Marks Y} (h : Marked t i s.1.2.1) :
    Leaves (fun r => Marked (t.after i x r.1.1) i r.1.2.1.2.1) (Streams.step₂ u i run x s w) := by
  have inner (sent y) (s : State₂ Y.G) : Leaves (fun r => Moved s.1.2.1 y (r.1.1, r.1.2.1.2.1)) (inner₅ i u run sent y s w) :=
    leaves_map (leaves_serve _ _ _ (leaves_serve _ _ _ (control_moved ..))) fun _ c => c
  have round (id x) : Leaves (fun r => r.2.1 = s.1) (roundProg i s id x) := by
    unfold roundProg
    cases s.2 id
    · rfl
    · exact leaves_next _ fun _ => leaves_map (leaves_all _) fun r _ => by cases r <;> rfl
  have pool (id x) (e : outer i (.inr x) s = (roundProg i s id x).via fun y => call (R := Steps.Ans Y.G) (.inl y)) (n : ∀ y, t.next i x y = t) :
      Leaves (fun r => Marked (t.after i (.inr x) r.1.1) i r.1.2.1.2.1) (Streams.step₂ u i run (.inr x) s w) := by
    rw [step₂_round _ _ _ _ _ id _ e]
    exact leaves_map (leaves_feed _ _ _ (round id x)) fun r e => by simp only [Marks.after, Sum.elim_inr, n, e]; exact h
  rcases x with x | x
  · exact leaves_map (inner _ (.inl x) s) fun _ c => h.kept c
  cases x
  case pool1 id S B =>
    refine leaves_map (inner _ (.inr (.join id S B)) s) fun ⟨⟨y, s'⟩, _⟩ c => ?_
    dsimp only at c ⊢
    split
    · subst y
      intro id' p hp
      rw [show s'.1.2.1.pools = _ from c] at hp
      by_cases e : id' = id
      · subst e; simp only [update_self, Option.mem_def, Option.some.injEq] at hp; subst hp
        exact ⟨by simp [Marks.after, Marks.next], nofun⟩
      · rw [update_of_ne e] at hp
        exact ⟨by simpa [Marks.after, Marks.next, e] using (h id' p hp).1, (h id' p hp).2⟩
    · cases y <;> first | exact h.kept c | contradiction
  case prove id b k os =>
    refine leaves_map (inner _ (.inr (.prove id b k os)) s) fun ⟨⟨y, s'⟩, _⟩ c => ?_
    dsimp only at c ⊢
    cases y
    case proved ct k' o =>
      obtain ⟨q, hq, c', e⟩ := c
      rw [if_neg nofun, show s'.1.2.1 = _ from e]
      intro id' p hp
      by_cases e : id' = id
      · subst e; simp only [Ledger.staged, update_self, Option.mem_def, Option.some.injEq] at hp; subst hp
        refine ⟨(h _ q hq).1, fun b' ct' k' c os st => ?_⟩
        by_cases e' : b' = b
        · subst e'; simp only [update_self, Stage.proved.injEq] at st; obtain ⟨rfl, rfl, -⟩ := st; simp [Marks.after, Marks.next]
        · simpa [Marks.after, Marks.next, e'] using (h _ q hq).2 b' ct' k' c os (by simpa only [update_of_ne e'] using st)
      · simp only [Ledger.staged, update_of_ne e] at hp
        exact ⟨(h id' p hp).1, by simpa [Marks.after, Marks.next, e] using (h id' p hp).2⟩
    all_goals split <;> exact h.kept c
  case pool7 id x =>
    have nd : Common.NoDraw (roundProg i s id (.pool7 id x)) := by
      unfold roundProg
      cases s.2 id
      · trivial
      · exact noDraw_bind (by exact fun _ => trivial) fun _ => noDraw_bind (noDraw_bind (noDraw_members _ _ _ (by exact fun _ _ => trivial))
          fun _ => trivial) fun _ => trivial
    rw [step₂_ready _ _ _ _ _ _ _ nd]
    exact leaves_bind (round id _) fun r e => leaves_map (inner _ (.inr (.ready id)) r.2) fun _ c => Marked.kept (by rw [e]; exact h) c
  case commit id b => exact leaves_map (inner _ (.inr (.commit id b)) s) fun _ c => h.kept c
  case reveal id b x y => exact leaves_map (inner _ (.inr (.reveal id b x y)) s) fun _ c => h.kept c
  case score id b x => exact leaves_map (inner _ (.inr (.score id b x)) s) fun _ c => h.kept c
  case answer id b x => exact leaves_map (inner _ (.inr (.answer id b)) s) fun ⟨⟨y, _⟩, _⟩ c => h.kept (by cases y <;> first | exact c | exact c.2)
  all_goals exact pool _ _ rfl fun _ => rfl
theorem step₂_proved (u : Streams.Supply (Γ := Y.G) Y.N) (i run id b x) (s : State₂ Y.G) (w) :
    Leaves (fun r => ∀ v, r.1.1 = .inner (.response v) → provedAt s.1.2.1 id b ≠ none) (Streams.step₂ u i run (.inr (.answer id b x)) s w) :=
  leaves_map (leaves_map (P' := fun r => Moved s.1.2.1 (.inr (.answer id b)) (r.1.1, r.1.2.1.2.1))
    (leaves_serve _ _ _ (leaves_serve _ _ _ (control_moved ..))) fun _ c => c) fun ⟨⟨y, _⟩, _⟩ c v e => by cases e; exact c.1

end Refine.Glaze.Play

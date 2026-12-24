import MoulinCores.Proof.Wire.Kept
import MoulinCores.Statement.Wire.First

/-! # Further facts on one step of the book, under all replies -/
noncomputable section
namespace MoulinCores.Wire.First.Ends
open Common Common.KeyOnly Finset Function Classical Outer
variable {p : Profile} {C : Finset p.Party} {N : Counts} {B : Book p} {α : Type}

theorem goes_of_ends {key : Key} {Φ : α → Prop} {c : MoulinCores.Code p α} (h : Outer.Ends Φ c) (V : Vault p) :
    Goes key (fun a _ => Φ a) c V := by
  induction c generalizing V with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb) V
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r) V
    · rw [Goes]
      split_ifs
      · exact fun o _ => ih _ (h _) _
      · exact ih _ (h _) _
theorem ends_ite {Q : Type} {A : Q → Type} {Φ : α → Prop} (c : Prop) [Decidable c] (a b : Prog Q A α) :
    Outer.Ends Φ (if c then a else b) ↔ (c → Outer.Ends Φ a) ∧ (¬ c → Outer.Ends Φ b) := by
  split_ifs with h <;> simp [h]
theorem ends_vault {x : Ask p} {Φ : x.Reply → Prop} : Outer.Ends Φ (vault x) ↔ ∀ r, Φ r := Iff.rfl
theorem ends_hash {x : Bytes} {Φ : Out → Prop} : Outer.Ends Φ (hash (p := p) x) ↔ ∀ r, Φ r := Iff.rfl

/-- The attempt is closed at `j`, or waits for Release. -/
def Late (B : Book p) (j : p.Party) (a : Name) : Prop :=
  B.status j a.1 = .passed ∧ (B.phase j a = none ∨ ∃ v, B.phase j a = some (.releasing, v))
/-- What grows, and what stays. -/
structure Grows (B B' : Book p) : Prop where
  key : B.key ≠ none → B.keyed → B'.key = B.key
  made : B.made ⊆ B'.made
  passed : ∀ j n, B.status j n = .passed → B'.status j n = .passed
  late : ∀ j a, Late B j a → B'.phase j a = none ∨ B'.phase j a = B.phase j a
/-- What an accepted opening, release or last reply says of the book before it. -/
def Says (B B' : Book p) : (x : Call p) → x.Reply → Prop
  | .act n (.open i j κ), some _ => ∀ v, B'.phase j (n, i) = some (.after p.last, v) →
      ∃ v₀ r, B.phase j (n, i) = some (.before p.last, v₀) ∧ B.At n r ∧ B.Free j r.crew (.kit κ) ∧ v.kit = κ
  | .act n (.release i j), some _ => ∃ v, B.phase j (n, i) = some (.releasing, v) ∧ B'.releases (n, i) j = some v
  | .act n (.tell i j ψ D), some _ => ∃ s v₀, B.phase j (n, i) = some (.after s, v₀) ∧ B'.opens = B.opens ∧ (s = p.last →
      B'.phase j (n, i) = none ∨ B'.phase j (n, i) =
        some (.releasing, { v₀ with low := fun l => if p.stage (p.slot l) = p.last then ψ l else v₀.low l, mask := D }))
  | _, _ => True

theorem Grows.refl : Grows B B := ⟨fun _ _ => rfl, subset_rfl, fun _ _ e => e, fun _ _ _ => .inr rfl⟩
theorem grows_of {B' : Book p} (made : B.made ⊆ B'.made := by exact subset_rfl) (e₁ : B'.key = B.key := by rfl)
    (e₂ : B'.status = B.status := by rfl) (e₃ : B'.phase = B.phase := by rfl) : Grows B B' :=
  ⟨fun _ _ => e₁, made, fun _ _ e => e₂ ▸ e, fun _ _ _ => .inr (by rw [e₃])⟩
theorem grows_phase {B' : Book p} {j a ph v} (h : B.phase j a = some (ph, v)) (hp : ph ≠ .releasing) (t)
    (e₃ : ∀ l a', B'.phase l a' = if l = j ∧ a' = a then t else B.phase l a') (e₀ : B'.made = B.made := by rfl)
    (e₁ : B'.key = B.key := by rfl) (e₂ : B'.status = B.status := by rfl) : Grows B B' := by
  refine ⟨fun _ _ => e₁, e₀ ▸ subset_rfl, fun _ _ e => e₂ ▸ e, fun l a' ⟨_, e⟩ => .inr ?_⟩
  rw [e₃, if_neg]
  rintro ⟨rfl, rfl⟩
  rcases e with e | ⟨w, e⟩ <;> rw [h] at e
  · exact nomatch e
  · exact hp (Prod.mk.inj (Option.some.inj e)).1
theorem grows_close {B' : Book p} {j a} (e₃ : ∀ l a', B'.phase l a' = if l = j ∧ a' = a then none else B.phase l a')
    (e₀ : B'.made = B.made := by rfl) (e₁ : B'.key = B.key := by rfl) (e₂ : B'.status = B.status := by rfl) : Grows B B' := by
  refine ⟨fun _ _ => e₁, e₀ ▸ subset_rfl, fun _ _ e => e₂ ▸ e, fun l a' _ => ?_⟩
  rw [e₃]; split_ifs
  · exact .inl rfl
  · exact .inr rfl
theorem grows_status {j n t} {B₀ : Book p} (h : B.status j n ≠ .passed) (e₀ : B₀.made = B.made := by rfl) (e₁ : B₀.key = B.key := by rfl)
    (e₂ : B₀.status = B.status := by rfl) (e₃ : B₀.phase = B.phase := by rfl) : Grows B (B₀.setStatus j n t) := by
  refine ⟨fun _ _ => e₁, e₀ ▸ subset_rfl, fun l m e => ?_, fun _ _ _ => .inr (by rw [← e₃]; rfl)⟩
  rw [Book.setStatus_status, if_neg, e₂]; exact e
  rintro ⟨rfl, rfl⟩; exact h e

theorem facts_act (pk : PK) {n r} (hr : B.At n r) (x : Act p) :
    Outer.Ends (fun o => Grows B o.2 ∧ Says B o.2 (.act n x) o.1) (B.act C N pk n r x) := by
  have no : Grows B B ∧ Says B B (.act n x) none := ⟨.refl, by cases x <;> trivial⟩
  cases x with
  | join j =>
    simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff]
    exact ⟨fun c => ⟨grows_status (by simp [c.2.1]), trivial⟩, fun _ => no⟩
  | fail j =>
    simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff]
    exact ⟨fun c => ⟨grows_status (by simp [c]), trivial⟩, fun _ => no⟩
  | pass j points =>
    simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff]
    refine ⟨fun c => ⟨⟨fun _ _ => rfl, subset_rfl, fun l m e => ?_, fun l a e => .inr ?_⟩, trivial⟩, fun _ => no⟩
    · show (B.setStatus j n .passed).status l m = _
      rw [Book.setStatus_status]; split_ifs; exacts [rfl, e]
    · show update B.phase j _ l a = _
      by_cases x : l = j
      · subst x
        rw [update_self, if_neg]
        rintro ⟨rfl, -⟩
        exact nomatch c.1.symm.trans e.1
      · rw [update_of_ne x]
  | nonce | kit | block =>
    simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
    exact ⟨fun _ _ => ⟨grows_of (Set.subset_insert ..), trivial⟩, fun _ => no⟩
  | start | enter | round | showBlock | showDither =>
    simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
    exact ⟨fun _ _ => ⟨grows_of, trivial⟩, fun _ => no⟩
  | spoil =>
    simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff]
    exact ⟨fun _ => ⟨grows_of, trivial⟩, fun _ => no⟩
  | top i j msg =>
    simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
    refine ⟨fun e => ?_, fun _ => no⟩
    obtain ⟨⟨_, v₀⟩, e₀, rfl : _ = Phase.ready⟩ := Option.map_eq_some_iff.1 e
    exact ⟨fun _ _ => ⟨grows_phase e₀ nofun _ (B.setPhase_phase j _ _), trivial⟩,
      fun _ _ => ⟨grows_phase e₀ nofun _ (B.setPhase_phase j _ _), trivial⟩⟩
  | hear i j w =>
    simp only [Book.act]
    split
    · next v e =>
      simp only [challengeOf, digest, Outer.Ends.seq_iff, ends_hash, Outer.Ends.pure_iff]
      intro _ _ _ o
      split_ifs
      · exact ⟨grows_phase e nofun _ (B.setPhase_phase j _ _), trivial⟩
      · exact ⟨grows_close (B.close_phase j _), trivial⟩
    · exact no
  | «open» i j κ =>
    simp only [Book.act]
    split
    · next t v e =>
      simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, Outer.Ends.seq_iff, ends_vault]
      have done (Spent : Item p → Prop) (c : t = p.last → B.Free j r.crew (.kit κ)) (z) :
          let B' := (B.mark j Spent .spent).opened j (n, i) t (if t = p.last then { v with kit := κ } else v)
          Grows B B' ∧ Says B B' (.act n (.open i j κ)) (some z) := by
        refine ⟨grows_phase e nofun _ ((B.mark j Spent .spent).setPhase_phase j _ _), fun w h => ?_⟩
        simp only [Book.opened, Book.setPhase, update_self, Option.some.injEq, Prod.mk.injEq, Phase.after.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨v, r, e, hr, c rfl, by rw [if_pos rfl]⟩
      exact ⟨fun c _ => ⟨fun _ _ _ => done _ c.2 _, fun _ => done _ c.2 _⟩, fun _ => no⟩
    · exact no
  | tell i j ψ D =>
    simp only [Book.act]
    split
    · next t v e =>
      simp only [Outer.Ends.pure_iff]
      split_ifs with h₁ h₂
      · subst h₂
        exact ⟨grows_phase e nofun _ (B.setPhase_phase j _ _), _, v, e, rfl, fun _ => .inr ((B.setPhase_phase ..).trans (if_pos ⟨rfl, rfl⟩))⟩
      · exact ⟨grows_phase e nofun _ (B.setPhase_phase j _ _), _, v, e, rfl, fun h => absurd h h₂⟩
      · exact ⟨grows_close (B.close_phase j _), _, v, e, rfl, fun _ => .inl ((B.close_phase ..).trans (if_pos ⟨rfl, rfl⟩))⟩
    · exact no
  | release i j =>
    simp only [Book.act]
    split
    · next v e =>
      simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, Outer.Ends.seq_iff, ends_vault]
      refine ⟨fun c => ⟨fun _ t => ?_, fun _ => ⟨grows_close ((B.mark j _ _).close_phase j _), v, e, by simp⟩⟩, fun _ => no⟩
      show _ ∧ _
      split_ifs <;> exact ⟨grows_close ((B.mark j _ _).close_phase j _), v, e, by simp⟩
    · exact no
  | ask i =>
    simp only [Book.act]
    split
    · simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
      exact ⟨fun _ _ => ⟨grows_of, trivial⟩, fun _ => no⟩
    · exact no
  | close i j => exact ⟨grows_close (B.close_phase j _), trivial⟩

theorem facts (x : Call p) : Outer.Ends (fun o => Grows B o.2 ∧ Says B o.2 x o.1) (Book.step C N x B) := by
  cases x with
  | key =>
    simp only [Book.step, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
    exact ⟨fun _ => ⟨.refl, trivial⟩, fun c _ => ⟨⟨fun _ e => (c e).elim, subset_rfl, fun _ _ e => e, fun _ _ _ => .inr rfl⟩, trivial⟩⟩
  | propose r => exact ⟨grows_of, trivial⟩
  | act n x =>
    simp only [Book.step]
    split
    · next pk r e e' => exact facts_act _ e' x
    · exact ⟨.refl, by cases x <;> trivial⟩
  | drop j z =>
    simp only [Book.step, Outer.Ends.pure_iff]
    split
    · exact ⟨grows_close (B.close_phase j _), trivial⟩
    · exact ⟨grows_of, trivial⟩
    · exact ⟨.refl, trivial⟩
  | restart j =>
    refine ⟨⟨fun _ _ => rfl, subset_rfl, fun l m e => ?_, fun l a _ => ?_⟩, trivial⟩
    · by_cases x : l = j
      · subst x; simp [e]
      · simp [x, e]
    · by_cases x : l = j
      · subst x; simp
      · simp [x]

/-- Only a join takes a signer into a batch. -/
theorem joins (x : Call p) : Outer.Ends (fun o => ∀ j n, o.2.status j n ≠ .idle → B.status j n ≠ .idle ∨ x = .act n (.join j) ∧ o.2.requests = B.requests)
    (Book.step C N x B) := by
  have st {j n t} {B₀ : Book p} (e₀ : B₀.status = B.status) (h : B.status j n ≠ .idle) (l m) (e : (B₀.setStatus j n t).status l m ≠ .idle) :
      B.status l m ≠ .idle := by
    rw [Book.setStatus_status] at e; split_ifs at e with c
    · rw [c.1, c.2]; exact h
    · exact e₀ ▸ e
  cases x with
  | key => simp only [Book.step, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]; exact ⟨fun _ _ _ e => .inl e, fun _ _ _ _ e => .inl e⟩
  | propose r => exact fun _ _ e => .inl e
  | drop j z => simp only [Book.step, Outer.Ends.pure_iff]; split <;> exact fun _ _ e => .inl e
  | restart j =>
    refine fun l m e => .inl fun x => e ?_
    by_cases z : l = j
    · subst z; simp [x]
    · simp [z, x]
  | act n x =>
    simp only [Book.step]
    split
    swap
    · exact fun _ _ e => .inl e
    cases x with
    | join j =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff]
      refine ⟨fun _ l m e => ?_, fun _ _ _ e => .inl e⟩
      rw [Book.setStatus_status] at e; split_ifs at e with c
      · rw [c.1, c.2]; exact .inr ⟨rfl, rfl⟩
      · exact .inl e
    | fail j =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff]
      exact ⟨fun c l m e => .inl (st rfl (by simp [c]) l m e), fun _ _ _ e => .inl e⟩
    | pass j points =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff]
      exact ⟨fun c l m e => .inl (st (B₀ := B) (t := .passed) rfl (by simp [c.1]) l m e), fun _ _ _ e => .inl e⟩
    | nonce | kit | block | start | enter | round | showBlock | showDither =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
      exact ⟨fun _ _ _ _ e => .inl e, fun _ _ _ e => .inl e⟩
    | spoil =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff]
      exact ⟨fun _ _ _ e => .inl e, fun _ _ _ e => .inl e⟩
    | top =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
      exact ⟨fun _ => ⟨fun _ _ _ _ e => .inl e, fun _ _ _ _ e => .inl e⟩, fun _ _ _ e => .inl e⟩
    | hear =>
      simp only [Book.act]
      split
      · simp only [challengeOf, digest, Outer.Ends.seq_iff, ends_hash, Outer.Ends.pure_iff]
        intro _ _ _ o
        split_ifs <;> exact fun _ _ e => .inl e
      · exact fun _ _ e => .inl e
    | «open» =>
      simp only [Book.act]
      split
      · simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, Outer.Ends.seq_iff, ends_vault]
        exact ⟨fun _ _ => ⟨fun _ _ _ _ _ e => .inl e, fun _ _ _ e => .inl e⟩, fun _ _ _ e => .inl e⟩
      · exact fun _ _ e => .inl e
    | tell =>
      simp only [Book.act]
      split
      · simp only [Outer.Ends.pure_iff]
        split_ifs <;> exact fun _ _ e => .inl e
      · exact fun _ _ e => .inl e
    | release =>
      simp only [Book.act]
      split
      · simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, Outer.Ends.seq_iff, ends_vault]
        refine ⟨fun c => ⟨fun _ t => ?_, fun _ _ _ e => .inl e⟩, fun _ _ _ e => .inl e⟩
        show ∀ _ _, _ → _
        split_ifs <;> exact fun _ _ e => .inl e
      · exact fun _ _ e => .inl e
    | ask =>
      simp only [Book.act]
      split
      · simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
        exact ⟨fun _ _ _ _ e => .inl e, fun _ _ _ e => .inl e⟩
      · exact fun _ _ e => .inl e
    | close => exact fun _ _ e => .inl e

end MoulinCores.Wire.First.Ends

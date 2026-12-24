import Ml87.Glaze.Groups.Statement.Engine
/-! # The reader of lists needs no more steps than the string has values, for groups at ML-DSA-87 -/
namespace Glaze.Game.Joined.OnEngine
open Flat

/-- A reader gives back at most the values that it was given. -/
def Shrinks (α : Type) [Flat α] : Prop := ∀ l (a : α) l', get l = some (a, l') → l'.length ≤ l.length

variable {α β : Type} [Flat α] [Flat β]

/-- Two bounds on the steps that both reach the length of the string give one result. -/
theorem many_steps (h : Shrinks α) : ∀ (j k : ℕ) (l : List Moulin.Fp), l.length ≤ j → l.length ≤ k → Flat.many (α := α) j l = Flat.many k l
  | j, k, [], _, _ => by cases j <;> cases k <;> rfl
  | 0, _, _ :: _, hj, _ => by simp at hj
  | _ + 1, 0, _ :: _, _, hk => by simp at hk
  | j + 1, k + 1, x :: l, hj, hk => by
    simp only [List.length_cons] at hj hk
    simp only [Flat.many]
    split_ifs
    · rfl
    · cases e : (get l : Option (α × List Moulin.Fp)) with
      | none => rfl
      | some y =>
        have := h l y.1 y.2 e
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [many_steps h j k y.2 (by omega) (by omega)]

theorem many_shrinks (h : Shrinks α) : ∀ (k : ℕ) (l : List Moulin.Fp) (a : List α) l', Flat.many k l = some (a, l') → l'.length ≤ l.length
  | 0, _, _, _, e => by simp [Flat.many] at e
  | _ + 1, [], _, _, e => by simp [Flat.many] at e
  | k + 1, x :: l, a, l', e => by
    simp only [Flat.many] at e
    split_ifs at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e; simp [← e.2]
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨y, e₁, z, e₂, -, rfl⟩ := e
      have := h l y.1 y.2 e₁
      have := many_shrinks h k y.2 z.1 z.2 e₂
      simp only [List.length_cons]; omega

theorem each_shrinks (h : Shrinks α) : ∀ (n : ℕ) (l : List Moulin.Fp) (a : Fin n → α) l', Flat.each n l = some (a, l') → l'.length ≤ l.length
  | 0, l, _, _, e => by simp only [Flat.each, Option.some.injEq, Prod.mk.injEq] at e; simp [← e.2]
  | n + 1, l, a, l', e => by
    simp only [Flat.each, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨y, e₁, z, e₂, -, rfl⟩ := e
    exact (each_shrinks h n y.2 z.1 z.2 e₂).trans (h l y.1 y.2 e₁)

theorem shrinks_byte : Shrinks (Fin 256) := by
  rintro (_ | ⟨x, l⟩) a l' e
  · cases e
  · change (if h : x.val < 256 then some ((⟨x.val, h⟩ : Fin 256), l) else none) = _ at e
    split_ifs at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e; simp [← e.2]
theorem shrinks_score : Shrinks Score := by
  rintro (_ | ⟨x, l⟩) a l' e
  · cases e
  · change some (down x, l) = _ at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e; simp [← e.2]
theorem shrinks_pair (h : Shrinks α) (h' : Shrinks β) : Shrinks (α × β) := by
  intro l a l' e
  change (do let (a, l) ← get l; let (b, l) ← get l; pure ((a, b), l) : Option ((α × β) × _)) = _ at e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨y, e₁, z, e₂, -, rfl⟩ := e
  exact (h' _ z.1 z.2 e₂).trans (h l y.1 y.2 e₁)
theorem shrinks_option (h : Shrinks α) : Shrinks (Option α) := by
  rintro (_ | ⟨x, l⟩) a l' e
  · cases e
  · change (if x = 0 then some (none, l) else (get l).map (Prod.map some id)) = _ at e
    split_ifs at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e; simp [← e.2]
    · obtain ⟨y, e₁, e₂⟩ := Option.map_eq_some_iff.1 e
      have := h l y.1 y.2 e₁
      have : l' = y.2 := (congrArg Prod.snd e₂).symm
      simp only [List.length_cons, this]; omega
theorem shrinks_list (h : Shrinks α) : Shrinks (List α) := fun l a l' e => many_shrinks h l.length l a l' e
theorem shrinks_each {n : ℕ} (h : Shrinks α) : Shrinks (Fin n → α) := fun l a l' e => each_shrinks h n l a l' e

theorem shrinks_listed : Shrinks Listed := by
  intro l a l' e
  obtain ⟨y, e₁, e₂⟩ := Option.map_eq_some_iff.1 e
  have := shrinks_pair (shrinks_list (shrinks_each shrinks_byte)) (shrinks_pair (shrinks_each shrinks_byte) (shrinks_each shrinks_byte)) l y.1 y.2 e₁
  rwa [show l' = y.2 from (congrArg Prod.snd e₂).symm]

/-- The reader of lists is the reader with any larger bound on its steps. -/
theorem get_list (h : Shrinks α) (l : List Moulin.Fp) (k : ℕ) (hk : l.length ≤ k) : (get l : Option (List α × _)) = Flat.many k l :=
  many_steps h l.length k l le_rfl hk

/-- The two lists that a public output holds: the nodes of an entry and the links of a view. -/
theorem _root_.Ml87.Glaze.Groups.lists_read (l : List Moulin.Fp) (k : ℕ) (hk : l.length ≤ k) :
    (get l : Option (List Common.Seed × _)) = Flat.many k l ∧ (get l : Option (List Four × _)) = Flat.many k l :=
  ⟨get_list (shrinks_each shrinks_byte) l k hk, get_list (shrinks_each shrinks_score) l k hk⟩

end Glaze.Game.Joined.OnEngine

import OneRound.TicketsProofReal

/-! The simulation, which reads neither the password nor the secret, and the map that turns its values into those of
the game with uniform functions. -/

open scoped BigOperators Classical
open Finset

set_option linter.unusedSectionVars false

namespace OneRound.Tickets

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {Server W V Key : Type} [Fintype Server]
  [Fintype W] [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] {T L B : ℕ}
  {F : Key → Input Server V T L → Alg Y V} {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] {word : D ↪ W}
  {typed : I → D → W}

local notation "𝒢" => game B F M C word typed
local notation "Book'" => Book X Server W V Key C I T L

/-- The values of the game with uniform functions, and further ones that only the simulation reads. -/
structure World (Y : X → Type) (W V Key D I : Type) (T L : ℕ) (M : Finset Server) where
  O : Oracle Y
  f : ↥Mᶜ × Input Server V T L → V
  H₁ : Salted Server W V T L → V
  H₂ : V × W → V × V
  pw : D
  random : V
  s : V
  σ : Server → Key
  c : Ticket Server T L → V
  CK : V × V
  e : Ticket Server T L × I → V

local notation "World'" => World Y W V Key D I T L M

variable (F) (ω : World Y W V Key D I T L M)

noncomputable def World.Q : Oracle (Value Y Server W V Key T L)
  | .pub x => ω.O x
  | .h₁ p => ω.H₁ p
  | .h₂ p => ω.H₂ p
  | .prf k key x => if h : k ∈ Mᶜ then ω.f (⟨k, h⟩, x) else (F key x).run ω.O

noncomputable def World.tab : Server → Input Server V T L → V := qf (ω.Q F) ω.σ

variable (word typed)

noncomputable def World.real (real : Bool) : Vals Y Server W V Key I T L :=
  realVals M (ω.tab F) (ω.Q F) (word ω.pw) (fun m => typed m ω.pw) ω.s fun k => if real then k else ω.random

/-- The salts of the corrupt servers are the prescribed ones. -/
def World.Prescribed (a : Met Server V T L) : Prop := ∀ k ∈ M, a.2 k = salt (ω.tab F) a.1 k

noncomputable def World.sim (m₀ : I) : Vals Y Server W V Key I T L where
  ask := ω.Q F
  tab := ω.tab F
  C := ω.CK.1
  c := ω.c
  digest a m := ω.e (a.1, m)
  accept a m d sum :=
    if m = m₀ ∧ ω.Prescribed F a ∧ sum = ∑ k ∈ a.1.1.1 ∩ M, ω.tab F k (.inr (a.1, d)) then some ω.CK.2 else none

/-- The input of `H₁` at set-up. -/
noncomputable def World.point (z : Ticket Server T L) : Salted Server W V T L := (z, salt (ω.tab F) z, word ω.pw)

variable (τ : Book X Server W V Key C I T L)

/-- The salt on which an honest client passed line 3 for `z`. -/
noncomputable def Book.honest (z : Ticket Server T L) : Option (Server → Option V) :=
  chosen fun u => ∃ c, τ.met c = some (z, u)

variable (M) in
/-- An honest server that did not answer on `(z, d)`. -/
noncomputable def Book.spare (z : Ticket Server T L) (d : V) : Option ↥Mᶜ :=
  chosen fun k => k.1 ∈ z.1.1 ∧ (k.1, .digest z d, true) ∉ τ.requests

noncomputable def ι₁ (j : Ticket Server T L × I) : Option (Salted Server W V T L) :=
  (τ.honest j.1).map fun u => (j.1, held M (ω.tab F) (j.1, u), typed j.2 ω.pw)

noncomputable def ι₃ (z : Ticket Server T L) : Option (↥Mᶜ × Input Server V T L) :=
  (τ.spare M z (ω.H₁ (ω.point F word z))).map fun k => (k, .inr (z, ω.H₁ (ω.point F word z)))

def P₀ : World' := { ω with random := ω.CK.2, CK := (ω.CK.1, ω.random) }

noncomputable def P₁ : World' :=
  { ω with H₁ := program (ι₁ F typed ω τ) ω.H₁ ω.e, e := displaced (ι₁ F typed ω τ) ω.H₁ ω.e }

noncomputable def shift (z : Ticket Server T L) : V :=
  ω.s + ∑ k ∈ z.1.1 with (τ.spare M z (ω.H₁ (ω.point F word z))).map Subtype.val ≠ some k,
    ω.tab F k (.inr (z, ω.H₁ (ω.point F word z)))

noncomputable def P₂ : World' := { ω with c := fun z => ω.c z - shift F word ω τ z }

noncomputable def P₃ : World' :=
  { ω with f := program (ι₃ F word ω τ) ω.f ω.c, c := displaced (ι₃ F word ω τ) ω.f ω.c }

noncomputable def P₄ : World' :=
  { ω with H₂ := Function.update ω.H₂ (ω.s, word ω.pw) ω.CK, CK := ω.H₂ (ω.s, word ω.pw) }

noncomputable def programmed (real : Bool) : World' :=
  P₄ word (P₃ F word (P₂ F word (P₁ F typed (if real then ω else P₀ ω) τ) τ) τ)

variable {F word typed ω τ}

theorem ι₁_inj (new : ∀ m m' pw, typed m pw = typed m' pw → m = m') (j j' p) (h : ι₁ F typed ω τ j = some p)
    (h' : ι₁ F typed ω τ j' = some p) : j = j' := by
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨u', -, e⟩ := Option.map_eq_some_iff.1 h'
  simp only [Prod.mk.injEq] at e
  exact Prod.ext e.1.symm (new _ _ _ e.2.2).symm

theorem ι₃_inj (z z' p) (h : ι₃ F word ω τ z = some p) (h' : ι₃ F word ω τ z' = some p) : z = z' := by
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨u', -, e⟩ := Option.map_eq_some_iff.1 h'
  simp only [Prod.mk.injEq, Sum.inr.injEq] at e
  exact e.2.1.symm

theorem tab_honest {k} (hk : k ∉ M) (x) : ω.tab F k x = ω.f (⟨k, mem_compl.2 hk⟩, x) := dite_eq_left _

theorem tab_corrupt {k} (hk : k ∈ M) (x) : ω.tab F k x = (F (ω.σ k) x).run ω.O := dite_eq_right (by simpa using hk)

theorem tab_P₃ {k x} (h : ∀ z hk, ι₃ F word ω τ z ≠ some (⟨k, hk⟩, x)) : (P₃ F word ω τ).tab F k x = ω.tab F k x := by
  by_cases hk : k ∈ M
  · rw [tab_corrupt hk, tab_corrupt hk]; rfl
  · rw [tab_honest hk, tab_honest hk]; exact program_of_ne _ _ fun z => h z _

theorem salt_P₃ (k z) : (P₃ F word ω τ).tab F k (.inl z) = ω.tab F k (.inl z) := tab_P₃ (by simp [ι₃])

theorem point_P₃ (z) : (P₃ F word ω τ).point F word z = ω.point F word z := by
  simp only [World.point, Prod.mk.injEq, true_and]
  exact ⟨funext fun k => by simp only [salt, salt_P₃], rfl⟩

theorem programmed_injective (new : ∀ m m' pw, typed m pw = typed m' pw → m = m') (τ : Book') (real) :
    Function.Injective fun ω : World' => programmed F word typed ω τ real := by
  have h₀ : Function.Injective fun ω : World' => if real then ω else P₀ ω := by
    cases real
    · exact Function.Involutive.injective (f := P₀) fun _ => rfl
    · exact fun _ _ => id
  have h₁ : Function.Involutive fun ω : World' => P₁ F typed ω τ := fun ω => by
    have : ι₁ F typed (P₁ F typed ω τ) τ = ι₁ F typed ω τ := rfl
    simp only [P₁] at this ⊢
    simp only [this, program_program, displaced_program (ι₁_inj new)]
  have h₂ : Function.Injective fun ω : World' => P₂ F word ω τ :=
    Function.LeftInverse.injective (g := fun ω => { ω with c := fun z => ω.c z + shift F word ω τ z }) fun ω => by
      have : shift F word (P₂ F word ω τ) τ = shift F word ω τ := rfl
      simp only [P₂] at this ⊢
      simp only [this, sub_add_cancel]
  have h₃ : Function.Involutive fun ω : World' => P₃ F word ω τ := fun ω => by
    have : ι₃ F word (P₃ F word ω τ) τ = ι₃ F word ω τ := by
      funext z
      simp only [ι₃, point_P₃]
      rfl
    simp only [P₃] at this ⊢
    simp only [this, program_program, displaced_program ι₃_inj]
  have h₄ : Function.Involutive fun ω : World' => P₄ word ω := fun ω => by simp [P₄]
  exact h₄.injective.comp (h₃.injective.comp (h₂.comp (h₁.injective.comp h₀)))

variable (F word typed ω τ) in
/-- What the proof uses of a programmed world `ρ`. -/
structure Programmed (ρ : World') (real : Bool) : Prop where
  O : ρ.O = ω.O
  σ : ρ.σ = ω.σ
  pw : ρ.pw = ω.pw
  s : ρ.s = ω.s
  H₁ : ρ.H₁ = program (ι₁ F typed ω τ) ω.H₁ ω.e
  H₂ : ∀ p ≠ (ω.s, word ω.pw), ρ.H₂ p = ω.H₂ p
  C : (ρ.H₂ (ω.s, word ω.pw)).1 = ω.CK.1
  K : (if real then (ρ.H₂ (ω.s, word ω.pw)).2 else ρ.random) = ω.CK.2
  salt : ∀ k z, ρ.tab F k (.inl z) = ω.tab F k (.inl z)
  answer : ∀ k z d, k ∈ M ∨ (k, .digest z d, true) ∈ τ.requests ∨ d ≠ ρ.H₁ (ω.point F word z) →
    ρ.tab F k (.inr (z, d)) = ω.tab F k (.inr (z, d))
  sum : ∀ z, τ.spare M z (ρ.H₁ (ω.point F word z)) ≠ none →
    ω.s + ∑ k ∈ z.1.1, ρ.tab F k (.inr (z, ρ.H₁ (ω.point F word z))) = ω.c z

theorem programmed_spec (real) : Programmed F word typed ω τ (programmed F word typed ω τ real) real := by
  let ω₁ := P₁ F typed (if real then ω else P₀ ω) τ
  let ω₂ := P₂ F word ω₁ τ
  have tab (k x) : (programmed F word typed ω τ real).tab F k x = (P₃ F word ω₂ τ).tab F k x := rfl
  have tab₂ : ω₂.tab F = ω.tab F := by cases real <;> rfl
  have point : ω₂.point F word = ω.point F word := by cases real <;> rfl
  have H₁ : (programmed F word typed ω τ real).H₁ = ω₂.H₁ := rfl
  have other (k z d) (h : ∀ hk, τ.spare M z d = some ⟨k, hk⟩ → d ≠ ω₂.H₁ (ω.point F word z)) :
      (P₃ F word ω₂ τ).tab F k (.inr (z, d)) = ω.tab F k (.inr (z, d)) := by
    rw [tab_P₃, tab₂]
    intro z' hk e
    obtain ⟨k', hk', e⟩ := Option.map_eq_some_iff.1 e
    simp only [Prod.mk.injEq, Sum.inr.injEq, point] at e hk'
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact h hk hk' rfl
  refine ⟨by cases real <;> rfl, by cases real <;> rfl, by cases real <;> rfl, by cases real <;> rfl,
    by cases real <;> rfl, fun p hp => ?_, ?_, ?_, fun k z => ?_, fun k z d h => ?_, fun z hz => ?_⟩
  · cases real <;> exact Function.update_of_ne hp ..
  · cases real <;> simp [programmed, P₄, P₃, P₂, P₁, P₀]
  · cases real
    · rfl
    · exact congrArg Prod.snd (Function.update_self ..)
  · rw [tab, salt_P₃, tab₂]
  · rw [tab]
    refine other k z d fun hk hs => ?_
    rcases h with h | h | h
    exacts [absurd h (mem_compl.1 hk), absurd h (chosen_spec hs).2, h]
  · obtain ⟨⟨g, hg⟩, hs⟩ := Option.ne_none_iff_exists'.1 hz
    rw [H₁] at hs ⊢
    have at_g : (P₃ F word ω₂ τ).tab F g (.inr (z, ω₂.H₁ (ω.point F word z))) = ω₂.c z := by
      rw [tab_honest (mem_compl.1 hg)]
      exact program_of_eq ι₃_inj _ _ (by simp [ι₃, point, hs])
    have c₂ : ω₂.c z = ω.c z - (ω.s + ∑ k ∈ z.1.1.erase g, ω.tab F k (.inr (z, ω₂.H₁ (ω.point F word z)))) := by
      have : ω₂.c z = ω.c z - (ω.s + ∑ k ∈ z.1.1 with (τ.spare M z (ω₂.H₁ (ω.point F word z))).map Subtype.val ≠ some k,
          ω.tab F k (.inr (z, ω₂.H₁ (ω.point F word z)))) := by cases real <;> rfl
      rw [this, hs]
      congr 3
      ext k
      simp [and_comm, eq_comm]
    simp only [tab]
    rw [← add_sum_erase _ _ (chosen_spec hs).1, at_g, c₂, sum_congr rfl fun k hk => other k z _ fun _ e =>
      absurd (by simpa [hs] using e) (ne_of_mem_erase hk).symm]
    abel

end OneRound.Tickets

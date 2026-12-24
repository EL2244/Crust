import Proof.Cover
/-!
Two conflicting exits, for Appendix A. The party's own is called for at height `e` and has only a PQC witness. The
adversary's has an ECC witness and pays the party as much. The adversary can `sweep` the coin after `δ` blocks.
-/
namespace Upgrade.Cover.Rival

inductive Tx | mine | theirs | sweep deriving DecidableEq
inductive Wit | pqc | ecc | free deriving DecidableEq
open Tx Wit Item Classical

@[reducible] noncomputable def exits (e δ : ℕ) : Protocol where
  Event := Unit
  Tx := Tx
  Wit := Wit
  Secret := Unit
  Key := Bool
  Msg := Wit
  items w := {signature (decide (w = pqc)) w}
  pqc w := w ≠ ecc
  completes t
    | pqc => t = mine
    | ecc => t = theirs
    | free => t = sweep
  conflict t t' := t ≠ t'
  ancestor _ _ := False
  consistent o := (∀ h, sweep ∈ o.block h → e + δ ≤ h) ∧ ∀ h h' t t', t ∈ o.block h → t' ∈ o.block h' → t = t'
  needs _ := ∅
  own k := k = true
  oneTime _ := False
  given _ _ := ∅
  gets _ _ := Set.univ
  called _ t := if t = mine then some e else none
  usual _ _ := pqc
  backup _ _ := pqc
  payout o := if ∃ h, sweep ∈ o.block h then 0 else 1

variable {e δ Δ D b c l m : ℕ} {re : Prop} {sh : ℕ → Prop} {τ : Tx}

theorem called_iff {o t e'} : (exits e δ).called o t = some e' ↔ t = mine ∧ e' = e := by
  simp only [exits]; split_ifs with h <;> simp [h, eq_comm]

theorem makes {o s} : Makes (P := exits e δ) o s mine pqc := ⟨rfl, fun _ _ => ⟨0, by omega, trivial⟩⟩

theorem guarantees (le : Δ ≤ D) (lt : D < δ) : Guarantees (exits e δ) 1 Δ D := fun r l _ _ tk => by
  have : Settled r.outline mine (e + D) :=
    (tk mine e (called_iff.2 ⟨rfl, rfl⟩)).elim (·.mono (by omega)) (·.2)
  obtain ⟨s, a, t', k, -⟩ := this
  refine (ite_eq_right fun ⟨h, g⟩ => ?_).ge
  obtain rfl := l.consistent.2 s h _ _ k g
  have := l.consistent.1 s k; omega

/-- The contract meets every hypothesis on the protocol. -/
theorem premises (le : Δ ≤ D) (lt : D < δ) : let P := exits e δ
    Able P ∧ Covered P ∧ Ordered P ∧ Guarantees P 1 Δ D ∧ Alone P (¬ P.pqc ·) ∧ Alone P P.pqc := by
  have able : Able (exits e δ) := fun _ _ t _ c => by obtain ⟨rfl, -⟩ := called_iff.1 c; exact makes
  refine ⟨able, ⟨fun _ _ t _ c => by obtain ⟨rfl, -⟩ := called_iff.1 c; exact ⟨by simp, makes⟩, fun r l => ?_⟩,
    ⟨⟨fun _ => ⟨_, nofun⟩⟩, nofun⟩, guarantees le lt, fun _ _ t _ _ w c k v => ?_, fun r l t _ _ w c k v => ?_⟩
  · refine harmless able l ⟨fun s t x _ k => by simp at k, fun h k m₁ m₂ _ ot => ot.elim, fun s t k m t' w' se i _ c j => ?_⟩
    obtain ⟨-, e, c', -⟩ := l.sends s t _ se
    obtain ⟨rfl, -⟩ := called_iff.1 c'
    cases w' <;> simp_all
  · obtain ⟨rfl, -⟩ := called_iff.1 c
    have := v.1; cases w <;> simp_all
  · obtain ⟨rfl, -⟩ := called_iff.1 c
    have := v.1
    cases w <;> simp at this
    rcases v.2 _ rfl with (⟨_, -, g⟩ | ⟨s, lt, t, w, se, g⟩) | g | ⟨g, -⟩
    · cases g
    · obtain ⟨-, _, c', -⟩ := l.sends s t w se
      obtain ⟨rfl, -⟩ := called_iff.1 c'
      exact ⟨s, lt, w, se, by cases w <;> simp_all⟩
    · simp at g
    · cases g

variable (e δ b c m τ) in
/-- The party sends at `e`, and again at the cutoff `c` if it switches there. Block `m` holds `τ`. -/
def story : Run (exits e δ) where
  events _ := ∅
  mined h t w := h = m ∧ t = τ ∧ w = if τ = mine then pqc else free
  sent s t w := t = mine ∧ w = pqc ∧ (s = e ∨ s = c ∧ b = c)

theorem settled_iff {h} : Settled (story e δ b c m τ).outline mine h ↔ m ≤ h :=
  ⟨fun ⟨_, a, _, ⟨_, k, _⟩, _⟩ => k ▸ a, fun a => ⟨m, a, τ, ⟨_, rfl, rfl, rfl⟩, (eq_or_ne τ mine).imp_right (.inl ·.symm)⟩⟩

/-- The other exit outbids the party's in answer to block `c - 1`, is not mined, and is evicted at `c`. -/
theorem disabled (hb : b ≤ e ∨ b = c) (ec : e < c) (late : c < e + Δ) (cm : c < m) (hm : b = c → m ≤ c + Δ)
    (hτ : τ = mine ∨ τ = sweep ∧ e + δ ≤ m) (open' : ¬ sh (c - 1)) :
    Disabled ⟨c, 0, re, l, sh⟩ Δ b (story e δ b c m τ) := by
  have seen : ∀ {h}, e < h → (story e δ b c m τ).Spends h mine pqc := fun a =>
    ⟨rfl, by rintro _ rfl; exact .inl (.inr ⟨e, a, _, _, ⟨rfl, rfl, .inl rfl⟩, rfl⟩)⟩
  refine ⟨⟨?_, by simp [story], ?_, fun _ _ _ _ _ _ => ⟨0, by omega, trivial⟩, ?_, ?_⟩, ?_,
    ⟨fun h t => if t = mine ∧ e ≤ h ∧ (h < c ∨ b = c) then some pqc else none,
      fun h t => if t = mine ∧ h + 1 = c then some ecc else none, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases hτ with rfl | ⟨rfl, a⟩ <;> simp_all [Run.outline, story]
  · rintro _ _ _ ⟨rfl, rfl, rfl⟩
    rcases hτ with rfl | ⟨rfl, -⟩
    · exact seen (by omega)
    · exact ⟨rfl, by rintro _ rfl; exact .inr (.inl (by simp))⟩
  · rintro s _ _ ⟨rfl, rfl, k⟩
    exact ⟨makes, e, called_iff.2 ⟨rfl, rfl⟩, .inr ⟨by omega, rfl⟩⟩
  · intro t _ k
    obtain ⟨rfl, rfl⟩ := called_iff.1 k
    exact ⟨_, rfl, rfl, .inl rfl⟩
  · rintro _ _ _ ⟨-, -, rfl⟩ -; split_ifs <;> simp
  · intro h t w k
    split_ifs at k with a; cases k
    exact a.1 ▸ seen (by omega)
  · rintro s _ _ ⟨rfl, rfl, k⟩ -
    exact .inr (.inl ⟨pqc, ite_eq_left ⟨rfl, by omega⟩, by simp⟩)
  · intro h t w k
    split_ifs at k with a; cases k
    by_cases g : h + 1 = c
    · exact .inr (.inr (.inr (.inr ⟨ecc, ite_eq_left ⟨a.1, g⟩, by simp, by simp [g]⟩)))
    · exact .inl (ite_eq_left ⟨a.1, by omega⟩)
  · intro h t w k _
    split_ifs at k; cases k; simp
  · intro h t w k
    split_ifs at k with a; cases k
    obtain ⟨rfl, rfl⟩ := a
    exact ⟨⟨theirs, rfl, by rintro _ rfl; exact .inr (.inl (by simp))⟩,
      fun g => g.elim (by simp) fun g => (open' g.1).elim⟩
  · intro t _ s w k _ k₀ _ _ rv _
    obtain ⟨rfl, rfl⟩ := called_iff.1 k
    split_ifs at k₀ with a
    refine settled_iff.2 (by_contra fun n => ?_)
    have := rv (c - 1) ecc (by omega) (by omega) (ite_eq_left ⟨rfl, by omega⟩)
    simp at this; omega
  · intro s t w
    by_cases a : t = mine
    · subst a; simp only [Pending, settled_iff, makes]; simp [story]; grind
    · simp [story, a]

/-- Unless nodes shield PQC spends in the last block, the party loses with any notice and with an allowance below
`c + Δ - e`, which is `2Δ - 1` for `e = c - Δ + 1`. It may switch before the event or send again at the cutoff. -/
theorem outbid_late (hb : b ≤ e ∨ b = c) (ec : e < c) (late : c < e + Δ) (lo : c < e + δ) (hi : e + δ ≤ c + Δ)
    (open' : ¬ sh (c - 1)) : ¬ Safe (exits e δ) 1 ⟨c, 0, re, l, sh⟩ Δ b := fun S => by
  have := S _ (disabled (m := e + δ) hb ec late lo (fun _ => hi) (.inr ⟨rfl, le_rfl⟩) open')
  simp [Run.outline, story] at this

/-- Without notice, a transaction that has only a PQC witness can take all of `2Δ - 1` blocks. -/
theorem run_outbid (h : 2 ≤ Δ) (open' : ¬ sh (e + Δ - 2)) :
    ∃ r : Run (exits e δ), Disabled ⟨e + Δ - 1, 0, re, l, sh⟩ Δ (e + Δ - 1) r ∧ r.sent e mine pqc ∧
      ¬ Settled r.outline mine (e + 2 * Δ - 2) ∧ r.mined (e + 2 * Δ - 1) mine pqc :=
  ⟨story e δ _ _ (e + 2 * Δ - 1) mine, disabled (.inr rfl) (by omega) (by omega) (by omega) (by omega) (.inl rfl) open',
    ⟨rfl, rfl, .inl rfl⟩, by rw [settled_iff]; omega, rfl, rfl, rfl⟩

/-- With a shield from the announcement on, `Δ - 1` blocks' notice keeps the payout. -/
theorem shielded {a : ℕ} (ac : a ≤ c) (n : a + Δ ≤ c + 1) : Safe (exits e (Δ + 1)) 1 ⟨c, 0, False, l, (a ≤ ·)⟩ Δ a :=
  let ⟨_, C, O, G, al, _⟩ := premises (e := e) (le_refl Δ) (Nat.lt_succ_self Δ)
  notice C O G ac n id al fun _ k _ => k

end Upgrade.Cover.Rival

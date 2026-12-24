import SeedEngine.Statement.Branches
import SeedEngine.Proof.ChainTable

/-! # Chains and trees of digests in the table of the oracle

The test on the chain reads expansions and coins of trees that may be hashed later than the chain. So the table is filled at these
calls by a uniform table `ω`, and the potential is the chance over `ω` that the table is not clean or holds a win. A call of an
opened coin or a tree keeps the mean over `ω`, and each call adds its luck and the chance that its digest is held or named. -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common
open scoped ENNReal

namespace Branch
section General
variable {Z : Type} {V : Z → Type}

/-- The number of calls in a table. -/
def sz (T : Tab V) : ℝ≥0∞ := ∑' z, ind (T z ≠ none)

theorem sz_update (T : Tab V) (z) (a : V z) : sz (update T z (some a)) ≤ sz T + 1 := by
  unfold sz
  calc ∑' y, ind (update T z (some a) y ≠ none) ≤ ∑' y, (ind (T y ≠ none) + if y = z then 1 else 0) :=
        ENNReal.tsum_le_tsum fun y => by
          by_cases e : y = z
          · rw [if_pos e]; exact (ind_le_one _).trans le_add_self
          · rw [update_of_ne e]; exact le_self_add
    _ = _ := by rw [ENNReal.tsum_add, tsum_ite_eq]

theorem mean_named {Dg : Type} [Fintype Dg] [Nonempty Dg] (T : Tab V) (E : Z → Dg → Prop) (h1 : ∀ z g, E z g → T z ≠ none)
    (h2 : ∀ z g g', E z g → E z g' → g = g') : mean (unif Dg) (fun g => ind (∃ z, E z g)) ≤ sz T / Fintype.card Dg := by
  refine (mean_mono _ fun g _ => Chain.ind_exists_le _).trans ?_
  rw [Chain.mean_tsum, sz, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases h : ∃ g, E z g
  · obtain ⟨g, hg⟩ := h
    rw [ind_pos (h1 z g hg), one_mul, ← unif_apply g, ← mean_ind_eq]
    exact mean_ind_mono _ fun g' _ h' => h2 z _ _ h' hg
  · exact mean_le _ fun g _ => (ind_neg fun k => h ⟨g, k⟩).le.trans zero_le

/-- One entry of a uniform table may be drawn anew. -/
theorem mean_redraw {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] (k : ι) (F : (ι → A) → ℝ≥0∞) :
    mean (unif A) (fun a => mean (unif (ι → A)) fun ω => F (update ω k a)) = mean (unif (ι → A)) F := by
  let e : A × (ι → A) ≃ A × (ι → A) := Involutive.toPerm (fun y => (y.2 k, update y.2 k y.1)) fun y => by simp
  rw [← mean_unif_prod (fun y : A × (ι → A) => F (update y.2 k y.1))]
  refine (mean_unif_equiv e fun y => F y.2).trans ?_
  rw [mean_unif_prod]
  exact mean_const (unif A) (mean (unif (ι → A)) F)
end General

variable {Part Coins Coin : Type} {S : Calling Part}

/-- The table of the oracle. -/
abbrev Tb (S : Calling Part) (Coins Coin : Type) := Tab (S.Ans Coins Coin)

/-- The digest in an answer. -/
def dig : (z : S.Ask) → S.Ans Coins Coin z → Option S.Dg
  | .name _, a => some a
  | .chain .., a => some a.1
  | .coin .., _ => none
  | .link .., a => some a.1

/-- The digest from which a call steps. -/
def src : S.Ask → Option S.Dg
  | .chain _ g _ => some g
  | .link _ _ _ h _ => some h
  | _ => none

/-- No two calls have given one digest. -/
def Clean (T : Tb S Coins Coin) : Prop :=
  ∀ z z' a a' g, T z = some a → T z' = some a' → dig z a = some g → dig z' a' = some g → z = z'

/-- Some call of the table gave `g`. -/
def Holds (T : Tb S Coins Coin) (g : S.Dg) : Prop := ∃ z a, T z = some a ∧ dig z a = some g
/-- Some call of the table steps from `g`. -/
def Names (T : Tb S Coins Coin) (g : S.Dg) : Prop := ∃ z, T z ≠ none ∧ src z = some g

/-- Functions for the calls of opened coins and of trees. -/
abbrev Side (S : Calling Part) (Coin : Type) := (S.Dg → S.O → S.Wide) × (S.Dg → S.D → ℕ → S.Dg → Part → S.Dg × Coin)

/-- The parts with their coins under fixed functions. -/
def grown (φ : Side S Coin) (g : S.Dg) (p : S.D) : List Part → S.Dg → List (Part × Coin) → List (Part × Coin)
  | [], _, l => l
  | a :: parts, h, l => grown φ g p parts (φ.2 g p (l.length + 1) h a).1 (l ++ [(a, (φ.2 g p (l.length + 1) h a).2)])

/-- What a round holds under fixed functions. -/
def said (φ : Side S Coin) (x : S.Name) (rid : S.Dg) (r : ℕ) (g : S.Dg) (e : S.Str) : S.Said Coin :=
  ⟨e, (S.opens x r e).map (φ.1 rid), fun p => grown φ g p (S.lists x r e p) g []⟩

theorem grown_congr {φ φ' : Side S Coin} {g : S.Dg} (h : φ.2 g = φ'.2 g) (p parts k l) :
    grown φ g p parts k l = grown φ' g p parts k l := by
  induction parts generalizing k l with
  | nil => rfl
  | cons a parts ih => simp only [grown, h, ih]

theorem said_congr {φ φ' : Side S Coin} {g : S.Dg} (h1 : φ.1 = φ'.1) (h : φ.2 g = φ'.2 g) (x rid r e) :
    said φ x rid r g e = said φ' x rid r g e := by
  simp only [said, h1, grown_congr h]

/-- The table holds the calls of the chain that lead from the name `x` to a digest and a view. -/
inductive Leads (T : Tb S Coins Coin) (φ : Side S Coin) (x : S.Name) (g₀ : S.Dg) : S.Dg → S.View Coins Coin → Prop
  | base : T (.name x) = some g₀ → Leads T φ x g₀ g₀ []
  | step {g g' : S.Dg} {t : S.View Coins Coin} {e : S.Str} {c : Coins} : Leads T φ x g₀ g t →
      T (.chain (t.length + 1) g e) = some (g', c) → Leads T φ x g₀ g' (t ++ [(said φ x g₀ (t.length + 1) g e, c)])

/-- The table holds the calls of a tree that lead from `g` to a digest and a list of parts. -/
inductive Grown (T : Tb S Coins Coin) (g : S.Dg) (p : S.D) : S.Dg → List (Part × Coin) → Prop
  | zero : Grown T g p g []
  | succ {h h' : S.Dg} {l : List (Part × Coin)} {a : Part} {c : Coin} : Grown T g p h l →
      T (.link g p (l.length + 1) h a) = some (h', c) → Grown T g p h' (l ++ [(a, c)])

variable {T T' : Tb S Coins Coin} {φ φ' : Side S Coin} {x x' : S.Name} {g₀ g₀' g g' h h' : S.Dg} {t t' : S.View Coins Coin}
  {z : S.Ask} {p : S.D} {l l' : List (Part × Coin)}

theorem Leads.name (c : Leads T φ x g₀ g t) : T (.name x) = some g₀ := by
  induction c with
  | base h => exact h
  | step _ _ ih => exact ih

theorem Leads.mono (c : Leads T φ x g₀ g t) (e : ∀ z a, T z = some a → T' z = some a) : Leads T' φ x g₀ g t := by
  induction c with
  | base h => exact .base (e _ _ h)
  | step _ h ih => exact .step ih (e _ _ h)

theorem Grown.mono (c : Grown T g p h l) (e : ∀ z a, T z = some a → T' z = some a) : Grown T' g p h l := by
  induction c with
  | zero => exact .zero
  | succ _ h ih => exact .succ ih (e _ _ h)

theorem Leads.nil (c : Leads T φ x g₀ g t) (h : t = []) : g = g₀ := by
  cases c with
  | base => rfl
  | step => simp at h

theorem Grown.nil (c : Grown T g p h l) (k : l = []) : h = g := by
  cases c with
  | zero => rfl
  | succ => simp at k

/-- In a clean table a digest fixes the name and the view. -/
theorem Leads.unique (hc : Clean T) (c : Leads T φ x g₀ g t) (c' : Leads T φ x' g₀' g' t') (e : g = g') :
    x = x' ∧ g₀ = g₀' ∧ t = t' := by
  induction c generalizing g' t' with
  | base h =>
    cases c' with
    | base h' => exact ⟨Calling.Ask.name.inj (hc _ _ _ _ _ h h' rfl (congrArg some e.symm)), e, rfl⟩
    | step _ h' => cases hc _ _ _ _ _ h h' rfl (congrArg some e.symm)
  | step _ h ih =>
    cases c' with
    | base h' => cases hc _ _ _ _ _ h h' rfl (congrArg some e.symm)
    | step d h' =>
      obtain ⟨-, e₁, rfl⟩ := Calling.Ask.chain.inj (hc _ _ _ _ _ h h' rfl (congrArg some e.symm))
      obtain ⟨rfl, rfl, rfl⟩ := ih d e₁
      subst e₁
      rw [h] at h'
      cases h'
      exact ⟨rfl, rfl, rfl⟩

/-- In a clean table a digest and a length fix the parts. -/
theorem Grown.unique (hc : Clean T) (c : Grown T g p h l) (c' : Grown T g p h' l') (e : h = h') (len : l.length = l'.length) :
    l = l' := by
  induction c generalizing h' l' with
  | zero => exact (List.length_eq_zero_iff.1 len.symm).symm
  | succ _ k ih =>
    cases c' with
    | zero => simp at len
    | succ d k' =>
      obtain ⟨-, -, e₀, e₁, rfl⟩ := Calling.Ask.link.inj (hc _ _ _ _ _ k k' rfl (congrArg some e.symm))
      obtain rfl := ih d e₁ (by omega)
      subst e₁
      rw [k] at k'
      cases k'
      rfl

/-- No tree grows from a digest that no call names. -/
theorem Grown.eq_nil (c : Grown T g p h l) (new : ¬ Names T g) : l = [] := by
  induction c with
  | zero => rfl
  | succ c k ih =>
    obtain rfl := c.nil ih
    exact absurd ⟨_, by rw [k]; exact Option.some_ne_none _, rfl⟩ new

/-- A view does not read the trees that grow from its last digest. -/
theorem Leads.change (hc : Clean T) (c : Leads T φ x g₀ g t) (h1 : φ.1 = φ'.1) (h2 : ∀ g₁ ≠ g, φ.2 g₁ = φ'.2 g₁) :
    Leads T φ' x g₀ g t := by
  have key : ∀ g₁ t₁, Leads T φ x g₀ g₁ t₁ → t₁.length ≤ t.length → Leads T φ' x g₀ g₁ t₁ := fun g₁ t₁ d => by
    induction d with
    | base h => exact fun _ => .base h
    | step d h ih =>
      intro len
      rw [said_congr h1 (h2 _ fun e => ?_)]
      · exact .step (ih (by simp at len; omega)) h
      · obtain ⟨-, -, rfl⟩ := d.unique hc c e
        simp at len
  exact key g t c le_rfl

/-- The views that a new call adds. -/
theorem leads_update {a : S.Ans Coins Coin z} (new : ∀ g, dig z a = some g → ¬ Names T g)
    (c : Leads (update T z (some a)) φ x g₀ g t) :
    Leads T φ x g₀ g t ∨ (t = [] ∧ dig z a = some g ∧ z = .name x) ∨ ∃ (g₁ : S.Dg) (t₁ : S.View Coins Coin) (e : S.Str) (k : Coins),
      Leads T φ x g₀ g₁ t₁ ∧ dig z a = some g ∧ (⟨z, a⟩ : Σ z, S.Ans Coins Coin z) = ⟨.chain (t₁.length + 1) g₁ e, (g, k)⟩ ∧
        t = t₁ ++ [(said φ x g₀ (t₁.length + 1) g₁ e, k)] := by
  induction c with
  | base h =>
    by_cases e : Calling.Ask.name x = z
    · subst e
      rw [update_self] at h
      exact .inr (.inl ⟨rfl, h, rfl⟩)
    · rw [update_of_ne e] at h; exact .inl (.base h)
  | @step g g' t e k c h ih =>
    by_cases e' : Calling.Ask.chain (t.length + 1) g e = z
    · subst e'
      rw [update_self] at h
      obtain rfl := Option.some.inj h
      rcases ih with c₀ | ⟨-, -, z0⟩ | ⟨g₁, t₁, e₁, k₁, -, -, h1, rfl⟩
      · exact .inr (.inr ⟨g, t, e, k, c₀, rfl, rfl, rfl⟩)
      · cases z0
      · have := (Calling.Ask.chain.inj (congrArg Sigma.fst h1)).1
        simp at this
    · rw [update_of_ne e'] at h
      have old : dig z a ≠ some g := fun k => new g k ⟨.chain (t.length + 1) g e, by rw [h]; exact Option.some_ne_none _, rfl⟩
      rcases ih with c₀ | ⟨-, z1, -⟩ | ⟨-, -, -, -, -, h0, -⟩
      · exact .inl (.step c₀ h)
      · exact absurd z1 old
      · exact absurd h0 old

/-- The lists that a new call adds. -/
theorem grown_update {a : S.Ans Coins Coin z} (new : ∀ g, dig z a = some g → ¬ Names T g)
    (c : Grown (update T z (some a)) g p h l) :
    Grown T g p h l ∨ ∃ (h₁ : S.Dg) (l₁ : List (Part × Coin)) (b : Part) (k : Coin), Grown T g p h₁ l₁ ∧ dig z a = some h ∧
      (⟨z, a⟩ : Σ z, S.Ans Coins Coin z) = ⟨.link g p (l₁.length + 1) h₁ b, (h, k)⟩ ∧ l = l₁ ++ [(b, k)] := by
  induction c with
  | zero => exact .inl .zero
  | @succ h h' l b k c hT ih =>
    by_cases e' : Calling.Ask.link g p (l.length + 1) h b = z
    · subst e'
      rw [update_self] at hT
      obtain rfl := Option.some.inj hT
      rcases ih with c₀ | ⟨h₁, l₁, b₁, k₁, -, -, h1, rfl⟩
      · exact .inr ⟨h, l, b, k, c₀, rfl, rfl, rfl⟩
      · have := (Calling.Ask.link.inj (congrArg Sigma.fst h1)).2.2.1
        simp at this
    · rw [update_of_ne e'] at hT
      rcases ih with c₀ | ⟨-, -, -, -, -, h0, -⟩
      · exact .inl (.succ c₀ hT)
      · exact absurd ⟨.link g p (l.length + 1) h b, by rw [hT]; exact Option.some_ne_none _, rfl⟩ (new _ h0)

theorem clean_update {a : S.Ans Coins Coin z} (hc : Clean T) (new : ∀ g, dig z a = some g → ¬ Holds T g) :
    Clean (update T z (some a)) := by
  intro z₁ z₂ a₁ a₂ g h₁ h₂ e e'
  by_cases e₁ : z₁ = z <;> by_cases e₂ : z₂ = z
  · rw [e₁, e₂]
  · subst e₁
    rw [update_self] at h₁; rw [update_of_ne e₂] at h₂
    obtain rfl := Option.some.inj h₁
    exact absurd ⟨z₂, a₂, h₂, e'⟩ (new g e)
  · subst e₂
    rw [update_self] at h₂; rw [update_of_ne e₁] at h₁
    obtain rfl := Option.some.inj h₂
    exact absurd ⟨z₁, a₁, h₁, e⟩ (new g e')
  · rw [update_of_ne e₁] at h₁; rw [update_of_ne e₂] at h₂
    exact hc _ _ _ _ _ h₁ h₂ e e'

section Wins
variable (Wins : S.Name → S.Dg → S.View Coins Coin → Prop)
  (Proves : S.Name → S.Dg → S.View Coins Coin → S.D → List (Part × Coin) → Prop)

/-- No view and no list that the table holds is a win. -/
def Safe (T : Tb S Coins Coin) (φ : Side S Coin) : Prop :=
  ∀ x g₀ g t, Leads T φ x g₀ g t → ¬ Wins x g₀ t ∧ ∀ p h l, Grown T g p h l → ¬ Proves x g₀ t p l

/-- The coins of the call turn a view or a list of the table into a win. -/
def Lucky (T : Tb S Coins Coin) (φ : Side S Coin) : (z : S.Ask) → S.Ans Coins Coin z → Prop
  | .chain _ g e, a => ∃ x g₀ t, Leads T φ x g₀ g t ∧ ¬ Wins x g₀ t ∧ Wins x g₀ (t ++ [(said φ x g₀ (t.length + 1) g e, a.2)])
  | .link g p i h b, a => ∃ x g₀ t l, Leads T φ x g₀ g t ∧ Grown T g p h l ∧ l.length + 1 = i ∧ ¬ Proves x g₀ t p l ∧
      Proves x g₀ t p (l ++ [(b, a.2)])
  | _, _ => False

/-- Two functions that differ at the call `z` at most. -/
def Near (φ φ' : Side S Coin) : S.Ask → Prop
  | .link g .. => φ'.1 = φ.1 ∧ ∀ g₁ ≠ g, φ'.2 g₁ = φ.2 g₁
  | .coin .. => True
  | _ => φ' = φ

variable {Wins Proves}

theorem safe_update {a : S.Ans Coins Coin z} (h0 : ∀ x g, ¬ Wins x g []) (h0' : ∀ x g t p, ¬ Proves x g t p []) (hc : Clean T)
    (hs : Safe Wins Proves T φ') (near : Near φ φ' z) (new : ∀ g, dig z a = some g → ¬ Names T g)
    (luck : ¬ Lucky Wins Proves T φ z a) : Safe Wins Proves (update T z (some a)) φ' := by
  intro x g₀ g t c
  rcases leads_update new c with c₀ | ⟨rfl, hg, rfl⟩ | ⟨g₁, t₁, e, k, c₀, hg, h1, rfl⟩
  · refine ⟨(hs _ _ _ _ c₀).1, fun p h l d => ?_⟩
    rcases grown_update new d with d₀ | ⟨h₁, l₁, b, k, d₀, -, h1, rfl⟩
    · exact (hs _ _ _ _ c₀).2 _ _ _ d₀
    · cases h1
      exact fun w => luck ⟨x, g₀, t, l₁, c₀.change hc near.1 near.2, d₀, rfl, (hs _ _ _ _ c₀).2 _ _ _ d₀, w⟩
  · refine ⟨h0 _ _, fun p h l d => ?_⟩
    rcases grown_update new d with d₀ | ⟨h₁, l₁, b, k, -, -, h1, -⟩
    · rw [d₀.eq_nil (new _ hg)]; exact h0' _ _ _ _
    · cases h1
  · cases h1
    obtain rfl : φ' = φ := near
    refine ⟨fun w => luck ⟨x, g₀, t₁, c₀, (hs _ _ _ _ c₀).1, w⟩, fun p h l d => ?_⟩
    rcases grown_update new d with d₀ | ⟨h₁, l₁, b, k, -, -, h1, -⟩
    · rw [d₀.eq_nil (new _ hg)]; exact h0' _ _ _ _
    · cases h1
end Wins
end Branch

end SeedEngine.Proof

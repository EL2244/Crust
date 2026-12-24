import SeedEngine.Statement.Chain
import Common.Tools.OracleTable

/-! # Chains of digests in the table of the oracle

A table is *clean* if no two calls gave one digest, and *safe* if each transcript that it holds is caught. One call keeps both,
but for a digest that the table holds or names, or for coins that free a transcript. The chances add along a run. -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common Hashing
open scoped ENNReal

namespace Chain
variable {Name Dg Str Coins : Type}

/-- The table of the oracle. -/
abbrev Tb (Name Dg Str Coins : Type) := (z : Hashing Name Dg Str) → Option (Ans Coins z)

/-- The digest in an answer. -/
def dig : (z : Hashing Name Dg Str) → Ans Coins z → Dg
  | .name _, a => a
  | .step .., a => a.1

/-- No two calls have given one digest. -/
def Clean (T : Tb Name Dg Str Coins) : Prop := ∀ z z' a a', T z = some a → T z' = some a' → dig z a = dig z' a' → z = z'

/-- The table holds the calls that lead from the name `x`, with its digest `g₀`, to a digest and a transcript. -/
inductive Leads (T : Tb Name Dg Str Coins) (x : Name) (g₀ : Dg) : Dg → List (Str × Coins) → Prop
  | base : T (.name x) = some g₀ → Leads T x g₀ g₀ []
  | step {g g' : Dg} {t : List (Str × Coins)} {e : Str} {c : Coins} : Leads T x g₀ g t →
      T (.step (t.length + 1) g e) = some (g', c) → Leads T x g₀ g' (t ++ [(e, c)])

/-- Each transcript that the table holds is caught. -/
def Safe (T : Tb Name Dg Str Coins) (Caught : Name → Dg → List (Str × Coins) → Prop) : Prop :=
  ∀ x g₀ g t, Leads T x g₀ g t → Caught x g₀ t

variable {T T' : Tb Name Dg Str Coins} {x x' : Name} {g₀ g₀' g g' : Dg} {t t' : List (Str × Coins)} {z : Hashing Name Dg Str}
  {Caught : Name → Dg → List (Str × Coins) → Prop}

theorem Leads.name (c : Leads T x g₀ g t) : T (.name x) = some g₀ := by
  induction c with
  | base h => exact h
  | step _ _ ih => exact ih

theorem Leads.mono (c : Leads T x g₀ g t) (e : ∀ z a, T z = some a → T' z = some a) : Leads T' x g₀ g t := by
  induction c with
  | base h => exact .base (e _ _ h)
  | step _ h ih => exact .step ih (e _ _ h)

theorem Leads.nil (c : Leads T x g₀ g t) (h : t = []) : g = g₀ := by
  cases c with
  | base => rfl
  | step => simp at h

/-- In a clean table a digest fixes the name and the transcript. -/
theorem Leads.unique (hc : Clean T) (c : Leads T x g₀ g t) (c' : Leads T x' g₀' g' t') (e : g = g') :
    x = x' ∧ g₀ = g₀' ∧ t = t' := by
  induction c generalizing g' t' with
  | base h =>
    cases c' with
    | base h' => exact ⟨Hashing.name.inj (hc _ _ _ _ h h' e), e, rfl⟩
    | step _ h' => cases hc _ _ _ _ h h' e
  | step _ h ih =>
    cases c' with
    | base h' => cases hc _ _ _ _ h h' e
    | step d h' =>
      obtain ⟨-, e₁, rfl⟩ := Hashing.step.inj (hc _ _ _ _ h h' e)
      obtain ⟨rfl, rfl, rfl⟩ := ih d e₁
      subst e₁
      rw [h] at h'
      cases h'
      exact ⟨rfl, rfl, rfl⟩

theorem mean_tsum {α ι : Type} (p : PMF α) (f : ι → α → ℝ≥0∞) : mean p (fun a => ∑' i, f i a) = ∑' i, mean p (f i) := by
  simp only [mean, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

theorem ind_exists_le {ι : Type} (E : ι → Prop) : ind (∃ i, E i) ≤ ∑' i, ind (E i) := by
  by_cases h : ∃ i, E i
  · obtain ⟨i, hi⟩ := h
    exact (ind_le_one _).trans ((ind_pos hi).ge.trans (ENNReal.le_tsum (f := fun i => ind (E i)) i))
  · rw [ind_neg h]; exact zero_le

/-- The number of calls in the table. -/
def sz (T : Tb Name Dg Str Coins) : ℝ≥0∞ := ∑' z, ind (T z ≠ none)

theorem sz_empty : sz (fun _ => none : Tb Name Dg Str Coins) = 0 := by simp [sz, ind]

theorem sz_update (T : Tb Name Dg Str Coins) (z) (a : Ans Coins z) : sz (update T z (some a)) ≤ sz T + 1 := by
  unfold sz
  calc ∑' y, ind (update T z (some a) y ≠ none) ≤ ∑' y, (ind (T y ≠ none) + if y = z then 1 else 0) :=
        ENNReal.tsum_le_tsum fun y => by
          by_cases e : y = z
          · rw [if_pos e]; exact (ind_le_one _).trans le_add_self
          · rw [update_of_ne e]; exact le_self_add
    _ = _ := by rw [ENNReal.tsum_add, tsum_ite_eq]

/-- The call gave the digest `g`. -/
def Holds (T : Tb Name Dg Str Coins) (z : Hashing Name Dg Str) (g : Dg) : Prop := ∃ a, T z = some a ∧ dig z a = g
/-- The call is a step from the digest `g`. -/
def Names (T : Tb Name Dg Str Coins) (z : Hashing Name Dg Str) (g : Dg) : Prop := T z ≠ none ∧ ∃ r e, z = .step r g e

/-- The transcripts that a new call adds: the empty one, or one step from a transcript that the table held. -/
theorem leads_update {a : Ans Coins z} (new : ¬ ∃ z', Names T z' (dig z a)) (c : Leads (update T z (some a)) x g₀ g t) :
    Leads T x g₀ g t ∨ (t = [] ∧ g = dig z a) ∨ ∃ (g₁ : Dg) (t₁ : List (Str × Coins)) (e : Str) (k : Coins),
      Leads T x g₀ g₁ t₁ ∧ g = dig z a ∧
        (⟨z, a⟩ : Σ z, Ans Coins z) = ⟨.step (t₁.length + 1) g₁ e, (g, k)⟩ ∧ t = t₁ ++ [(e, k)] := by
  induction c with
  | base h =>
    by_cases e : Hashing.name x = z
    · subst e
      rw [update_self] at h
      exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
    · rw [update_of_ne e] at h; exact .inl (.base h)
  | @step g g' t e k c h ih =>
    by_cases e' : Hashing.step (t.length + 1) g e = z
    · subst e'
      rw [update_self] at h
      obtain rfl := Option.some.inj h
      rcases ih with c₀ | ⟨z0, -⟩ | ⟨g₁, t₁, e₁, k₁, -, -, h1, rfl⟩
      · exact .inr (.inr ⟨g, t, e, k, c₀, rfl, rfl, rfl⟩)
      · have := c.name
        rw [update_of_ne (by simp)] at this
        obtain rfl := c.nil z0
        subst z0
        exact .inr (.inr ⟨g, [], e, k, .base this, rfl, rfl, rfl⟩)
      · have := (Hashing.step.inj (congrArg Sigma.fst h1)).1
        simp at this
    · rw [update_of_ne e'] at h
      have old : g ≠ dig z a := fun k => new ⟨.step (t.length + 1) g e, by rw [h]; exact Option.some_ne_none _, _, e, by rw [k]⟩
      rcases ih with c₀ | ⟨-, z1⟩ | ⟨-, -, -, -, -, h0, -⟩
      · exact .inl (.step c₀ h)
      · exact absurd z1 old
      · exact absurd h0 old

theorem clean_update {a : Ans Coins z} (hc : Clean T) (new : ¬ ∃ z', Holds T z' (dig z a)) : Clean (update T z (some a)) := by
  intro z₁ z₂ a₁ a₂ h₁ h₂ e
  by_cases e₁ : z₁ = z <;> by_cases e₂ : z₂ = z
  · rw [e₁, e₂]
  · subst e₁
    rw [update_self] at h₁; rw [update_of_ne e₂] at h₂
    exact absurd ⟨z₂, a₂, h₂, by rw [← e, Option.some.inj h₁]⟩ new
  · subst e₂
    rw [update_self] at h₂; rw [update_of_ne e₁] at h₁
    exact absurd ⟨z₁, a₁, h₁, by rw [e, Option.some.inj h₂]⟩ new
  · rw [update_of_ne e₁] at h₁; rw [update_of_ne e₂] at h₂
    exact hc _ _ _ _ h₁ h₂ e

/-- The coins of the call free a transcript that the table holds. -/
def Lucky (T : Tb Name Dg Str Coins) (Caught : Name → Dg → List (Str × Coins) → Prop) :
    (z : Hashing Name Dg Str) → Ans Coins z → Prop
  | .name _, _ => False
  | .step _ g e, a => ∃ x g₀ t, Leads T x g₀ g t ∧ ¬ Caught x g₀ (t ++ [(e, a.2)])

section Tables
variable {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {z : Z} {T : Tab V} {o : V z × Tab V}

theorem ro_extends (ho : o ∈ (ro ν z T).support) : ∀ z' a, T z' = some a → o.2 z' = some a := fun z' a h => by
  obtain ⟨e, e'⟩ := mem_ro _ ho
  rw [e]
  by_cases k : z' = z
  · subst k; rw [update_self, e' a h]
  · rwa [update_of_ne k]

theorem ro_holds (ho : o ∈ (ro ν z T).support) : o.2 z = some o.1 := by
  rw [(mem_ro _ ho).1, update_self]

/-- Each result under random oracles is a result under some fixed functions. -/
theorem support_fixed {α : Type} (p : Prog Z V α) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) p T).support, (∀ z a, T z = some a → r.2 z = some a) ∧
      ∀ f, (∀ z a, r.2 z = some a → f z = a) → r.1 ∈ (fixed f p).support := by
  induction p generalizing T with
  | ret a => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨fun _ _ h => h, fun _ _ => by simp [fixed]⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ⟨(ih b T r hr).1, fun f hf => (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, (ih b T r hr).2 f hf⟩⟩
  | ask x k ih =>
    intro r hr
    obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨h1, h2⟩ := ih o.1 o.2 r hr
    refine ⟨fun z a h => h1 _ _ (ro_extends ho z a h), fun f hf => ?_⟩
    rw [fixed, hf x o.1 (h1 _ _ (ro_holds ho))]
    exact h2 f hf

/-- A program that returns a true proposition under all fixed functions does so under random oracles. -/
theorem law_eq_one (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop)
    (h : ∀ f, ∀ b ∈ (fixed f p).support, b) : (Env.random ν).law p True = 1 := by
  rw [Env.law_true]
  refine (mean_pure _ _).trans ((mean_congr _ fun r hr => ind_pos ?_).trans (mean_const _ 1))
  exact h (fun z => (r.2 z).getD (ν z).support_nonempty.some) _ ((support_fixed p _ r hr).2 _ fun z a e => by simp [e])
end Tables

theorem walk_calls (es : List Str) (g : Dg) (t : List (Str × Coins)) :
    (walk Coins es g t : Prog (Hashing Name Dg Str) _ _).Calls (fun _ => true) es.length := by
  induction es generalizing g t with
  | nil => trivial
  | cons e es ih => exact ⟨by simp, fun a => ih _ _⟩

variable [Fintype Dg] [Nonempty Dg] [Fintype Coins] [Nonempty Coins]

/-- The distribution of a new answer. -/
def answer (Coins : Type) [Fintype Coins] [Nonempty Coins] : (z : Hashing Name Dg Str) → PMF (Ans Coins z)
  | .name _ => (unif Dg : PMF Dg)
  | .step .. => (unif (Dg × Coins) : PMF (Dg × Coins))

theorem oracle_eq : (oracle Coins : Env (Hashing Name Dg Str) (Ans Coins)) = Env.random (answer Coins) :=
  congrArg Env.random (funext fun z => by cases z <;> rfl)

theorem sz_ro {r : Ans Coins z × Tb Name Dg Str Coins} (hr : r ∈ (ro (answer Coins) z T).support) : sz r.2 ≤ sz T + 1 := by
  rw [(mem_ro _ hr).1]; exact sz_update ..

theorem mean_dig (z : Hashing Name Dg Str) (f : Dg → ℝ≥0∞) :
    mean (answer Coins z) (fun a => f (dig z a)) = mean (unif Dg) f := by
  cases z with
  | name x => rfl
  | step r g e => exact (mean_unif_prod _).trans (mean_congr _ fun a _ => mean_const _ (f a))

omit [Fintype Coins] [Nonempty Coins] in
theorem mean_old (T : Tb Name Dg Str Coins) : mean (unif Dg) (fun g => ind ((∃ z, Holds T z g) ∨ ∃ z, Names T z g)) ≤
    2 * sz T / Fintype.card Dg := by
  have one : ∀ (E : Hashing Name Dg Str → Dg → Prop), (∀ z g, E z g → T z ≠ none) → (∀ z g g', E z g → E z g' → g = g') →
      mean (unif Dg) (fun g => ind (∃ z, E z g)) ≤ sz T / Fintype.card Dg := fun E h1 h2 => by
    refine (mean_mono _ fun g _ => ind_exists_le _).trans ?_
    rw [mean_tsum, sz, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun z => ?_
    by_cases h : ∃ g, E z g
    · obtain ⟨g, hg⟩ := h
      rw [ind_pos (h1 z g hg), one_mul, ← unif_apply g, ← mean_ind_eq]
      exact mean_ind_mono _ fun g' _ h' => h2 z _ _ h' hg
    · exact mean_le _ fun g _ => (ind_neg fun k => h ⟨g, k⟩).le.trans zero_le
  refine (mean_ind_or_le _ _ _).trans ?_
  rw [two_mul, ENNReal.add_div]
  refine add_le_add (one _ ?_ ?_) (one _ (fun _ _ h => h.1) ?_)
  · rintro z g ⟨a, h, -⟩; simp [h]
  · rintro z g g' ⟨a, h, rfl⟩ ⟨a', h', rfl⟩; rw [h] at h'; cases h'; rfl
  · rintro z g g' ⟨-, r, e, rfl⟩ ⟨-, r', e', h⟩; exact (Hashing.step.inj h).2.1

/-- Uniform coins free a caught transcript with chance at most `ε`, whatever the reply. -/
def Rounds (Caught : Name → Dg → List (Str × Coins) → Prop) (ε : ℝ≥0∞) : Prop :=
  ∀ x g t e, Caught x g t → mean (unif Coins) (fun c => ind (¬ Caught x g (t ++ [(e, c)]))) ≤ ε

variable {ε : ℝ≥0∞}

theorem mean_lucky (hr : Rounds Caught ε) (hc : Clean T) (hs : Safe T Caught) (z : Hashing Name Dg Str) :
    mean (answer Coins z) (fun a => ind (Lucky T Caught z a)) ≤ ε := by
  cases z with
  | name x => exact mean_le _ fun a _ => (ind_neg id).le.trans zero_le
  | step r g e =>
    refine (mean_unif_prod (fun a : Dg × Coins => ind (Lucky T Caught (.step r g e) a))).le.trans (mean_le _ fun g' _ => ?_)
    by_cases h : ∃ c, Lucky T Caught (.step r g e) (g', c)
    · obtain ⟨-, x, g₀, t, c, -⟩ := h
      refine le_trans (mean_ind_mono _ ?_) (hr x g₀ t e (hs _ _ _ _ c))
      rintro k - ⟨x', g₀', t', c', h⟩
      obtain ⟨rfl, rfl, rfl⟩ := c'.unique hc c rfl
      exact h
    · exact mean_le _ fun c _ => (ind_neg fun k => h ⟨c, k⟩).le.trans zero_le

/-- One call leaves the table clean and safe, but for a collision, a named digest or lucky coins. -/
theorem fresh_call (h0 : ∀ x g, Caught x g []) (hr : Rounds Caught ε) (hc : Clean T) (hs : Safe T Caught)
    (z : Hashing Name Dg Str) :
    mean (ro (answer Coins) z T) (fun r => ind ¬ (Clean r.2 ∧ Safe r.2 Caught)) ≤ ε + 2 * sz T / Fintype.card Dg := by
  cases h : T z with
  | some a => rw [ro_some _ h, mean_pure, ind_neg fun k => k ⟨hc, hs⟩]; exact zero_le
  | none =>
    rw [ro_none _ h, mean_map]
    refine le_trans (mean_ind_mono _ (E' := fun a => Lucky T Caught z a ∨
      ((∃ z', Holds T z' (dig z a)) ∨ ∃ z', Names T z' (dig z a))) fun a _ bad => ?_) ((mean_ind_or_le _ _ _).trans
        (add_le_add (mean_lucky hr hc hs z) ((mean_dig z fun g => ind _).le.trans (mean_old T))))
    by_contra n
    simp only [not_or] at n
    refine bad ⟨clean_update hc n.2.1, fun x g₀ g t c => ?_⟩
    rcases leads_update n.2.2 c with c₀ | ⟨rfl, -⟩ | ⟨g₁, t₁, e, k, c₀, -, h1, rfl⟩
    · exact hs _ _ _ _ c₀
    · exact h0 _ _
    · cases h1
      by_contra f
      exact n.1 ⟨x, g₀, t₁, c₀, f⟩

/-- A run of counted calls leaves the table clean and safe, but for the sum of the chances of its calls. -/
theorem run_safe (h0 : ∀ x g, Caught x g []) (hr : Rounds Caught ε) {α : Type} (p : Prog (Hashing Name Dg Str) (Ans Coins) α)
    {m : ℕ} (hp : p.Calls (fun _ => true) m) {T : Tb Name Dg Str Coins} (hc : Clean T) (hs : Safe T Caught) :
    mean (lawWith (ro (answer Coins)) p T) (fun r => ind ¬ (Clean r.2 ∧ Safe r.2 Caught)) ≤
      m * ε + m * (2 * sz T + m) / Fintype.card Dg := by
  induction p generalizing m T with
  | ret a => exact (mean_pure _ _).le.trans ((ind_neg fun k => k ⟨hc, hs⟩).le.trans zero_le)
  | draw p k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b (hp b) hc hs)
  | ask z k ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hp.1; simp at this; omega⟩
    refine (mean_bind _ _ _).le.trans ((mean_mono _ (g' := fun r => ind (¬ (Clean r.2 ∧ Safe r.2 Caught)) +
      (m * ε + m * (2 * (sz T + 1) + m) / Fintype.card Dg)) fun r hr => ?_).trans ?_)
    · by_cases a : Clean r.2 ∧ Safe r.2 Caught
      · refine ((ih r.1 (m := m) (hp.2 r.1) a.1 a.2).trans ?_).trans le_add_self
        have := sz_ro hr
        gcongr
      · rw [ind_pos a]; exact (mean_ind_le_one _ _).trans le_self_add
    · rw [mean_add_const]
      refine (add_le_add_left (fresh_call h0 hr hc hs z) _).trans ?_
      calc _ = (m + 1) * ε + (2 * sz T + m * (2 * (sz T + 1) + m)) / (Fintype.card Dg : ℝ≥0∞) := by
            simp only [ENNReal.add_div]; ring
        _ ≤ _ := by
            refine add_le_add (le_of_eq (by push_cast; rfl)) ?_
            gcongr ?_ / _
            exact le_self_add.trans (le_of_eq (show _ + 1 = _ by push_cast; ring))

/-- After a walk the table leads to its transcript. -/
theorem walk_leads (es : List Str) {r : List (Str × Coins) × Tb Name Dg Str Coins}
    (hr : r ∈ (lawWith (ro (answer Coins)) (walk Coins es g t) T).support) (c : Leads T x g₀ g t) :
    ∃ g', Leads r.2 x g₀ g' r.1 := by
  induction es generalizing g t T with
  | nil => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨g, c⟩
  | cons s es ih =>
    obtain ⟨o, ho, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call] at ho
    exact ih hr (.step (c.mono (ro_extends ho)) (ro_holds ho))

/-- The bound for a test `Caught'` that holds wherever a round-by-round state `Caught` holds. -/
theorem hashed_of_le {Caught' : Name → Dg → List (Str × Coins) → Prop} (h0 : ∀ x g, Caught x g []) (hr : Rounds Caught ε)
    (le : ∀ x g t, Caught x g t → Caught' x g t) (A : Prog (Hashing Name Dg Str) (Ans Coins) (Name × List Str)) (Q : ℕ)
    (hQ : (cheats Coins Caught' A).Calls (fun _ => true) Q) :
    (oracle Coins).law (cheats Coins Caught' A) True ≤ Q * ε + Q ^ 2 / Fintype.card Dg := by
  have run := run_safe h0 hr (cheats Coins Caught' A) hQ (T := fun _ => none)
    (fun _ _ _ _ h => nomatch h) fun _ _ _ _ c => nomatch c.name
  rw [oracle_eq, Env.law_true]
  refine (mean_pure _ _).le.trans (le_trans (mean_ind_mono _ fun r hr win good => ?_) (run.trans (le_of_eq ?_)))
  · obtain ⟨y, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨g, h2, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨o, h3, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    rw [lawWith_call] at h2
    obtain ⟨g', c⟩ := walk_leads _ h3 (.base (ro_holds h2))
    exact win (le _ _ _ (good.2 _ _ _ _ c))
  · rw [sz_empty, mul_zero, zero_add, sq]

theorem sq_le (Q : ℕ) (n : ℝ≥0∞) : (Q : ℝ≥0∞) ^ 2 / n ≤ 2 * Q ^ 2 / n := by
  gcongr; rw [two_mul]; exact le_self_add
end Chain

theorem hashed : Hashed := fun _ _ _ _ _ _ _ _ _ _ h0 hr A Q hQ =>
  (Chain.hashed_of_le h0 hr (fun _ _ _ h => h) A Q hQ).trans (add_le_add_right (Chain.sq_le _ _) _)

end SeedEngine.Proof

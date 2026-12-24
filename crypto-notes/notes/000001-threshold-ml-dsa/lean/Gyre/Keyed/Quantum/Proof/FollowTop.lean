import Gyre.Keyed.Quantum.Proof.FollowRel
import Gyre.Keyed.Quantum.Proof.Lazy
import Gyre.Late.Proof.Tables
import Common.OracleGames.Proof.WholeTop
/-! # Follows from its steps

On each fixed table the two runs stay related until game 3 makes a clash, and a win of game 3 before a clash is a win of the
late game. Averaged over the tables, game 3 wins no more often than the simulator over the late game, which is the late game
under the simulator. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

section General
variable {Q α β σ τ : Type} {R : Q → Type}
/-- A coupling keeps each fact that holds of every result of its left law. -/
theorem coupled_support {Rel : α → β → Prop} {P : α → Prop} {k ε : ℝ≥0∞} {q : PMF α} {q' : PMF β}
    (c : Coupled Rel k ε q q') (h : ∀ a ∈ q.support, P a) : Coupled (fun a b => P a ∧ Rel a b) k ε q q' := fun F F' h1 hF => by
  have e : mean q F = mean q fun a => if P a then F a else 0 := mean_congr q fun a ha => by simp [h a ha]
  rw [e]
  refine c _ F' (fun a => ?_) fun a b r => ?_
  · split
    · exact h1 a
    · exact zero_le_one
  · split
    · exact hF a b ⟨‹_›, r⟩
    · exact zero_le
/-- Two hosts that stay related until the first is bad, which no later state of it leaves. -/
theorem coupled_until {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Bad : σ → Prop}
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (hh : ∀ x s t, Inv s t → ¬ Bad s → Coupled (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (c : Prog Q R α) {s : σ} {t : τ} (hs : Bad s ∨ Inv s t) :
    Coupled (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h c s) (lawWith h' c t) := by
  have bad (c : Prog Q R α) {β : Type} (l : PMF β) (Rel : α × σ → β → Prop) (s) (hb : Bad s) :
      Coupled (fun r r' => Bad r.2 ∨ Rel r r') 1 0 (lawWith h c s) l := fun F F' _ hF => by
    rw [one_mul, add_zero]
    exact mean_le _ fun a ha => le_mean _ fun b _ => hF a b (.inl (lawWith_inv (Inv := Bad) stays c hb a ha))
  induction c generalizing s t with
  | ret a => exact Coupled.pure (hs.imp id fun i => ⟨rfl, i⟩)
  | draw l k ih =>
    simpa [lawWith] using (Coupled.refl l).bind (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t)
      fun b b' e => by subst e; exact ih b hs
  | ask x k ih =>
    by_cases hb : Bad s
    · exact bad _ _ _ s hb
    simpa [lawWith] using (hh x s t (hs.resolve_left hb) hb).bind (f := fun r => lawWith h (k r.1) r.2)
      (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        rcases e with e | ⟨e1, e2⟩
        · exact bad _ _ _ _ e
        · have := ih r.1 (.inr e2); rwa [e1] at this ⊢
end General

instance countableIn (x : In p π) : Countable x.Out := by cases x <;> infer_instance
instance countableLate (x : Late.In (kinds p π)) : Countable x.Out := by cases x <;> infer_instance
instance countableTables (x : Late.In (kinds p π) ⊕ Side p π) : Countable (Two Late.In.Out Side.Out x) := by
  rcases x with x | x | x | a <;> infer_instance

variable (T : Table p π) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes)
  (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- Each result on a fixed table is a leaf of the program on that table. -/
theorem fixed_leaves {α : Type} {P : α → Prop} (c : Tabs p π α) (h : Leaves P (onT T c)) : ∀ r ∈ (fixed T c).support, P r := by
  induction c with
  | ret a => intro r hr; simp only [fixed, PMF.mem_support_pure_iff] at hr; subst hr; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hb
  | ask x k ih => exact ih (T x) h
/-- Game 3 is sound, and related to the simulator over the late game. -/
def Joint (u : Mem p π × Log p π) (v : Mem p π × Late.State (kinds p π)) : Prop :=
  Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2 ∧ Rel T z ω u v

namespace Step
/-- All steps of Follows. -/
structure All : Prop where
  reads : Reads
  quiet : Quiet
  start : Start
  deal : Deal
  test : Test
  parts : Parts
  sums : Sums
  coin : Coin
  vouch : Vouch
  pass : Pass
  release : Release
  take : Take
  message : Message
  vote : Vote
  disclose : Disclose
  ends : Ends
  flattens : Flattens
end Step

variable {T z ω enc mat Γ H E}
theorem Step.All.mirrors (S : Step.All) (G : Γ.Good) (hp : p.Ok) (hT : 2 ≤ p.T) (hr : p.rows ≤ 2 ^ 24) (he : Injective enc)
    (hω : Injective ω.2) (x : In p π ⊕ Move p π) : Mirrors T z ω enc mat Γ H E x := by
  have A {P : (p : Setup) → (π : Primitives) → Table p π → Seeds p.N π → Late.Draws (kinds p π) → (Use × Digest → Bytes) →
      (Rho → Vec 6 Fq → List Fq) → Suite → (Bytes → Out) → (Rho → Mat) → Prop} (h : Along P) : P p π T z ω enc mat Γ H E :=
    h p π T z ω enc mat Γ G H E hp hT hr he hω
  rcases x with x | mv
  · exact A S.reads x
  cases mv with
  | link i u => exact A S.quiet _ trivial
  | record c => exact A S.quiet _ trivial
  | answer n l s => exact A S.quiet _ trivial
  | attest n y => exact A S.quiet _ trivial
  | approve n m => exact A S.quiet _ trivial
  | endorse i name m => exact A S.quiet _ trivial
  | certify i d => exact A S.quiet _ trivial
  | status n => exact A S.quiet _ trivial
  | start i job => exact A S.start i job
  | deal n M a o => exact A S.deal n M a o
  | test n D h w s a => exact A S.test n D h w s a
  | parts n g => exact A S.parts n g
  | sums n o => exact A S.sums n o
  | coin n => exact A S.coin n
  | vouch n => exact A S.vouch n
  | pass n τ => exact A S.pass n τ
  | release n => exact A S.release n
  | take n P τ => exact A S.take n P τ
  | message n m a => exact A S.message n m a
  | vote n => exact A S.vote n
  | disclose n τ => exact A S.disclose n τ

/-- On a fixed table, game 3 wins no more often than the simulator over the late game. -/
theorem fixed_le (S : Step.All) (kept : Kept) (G : Γ.Good) (hp : p.Ok) (hT : 2 ≤ p.T) (hr : p.rows ≤ 2 ^ 24) (he : Injective enc)
    (hω : Injective ω.2) (𝒜 : Adversary p π) (NG N : ℕ) :
    mean (fixed T ((𝒜 z.public).serve (host 3 z ω enc mat Γ H E) (.empty, []))) (fun y => Common.ind (Wins H E NG N y.1 y.2)) ≤
      mean (fixed T ((𝒜 z.public).serve (simHost z ω enc mat Γ H E) (.empty, lateStart)))
        (fun y => Common.ind (LateWins H E NG N y.1 y.2.2)) := by
  rw [fixed_serve, fixed_serve]
  have stays : ∀ x (s : Mem p π × Log p π), Clash s.2 → ∀ r ∈ (fixed T (host 3 z ω enc mat Γ H E x s)).support, Clash r.2.2 :=
    fun x s hs r hr => hs.suffix (fixed_leaves T _ (kept p π 3 z ω enc mat Γ H E T x s he hω) r hr).1
  have step : ∀ x u v, Joint T z ω enc u v → ¬ Clash u.2 → Coupled (fun r r' => Clash r.2.2 ∨ r.1 = r'.1 ∧ Joint T z ω enc r.2 r'.2) 1 0
      (fixed T (host 3 z ω enc mat Γ H E x u)) (fixed T (simHost z ω enc mat Γ H E x v)) := fun x u v ⟨hs, hR⟩ hc => by
    refine (coupled_support (S.mirrors G hp hT hr he hω x u v hc hs hR)
      fun r hr => (fixed_leaves T _ (kept p π 3 z ω enc mat Γ H E T x u he hω) r hr).2 hs).mono ?_ le_rfl le_rfl
    rintro r r' ⟨h₁ | h₁, h₂ | ⟨e, h₂⟩⟩
    · exact .inl h₁
    · exact .inl h₁
    · exact .inl h₂
    · exact .inr ⟨e, h₁, h₂⟩
  have c := coupled_until (Inv := Joint T z ω enc) stays step (𝒜 z.public) (.inr ⟨sound_empty T z _ _ enc, rel_start T z ω⟩)
  have := c (fun y => Common.ind (Wins H E NG N y.1 y.2)) (fun y => Common.ind (LateWins H E NG N y.1 y.2.2))
    (fun _ => ind_le_one _) fun r r' h => by
      rcases h with h | ⟨e, hs, hR⟩
      · rw [ind_neg fun w => w.1 h]; exact zero_le
      · refine ind_mono fun w => ?_
        rw [← e]
        exact S.ends p π T z ω enc mat Γ G H E hp hT hr he hω NG N r.1 r.2 r'.2 w.1 hs hR w
  simpa only [one_mul, add_zero] using this

/-- Follows, from its steps and the invariant. -/
theorem follows (S : Step.All) (kept : Kept) : Follows := by
  intro p π enc mat Γ G H E 𝒜 NG N a hp hT hr he _
  refine le_trans ?_ (S.flattens p π enc mat Γ G H E 𝒜 NG N)
  unfold wins simWins
  have one : ∀ z ω, Common.ind (Injective ω.2) * simAt z ω enc mat Γ H E NG N 𝒜 ≤ 1 := fun z ω =>
    mul_le_one' (ind_le_one _) (mean_le _ fun _ _ => ind_le_one _)
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun z _ => mean_le _ fun ω _ => one z ω))
    (mean_mono _ fun z _ => mean_mono _ fun ω _ => ?_)
  by_cases hω : Injective ω.2
  · gcongr
    unfold winsAt simAt
    exact Gyre.Late.averaged' law₂ _ _ _ _ fun T => fixed_le S kept G hp hT hr he hω 𝒜 NG N
  · simp [ind_neg hω]
end Gyre.Keyed.Typed.Lifted

import Nunatak.Proof.Run
import Nunatak.Proof.Plan
import Nunatak.Proof.NearCount
import Common.Tools.Coupled
/-! # Forgeries near an attempt that is never opened: definitions and tools

The hop that removes forgeries near an attempt `τ` compares two runs. The first is the detached game, in which attempt
`τ` draws its hidden attempt piece when its message comes. The second is the distinguisher `nearTest` on a true sample,
which fixes `b = A m_J - m'_J` before the run and stops the run if attempt `τ` is opened. Two steps join them. First, the
masks of attempt `τ` may be drawn at the start (`fixedAnswer`), since no other step reads them. Then the two runs agree
until attempt `τ` is opened, after which the first run's event is false. This file holds the answer with fixed masks, the
event of the first run, the last step of `nearTest`, and general tools for both steps. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! ## Runs that agree until the first one dies -/
section Rel
variable {Q α σ τ : Type} {R : Q → Type}
/-- **Related until a dead state, one-sided.** Two hosts with different states, related by `Rel`. Suppose that, from
related states, each step can be coupled so that either the answers agree and the states stay related, or the first run
reaches a dead state, which it never leaves. Then a test that is zero on dead states of the first run, and is dominated
along `Rel` at the end, has no greater mean under the first host. -/
theorem mean_lawWith_rel_le {h₁ : (x : Q) → σ → PMF (R x × σ)} {h₂ : (x : Q) → τ → PMF (R x × τ)}
    {Rel : σ → τ → Prop} {Dead : σ → Prop}
    (step : ∀ x s t, Rel s t → Coupled (fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Dead r.2) 1 0 (h₁ x s) (h₂ x t))
    (stays : ∀ x s, Dead s → ∀ r ∈ (h₁ x s).support, Dead r.2)
    {F₁ : α × σ → ℝ≥0∞} {F₂ : α × τ → ℝ≥0∞} (hd : ∀ r, Dead r.2 → F₁ r = 0) (h1 : ∀ r, F₁ r ≤ 1)
    (hF : ∀ a s t, Rel s t → F₁ (a, s) ≤ F₂ (a, t)) (p : Prog Q R α) {s : σ} {t : τ} (hst : Rel s t) :
    mean (lawWith h₁ p s) F₁ ≤ mean (lawWith h₂ p t) F₂ := by
  have dead : ∀ (p : Prog Q R α) s, Dead s → mean (lawWith h₁ p s) F₁ = 0 := fun p s hs => by
    have hend := lawWith_inv (h := h₁) (Inv := Dead) stays p hs
    rw [mean_congr _ fun r hr => hd r (hend r hr)]
    exact mean_const _ _
  induction p generalizing s t with
  | ret a => exact (mean_pure _ _).trans_le ((hF a s t hst).trans_eq (mean_pure _ _).symm)
  | draw l k ih =>
    show mean (l.bind fun b => lawWith h₁ (k b) s) F₁ ≤ mean (l.bind fun b => lawWith h₂ (k b) t) F₂
    rw [mean_bind, mean_bind]
    exact mean_mono l fun b _ => ih b hst
  | ask x k ih =>
    show mean ((h₁ x s).bind fun r => lawWith h₁ (k r.1) r.2) F₁ ≤
      mean ((h₂ x t).bind fun r => lawWith h₂ (k r.1) r.2) F₂
    rw [mean_bind, mean_bind]
    have := step x s t hst (fun r => mean (lawWith h₁ (k r.1) r.2) F₁) (fun r => mean (lawWith h₂ (k r.1) r.2) F₂)
      (fun r => mean_le_one _ fun r' => h1 r') fun r r' hr => by
        rcases hr with ⟨e, hr⟩ | hr
        · rw [e]; exact ih r'.1 hr
        · rw [dead _ _ hr]; exact zero_le
    simpa using this
end Rel

/-! ## Programs with no calls -/
section Closed
variable {α β γ : Type}
/-- The results of a program with no calls meet what its leaves meet. -/
theorem law_support_leaves {p : Prog Empty (fun _ => Unit) α} {P : α → Prop} (h : Leaves P p) :
    ∀ a ∈ (law p).support, P a := by
  intro y hy
  obtain ⟨s, -, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  rw [PMF.support_map] at hs
  obtain ⟨r, hr, rfl⟩ := hs
  exact lawWith_leaves h s r hr
/-- Two programs that start with one program couple along the couplings of their continuations. -/
theorem coupled_bind_same {Rel : α → β → Prop} (p : Prog Empty (fun _ => Unit) γ)
    {f₁ : γ → Prog Empty (fun _ => Unit) α} {f₂ : γ → Prog Empty (fun _ => Unit) β}
    (h : ∀ c, Coupled Rel 1 0 (law (f₁ c)) (law (f₂ c))) : Coupled Rel 1 0 (law (p >>= f₁)) (law (p >>= f₂)) := by
  rw [Gyre.Online.law_bind, Gyre.Online.law_bind]
  simpa using Coupled.bind (Coupled.refl (law p)) fun a b (e : a = b) => e ▸ h a
theorem coupled_pure {Rel : α → β → Prop} {a : α} {b : β} (h : Rel a b) :
    Coupled Rel 1 0 (law (pure a : Prog Empty (fun _ => Unit) α)) (law (pure b : Prog Empty (fun _ => Unit) β)) := by
  rw [Gyre.Online.law_pure, Gyre.Online.law_pure]; exact Coupled.pure h
end Closed

/-! ## Masks drawn ahead -/
/-- The masks `m` and `m'` of an attempt piece, without its dither. -/
abbrev Masks := Vec 5 (Fin 342) × Vec 6 (Fin 18)
/-- The attempt piece with the masks `β` and the dither of `p`. -/
def withMasks (β : Masks) (p : AttemptPiece) : AttemptPiece := (β.1, β.2, p.2.2)

/-- Uniform masks with the dither of a uniform attempt piece make a uniform attempt piece. -/
theorem bind_withMasks {γ : Type} (g : AttemptPiece → PMF γ) :
    (unif Masks).bind (fun β => (unif AttemptPiece).bind fun p => g (withMasks β p)) = (unif AttemptPiece).bind g := by
  refine ext_mean fun φ => ?_
  simp only [mean_bind, mean_unif_prod, withMasks, mean_const]

/-- The answer of the detached game in which the hidden attempt piece of attempt `τ` has the masks `β`. -/
def fixedAnswer (H : Bytes → Out) (N τ : ℕ) (A : Mat) (s : Pair) (β : Masks) : Ans := fun j J X prev P _ mu => do
  let X ← refresh N J X prev
  let p ← sample (unif AttemptPiece)
  let p := if j = τ then withMasks β p else p
  pure (X, update P J p, ← settle (fixedHash H) A s J X (update P J p) mu, false)

/-- The event of the first run at its end: attempt `τ` exists and is never opened, and the forgery is near it, with the
true `A m_J - m'_J` of its hidden piece. -/
def nearLast (H : Bytes → Out) (pk : PK) (A : Mat) (τ : ℕ) (o : Bytes × Sig) (st : State) : ℝ≥0∞ :=
  match st.attempts[τ]? with
  | some r => match st.nonces[r.nonce]? with
    | some n => ind (¬ st.Opened τ) * law (near (fixedHash H) pk A n.J r (maskImage A (r.P n.J)) o) True
    | none => 0
  | none => 0

/-- The chance, in the detached game, that attempt `τ` is never opened and the forgery is near it. -/
def nearMass (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA)) (τ : ℕ) : ℝ≥0∞ :=
  mean (law (World.plain H expandA).matrix) fun a => mean Stock.key fun s =>
    mean (lawWith (host H (PK.of a (image a.2 s)) (detachedAnswer (.plain H expandA) N a.2 s)) (B (a, image a.2 s))
      State.empty) fun r => nearLast H (PK.of a (image a.2 s)) a.2 τ r.1 r.2

/-- The last step of `nearTest`. -/
def nearFin (H : Bytes → Out) (pk : PK) (A : Mat) (b : Vec 6 Fq) (τ : ℕ) (x : (Bytes × Sig) × State) :
    Prog Empty (fun _ => Unit) Prop :=
  match x.2.attempts[τ]? with
  | some r => match x.2.nonces[r.nonce]? with
    | some n => do pure (x.2.stopped = false ∧ (← near (fixedHash H) pk A n.J r b x.1))
    | none => pure False
  | none => pure False

theorem nearTest_eq (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA)) (τ : ℕ)
    (a : Rho × Mat) (b : Vec 6 Fq) : nearTest (.plain H expandA) N B τ a b =
      (sample Stock.key >>= fun s => runOf (.plain H expandA) B a s (probeAnswer (.plain H expandA) N a s b τ) >>=
        nearFin H (PK.of a (image a.2 s)) a.2 b τ) := by
  unfold nearTest nearFin
  rfl

/-! ## What a step of the parties keeps -/
/-- From `st` to `st'`, attempts are only added, and a nonce keeps its hidden piece, and all of itself once spent. -/
structure Grows (st st' : State) : Prop where
  grow : st.attempts <+: st'.attempts
  keep : ∀ (i : ℕ) (n : NonceRec), st.nonces[i]? = some n → ∃ n' : NonceRec, st'.nonces[i]? = some n' ∧ n'.J = n.J ∧ (n.spent = true → n' = n)

theorem Grows.refl (st : State) : Grows st st :=
  ⟨List.prefix_refl _, fun _ n h => ⟨n, h, rfl, fun _ => rfl⟩⟩

theorem grows_set {st : State} {i : ℕ} {r r' : NonceRec} (hi : st.nonces[i]? = some r) (hJ : r'.J = r.J)
    (hs : r.spent = false) : ∀ (k : ℕ) (n : NonceRec), st.nonces[k]? = some n →
      ∃ n' : NonceRec, (st.nonces.set i r')[k]? = some n' ∧ n'.J = n.J ∧ (n.spent = true → n' = n) := by
  intro k n hk
  rw [List.getElem?_set]
  by_cases e : i = k
  · subst e
    rw [hi] at hk
    cases hk
    have : i < st.nonces.length := by
      rcases List.getElem?_eq_some_iff.1 hi with ⟨h, _⟩; exact h
    exact ⟨r', by simp [this], hJ, fun h => by simp [hs] at h⟩
  · exact ⟨n, by simp [e, hk], rfl, fun _ => rfl⟩

/-- Every step of the parties grows the state. -/
theorem parties_grows_near (H : Bytes → Out) (pk : PK) (ans : Ans) (x : Empty ⊕ Ask) (st : State) :
    Leaves (fun r => Grows st r.2) (parties (fun y => call y) (fixedHash H) pk ans x st) := by
  rcases x with y | x
  · exact y.elim
  cases x with
  | nonce J X =>
    refine leaves_bind_all_near fun x => ?_
    refine ⟨List.prefix_refl _, fun i n h => ⟨n, ?_, rfl, fun _ => rfl⟩⟩
    have : i < st.nonces.length := by rcases List.getElem?_eq_some_iff.1 h with ⟨h', _⟩; exact h'
    simp [List.getElem?_append_left this, h]
  | attempt n P msg =>
    simp only [parties]
    split
    · rename_i r hr
      split
      · exact Grows.refl st
      · rename_i hs
        refine leaves_bind_all_near fun mu => leaves_bind_all_near fun x => ?_
        obtain ⟨X, P', ⟨⟨v, rel⟩, σ⟩, stops⟩ := x
        exact ⟨List.prefix_append _ _, grows_set hr rfl (by simpa using hs)⟩
    · exact Grows.refl st
  | reveal a =>
    simp only [parties]
    split
    · rename_i t ht
      split
      · rename_i r hr
        split
        · rename_i hc
          exact ⟨List.prefix_refl _, grows_set hr rfl hc.1⟩
        · exact Grows.refl st
      · exact Grows.refl st
    · exact Grows.refl st

theorem host_grows (H : Bytes → Out) (pk : PK) (ans : Ans) (x : Empty ⊕ Ask) (st : State) :
    ∀ r ∈ (host H pk ans x st).support, Grows st r.2 :=
  law_support_leaves (parties_grows_near H pk ans x st)

/-- An opened attempt stays opened. -/
theorem Grows.opened {st st' : State} (g : Grows st st') {τ : ℕ} (h : st.Opened τ) : st'.Opened τ := by
  obtain ⟨r, hr, n, hn, hs, hl⟩ := h
  obtain ⟨n', hn', -, e⟩ := g.keep _ n hn
  cases e hs
  refine ⟨r, ?_, n, hn', hs, hl⟩
  rcases List.getElem?_eq_some_iff.1 hr with ⟨h1, -⟩
  obtain ⟨l, hl'⟩ := g.grow
  rw [← hl', List.getElem?_append_left h1]
  exact hr

/-- A step of the parties reads the answer only at the index of the next attempt. -/
theorem host_congr_near (H : Bytes → Out) (pk : PK) {ans ans' : Ans} (x : Empty ⊕ Ask) (st : State)
    (h : ans st.attempts.length = ans' st.attempts.length) : host H pk ans x st = host H pk ans' x st := by
  unfold host
  congr 1
  rcases x with y | x
  · exact y.elim
  cases x <;> simp only [parties, h]
end Nunatak

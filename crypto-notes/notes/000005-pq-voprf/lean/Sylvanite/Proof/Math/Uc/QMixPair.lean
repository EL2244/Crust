import Sylvanite.Proof.Math.Uc.QPhysEq
/-! Two engines related call by call (`Pair`), and the joint runs of their calls, of low calls and of `callOn`. -/
set_option linter.unusedSectionVars false
namespace Sylvanite
open Sylvanite.Comp hiding pure

/-- Related handlers for a program that makes no call of positive weight. -/
theorem Joint.sim_free {X X' τ τ' α Y σ σ' : Type} {RX : X → Type} {RX' : X' → Type} {RY : Y → Type}
    {h : ∀ x, τ → PMF (RX x × τ)} {h' : ∀ x, τ' → PMF (RX' x × τ')}
    {k : ∀ y, σ → Comp X RX (RY y × σ)} {k' : ∀ y, σ' → Comp X' RX' (RY y × σ')}
    {Φ : σ → σ' → τ → τ' → Prop} {w : Y → ℕ}
    (e : ∀ y s s', w y = 0 → Joint h h' (Φ s s') (k y s) (k' y s')
      fun o o' u u' => o.1 = o'.1 ∧ Φ o.2 o'.2 u u')
    {c : Comp Y RY α} (hc : c.Cost w 0) (s s') : Joint h h' (Φ s s') (c.sim k s) (c.sim k' s')
      fun o o' u u' => o.1 = o'.1 ∧ Φ o.2 o'.2 u u' := by
  induction c generalizing s s' with
  | pure a => exact .pure fun _ _ p => ⟨rfl, p⟩
  | query y c ih =>
    obtain ⟨h0, hk⟩ := hc.of_query
    refine (e y s s' (by omega)).bind ?_
    rintro ⟨a, s⟩ ⟨b, s'⟩
    exact .of_pre fun (e : a = b) => e ▸ ih a ((hk _).mono (by omega)) s s'
  | sample p c ih => exact fun u u' r => Lift.bind_same _ fun b _ => ih b (hc.of_sample b) s s' u u' r

namespace Final.Uc.Wrap
open Model
variable {Q O Leak ι ι' τ τ' : Type} {R : Q → Type} {S : Scheme Q R Leak} [Fintype O] [Nonempty O]
  (K : Kit S O) {M : Model Q R} {W W' : World Q R O}

/-- A classical call of an engine. -/
abbrev engIn (M : Model Q R) (q : Q ⊕ Final.SimQ) : (M.E ⊕ Q) ⊕ Final.SimQ :=
  q.elim (fun q => .inl (.inr q)) .inr

variable (eng : ∀ q : (M.E ⊕ Q) ⊕ Final.SimQ, ι × Purse O →
    SimProg W (SumR (SumR M.RE R) (Final.SimQ.Ans Leak) q × (ι × Purse O)))
  (eng' : ∀ q : (M.E ⊕ Q) ⊕ Final.SimQ, ι' × Purse O →
    SimProg W' (SumR (SumR M.RE R) (Final.SimQ.Ans Leak) q × (ι' × Purse O)))
  (A : ∀ x, τ → PMF (SumR (SumR W.M.RE (SumR R fun _ => O)) (fun _ : Triple => Option O) x × τ))
  (A' : ∀ x, τ' → PMF (SumR (SumR W'.M.RE (SumR R fun _ => O)) (fun _ : Triple => Option O) x × τ'))

/-- `Φ n c` relates the engines after `n` keys, with `c` corrupt. -/
structure Pair (Φ : ℕ → List ℕ → ι → ι' → τ → τ' → Prop) : Prop where
  bytes : W.bytes = W'.bytes
  call : ∀ q, q.elim (fun _ => True) Asked → ∀ n c t t' (b : Purse O), (∀ i ∈ c, i ∈ b.book.corrupt) → Joint A A' (Φ n c t t')
    (eng (engIn M q) (t, b)) (eng' (engIn M q) (t', b)) fun o o' u u' => o.1 = o'.1 ∧ o.2.2 = o'.2.2 ∧
      o'.2.2.book = b.book ∧ Φ (nextKeys q n) (nextCorrupt q n c) o.2.1 o'.2.1 u u'
  read : ∀ p n c t t', Joint A A' (Φ n c t t') (alone (Uc.read p)) (alone (Uc.read p))
    fun a b u u' => a = b ∧ Φ n c t t' u u'

/-- Equal purses, and engines related at the count of the book. -/
def AtBook (Φ : ℕ → List ℕ → ι → ι' → τ → τ' → Prop) (t : ι × Purse O) (t' : ι' × Purse O) (u : τ) (u' : τ') :
    Prop := t.2 = t'.2 ∧ Φ t'.2.book.keys t'.2.book.corrupt t.1 t'.1 u u'

variable {eng eng' A A'} {Φ : ℕ → List ℕ → ι → ι' → τ → τ' → Prop} (P : Pair eng eng' A A' Φ)
include P

theorem Pair.plain (q : Q ⊕ Final.SimQ) (hq : q.elim (fun _ => True) Asked) (h₁ : ∀ n, nextKeys q n = n) (h₂ : ∀ n c, nextCorrupt q n c = c)
    (t t') : Joint A A' (AtBook Φ t t') (eng (engIn M q) t) (eng' (engIn M q) t')
      fun o o' u u' => o.1 = o'.1 ∧ AtBook Φ o.2 o'.2 u u' := by
  obtain ⟨t, b⟩ := t; obtain ⟨t', _⟩ := t'
  refine .of_pre ?_
  rintro (rfl : b = _)
  refine (P.call q hq _ _ t t' b fun _ h => h).mono (fun _ _ h => h) fun _ _ _ _ p => ⟨p.1, p.2.1, ?_⟩
  rw [p.2.2.1]; simpa only [h₁, h₂] using p.2.2.2

theorem Pair.low (q : Low) (t t') : Joint A A' (AtBook Φ t t') (lowOn (S := S) eng q t)
    (lowOn (S := S) eng' q t') fun o o' u u' => o.1 = o'.1 ∧ AtBook Φ o.2 o'.2 u u' := by
  have pl := fun q hq h₁ h₂ => P.plain (.inr q) hq h₁ h₂
  obtain ⟨t, b⟩ := t; obtain ⟨t', _⟩ := t'
  refine .of_pre ?_
  rintro (rfl : b = _)
  have pre : ∀ u u', Φ b.book.keys b.book.corrupt t t' u u' → AtBook Φ (t, b) (t', b) u u' :=
    fun _ _ h => ⟨rfl, h⟩
  cases q with
  | key src =>
    refine (P.call (.inr (.key src)) trivial _ _ t t' b fun _ h => h).map ?_
    rintro ⟨a, s, c⟩ ⟨_, s', _⟩ u u' ⟨rfl : a = _, rfl : c = _, h2, h3⟩
    dsimp only at h2
    exact ⟨rfl, rfl, by simpa only [withBook, Scheme.note, h2, nextKeys, nextCorrupt] using h3⟩
  | corrupt i =>
    refine (P.call (.inr (.corrupt i)) trivial _ _ t t' { b with book := S.note b.book (.corrupt i) none }
      fun j hj => ?_).mono (fun _ _ h => h) fun o o' u u' p => ⟨p.1, p.2.1, ?_⟩
    · simp only [Scheme.note]; split <;> simp [hj]
    · have := p.2.2.2
      rw [p.2.2.1]
      simp only [Scheme.note, nextKeys, nextCorrupt] at this ⊢
      split_ifs at this ⊢ <;> exact this
  | upkeep i => exact (pl (.upkeep i) trivial (fun _ => rfl) (fun _ _ => rfl) _ _).mono pre fun _ _ _ _ p => p
  | accept i tag req => exact (pl (.accept i tag req) trivial (fun _ => rfl) (fun _ _ => rfl) _ _).mono pre fun _ _ _ _ p => p
  | respond i tag req =>
    refine (pl (.respond i tag req) trivial (fun _ => rfl) (fun _ _ => rfl) _ _).mono (fun u u' r => ⟨rfl, ?_⟩)
      fun _ _ _ _ p => p
    simp only [withBook, Book.answer]
    split <;> exact r
  | test p y =>
    refine ((pl (.permit p.1 p.2.1 p.2.2.length) trivial (fun _ => rfl) (fun _ _ => rfl) _ _).mono pre
      fun _ _ _ _ p => p).bind ?_
    rintro ⟨a, s, c⟩ ⟨_, s', _⟩
    refine .of_pre ?_
    rintro (rfl : a = _)
    refine .of_pre ?_
    rintro (rfl : c = _)
    refine (P.read _ _ _ s s').bind fun a b => .of_pre ?_
    rintro rfl
    rw [P.bytes]
    exact ((pl (.verdict ..) trivial (fun _ => rfl) (fun _ _ => rfl) (s, c) (s', c)).mono (fun _ _ h => ⟨rfl, h⟩)
      fun _ _ _ _ p => p).map fun _ _ _ _ p => ⟨rfl, p.2⟩
  | hide p =>
    refine .pure fun u u' r => ⟨rfl, rfl, ?_⟩
    dsimp only; split <;> exact r

theorem Pair.callOn (q : SimQ) (c : Core S) (t t') : Joint A A' (AtBook Φ t t')
    (callOn K eng q (c, t)) (callOn K eng' q (c, t'))
    fun o o' u u' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ AtBook Φ o.2.2 o'.2.2 u u' := by
  have pl := fun q hq h₁ h₂ => P.plain (.inr q) hq h₁ h₂
  have co : ∀ q, Joint A A' (AtBook Φ t t') (coreOn K eng q (c, t)) (coreOn K eng' q (c, t'))
      fun o o' u u' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ AtBook Φ o.2.2 o'.2.2 u u' := fun q =>
    (Joint.sim_free (Φ := AtBook Φ) (by
      rintro ((e | q) | q) s s' h
      exacts [absurd h one_ne_zero, P.plain (.inl q) trivial (fun _ => rfl) (fun _ _ => rfl) s s', P.low q s s'])
      (eff_core K q c) t t').map fun _ _ _ _ p => ⟨by rw [p.1], by rw [p.1], p.2⟩
  have pe : ∀ i tag l t t', Joint A A' (AtBook Φ t t') (permitsOn eng i tag l t) (permitsOn eng' i tag l t')
      (AtBook Φ) := by
    intro i tag l
    induction l with
    | nil => exact fun _ _ => .pure fun _ _ p => p
    | cons n l ih =>
      exact fun t t' => (pl (.permit i tag n) trivial (fun _ => rfl) (fun _ _ => rfl) t t').bind
        fun _ _ => Joint.of_pre fun _ => ih _ _
  cases q
  any_goals exact co _
  · exact (pl (.permit ..) trivial (fun _ => rfl) (fun _ _ => rfl) t t').map fun _ _ _ _ p => ⟨p.1, rfl, p.2⟩
  · exact (pl (.verdict ..) trivial (fun _ => rfl) (fun _ _ => rfl) t t').map fun _ _ _ _ p => ⟨p.1, rfl, p.2⟩
  refine (co _).bind ?_
  rintro ⟨a, c, s⟩ ⟨_, _, s'⟩
  refine .of_pre ?_
  rintro (rfl : a = _)
  refine .of_pre ?_
  rintro (rfl : c = _)
  dsimp only
  split
  · exact (pe _ _ _ s s').map fun _ _ _ _ p => ⟨rfl, rfl, p⟩
  · exact .pure fun _ _ p => ⟨rfl, rfl, p⟩

end Final.Uc.Wrap
end Sylvanite

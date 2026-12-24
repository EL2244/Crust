import Graupel.Turns.Whole.Proof.HeldPlan
/-! The game between sums with tokens and the signer with tokens: the sums come from the box of smudging. -/
open Common
namespace Graupel.Proof.Two.Up.Tokens.Held
export Graupel.Proof.Two.Up.Held (floods missing Small blinded listing Listed Hop6 Z1)
end Graupel.Proof.Two.Up.Tokens.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Tokens.Held
open Classical Finset Function Common
open Real (exp exp_pos rpow_le_rpow)
open Graupel.Proof.Sign (Caps Top Public)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Sums (Over up plainX armed plainLock plainZ)
open Graupel.Turns (Token Accepted)
open Graupel.Turns.Whole (weight)
variable {α : Type} {E : Engine} {S : Setup E} (R : Rosters S) (C : Caps) (H : ℕ)

section
variable (S : Setup E) (T : ℕ) (P : Finset Party) (m : ℕ) (k : SmudgeStep) {n : ℕ}
def inputs (v : Party → Fin n → ZQ) (i : Fin n) (a : Fin #(P \ S.bad)) : tableSampler.W (k.draw i) := S.cut _ m (v (S.hon P a) i)
variable (v : Party → Fin n → ZQ) (K : Fin n → ZQ) (r : Fin n → ℝ)
def Fit : Prop := ∃ e : Fin n → ℝ, ∑ i, (m * e i) ^ 2 ≤ (SmudgeStep.cap T k) ∧ ∀ i, EqModOne (∑ j ∈ P \ S.bad, v j i + K i) (r i + e i)
def Centred (c : Fin n → ℝ) : Prop := ∑ i, (∑ a, (inputs S P m k v i a).1.1 - c i) ^ 2 ≤ (SmudgeStep.cap T k) ∧ ∀ i, ∃ z : ℤ,
  c i = m * r i - m * ((K i).val / realQ) + m * z
def ask : SumRequest tableSampler := ⟨k, n, _, inputs S P m k v, if h : ∃ c, Centred S T P m k v K r c then h.choose else 0⟩
def sought : Over E (Fin n → ℤ) :=
  (fun (y : Option (ask S T P m k v K r).Value) i => y.elim 0 fun y => (y i).2) <$> call (Sum.inl (Sum.inr (ask S T P m k v K r)))
end
def seeks (X : S.Share) (r : ℕ) (off : Party → S.Share) (P : Finset Party) (m : ℕ) (k : SmudgeStep) {n : ℕ}
    (v : (Party → S.Share) → Party → Fin n → ZQ) (y : Fin n → ℝ) : Over E (Fin n → ℤ) :=
  sought (R.at r) R.most P m k (v (R.share X r off)) (missing (R.at r) P v off) y
/-- A uniform token for each party of B, and 0 for the others. -/
def lot (T : ℕ) (B : Finset Party) : PMF (Party → Token T) := each 128 fun j => if j ∈ B then unif (Token T) else .pure 0
def asking (κ : Keys E) (T : Table E) (r : ℕ) (off : Party → S.Share) :
    Code (Two (SmudgeReply tableSampler (Top.Ans E)) Nothing) E (Vec 5 Fq) where
  up := up
  piece _ := sample (unif Dig)
  shown x b := (fun y => (Common.image T.A (halves y), modq (halves y).1)) <$>
    seeks R (S.whole κ) r off x.set q .nonce ((R.at r).ofX x.set · (S.eval T b) x.k) (plainX κ b x.k)
  drawn x := sample (lot #x.set (x.set \ R.bad r))
  told h := (fun y => y 0) <$> seeks R (S.whole κ) r off h.x.set (2 ^ 8 * P4) .value ((R.at r).ofL h.x.set · (h.ctL (R.at r) T))
    fun _ => (armed κ h.α h.x.k h.c).v.val / P4
  closed h l' := do
    let a ← multipliers up h.x.τ h.name l'
    let f ← seeks R (S.whole κ) r off h.x.set (2 ^ 11) .lock (lockOf (R.at r) T h · a l') (plainLock κ (armed κ h.α h.x.k h.c) a l')
    pure (spread (f ·) + ∑ j ∈ h.x.set \ R.bad r, carried h.x.set j (h.tk j))
  tests _ e x := pure (if Accepted #e.set (fun i => x i) (e.tk (e.hon.min.getD 0)) then some 0 else none)
  responds h _ := if h.x.exact then
      pure (raisedAt 0 (h.y + scale h.c ((∑ j ∈ h.x.set \ R.bad r, weight h.x.set j * away (R.bad r) j) • modq κ.k.s.1)))
    else (fun z => raisedAt h.x.g h.y + fineAt h.x.g z) <$>
      seeks R (S.whole κ) r off h.x.set (q * 2 ^ h.x.g.val) .response ((R.at r).ofZ h.x.set · (S.ctZ T h.c)) (plainZ κ h.c)
def asks (v : Ends E α) : Layer (Public E) (Call.Reply (S := S)) α Unit (SmudgeReply tableSampler (Top.Ans E)) Bool where
  σ := Keys E × State S (Vec 5 Fq)
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := (fun κ => (κ.table.toPublic, κ, State.start)) <$> (start E).via up
  host x s := (fun r => (r.1, s.1, r.2)) <$>
    serve R C H s.1.table (asking R s.1) (fun T ρ => listing ((R.weights T ρ).at (S.whole s.1))) x s.2
  last a s := (· && decide (R.Short s.1 (added s.1.table s.2.e) ∧ R.Exact s.1)) <$> (v a s.1.table.pk s.2.t.mus).via up

def Hop5 : Prop := ∀ C H (E : Sign.Engine) (S : Setup E) (R : Rosters S) eK a, Ranges C R eK a → ∀ (α : Type) (v : Ends E α) B,
  (held R C H v).chance B ≤ (floods (Top.dist E) R.most H SumRequest.real).chance ((asks R C H v).run B) + eK
def Known : Prop := ∀ C H (E : Sign.Engine) (S : Setup E) (R : Rosters S) eK a, Ranges C R eK a → ∀ (α : Type) (v : Ends E α) B,
  (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))).chance ((asks R C H v).run B) ≤
    (Sign.Tokens.tokens C E v).chance ((toSign R C H α).run B)

theorem chain (h5 : Hop5) (h6 : Hop6) (k : Known) : Simulated := fun C H E S R eK a r α v B b hb => by
  have o := r.base.order
  have six := h6 _ _ (Top.dist E) R.most H (2 ^ C.bits) a ((asks R C H v).run B) r.base.fits.most.2
    (Nat.pow_le_pow_right two_pos r.base.grid) o.1 o.2
  have e : 0 ≤ 1 - 1 / a := sub_nonneg.2 (div_le_one_of_le₀ o.1.le (by linarith [o.1]))
  refine (h5 C H E S R eK a r α v B).trans ((add_comm _ _).trans_le (add_le_add_right (six.trans ?_) _))
  exact rpow_le_rpow (mul_nonneg (exp_pos _).le (Sign.chance_nonneg ..))
    (mul_le_mul_of_nonneg_left ((k C H E S R eK a r α v B).trans hb) (exp_pos _).le) e
end Graupel.Proof.Two.Up.Tokens.Held

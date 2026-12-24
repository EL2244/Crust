import Graupel.Proof.TwoUpSumPlan
import Graupel.Statement.Reductions.Caller
open Common
namespace Graupel.Proof.Two.Up
export Graupel (EqModOne Party ZQ encodeString)
export Graupel.Proof.Up (Code Keys Table fine halves masking modulus multipliers spread)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (Ends added)
end Graupel.Proof.Two.Up.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Finset Function Common
open Real (exp exp_pos rpow_le_rpow)
open Graupel (Key)
open Common (Game Layer Nothing)
open Graupel.Proof.Sign (Caps Top Public raised)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Sums (Over up inputs plainX armed plainLock plainZ)
variable {Z α : Type} {V : Z → Type} {E : Engine} {S : Setup E} (R : Rosters S) (C : Caps) (H : ℕ)

def floods (ν : (z : Z) → PMF (V z)) (T H : ℕ) (law : (x : SumRequest tableSampler) → PMF x.Value) : Game Unit (SmudgeReply tableSampler V) Bool :=
  .on ν (pure ((), (0 : SmudgeStep → ℕ))) (fun
    | .inl z, s => (·, s) <$> call z
    | .inr x, s => if x.Fits (SmudgeStep.cap T) T ∧ s x.step < x.step.count H then
        (fun v => (some v, update s x.step (s x.step + 1))) <$> sample (law x) else pure (none, s)) fun b _ => pure b
section
variable (S : Setup E) (T : ℕ) (P : Finset Party) (k : SmudgeStep) {n : ℕ}
def missing (v : (Party → S.Share) → Party → Fin n → ZQ) (off : Party → S.Share) : Fin n → ZQ := ∑ j ∈ P, v 0 j - ∑ j ∈ P \ S.bad, v off j
variable (v : Party → Fin n → ZQ) (K : Fin n → ZQ) (r : Fin n → ℝ)
def Fit : Prop := ∃ e : Fin n → ℝ, ∑ i, (modulus k * e i) ^ 2 ≤ (SmudgeStep.cap T k) ∧ ∀ i, EqModOne (∑ j ∈ P \ S.bad, v j i + K i) (r i + e i)
def Centred (c : Fin n → ℝ) : Prop := ∑ i, (∑ a, (inputs S P k v i a).1.1 - c i) ^ 2 ≤ (SmudgeStep.cap T k) ∧ ∀ i, ∃ z : ℤ,
  c i = modulus k * r i - modulus k * ((K i).val / realQ) + modulus k * z
def ask : SumRequest tableSampler := ⟨k, n, _, inputs S P k v, if h : ∃ c, Centred S T P k v K r c then h.choose else 0⟩
def sought : Over E (Fin n → ℤ) :=
  (fun (y : Option (ask S T P k v K r).Value) i => y.elim 0 fun y => (y i).2) <$> call (Sum.inl (Sum.inr (ask S T P k v K r)))
end
def Rosters.share (X : S.Share) (r : ℕ) (off : Party → S.Share) (j : Party) : S.Share := R.targets.ell r j • X + off j
def Rosters.sought (X : S.Share) (r : ℕ) (off : Party → S.Share) (P : Finset Party) (k : SmudgeStep) {n : ℕ}
    (v : (Party → S.Share) → Party → Fin n → ZQ) (y : Fin n → ℝ) : Over E (Fin n → ℤ) :=
  Held.sought (R.at r) R.most P k (v (R.share X r off)) (missing (R.at r) P v off) y
def asking (κ : Keys E) (T : Table E) (r : ℕ) (off : Party → S.Share) :
    Code (Two (SmudgeReply tableSampler (Top.Ans E)) Nothing) E (Vec 5 Fq) where
  up := up
  piece _ := sample (unif Dig)
  shown x b := (fun y => (Common.image T.A (halves y), modq (halves y).1)) <$>
    R.sought (S.whole κ) r off x.set .nonce ((R.at r).ofX x.set · (S.eval T b) x.k) (plainX κ b x.k)
  told h := (fun y => y 0) <$> R.sought (S.whole κ) r off h.x.set .value ((R.at r).ofL h.x.set · (h.ctL (R.at r) T))
    fun _ => (armed κ h.α h.x.k h.c).v.val / P4
  closed h l' := do
    let a ← multipliers up h.x.τ h.name l'
    let sd ← each _ fun _ => sample (unif Key)
    let f ← R.sought (S.whole κ) r off h.x.set .lock (Kept.lock (R.at r) T h · a l') (plainLock κ (armed κ h.α h.x.k h.c) a l')
    let z ← R.sought (S.whole κ) r off h.x.set .response ((R.at r).ofZ h.x.set · (S.ctZ T h.c)) (plainZ κ h.c)
    let s ← each _ fun i => masking up h.x.τ ((R.at r).hon h.x.set i) (sd i)
    pure (fun π => spread (f ·) π + ∑ i, encodeString h.x.set ((R.at r).hon h.x.set i) (sd i) π, raised h.y + fine z + ∑ i, s i)
def Small (x : Values) (c : Fin 40 → ℤ) : Prop := (∀ i, (c i : ZQ) = x i) ∧ ∑ i, (c i : ℝ) ^ 2 ≤ (SmudgeStep.cap 0 .reshare)
def blinded (x : Values) : SumRequest tableSampler := let c : Fin 40 → ℤ := if h : ∃ c, Small x c then h.choose else 0
  ⟨.reshare, 40, 1, fun i _ => ⟨(c i, c i), by simp [SmudgeStep.draw, NoiseDraw.bits]⟩, 0⟩
def listing (x : Values) : Over E Values :=
  (fun (y : Option (blinded x).Value) i => y.elim 0 fun y => ((y i).2 : ZQ)) <$> call (Sum.inl (Sum.inr (blinded x)))
def asks (v : Ends E α) : Layer (Public E) (Call.Reply (S := S)) α Unit (SmudgeReply tableSampler (Top.Ans E)) Bool where
  σ := Keys E × State S (Vec 5 Fq)
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := (fun κ => (κ.table.toPublic, κ, State.start)) <$> (start E).via up
  host x s := (fun r => (r.1, s.1, r.2)) <$>
    serve R C H s.1.table (asking R s.1) (fun T ρ => listing ((R.weights T ρ).at (S.whole s.1))) x s.2
  last a s := (· && decide (R.Short s.1 (added s.1.table s.2.e) ∧ R.Exact s.1)) <$> (v a s.1.table.pk s.2.t.mus).via up

def Fitted : Prop := ∀ (E : Sign.Engine) (S : Setup E) (R : Rosters S) κ r off P, R.Fits → S.Exact κ → (R.at r).Takes P →
  let fit {n : ℕ} (k) (v : (Party → S.Share) → Party → Fin n → ZQ) :=
    Fit (R.at r) R.most P k (v (R.share (S.whole κ) r off)) (missing (R.at r) P v off)
  (∀ b k, S.passes (S.eval κ.table b) → fit .nonce ((R.at r).ofX P · (S.eval κ.table b) k) (plainX κ b k) ∧ ∀ c, GoodChallenge c → ∀ j,
    let ct := S.ctL j κ.table (S.eval κ.table b) k c; let o := armed κ b k c
    fit .value ((R.at r).ofL P · ct) (fun _ => o.v.val / P4) ∧ ∀ m l', fit .lock
      ((R.at r).ofLock P · m (S.switched j κ.table (S.ctD ct l') (S.ctB j κ.table (S.eval κ.table b) k (rangeOf l'))))
      (plainLock κ o m l')) ∧
  ∀ c, GoodChallenge c → fit .response ((R.at r).ofZ P · (S.ctZ κ.table c)) (plainZ κ c)
def Listed : Prop := ∀ (E : Sign.Engine) (S : Setup E) (R : Rosters S) κ T ρ, R.Exact κ → R.Short κ T → Ranged ρ →
  ∃ c, Small ((R.weights T ρ).at (S.whole κ)) c
def Hop5 : Prop := Fitted → Listed → ∀ C H (E : Sign.Engine) (S : Setup E) (R : Rosters S) eK a, Ranges C R eK a → ∀ (α : Type) (v : Ends E α) B,
  (held R C H v).chance B ≤ (floods (Top.dist E) R.most H SumRequest.real).chance ((asks R C H v).run B) + eK
def Hop6 : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (T H N : ℕ) [NeZero N] (a : ℝ) B, T ≤ 128 → 2 ^ 10 ≤ N →
  1 < a → a ≤ 4096 → (floods ν T H SumRequest.real).chance B ≤
    (exp (Flood.lnR T H) * (floods ν T H (SumRequest.ideal N)).chance B) ^ (1 - 1 / a)
def Known : Prop := Fitted → Listed → ∀ C H (E : Sign.Engine) (S : Setup E) (R : Rosters S) eK a, Ranges C R eK a → ∀ (α : Type) (v : Ends E α) B,
  (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))).chance ((asks R C H v).run B) ≤
    (signed C E v).chance ((Reductions.toSign R C H α).run B)

theorem chain (f : Fitted) (l : Listed) (h5 : Hop5) (h6 : Hop6) (k : Known) : Simulated := fun C H E S R eK a r α v B b hb => by
  have six := h6 _ _ (Top.dist E) R.most H (2 ^ C.bits) a ((asks R C H v).run B) r.fits.most.2
    (Nat.pow_le_pow_right two_pos r.grid) r.order.1 r.order.2
  have e : 0 ≤ 1 - 1 / a := sub_nonneg.2 (div_le_one_of_le₀ r.order.1.le (by linarith [r.order.1]))
  refine (h5 f l C H E S R eK a r α v B).trans ((add_comm _ _).trans_le (add_le_add_right (six.trans ?_) _))
  exact rpow_le_rpow (mul_nonneg (exp_pos _).le (Sign.chance_nonneg ..))
    (mul_le_mul_of_nonneg_left ((k f l C H E S R eK a r α v B).trans hb) (exp_pos _).le) e
end Graupel.Proof.Two.Up.Held

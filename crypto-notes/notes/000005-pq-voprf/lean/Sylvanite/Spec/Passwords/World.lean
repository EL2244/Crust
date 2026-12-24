import Sylvanite.Spec.Passwords.Common
import Sylvanite.Spec.Bridge
/-!
How a password game runs: the honest parties' calls are answered by the scheme, the hash oracle,
uniform bytes and a function `hard` for Argon2id. The adversary may read what the scheme leaks.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Bridge

abbrev H := RB Bytes Block
/-- `n` uniform bytes. -/
noncomputable def bytes (n : ℕ) : PMF Bytes :=
  (PMF.uniformOfFintype (List.Vector Byte n)).map List.Vector.toList

variable {Leak G σ α : Type} {RG : G → Type} (S : Scheme Bytes H Leak)
  (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H}

/-- The scheme with one input per request. Each call adds its leakage to the log. -/
noncomputable def scheme : ∀ q : OQ S.CK S.St S.SK, List Leak → Comp Bytes H (OR q × List Leak)
  | .gen, l => do
    let (a, k) ← S.keyGen (← Comp.coin S.seed)
    pure (k.map fun k => (k.1, k.2, S.ref k.1), a :: l)
  | .corrupt sk, l => pure (S.secret sk, l)
  | .evaluate sk t req, l => (fun o => (o.2, o.1 :: l)) <$> S.blindEval sk t req
  | .validate pk kref, l => (fun o => (o.2, o.1 :: l)) <$> S.validate pk (some kref)
  | .blind k t x, l => (fun o => (o.2, o.1 :: l)) <$> S.blind k t [x]
  | .finalize st r, l => (fun o => (o.1.2.bind List.head?, o.1.1 :: l)) <$> S.finalize st r

noncomputable def world : ∀ q : Call S.CK S.St S.SK, List Leak → Comp Bytes H (q.Ans × List Leak)
  | .block s, l => (·, l) <$> Comp.ask (R := H) (domain ++ s)
  | .rand n, l => (·, l) <$> Comp.coin (bytes n)
  | .hard c salt y, l => pure (hard c salt y, l)
  | .oprf q, l => scheme S q l

/-- An adversary against the oracles `G`; `inr ()` reads the leakage so far. -/
abbrev Adv (M : Model Bytes H) (Leak G : Type) (RG : G → Type) :=
  M.Adv (G ⊕ Unit) (SumR RG fun _ => List Leak)

/-- A game: its oracles, written for any types of keys and sessions; what it notes on each query of the
adversary to the hash oracle, of weight `n`; and its verdict on the adversary's output. -/
structure Game (G : Type) (RG : G → Type) (α : Type) where
  σ : (K St SK : Type) → Type
  init : ∀ {K St SK}, Hon K St SK (σ K St SK)
  step : ∀ {K St SK} (q : G), σ K St SK → Hon K St SK (RG q × σ K St SK)
  tick : ∀ {K St SK}, ℕ → σ K St SK → σ K St SK
  judge : ∀ {K St SK}, α → σ K St SK → Bool

noncomputable def Game.play (g : Game G RG α) (A : Adv M Leak G RG α) : PMF Bool :=
  M.run do
    let (s, l) ← hon (g.init.sim (world S hard) [])
    (fun o => g.judge o.1 o.2.1) <$> A.sim (R' := SumR M.RE H) (fun
      | .inl q, s => (·, g.tick (Sum.elim M.cost (fun _ => 1) q) s.1, s.2) <$> Comp.ask q
      | .inr (.inl q), s => hon ((fun o => (o.1.1, o.1.2, o.2)) <$> (g.step q s.1).sim (world S hard) s.2)
      | .inr (.inr _), s => pure (s.2, s)) (s, l)

/-- A law of passwords under which no `g` of them have more than probability `p`. -/
def Dict (g : ℕ) (p : ℝ≥0∞) (D : PMF Bytes) : Prop := ∀ s : Finset Bytes, s.card ≤ g → Pr D (· ∈ s) ≤ p

end Sylvanite.Pw

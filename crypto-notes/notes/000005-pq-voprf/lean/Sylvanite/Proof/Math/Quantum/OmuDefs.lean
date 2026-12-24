import Sylvanite.Spec.Math.Quantum.OmuDefs
import Sylvanite.Proof.Math.Quantum.Defs
import Sylvanite.Spec.Reductions
import Sylvanite.Proof.Math.Oracle.Split
import Sylvanite.Proof.Math.Protocol.Omu.Queries
/-!
Query bounds for quantum forgers, for adversaries of the game with witnesses and for its continuation, the ideal bound
of the continuation and of game G9, and what the unforgeability proof asks of the two proof systems.
-/
open ENNReal
namespace Sylvanite
open Quantum Matrix Params
open Sylvanite.Comp hiding pure
open Privacy (piPMF)

namespace ProofSys
variable {St Ctx Wit : Type}

variable (P : ProofSys St Ctx Wit)

variable {P} in
/-- Zero knowledge when the proof is made from a table of at most `T₀` entries, before a quantum
continuation with at most `T` queries starts. -/
structure Sim.ZKFirst (X : P.Sim) (Hon : St → Ctx → Wit → Prop) (δ : ℕ → ℕ → ℝ≥0∞) : Prop where
  close : ∀ st ctx w m, Hon st ctx w → ∀ (T₀ T : ℕ) (L : P.L), L.length ≤ T₀ →
    ∀ (M : Reg P.Q) (D : Option P.Proof → Prog P.R M P.Q P.R Bool),
    (∀ π, (D π).Cost (weight 1 fun _ => 1) T) →
    Close (δ T₀ T) (((P.prove st ctx w m >>= fun π => den ask (D π)).run P.ro L).map Prod.fst)
      (X.Dchal.bind fun ρ => (X.sim st ctx ρ (X.proj st ctx w m ρ) L).bind fun o =>
        ((den ask (D o.1)).run P.ro o.2).map Prod.fst)

section
variable {Q₂ : Type} (R₂ : Q₂ → Type) (Y : Type) (RY : Y → Type)

variable {R₂ Y RY}

/-- The real verifier, and a challenger `k` that does not use the proof system's oracle. -/
def serveV {σ : Type} (ctx : St → Ctx) (k : ∀ y, σ → Comp Q₂ R₂ (RY y × σ)) :
    ∀ x : P.VQ Q₂ Y, σ → Comp (P.Q ⊕ Q₂) (SumR P.R R₂) (P.VR R₂ Y RY Bool x × σ)
  | .inl q, s => (·, s) <$> ask q
  | .inr (.inl v), s => (·, s) <$> liftL (P.verify v.1 (ctx v.1) v.2)
  | .inr (.inr y), s => liftR (k y s)

/-- Only the verdict of the extracting verifier is used. -/
def verdict {M : Reg (P.Q ⊕ Q₂)} : ∀ x : Op (SumR P.R R₂) M ⊕ P.VQ Q₂ Y,
    Prog (SumR P.R R₂) M (P.VQ Q₂ Y) (P.VR R₂ Y RY (Option Wit))
      (SumR OpR (P.VR R₂ Y RY Bool) x)
  | .inr (.inr (.inl v)) => Option.isSome <$> ask (Q := Op (SumR P.R R₂) M ⊕ P.VQ Q₂ Y)
      (R := SumR OpR (P.VR R₂ Y RY (Option Wit))) (.inr (.inr (.inl v)))
  | .inl o => ask (Q := Op (SumR P.R R₂) M ⊕ P.VQ Q₂ Y)
      (R := SumR OpR (P.VR R₂ Y RY (Option Wit))) (.inl o)
  | .inr (.inl q) => ask (Q := Op (SumR P.R R₂) M ⊕ P.VQ Q₂ Y)
      (R := SumR OpR (P.VR R₂ Y RY (Option Wit))) (.inr (.inl q))
  | .inr (.inr (.inr y)) => ask (Q := Op (SumR P.R R₂) M ⊕ P.VQ Q₂ Y)
      (R := SumR OpR (P.VR R₂ Y RY (Option Wit))) (.inr (.inr (.inr y)))

/-- The challenger `k`, with the hash calls passed on. -/
def serve₂ {σ : Type} (k : ∀ y, σ → Comp Q₂ R₂ (RY y × σ)) :
    ∀ x : Q₂ ⊕ Y, σ → Comp Q₂ R₂ (SumR R₂ RY x × σ)
  | .inl q, s => (·, s) <$> ask q
  | .inr y, s => k y s

variable {P} [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

/-- Weights on the calls: hash queries of the first oracle, and verifications. -/
def wH : P.VQ Q₂ Y → ℕ | .inl (.inl _) => 1 | _ => 0
def wVer : P.VQ Q₂ Y → ℕ | .inr (.inl _) => 1 | _ => 0

/-- `T` bounds the superposition queries and the classical queries to the proof system's oracle,
`n` the verifications. `ctx` is a fixed function. An extractor that finds witnesses by exhaustive
search also meets this; knowledge is a property of the named extractor (`Rbr.qext`). -/
structure QExt.Sound (X : P.QExt R₂ Y RY) (Rel : St → Ctx → Wit → Prop)
    (dl cm : ℕ → ℕ → ℝ≥0∞) : Prop where
  wit : ∀ ctx M v t, (X.step ctx (M := M) (.inr (.inr (.inl v))) t).Ends
    fun o => ∀ w, o.1 = some w → Rel v.1 (ctx v.1) w
  hash : ∀ ctx M q t, X.step ctx (M := M) (.inr (.inl (.inr q))) t =
    (·, t) <$> ask (Q := Op R₂ (X.reg M) ⊕ (Q₂ ⊕ Y)) (R := SumR OpR (SumR R₂ RY)) (.inr (.inl q))
  pass : ∀ ctx M y t, X.step ctx (M := M) (.inr (.inr (.inr y))) t =
    (·, t) <$> ask (Q := Op R₂ (X.reg M) ⊕ (Q₂ ⊕ Y)) (R := SumR OpR (SumR R₂ RY)) (.inr (.inr y))
  /-- The other steps make no classical call, and at most one superposition query for each one. -/
  op : ∀ ctx M (o : Op (SumR P.R R₂) M) t w, (X.step ctx (M := M) (Sum.inl o) t).Cost (weight 1 w)
    (weight 1 (fun _ : Empty => 0) (Sum.inl o : Op (SumR P.R R₂) M ⊕ Empty))
  own : ∀ ctx M q t w, (X.step ctx (M := M) (.inr (.inl (.inl q))) t).Cost (weight 1 w) 0
  ver : ∀ ctx M v t w, (X.step ctx (M := M) (.inr (.inr (.inl v))) t).Cost (weight 1 w) 0
  bound : ∀ ctx M {α σ : Type} (A : Prog (SumR P.R R₂) M (P.VQ Q₂ Y) (P.VR R₂ Y RY Bool) α)
    (T n : ℕ), A.Cost (weight 1 wH) T → A.Cost (weight 0 wVer) n →
    ∀ (k : ∀ y, σ → Comp Q₂ R₂ (RY y × σ)) (s : σ) (L : Log Q₂ R₂) (E : α × σ → Prop),
    rt (Pr (((den (fun q => ask (R := P.VR R₂ Y RY Bool) (Sum.inl q)) A).sim (P.serveV ctx k) s).run
        (prodH P.ro (Sylvanite.ro (unif R₂))) ([], L)) fun o => E o.1)
      ≤ rt (Pr (((den (fun q => ask (R := SumR R₂ RY) (Sum.inl q)) ((A.subst P.verdict).sim (X.step ctx) X.init)).sim
          (serve₂ k) s).run (Sylvanite.ro (unif R₂)) L)
          (fun o => X.ok o.1.1.2 ∧ E (o.1.1.1, o.1.2)) + dl T n ^ 2) + cm T n
end
end ProofSys

namespace Suite
variable (S : Suite)

variable {S} {M : Reg S.Q}

def WitQ.wE : S.WitQ → ℕ | .eval .. => 1 | _ => 0
def WitQ.wV : S.WitQ → ℕ | .check .. => 1 | _ => 0

/-- At most `qH` hash queries, classical or in superposition, `qE` requests and `qV` tests. -/
def QOmuAdv.Bounded (A : S.QOmuAdv M) (qH qE qV : ℕ) : Prop :=
  ∀ pk π, (A pk π).Cost (weight 1 OQ.wH) qH ∧ (A pk π).Cost (weight 0 OQ.wE) qE ∧
    (A pk π).Cost (weight 0 OQ.wV) qV

def WAdv.Bounded (A : S.WAdv M) (qH qE qV : ℕ) : Prop :=
  ∀ k, (A k).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) qH ∧
    (A k).Cost (weight 0 (Sum.elim (fun _ => 0) WitQ.wE)) qE ∧
    (A k).Cost (weight 0 (Sum.elim (fun _ => 0) WitQ.wV)) qV

/-- At most `T` queries that can reach the key proof's oracle, and `n` symbol calls. -/
def After.Bounded (B : S.After M) (T n : ℕ) : Prop :=
  ∀ k, (B k).Cost (weight 1 fun | .inl (.inr (.inr _)) => 1 | _ => 0) T ∧
    (B k).Cost (weight 0 (Sum.elim (fun _ => 0) fun _ => 1)) n

/-- Tables of the protocol hashes that hold only seed expansions and key ids. -/
def FreshH (L : S.Logs) : Prop := ∀ x ∈ L.1, (∃ s, x.1 = .expA s) ∨ ∃ pk π, x.1 = .kid pk π

/-- The experiment succeeds with probability at most `b` when the symbols are uniform. -/
def After.IdealLe (B : S.After M) (b : ℝ≥0∞) : Prop :=
  ∀ (k : S.Pub) (L : S.Logs), FreshH L →
    Pr ((PMF.uniformOfFintype (S.SymQ → S.P.Mu)).bind fun G =>
      (B.sym k L).eval fun q => (G q : S.P.F)) (· = true) ≤ b

variable (S) in
/-- `b` bounds game G9, the game in which the symbols are uniform. -/
def G9Le (b : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (M : Reg S.Q) (A : S.WAdv M) qH qE qV, A.Bounded qH qE qV → A.play.IdealLe (b qH qE qV)

end Suite
end Sylvanite

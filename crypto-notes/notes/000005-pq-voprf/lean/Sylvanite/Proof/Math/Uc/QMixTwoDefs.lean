import Sylvanite.Spec.Math.Uc.QMixTwoDefs
import Sylvanite.Spec.Uc.QMixInside
import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Proof.Math.Quantum.ZkOneSuites
import Sylvanite.Proof.Math.Final.Setting
/-! The wrapper split into its bookkeeping (`shell`) and the programs that it runs (`work`). -/
open ENNReal
namespace Sylvanite.Final.Uc
open Quantum Model

section Patched
variable {Q G σ : Type} {R : Q → Type} {RG : G → Type} [DecidableEq Q] {M : Reg Q}

/-- The program on the oracle changed by `P`. -/
def onPatch {β} (P : Log Q R) (c : Comp Q R β) : Comp Q R β :=
  c.subst fun q => (P.get q).elim (Comp.ask q) pure

/-- Calls return entries, which queries and all calls outside `b` read from then on. -/
noncomputable def patched (b : G → Bool) (h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)) :
    ∀ x : Op R M ⊕ G, Log Q R × σ → Prog R M Q R (SumR OpR RG x × (Log Q R × σ))
  | .inl (.act J), s => (·, s) <$> Comp.ask (Q := Op R M ⊕ Q) (R := SumR OpR R) (.inl (.act J))
  | .inl (.query q), s => (·, s) <$>
      Comp.ask (Q := Op R M ⊕ Q) (R := SumR OpR R) (.inl (.query (overQuery s.1 q)))
  | .inr g, s => (fun o => (o.1.1, o.2 ++ s.1, o.1.2)) <$>
      liftR (if b g then h g s.2 else onPatch s.1 (h g s.2))

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

noncomputable def patchedLaw (b : G → Bool) (h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)) {α}
    (c : Comp (Op R M ⊕ G) (SumR OpR RG) α) (s : σ) : PMF α :=
  (qrom R M).run (Prod.fst <$> c.sim (patched b h) ([], s))
end Patched

abbrev None (Q : Type) : Q → Prop := fun _ => False

section Shell
variable {Q Leak α : Type} {R : Q → Type}

/-- The programs that the wrapper runs, and the calls that it passes on. -/
inductive Job (Q CK St : Type)
  | hash (q : Q)
  | validate (pk : Bytes) (ref : Option Bytes)
  | stored (sh ref : Bytes)
  | start (ck : CK) (tag : Bytes) (xs : List Bytes)
  | finish (st : St) (resp : Bytes)
  | out (q : Call (None Q))

abbrev Job.Ans (R : Q → Type) (Leak : Type) {CK St : Type} : Job Q CK St → Type
  | .hash q => R q
  | .validate .. => Leak × Option CK
  | .stored .. => Leak × Option CK
  | .start .. => Leak × Option (Bytes × St)
  | .finish .. => (Leak × Option (List Bytes)) × St
  | .out q => q.Ans R Leak

def Job.isOut {CK St} : Job Q CK St → Bool | .out _ => true | _ => false
def Job.wStart {CK St} : Job Q CK St → ℕ | .start .. => 1 | _ => 0

variable (S : Scheme Q R Leak) [DecidableEq Q]

abbrev Start := S.CK → Bytes → List Bytes → Comp Q R ((Leak × Option (Bytes × S.St)) × Log Q R)

/-- The real Finalize with another Blind, and no table. -/
def Inside.mk' (st : Start S) : Inside S := ⟨S.St, fun _ _ => false, st, S.finalize⟩

noncomputable def work (st : Start S) : ∀ g : Job Q S.CK S.St, S.Servers × S.Clients →
    Comp Q R ((g.Ans R Leak × (S.Servers × S.Clients)) × Log Q R)
  | .hash q, s => (fun r => ((r, s), [])) <$> Comp.ask q
  | .validate pk r, s => (fun r => ((r, s), [])) <$> S.validate pk r
  | .stored sh r, s => (fun r => ((r, s), [])) <$> S.stored sh r
  | .start ck t xs, s => (fun o => ((o.1, s), o.2)) <$> st ck t xs
  | .finish x r, s => (fun r => ((r, s), [])) <$> S.finalize x r
  | .out q, s => (·, []) <$> parties S ⊤ q s

/-- Programs that only keep books. -/
abbrev Shell (M : Reg Q) := Comp (Op R M ⊕ Job Q S.CK S.St) (SumR OpR (Job.Ans R Leak))

/-- The number of hash queries of a job, given bounds for the programs. -/
def Job.cost {CK St} (cKey cLoad cBlind cEval cFin cVal : ℕ) : Job Q CK St → ℕ
  | .hash _ => 1
  | .validate .. | .stored .. | .out (.cli (.load _)) => cLoad
  | .start .. | .out (.cli (.start ..)) => cBlind
  | .finish .. | .out (.cli (.finish ..)) => cFin
  | .out (.key _) => cKey + 1
  | .out (.upkeep _) => cKey
  | .out (.eval ..) => cEval
  | .out (.value ..) | .out (.check ..) => cVal
  | .out (.corrupt _) | .out (.hash ..) => 0

/-- All hash queries in the run of the wrapper. -/
def tTwo (cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF : ℕ) : ℕ :=
  qH + (u * (cKey + 1) + qU * cKey + qE * cEval + qV * cVal + 2 * qL * cLoad + qS * cBlind + qF * cFin)

variable {S} {M : Reg Q} (made : List (Scheme.Given Leak))
open Inside

abbrev ShBooks (S : Scheme Q R Leak) := (Inside.real S).State

def job (g : Job Q S.CK S.St) : Shell S M (g.Ans R Leak) :=
  Comp.ask (Q := Op R M ⊕ Job Q S.CK S.St) (R := SumR OpR (Job.Ans R Leak)) (.inr g)

def shLive (s : ShBooks S) (i : ℕ) (q : Call (None Q)) (d : q.Ans R Leak) :
    Shell S M (q.Ans R Leak × ShBooks S) :=
  if (s.live.getD i none).isSome then (·, s) <$> job (.out q) else pure (d, s)

def shPass (l : Load) (s : ShBooks S) : Shell S M ((List Leak × Option Bytes) × ShBooks S) :=
  (fun r => (r, { s with held := s.held ++ [r.2.map fun _ => .inl s.loads], loads := s.loads + 1 })) <$>
    job (.out (.cli (.load l)))

def shSort (pk : Bytes) (o : Leak × Option S.CK) (s : ShBooks S) :
    Shell S M ((List Leak × Option Bytes) × ShBooks S) :=
  match o.2 with
  | none => pure (([o.1], none), { s with held := s.held ++ [none] })
  | some ck =>
    if S.cref ck ∉ refs made then
      pure (([o.1], some (S.cref ck)),
        { s with held := s.held ++ [some (.inr ck)], valid := S.cref ck :: s.valid })
    else if s.live.any (·.any (·.2 = S.cref ck)) then shPass (.full pk (some (S.cref ck))) s
    else pure (([o.1], none), { s with held := s.held ++ [none], early := true })

def shAnswer (lim : ℕ∞) : ∀ q : Call (None Q), ShBooks S → Shell S M (q.Ans R Leak × ShBooks S)
  | .hash _ h, _ => h.elim
  | .key src, s =>
    let r := if src.any (· ∈ s.labels) then ([], none) else made.getD s.live.length ([], none)
    pure (r, { s with live := s.live ++ [r.2], labels := src.toList ++ s.labels })
  | .corrupt i, s => shLive s i (.corrupt i) none
  | .upkeep i, s => shLive s i (.upkeep i) ([], none)
  | .eval i t req, s => shLive s i (.eval i t req) ([], none)
  | .value i t x, s => shLive s i (.value i t x) ([], none)
  | .check i t x y, s => shLive s i (.check i t x y) ([], false)
  | .cli (.load (.full pk ref)), s => job (.validate pk ref) >>= fun o => shSort made pk o s
  | .cli (.load (.short sh ref)), s =>
    if ref ∈ refs made then shPass (.short sh ref) s
    else if ref ∉ s.valid then pure (([], none), { s with held := s.held ++ [none] }) else
    (fun o => (([o.1], o.2.map S.cref), { s with held := s.held ++ [o.2.map .inr] })) <$>
      job (.stored sh ref)
  | .cli (.start k t xs), s =>
    match s.held[k]?.join with
    | none => pure (([], none), { s with sessions := s.sessions ++ [none] })
    | some (.inl k') => (fun r => (r, { s with
        sessions := s.sessions ++ [r.2.map fun _ => .inl s.starts], starts := s.starts + 1 })) <$>
        job (.out (.cli (.start k' t xs)))
    | some (.inr ck) => (fun o => (([o.1], o.2.map Prod.fst), { s with
        sessions := s.sessions ++ [o.2.map fun r => .inr r.2]
        asked := (ck, t, xs) :: s.asked })) <$> job (.start ck t xs)
  | .cli (.finish j resp), s =>
    match s.sessions[j]?.join with
    | none => pure (([], none), s)
    | some e => if lim ≤ s.rejected then pure (([], none), s) else
      (fun o : (List Leak × Option (List Bytes)) × ShBooks S =>
        (o.1, { o.2 with rejected := s.rejected + if o.1.2.isSome then 0 else 1 })) <$>
      match e with
      | .inl j' => (·, s) <$> job (.out (.cli (.finish j' resp)))
      | .inr st => (fun o => (([o.1.1], o.1.2),
          { s with sessions := s.sessions.set j (some (.inr o.2)) })) <$> job (.finish st resp)

def shStep (lim : ℕ∞) : ∀ q : (Op R M ⊕ Q) ⊕ Call (None Q), ShBooks S →
    Shell S M (SumR (SumR OpR R) (Call.Ans R Leak) q × ShBooks S)
  | .inl (.inl o), s => (·, s) <$>
      Comp.ask (Q := Op R M ⊕ Job Q S.CK S.St) (R := SumR OpR (Job.Ans R Leak)) (.inl o)
  | .inl (.inr q), s => (·, s) <$> job (.hash q)
  | .inr q, s => shAnswer made lim q s

def shKeys : ℕ → Shell S M (List (Scheme.Given Leak))
  | 0 => pure []
  | u + 1 => do let ks ← shKeys u; (fun r => ks ++ [r]) <$> job (.out (.key none))

variable (S) [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- The wrapper's bookkeeping around `Z`: the result and the flag `early`. -/
def shell (u : ℕ) (lim : ℕ∞) (Z : Env (qrom R M) (None Q) Leak α) : Shell S M (α × Bool) :=
  shKeys u >>= fun made => Prod.map id (·.early) <$> Comp.sim (shStep made lim) Z {}
end Shell

/-- `ι` reads what the bridge defines. -/
def Reads {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Final.Setting C N)
    (ι : ∀ q, Comp Bytes (Bridge.RB Bytes Block) (TR C N q)) : Prop :=
  ∀ O q, (ι q).eval O = PMF.pure (T.ext O q)

end Sylvanite.Final.Uc

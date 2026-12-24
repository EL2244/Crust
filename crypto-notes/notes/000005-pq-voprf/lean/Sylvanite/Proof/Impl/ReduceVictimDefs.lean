import Sylvanite.Proof.Impl.ReduceForgerDefs
import Sylvanite.Proof.Impl.ReduceLayer
import Sylvanite.Spec.Cost.LayerVictim
import Sylvanite.Spec.Final.RedPassword
import Sylvanite.Proof.Math.Cost.Cross
/-! What victim.rs needs of the client code, its invariant, and the handler that it implements. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Victim
open Final Cost Scheme Trie Table Privacy

/-- The strings that reach the hash function. -/
def pub (b : Bytes) : Bool := notCoins b && !(two b && decide (b.length < 2 ^ 31))

variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} (K : ClientCode cx S L X E ε)

/-- The clients do not depend on the private strings, apart from their coins. -/
structure Closed : Prop where
  validate : ∀ H F pk r, (S.validate pk r).eval (blend pub H F) = (S.validate pk r).eval H
  stored' : ∀ H F sh r, (S.stored sh r).eval (blend pub H F) = (S.stored sh r).eval H
  start : ∀ H F ck t l, (X.start ck t l).eval (blend pub H F) = (X.start ck t l).eval H
  att : ∀ H F, K.att (blend pub H F) = K.att H
  ver : ∀ H F, K.ver (blend pub H F) = K.ver H
  stored : ∀ O sh r, @dummy.stored (Hasher.oracle O) cx sh r ⦃ o =>
    ∃ o', (S.stored (bs sh) (bs r)).eval O = PMF.pure (0, o') ∧ Option.Rel K.Key o o' ∧
      ∀ ck ∈ o', S.cref ck = bs r ⦄
  blind : ∀ H key ck info tw h, K.Key key ck → K.Tw tw (bs info) h →
    ∃ p : Comp Bytes (fun _ => Block) (Option (Bytes × X.St)),
      Close ε (K.att H ck (bs info) h) (Sylvanite.out (unif _) p []) ∧ ∀ F,
      @dummy.blind (Hasher.oracle (blend pub H F)) cx key info tw ⦃ r => ∃ o,
        p.eval F = PMF.pure o ∧
        Option.Rel (fun a b => bv a.1 = b.1 ∧ a.1.length < 2 ^ 24 ∧ K.Dm a.2 b.2) r o ⦄
  pick : ∃ p : Comp Bytes (fun _ => Block) K.Sel, Sylvanite.out (unif _) p [] = K.sel ∧ ∀ H F,
    @dummy.pick (Hasher.oracle (blend pub H F)) cx ⦃ r => ∃ s, p.eval F = PMF.pure s ∧ K.Src r s ⦄

/-- Calls that the layer can take. -/
def Small : Told → Prop
  | .pw (.srv q) => Forger.Small (.inr q)
  | .set x => x.length < 65535
  | .pw (.steal i t) | .pw (.watch i t) | .pw (.start i t) | .pw (.cli (.start i t _))
  | .pw (.cli (.finish i t)) => i < 2 ^ 128 ∧ t.length < 2 ^ 30
  | .pw (.cli (.load (.full pk r))) => pk.length < 2 ^ 30 ∧ ∀ x ∈ r, x.length < 2 ^ 30
  | .pw (.cli (.load (.short sh r))) => sh.length < 2 ^ 30 ∧ r.length < 2 ^ 30
  | .pw (.enrol _) => True

structure HeldWf (c : ℕ) (s : victim.Held) : Prop where
  ok : Ok s.keys ∧ Ok s.valid ∧ Ok s.sessions
  pw : ∀ x ∈ s.pw, x.length < 65535
  loads : s.loads.val ≤ c
  starts : s.starts.val ≤ c
  keys : ∀ b k, lookB s.keys b = some k → ∃ ck, K.Key k ck
  sessions : ∀ b d, lookB s.sessions b = some (some d) → ∃ st, K.Dm d st

/-- `m` holds the strings of a small call with opcode `op`, or asks for the output. -/
def IsCall (op : U8) (m : RMsg) : Prop :=
  (∃ q, Small q ∧ toldMsg q = (op, ofMsg m)) ∨ (op = 255#u8 ∧ ofMsg m = [])

/-- A number and a string. -/
def Pair (m : RMsg) : Prop := ∃ i t, m.val = [i, t] ∧ i.length = 16 ∧ t.length < 2 ^ 30

/-- `c` bounds the counters once the call is over. -/
def Wf (c : ℕ) : victim.VictimPhase → Prop
  | .Fresh => True
  | .Ready s | .Passing s => HeldWf K c s
  | .Called s op m => HeldWf K (c - 1) s ∧ 0 < c ∧ IsCall op m
  | .Trying s m tw a => HeldWf K (c - 1) s ∧ 0 < c ∧ Pair m ∧ a.val < 32 ∧
      ∃ h, K.Tw tw ((ofMsg m).getD 1 []) h
  | .Picked s m src => HeldWf K c s ∧ Pair m ∧ ∃ x, K.Src src x

/-- The phases whose step is routed. -/
def routedAt : victim.VictimPhase → Bool
  | .Called .. | .Trying .. | .Picked .. => true
  | _ => false

/-- Steps, hashes and bytes hashed, by kind of step, and steps for each byte of the call. -/
structure Nums where
  (light pwd b : ℕ)
  (load prep attempt pick close : ℕ × ℕ × ℕ)

def Nums.first (n : Nums) (op : U8) : ℕ × ℕ × ℕ :=
  if op.val ≤ 11 ∨ 18 < op.val then (n.light, 0, 0) else if op.val ≤ 14 then (n.pwd, 0, 0)
  else if op.val ≤ 16 then n.load else if op.val = 17 then n.prep else n.pick

def Nums.lim (n : Nums) : victim.VictimPhase → ℕ × ℕ × ℕ
  | .Called _ op _ => n.first op
  | .Trying .. => n.attempt
  | _ => n.close

/-- The size of the call that is being served. -/
def held : victim.VictimPhase → ℕ
  | .Called _ _ m | .Trying _ m .. | .Picked _ m _ => size (ofMsg m)
  | _ => 0

/-- Bounds on the routed steps. -/
structure Steps (n : Nums) : Prop where
  fuel : ∀ s, (n.lim s).2.1 ≤ Env.fuel
  step : ∀ c s m w O, c < 2 ^ 127 → Wf K c s → routedAt s →
    let r := (victimProgram cx).code s 0#u8 m w O
    r.val.isSome → r.steps ≤ (n.lim s).1 + n.b * held s ∧ r.asked.length ≤ (n.lim s).2.1 ∧
      (r.asked.map List.length).sum ≤ (n.lim s).2.2 ∧ ∀ x ∈ r.asked, x.length < 2 ^ 30

/-- The password and the clients. -/
abbrev Spec (X : S.ClientSim) := Option Bytes × X.mute.Clients

/-- `blankVictim` under `H`, without the records that only decide the winner. -/
noncomputable def mute (H : Bytes → Block) : ∀ q : Told, Spec X → Comp Srv (Srv.Ans ℕ) (q.Ans × Spec X)
  | .set x, s => pure ((), s.1.or (some x), s.2)
  | .pw (.enrol _), s => pure ((), s)
  | .pw (.srv q), s => (·, s) <$> Comp.ask (R := Srv.Ans ℕ) q
  | .pw (.steal i t), s => s.1.elim (pure (([], none), s)) fun x =>
      (·, s) <$> Comp.ask (R := Srv.Ans ℕ) (.value i t x)
  | .pw (.watch i t), s => s.1.elim (pure (([], none, none, none), s)) fun x =>
      (·, s) <$> Comp.ask (R := Srv.Ans ℕ) (.session i t (List.replicate S.nOut x) false)
  | .pw (.start i t), s => s.1.elim (pure (([], none), s)) fun x =>
      (·, s) <$> Comp.ask (R := Srv.Ans ℕ) (.start i t (List.replicate S.nOut x))
  | .pw (.cli q), s => (fun r => (r.1, s.1, r.2)) <$>
      Comp.coin ((X.mute.pwClient (List.replicate (s.1.elim 0 List.length) 0) q s.2).eval H)

/-- The same for all calls of the adversary. -/
noncomputable def muteAll (H : Bytes → Block) : ∀ q : (timed.E ⊕ Bytes) ⊕ Told, Spec X →
    Cost.Seen Srv (Srv.Ans ℕ) (SumR (SumR timed.RE fun _ => Block) Told.Ans q × Spec X)
  | .inl (.inl _), s => pure ((), s)
  | .inl (.inr b), s => (·, s) <$> str two H b
  | .inr q, s => liftR (mute H q s)

structure Rep (s : victim.Held) (f : Spec X) : Prop where
  pw : s.pw.map bv = f.1
  loads : s.loads.val = f.2.keys.length
  keys : ∀ i < 2 ^ 128, Option.Rel K.Key (lookB s.keys (num i)) f.2.keys[i]?.join
  valid : ∀ r, (lookB s.valid r).isSome ↔ r ∈ f.2.valid.map Prod.fst
  starts : s.starts.val = f.2.sessions.length
  sessions : ∀ j < 2 ^ 128, Option.Rel (fun o st => o.elim (st.2 = K.spent) (K.Dm · st.2))
    (lookB s.sessions (num j)) f.2.sessions[j]?.join

end Sylvanite.Impl.Victim

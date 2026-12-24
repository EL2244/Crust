import Sylvanite.Spec.Passwords.World
import Sylvanite.Spec.Uc.Functionality
import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-!
A password game as an environment of Spec/Uc, where keys and sessions are numbers, and the same game
in the ideal world.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model

/-- The hash inputs of the password layer. -/
abbrev free : Bytes → Prop := (domain <+: ·)

/-- The numbers of the next secret key, validated key and session, and the leakage so far. -/
structure Cnt (Leak : Type) where
  (nk nl ns : ℕ) 
  leaks : List Leak

variable {Leak G α β : Type} {RG : G → Type} (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H}

def ucall (q : Uc.Call free) : Uc.Env M free Leak (q.Ans H Leak) :=
  Model.call (RG := Uc.Call.Ans H Leak) q

/-- A party's call in the environment. -/
noncomputable def lower : ∀ q : Call ℕ ℕ ℕ, Cnt Leak → Uc.Env M free Leak (q.Ans × Cnt Leak)
  | .block s, c => (·, c) <$> ucall (.hash (domain ++ s) (List.prefix_append ..))
  | .rand n, c => (·, c) <$> Comp.coin (bytes n)
  | .hard k salt y, c => pure (hard k salt y, c)
  | .oprf .gen, c => (fun o => (o.2.map (c.nk, ·), { c with nk := c.nk + 1, leaks := o.1 ++ c.leaks })) <$>
      ucall (.key none)
  | .oprf (.corrupt j), c => (fun o => (o.getD [], c)) <$> ucall (.corrupt j)
  | .oprf (.evaluate j t req), c => (fun o => (o.2, { c with leaks := o.1 ++ c.leaks })) <$>
      ucall (.eval j t req)
  | .oprf (.validate pk kref), c => (fun o => (o.2.map fun _ => c.nl,
      { c with nl := c.nl + 1, leaks := o.1 ++ c.leaks })) <$> ucall (.cli (.load (.full pk (some kref))))
  | .oprf (.blind k t x), c => (fun o => (o.2.map (·, c.ns),
      { c with ns := c.ns + 1, leaks := o.1 ++ c.leaks })) <$> ucall (.cli (.start k t [x]))
  | .oprf (.finalize j r), c => (fun o => (o.2.bind List.head?, { c with leaks := o.1 ++ c.leaks })) <$>
      ucall (.cli (.finish j r))

noncomputable def envStep (g : Game G RG α) : ∀ q : (M.E ⊕ Bytes) ⊕ (G ⊕ Unit), g.σ ℕ ℕ ℕ × Cnt Leak →
    Uc.Env M free Leak (SumR (SumR M.RE H) (SumR RG fun _ => List Leak) q × (g.σ ℕ ℕ ℕ × Cnt Leak))
  | .inl q, s => (·, g.tick (Sum.elim M.cost (fun _ => 1) q) s.1, s.2) <$> alone (Comp.ask q)
  | .inr (.inl q), s => (fun o => (o.1.1, o.1.2, o.2)) <$> (g.step q s.1).sim (lower hard) s.2
  | .inr (.inr _), s => pure (s.2.leaks, s)

/-- The game and its adversary as one environment. -/
noncomputable def envOf (g : Game G RG α) (A : Adv M Leak G RG α) : Uc.Env M free Leak Bool := do
  let s ← g.init.sim (lower hard) ⟨0, 0, 0, []⟩
  (fun o => g.judge o.1 o.2.1) <$> A.sim (envStep hard g) s

/-! ### The ideal world, flattened -/
section
variable {O : Type} (S : Scheme Bytes H Leak) {W : Uc.World Bytes H O} (X : Uc.Simulator M W Leak)
  (ver : Bool)

/-- The leakage so far, the simulator's state and the functionality's. -/
abbrev HS := List Leak × X.σ × Uc.Fn

noncomputable abbrev fcall (q : Uc.Call free) (s : HS X) := Uc.functionality S X ver ⊤ q s.2

/-- A party's call in the ideal world. -/
noncomputable def hcall : ∀ q : Call ℕ ℕ ℕ, HS X → W.M.Prog (q.Ans × HS X)
  | .block b, s => (·, s) <$> Uc.hash (domain ++ b)
  | .rand n, s => (·, s) <$> Comp.coin (bytes n)
  | .hard k salt y, s => pure (hard k salt y, s)
  | .oprf .gen, s => (fun o => (o.1.2.map (s.2.2.keys.length, ·), o.1.1 ++ s.1, o.2)) <$>
      fcall S X ver (.key none) s
  | .oprf (.corrupt j), s => (fun o => (o.1.getD [], s.1, o.2)) <$> fcall S X ver (.corrupt j) s
  | .oprf (.evaluate j t req), s => (fun o => (o.1.2, o.1.1 ++ s.1, o.2)) <$> fcall S X ver (.eval j t req) s
  | .oprf (.validate pk kref), s => (fun o => (o.1.2.map fun _ => s.2.2.held.length, o.1.1 ++ s.1, o.2)) <$>
      fcall S X ver (.cli (.load (.full pk (some kref)))) s
  | .oprf (.blind k t x), s => (fun o => (o.1.2.map (·, s.2.2.sessions.length), o.1.1 ++ s.1, o.2)) <$>
      fcall S X ver (.cli (.start k t [x])) s
  | .oprf (.finalize j r), s => (fun o => (o.1.2.bind List.head?, o.1.1 ++ s.1, o.2)) <$>
      fcall S X ver (.cli (.finish j r)) s

noncomputable def hybStep (g : Game G RG α) : ∀ q : (M.E ⊕ Bytes) ⊕ (G ⊕ Unit), g.σ ℕ ℕ ℕ × HS X →
    W.M.Prog (SumR (SumR M.RE H) (SumR RG fun _ => List Leak) q × (g.σ ℕ ℕ ℕ × HS X))
  | .inl q, s => (fun o => (o.1, g.tick (Sum.elim M.cost (fun _ => 1) q) s.1, s.2.1, o.2)) <$>
      Uc.sim X (.inl q) s.2.2
  | .inr (.inl q), s => (fun o => (o.1.1, o.1.2, o.2)) <$> (g.step q s.1).sim (hcall hard S X ver) s.2
  | .inr (.inr _), s => pure (s.2.1, s)

/-- The whole game in the ideal world, with its final states. -/
noncomputable def hybProg (g : Game G RG α) (A : Adv M Leak G RG α) :
    W.M.Prog (α × (g.σ ℕ ℕ ℕ × HS X)) := do
  let s ← g.init.sim (hcall hard S X ver) ([], X.init, {})
  A.sim (hybStep hard S X ver g) s

noncomputable def hybrid (g : Game G RG α) (A : Adv M Leak G RG α) : PMF Bool :=
  W.M.run ((fun o => g.judge o.1 o.2.1) <$> hybProg hard S X ver g A)
end

/-! ### Linear use of sessions -/

/-- What each number stands for. A session that was finalized, or never started, stands for nothing. -/
structure Tab (K St SK : Type) where
  sks : List (Option SK) := []
  ks : List (Option K) := []
  sts : List (Option St) := []

variable {K St SK : Type}

namespace Tab
variable (T : Tab K St SK)
def addSK (o : Option SK) : Tab K St SK := { T with sks := T.sks ++ [o] }
def addK (o : Option K) : Tab K St SK := { T with ks := T.ks ++ [o] }
def addSt (o : Option St) : Tab K St SK := { T with sts := T.sts ++ [o] }
def close (j : ℕ) : Tab K St SK := { T with sts := T.sts.set j none }
def IsSK (sk : SK) (j : ℕ) : Prop := T.sks[j]? = some (some sk)
def IsK (k : K) (j : ℕ) : Prop := T.ks[j]? = some (some k)
def IsSt (st : St) (j : ℕ) : Prop := T.sts[j]? = some (some st)
end Tab

/-- The two programs make the same calls, the second on the numbers of the first one's keys and sessions,
and no session is finalized twice. -/
inductive Lin {α β : Type} (Φ : α → β → Tab K St SK → Prop) :
    Tab K St SK → Hon K St SK α → Hon ℕ ℕ ℕ β → Prop
  | pure {T a b} : Φ a b T → Lin Φ T (.pure a) (.pure b)
  | sample {T} {γ : Type} (p : PMF γ) {k k'} : (∀ r, Lin Φ T (k r) (k' r)) → Lin Φ T (.sample p k) (.sample p k')
  | block {T} (s) {k k'} : (∀ r, Lin Φ T (k r) (k' r)) → Lin Φ T (.query (.block s) k) (.query (.block s) k')
  | rand {T} (n) {k k'} : (∀ r, Lin Φ T (k r) (k' r)) → Lin Φ T (.query (.rand n) k) (.query (.rand n) k')
  | hard {T} (c s y) {k k'} : (∀ r, Lin Φ T (k r) (k' r)) →
      Lin Φ T (.query (.hard c s y) k) (.query (.hard c s y) k')
  | gen {T k k'} : (∀ r : Option (SK × Bytes × Bytes), Lin Φ (T.addSK (r.map Prod.fst)) (k r)
      (k' (r.map fun o => (T.sks.length, o.2)))) → Lin Φ T (.query (.oprf .gen) k) (.query (.oprf .gen) k')
  | corrupt {T sk j k k'} : T.IsSK sk j → (∀ r, Lin Φ T (k r) (k' r)) →
      Lin Φ T (.query (.oprf (.corrupt sk)) k) (.query (.oprf (.corrupt j)) k')
  | evaluate {T sk j} (t req) {k k'} : T.IsSK sk j → (∀ r, Lin Φ T (k r) (k' r)) →
      Lin Φ T (.query (.oprf (.evaluate sk t req)) k) (.query (.oprf (.evaluate j t req)) k')
  | validate {T} (pk kref) {k k'} : (∀ r : Option K, Lin Φ (T.addK r) (k r) (k' (r.map fun _ => T.ks.length))) →
      Lin Φ T (.query (.oprf (.validate pk kref)) k) (.query (.oprf (.validate pk kref)) k')
  | blind {T ck j} (t x) {k k'} : T.IsK ck j → (∀ r : Option (Bytes × St), Lin Φ (T.addSt (r.map Prod.snd)) (k r)
      (k' (r.map fun o => (o.1, T.sts.length)))) →
      Lin Φ T (.query (.oprf (.blind ck t x)) k) (.query (.oprf (.blind j t x)) k')
  | finalize {T st j} (r) {k k'} : T.IsSt st j → (∀ y, Lin Φ (T.close j) (k y) (k' y)) →
      Lin Φ T (.query (.oprf (.finalize st r)) k) (.query (.oprf (.finalize j r)) k')

/-- The game runs alike on keys and sessions and on their numbers, and finalizes no session twice. -/
def Game.Linear (g : Game G RG α) : Prop := ∀ K St SK : Type,
  ∃ R : g.σ K St SK → g.σ ℕ ℕ ℕ → Tab K St SK → Prop,
    Lin R {} g.init g.init ∧
    (∀ q s s' T, R s s' T → Lin (fun o o' T' => o.1 = o'.1 ∧ R o.2 o'.2 T') T (g.step q s) (g.step q s')) ∧
    (∀ n s s' T, R s s' T → R (g.tick n s) (g.tick n s') T) ∧
    ∀ a s s' T, R s s' T → g.judge a s = g.judge a s'

end Sylvanite.Pw

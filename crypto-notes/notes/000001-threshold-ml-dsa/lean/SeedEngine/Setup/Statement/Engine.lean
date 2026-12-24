import SeedEngine.Setup.Statement.Stored
import SeedEngine.Setup.Statement.Hedged
import SeedEngine.Setup.Statement.Honest
import SeedEngine.Keyed.Statement.Counter

/-! # The set-up of keys: the engine on stored keys

The honest parties of the engine read their streams from what a set-up has stored: `F` under the bytes of seeds and of keys for
covers, and reads under pair keys. One set-up serves the key. The environment *admits* it by naming a stored run of a party, and
a party draws a salt only after it has admitted its own run of this set-up. All other set-ups stay open to the environment, which may
play batches on them itself. So premises (P1) and (P2) of `proofs/seed-engine.md` are met by one set-up. This is step 1 of
the proof of Theorem 1 in `proofs/cores-joined.md` without the layer keys. Corruption is static and all oracles have classical calls.

**Model.** The environment cannot admit a set-up whose keys it has read. Once a set-up is admitted, it reads the keys of the engine
through `F` only, under labels of other steps, so this set-up serves no second profile. The holders of the admitted set-up are those
of the key. Further parties may run other set-ups with them, within the limit on lists of holders that `Statement.Real` states. All honest holders admit one name: the code between the levels refuses
a second one, which is a premise on callers. The profile is fixed before the name forms, so the test that a request names this
set-up is left to the environment.

Under seeds and keys for covers `F` also reads the name of the set-up. This name forms in the run, so the solvers for these keys are
written here. A solver draws a key for each name of a key, `2^N` or more among `N` holders, and uses those of hidden sets only. If `F` ignores the name, the game is that of
`Keyed.Statement.Worlds` (`Feeds`), and its claims apply. With long streams the term of a hidden seed splits as in `SetLong`. For
streams from AES the terms of the generator are then far larger than all others (`Keyed.Statement.Counter`).

**Not covered.** The engine on set-ups over stored pair keys or with `F` as an oracle, `F` under layer keys, several set-ups whose
batches are simulated in one game, set-ups among fewer holders, duties (S1) to (S3) on which set-ups a caller may admit, and all that
`Statement.Kem` and `Keyed.Statement.Worlds` leave out. The salts of batches stay uniform in all claims, where the specification hashes
fresh bytes. `SetLong` asks that streams under labels of other steps be exactly uniform, so it and `SetCipher` miss the uses `release`,
`runmask` and `runblind` of the specification in the form with AES (`ExactSeeds.Joined.WholeLong` splits the terms for one protocol
with such labels). -/
noncomputable section
namespace SeedEngine.Setup
open Finset Function Classical Common
open SeedEngine.Setting (KCall Has hiddenKeys asks partly streamed)

namespace Setting

/-- The name of the key of a set: a seed or a key for covers. -/
def setName {E : SeedEngine.Setting} : E.Sets ⊕ E.family → E.KeyName := Sum.map id fun B => .inr B.1

/-- A set-up `P` on terms that fit makes the keys of an engine `E`. Many terms may fit, such as those with any list of KEM keys. -/
structure Serves (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying) (P : Setting) where
  same : E.H ↪ P.H
  corrupt : ∀ j, same j ∈ P.corrupt ↔ j ∈ E.corrupt
  fits : P.Terms → Prop
  all : ∀ τ, fits τ → P.holders τ = univ.map same
  set : E.Sets ⊕ E.family ↪ P.S
  has : ∀ τ, fits τ → ∀ U, P.members τ (set U) = (univ.filter (Has · (setName U))).map same
  key : P.K ≃ K.Key
  label : K.Label ↪ P.X
  answer : ∀ l, P.Out (label l) ≃ K.Ans l

variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} (T : Serves E K P) {B Q α : Type} {RB : B → Type} {R : Q → Type}

variable (K P) in
/-- The calls of the environment at the level of the engine. -/
inductive Top
  /-- A call of the engine. The call that names streams does nothing here. -/
  | run (c : E.Call)
  /-- Party `i` admits its stored run. -/
  | admit (i : E.H) (m : P.Id)
  /-- Party `i` reads a key that it has, under a label of another step. -/
  | stream (i : E.H) (a : E.KeyName) (x : K.Other)

/-- The answers. -/
@[reducible] def Top.Ans : Top K P → Type
  | .run c => c.Ans
  | .admit .. => Unit
  | .stream _ _ x => Option (K.Out x)

variable (K P) in
/-- An environment of set-up and engine. -/
abbrev Joint (B : Type) (RB : B → Type) := Prog ((B ⊕ P.Look) ⊕ Top K P) (Two (Two RB Look.Ans) Top.Ans)

variable (K P) in
/-- What the code between the levels hands on. -/
inductive Down
  /-- A run is admitted, under this name. -/
  | fix (name : P.Dg)
  /-- A call of the engine, with the admitted runs. -/
  | run (c : E.Call) (runs : E.H → Option P.Id)
  | stream (i : E.H) (m : P.Id) (a : E.KeyName) (x : K.Other)

/-- The answers. -/
@[reducible] def Down.Ans : Down K P → Type
  | .fix _ => Unit
  | .run c _ => c.Ans
  | .stream _ _ _ x => K.Out x

variable (E P) in
/-- The admitted name, the admitted runs, and the names under which the environment has read keys. -/
structure Gate where
  name : Option P.Dg
  runs : E.H → Option P.Id
  shown : P.Dg → Prop

/-- The code between the levels. -/
def gate (lower : (c : B ⊕ P.Look) → Prog Q R (Two RB Look.Ans c)) (down : (c : Down K P) → Prog Q R c.Ans) :
    (c : (B ⊕ P.Look) ⊕ Top K P) → Gate E P → Prog Q R (Two (Two RB Look.Ans) Top.Ans c × Gate E P)
  | .inl (.inl c), t => (·, t) <$> lower (.inl c)
  | .inl (.inr (.result m)), t => (fun
      | none => (none, t)
      | some a => if t.name = some a.name then (some { a with keys := fun U => if U ∈ Set.range T.set then none else a.keys U }, t)
        else (some a, { t with shown := fun n => t.shown n ∨ n = a.name })) <$>
      (lower (.inr (.result m)) : Prog Q R (Option P.Result))
  | .inl (.inr (.read m l y)), t =>
    if y ∈ Set.range T.label then do
      let some a : Option P.Result ← lower (.inr (.result m)) | pure (none, t)
      if t.name = some a.name then pure (none, t)
      else (·, { t with shown := fun n => t.shown n ∨ n = a.name }) <$> lower (.inr (.read m l y))
    else (·, t) <$> lower (.inr (.read m l y))
  | .inr (.admit i m), t => do
    let some a : Option P.Result ← lower (.inr (.result m)) | pure ((), t)
    if a.party = T.same i ∧ T.fits a.terms ∧ (t.name = some a.name ∨ t.name = none ∧ ¬ t.shown a.name) then
      (·, { t with name := some a.name, runs := update t.runs i (some m) }) <$> down (.fix a.name)
    else pure ((), t)
  | .inr (.run (.draw i)), t => if (t.runs i).isSome then (·, t) <$> down (.run (.draw i) t.runs) else pure (none, t)
  | .inr (.run c), t => (·, t) <$> down (.run c t.runs)
  | .inr (.stream i a x), t =>
    match t.runs i with
    | some m => if Has i a then (some ·, t) <$> down (.stream i m a x) else pure (none, t)
    | none => pure (none, t)

/-! ## The engine as a user of stored keys -/
variable (X : E.Profile) (F : P.Dg → K.Fn)

/-- The other end of a pair. -/
def peer (i : E.H) (a : Sym2 E.H) : E.H := if h : i ∈ a then Sym2.Mem.other h else i

/-- Party `i` reads a label from its run `m`. -/
def fromRun (look : (c : P.Look) → Prog Q R c.Ans) (i : E.H) (m : P.Id) (l : K.Label) : Prog Q R (K.Ans l) :=
  let underSet (U : E.Sets ⊕ E.family) : Prog Q R (K.Ans l) :=
    (fun r : Option P.Result => r.elim (Classical.arbitrary _) fun a => F a.name (T.key ((a.keys (T.set U)).getD 0)) l) <$>
      look (.result m)
  match K.keyOf l with
  | .inl U => underSet (.inl U)
  | .inr (.inr U) => if h : U ∈ E.family then underSet (.inr ⟨U, h⟩) else pure (Classical.arbitrary _)
  | .inr (.inl a) => (fun v : Option (P.Out (T.label l)) => (v.map (T.answer l)).getD (Classical.arbitrary _)) <$>
      look (.read m (T.same (peer i a)) (T.label l))

/-- The honest parties of the engine. -/
def onRuns : (c : (B ⊕ P.Look) ⊕ Down K P) → E.Real →
    Prog ((B ⊕ P.Look) ⊕ E.Hash) (Two (Two RB Look.Ans) (SeedEngine.Setting.Hash.Ans E)) (Two (Two RB Look.Ans) Down.Ans c × E.Real)
  | .inl c, s => .ask (.inl c) fun a => .ret (a, s)
  | .inr (.fix _), s => pure ((), { s with known := some fun _ => s.hid })
  | .inr (.run (.fix _) _), s => pure ((), s)
  | .inr (.run c runs), s => (asks X c s).via fun
    | .inl z => .ask (.inr z) .ret
    | .inr (j, p, u) => K.read p u <$> (runs j).elim (pure (Classical.arbitrary _)) fun m =>
        fromRun T F (fun c => .ask (.inl (.inr c)) .ret) j m (.inl u)
  | .inr (.stream i m a x), s => (·, s) <$> fromRun T F (fun c => .ask (.inl (.inr c)) .ret) i m (.inr (a, x))

/-- The environment with the honest parties of the engine and its random oracle, as an environment of the set-up. -/
def above (A : Joint K P B RB α) : Prog (B ⊕ P.Look) (Two RB Look.Ans) α :=
  aside (SeedEngine.Setting.Hash.law E) ((·.1.1) <$> (A.serve (gate T (R := Two (Two RB Look.Ans) Down.Ans) (fun c => .ask (.inl c) .ret)
    fun c => .ask (.inr c) .ret) ⟨none, fun _ => none, fun _ => False⟩).serve (onRuns T X F) (.first (Classical.arbitrary _)))

/-! ## The ideal step as a part of the environment of the engine -/
variable (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (C : Finset E.Sets)

/-- What is named to the engine under the name `n`: streams from the values `v` that the adversary of the set-up has named, and from
uniform keys `hid` for honest sets. The engine ignores the entries at its hidden names. -/
def naming (n : P.Dg) (v : (P.S → P.K) × P.Streams) (hid : P.S → P.K) : K.Named :=
  let underSet (U : E.Sets ⊕ E.family) := Sum.inr (F n (T.key
    (if ∀ j, Has j (setName U) → j ∉ E.corrupt then hid (T.set U) else v.1 (T.set U))))
  fun
  | .inl U => underSet (.inl U)
  | .inr (.inr U) => if h : U ∈ E.family then underSet (.inr ⟨U, h⟩) else .inr (Classical.arbitrary _)
  | .inr (.inl a) => .inr fun l => if h : ∃ j ∈ a, j ∉ E.corrupt then
      T.answer l (v.2 (T.same h.choose) (T.same (peer h.choose a)) (T.label l)) else Classical.arbitrary _

/-- The ideal world of the set-up over its uniform values, with calls of the engine that names keys. -/
def onNames : (c : (B ⊕ P.Look) ⊕ Down K P) → (S.σ × P.Func) × K.Named →
    Prog (KCall K ⊕ P.Draw) (Two (KCall.Ans K) (Draw.Ans P)) (Two (Two RB Look.Ans) Down.Ans c × (S.σ × P.Func) × K.Named)
  | .inl c, s => (fun r => (r.1.1, (r.1.2, r.2), s.2)) <$> ((front opens S c s.1.1).serve step s.1.2).via fun z => .ask (.inr z) .ret
  | .inr (.fix n), s => .ask (.inr (.inl n)) fun hid =>
      let k := naming T F n ((s.1.2.named n).getD (Classical.arbitrary _)) hid
      .ask (.inl (.fix k)) fun _ => .ret ((), s.1, k)
  | .inr (.run c _), s => .ask (.inl (.run c)) fun a => .ret (a, s)
  | .inr (.stream _ _ a x), s =>
    if a ∈ hiddenKeys C then .ask (.inl (.read a x)) fun v => .ret (v.getD (Classical.arbitrary _), s)
    else pure (s.2.at (Classical.arbitrary _) (.inr (a, x)), s)

/-- The environment with the ideal world of the set-up, as an environment that names keys to the engine. -/
def beneath (A : Joint K P B RB α) : K.Holder α := do
  let s ← sample S.first
  aside (Draw.law P) ((·.1.1) <$> (A.serve (gate T (R := Two (Two RB Look.Ans) Down.Ans) (fun c => .ask (.inl c) .ret)
    fun c => .ask (.inr c) .ret) ⟨none, fun _ => none, fun _ => False⟩).serve (onNames T F opens S C)
      ((s, ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩), Classical.arbitrary _))

/-- The keys of honest pairs. -/
def honestPairs (E : SeedEngine.Setting) : Finset E.KeyName := (hiddenKeys ∅).filter fun a => ∃ b, a = .inr (.inl b)

/-! ## The solvers for hidden seeds and hidden keys for covers -/

/-- These keys. -/
def hiddenSets : Finset E.KeyName := hiddenKeys C \ honestPairs E

variable (K P) in
/-- Programs that call the hash of the engine and ask for streams by name and label. -/
abbrev Solving := Prog (E.Hash ⊕ P.Dg × K.Label) (Two (SeedEngine.Setting.Hash.Ans E) fun z => K.Ans z.2)

/-- A read under such a key is a call. Other reads go to the ideal step in the state `s`. -/
def openRead (s : P.Func) (i : E.H) (m : P.Id) (l : K.Label) : Prog ((E.Hash ⊕ P.Dg × K.Label) ⊕ P.Draw)
    (Two (Two (SeedEngine.Setting.Hash.Ans E) fun z => K.Ans z.2) (Draw.Ans P)) (K.Ans l) :=
  if K.keyOf l ∈ hiddenSets C then .ask (.inl (.inr ((s.name m).getD (Classical.arbitrary _), l))) .ret
  else fromRun T F (fun c => (Prod.fst <$> step (.inl (.look c)) s).via fun z => .ask (.inr z) .ret) i m l

/-- The ideal world of the set-up and the honest parties of the engine. -/
def onBoth : (c : (B ⊕ P.Look) ⊕ Down K P) → (S.σ × P.Func) × E.Real → Prog ((E.Hash ⊕ P.Dg × K.Label) ⊕ P.Draw)
    (Two (Two (SeedEngine.Setting.Hash.Ans E) fun z => K.Ans z.2) (Draw.Ans P)) (Two (Two RB Look.Ans) Down.Ans c × (S.σ × P.Func) × E.Real)
  | .inl c, s => (fun r => (r.1.1, (r.1.2, r.2), s.2)) <$> ((front opens S c s.1.1).serve step s.1.2).via fun z => .ask (.inr z) .ret
  | .inr (.fix _), s => pure ((), s.1, { s.2 with known := some fun _ => s.2.hid })
  | .inr (.run (.fix _) _), s => pure ((), s)
  | .inr (.run c runs), s => (fun r => (r.1, s.1, r.2)) <$> (asks X c s.2).via fun
    | .inl z => .ask (.inl (.inl z)) .ret
    | .inr (j, p, u) => K.read p u <$> (runs j).elim (pure (Classical.arbitrary _)) fun m => openRead T F C s.1.2 j m (.inl u)
  | .inr (.stream i m a x), s => (·, s) <$> openRead T F C s.1.2 i m (.inr (a, x))

/-- The whole run, with these reads as calls. -/
def revealed (A : Joint K P B RB α) : Solving K P α := do
  let s ← sample S.first
  aside (Draw.law P) ((·.1.1) <$> (A.serve (gate T (R := Two (Two RB Look.Ans) Down.Ans) (fun c => .ask (.inl c) .ret)
    fun c => .ask (.inr c) .ret) ⟨none, fun _ => none, fun _ => False⟩).serve (onBoth T X F opens S C)
      ((s, ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩), .first (Classical.arbitrary _)))

/-- **The solver for the key `a`** runs this once. -/
def setSolver (a : E.KeyName) (A : Joint K P B RB Prop) : Solving K P Prop :=
  Keyed.toKey (fun k z => F z.1 k z.2) (fun z => K.keyOf z.2) ∅ (hiddenSets C) a (revealed T X F opens S C A)

/-- The sum of their PRF terms. -/
def setTerms (A : Joint K P B RB Prop) : ℝ :=
  ∑ a ∈ hiddenSets C, Keyed.prf E.oracle (fun k (z : P.Dg × K.Label) => F z.1 k z.2) (setSolver T X F opens S C a A)

/-- A class of calls of the engine. -/
def Top.mark (o : E.Call → Bool) : (B ⊕ P.Look) ⊕ Top K P → Bool
  | .inr (.run c) => o c
  | _ => false

/-- The input of a start that the party takes. -/
def Top.taken : (c : (B ⊕ P.Look) ⊕ Top K P) → Two (Two RB Look.Ans) Top.Ans c → Option E.Name
  | .inr (.run c), a => SeedEngine.Setting.Call.taken c a
  | _, _ => none

/-! ## Premises, the ideal world and the price -/

variable (K) in
/-- The premises of `Keyed.Realizes`, where each set in `C` holds all corrupt holders. -/
structure Premises (M : E.Program → E.Matching) (k link apart : ℕ) (δ : ℝ) : Prop where
  setting : E.Ok
  profile : X.Ok M
  one : 1 ≤ k
  rings : ∀ c ∈ X.used, k ≤ residues (E.ring c).Λ
  linked : link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked
  reads : K.Reads X δ apart
  plus : E.plus ∈ C
  within : ∀ U ∈ C, E.corrupt ⊆ U.1

/-- The environment keeps to the counts of the engine, and makes at most `m` calls in which a party reads streams. -/
def Counted (A : Joint K P B RB α) (N : SeedEngine.Setting.Counts) (m : ℕ) : Prop :=
  N.Under Top.mark Top.taken A ∧ A.Calls (Top.mark SeedEngine.Setting.Call.reads) m

/-- **The ideal world:** the chance of a true result with the functionality and simulator of the engine, beside the ideal step and the
simulator `S` of the set-up. -/
def goal (M : E.Program → E.Matching) (A : Joint K P B RB Prop) : ℝ :=
  (streamed C (Classical.arbitrary _) (SeedEngine.Setting.ideal X M) (beneath T F opens S C A) True).toReal

/-- `ε_run`, the price of reading, and one PRF term for each hidden seed and each hidden key for covers. -/
def price (N : SeedEngine.Setting.Counts) (m k link apart : ℕ) (δ : ℝ) (A : Joint K P B RB Prop) : ℝ :=
  SeedEngine.Setting.bound X N k link + E.readCost N m δ apart + |setTerms T X F opens S C A|

/-! ## Salts and coins of the set-up from fresh bytes -/
variable {W : P.Wiring} (D : Hedging W)

/-- Messages of the network and calls of the hashes for salts and coins, in the order of `Statement.Hedged`. -/
def reorder : (c : (Wire W ⊕ Derive D) ⊕ P.Look) → Caller D (Two (Two Wire.Ans (Derive.Ans D)) Look.Ans c)
  | .inl (.inl c) => .ask (.inl (.inl c)) .ret
  | .inl (.inr z) => .ask (.inr z) .ret
  | .inr c => .ask (.inl (.inr c)) .ret

/-- The simulator for a KEM, with a random function for these hashes. -/
def freshSimulator : P.Simulator (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) where
  σ := (wiredSimulator W).σ × ((z : Derive D) → Option (Derive.Ans D z))
  first := (wiredSimulator W).first.map (·, fun _ => none)
  act
    | .inl c, s => (fun r => (r.1, r.2, s.2)) <$> (wiredSimulator W).act c s.1
    | .inr z, s => (fun r => (r.1, s.1, r.2)) <$> Keyed.fetch (Derive.law D) z s.2

/-- The message starts a run. -/
def freshOpens : Wire W ⊕ Derive D → Option (P.Id × P.H × P.Terms) := Sum.elim Wire.opens fun _ => none

end Setting
open _root_.SeedEngine.Setup.Setting

/-- **The ideal step gives the keys of the engine.** Let each set in `C` hold all corrupt holders. Over the ideal step, under any
simulator, and if `F` ignores the name, the engine runs as on uniform hidden keys, with random functions for honest pairs and named
values for all else. -/
def Feeds : Prop := ∀ (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying) (P : Setting) (T : Serves E K P) (X : E.Profile) (F : K.Fn)
  (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (C : Finset E.Sets),
  (∀ U ∈ C, E.corrupt ⊆ U.1) → ∀ (α : Type) (A : Joint K P B RB α),
  (idealWith opens S).law (above T X (fun _ => F) A) = partly X C F (honestPairs E) (beneath T (fun _ => F) opens S C A)

/-- **Theorem 1 on the ideal step of the set-up,** under any simulator for it. -/
def OnStep : Prop := ∀ (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying) (P : Setting) (T : Serves E K P) (X : E.Profile)
  (F : P.Dg → K.Fn) (C : Finset E.Sets) (M k link apart δ), Premises K X C M k link apart δ →
  ∀ (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (A : Joint K P B RB Prop) (N m),
  Counted A N m → |(idealWith opens S).Pr (above T X F A) - goal T X F opens S C M A| ≤ price T X F opens S C N m k link apart δ A

/-- **From a KEM to the functionality of the engine,** with uniform salts and coins, for one admitted set-up. -/
def Whole : Prop := ∀ (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying) (P : Setting), P.Ok → ∀ (T : Serves E K P) (X : E.Profile)
  (F : P.Dg → K.Fn) (C : Finset E.Sets) (M k link apart δ), Premises K X C M k link apart δ →
  ∀ (W : P.Wiring) (A : Joint K P (Wire W) Wire.Ans Prop) (N m q), Counted A N m → A.Calls (Sum.elim Wire.isHash fun _ => false) q →
  wired (above T X F A) ≤ goal T X F Wire.opens (wiredSimulator W) C M A + wiredBound (above T X F A) q +
    price T X F Wire.opens (wiredSimulator W) C N m k link apart δ A

/-- **The same with salts and coins of the set-up from fresh bytes,** as in Algorithm 6, for `q'` calls of the hashes that give them. -/
def WholeFresh : Prop := ∀ (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying) (P : Setting), P.Ok → ∀ (T : Serves E K P)
  (X : E.Profile) (F : P.Dg → K.Fn) (C : Finset E.Sets) (M k link apart δ), Premises K X C M k link apart δ →
  ∀ (W : P.Wiring) (D : Hedging W) (A : Joint K P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop) (N m) (q q' : ℕ),
  Counted A N m → A.Calls (fun | .inl (.inl (.inl (.hash _))) => true | _ => false) q →
  A.Calls (fun | .inl (.inl (.inr _)) => true | _ => false) q' →
  let A' := (above T X F A).via (reorder D)
  hedged D A' ≤ goal T X F (freshOpens D) (freshSimulator D) C M A + wiredBound (unhedged D A') q +
    (q' + Fintype.card P.Id) * Fintype.card P.Id / Fintype.card D.Fresh +
    price T X F (freshOpens D) (freshSimulator D) C N m k link apart δ A

/-- **The same with the one modulus `q`** (`Witness.FreshPaired` has two moduli, and `MoreRings.FreshAtSize` more rings). Take the sizes and caps of
`SeedEngine.AtSize` and of `AtSize`, 64 fresh bytes, and refused strings that cost at most `2⁻¹²⁹` in all.
Beside the terms of solvers and finders the bound is under `2⁻¹¹⁹`, with `2⁻¹⁶⁹` more for each
run of a set-up. The cap of 32 counts the parties of all set-ups. Up to `2⁶⁹` terms each for the KEM and the PRF remain. At `2⁶⁴` runs a
search with work `2¹²⁸`, for the coins of an encapsulation or for a pair key, gives `2⁻⁵⁹` for each of the two sums. With streams from
AES the terms of the generator are the largest. -/
def FreshAtSize : Prop := ∀ (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying) (P : Setting), P.Ok → ∀ (T : Serves E K P)
  (X : E.Profile) (F : P.Dg → K.Fn) (C : Finset E.Sets) (M l δ), E.Sized l → E.Rings l X.used → Premises K X C M (q ^ 11) 1 1 δ →
  Fintype.card P.K = 2 ^ 256 → Fintype.card P.Dg = 2 ^ 512 → Fintype.card P.Id ≤ 2 ^ 64 → Fintype.card P.H ≤ 32 →
  ∀ (W : P.Wiring) (D : Hedging W), W.κ.failure ≤ 1 / 2 ^ 174 → Fintype.card D.Fresh = 2 ^ 512 →
  ∀ (A : Joint K P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop) (N m), Counted A N m → N.Capped X →
  E.perStep * m * δ ≤ 1 / 2 ^ 129 → A.Calls (fun | .inl (.inl (.inl (.hash _))) | .inl (.inl (.inr _)) => true | _ => false) (2 ^ 128) →
  let A' := (above T X F A).via (reorder D)
  hedged D A' < goal T X F (freshOpens D) (freshSimulator D) C M A + wiredTerms (unhedged D A') +
    |setTerms T X F (freshOpens D) (freshSimulator D) C A| + 1 / 2 ^ 119 + Fintype.card P.Id / 2 ^ 169

/-- **From an honest dealer with uniform keys to the functionality of the engine.** -/
def FromDealer : Prop := ∀ (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying) (P : Setting) (T : Serves E K P) (X : E.Profile)
  (F : P.Dg → K.Fn) (C : Finset E.Sets) (M k link apart δ), Premises K X C M k link apart δ →
  ∀ (D : Type) (seen : P.Dg × Sym2 P.H → D) (F' : P.K → (y : D × P.X) → P.Out y.2) (B : Type) (RB : B → Type)
  (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (A : Joint K P B RB Prop) (N m), Counted A N m →
  let game := dealt opens S seen (above T X F A)
  (underKeys F').Pr game ≤ goal T X F opens S C M A + prfTerms F' (Fintype.card P.Id * Fintype.card P.H) game +
    price T X F opens S C N m k link apart δ A

/-- **The calls of the engine.** It sends no message to the set-up. For `N` holders a step makes at most `N + 1` times as many reads
of pair keys as there are pairs, those of a holder with itself among them. -/
def AboveCalls : Prop := ∀ (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying) (P : Setting) (T : Serves E K P) (X : E.Profile)
  (F : P.Dg → K.Fn) (B α : Type) (RB : B → Type) (A : Joint K P B RB α) (o : B → Bool) (n m q : ℕ),
  A.Calls (fun | .inl (.inl c) => o c | _ => false) n → A.Calls (Top.mark SeedEngine.Setting.Call.reads) m →
  A.Calls (fun | .inl (.inr (.read ..)) | .inr (.stream ..) => true | _ => false) q →
  (above T X F A).Calls (Sum.elim o fun _ => false) n ∧ (above T X F A).Calls (fun | .inr (.read ..) => true | _ => false)
    (m * (Fintype.card (Sym2 E.H) * (Fintype.card E.H + 1)) + q)

/-- **The calls of the environment that names keys,** as the claims of `Keyed.Statement.Worlds` count them. -/
def BeneathCalls : Prop := ∀ (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying) (P : Setting) (T : Serves E K P) (F : P.Dg → K.Fn)
  (B α : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (C : Finset E.Sets)
  (A : Joint K P B RB α),
  let A' := beneath T F opens S C A
  (∀ N : SeedEngine.Setting.Counts, N.Under Top.mark Top.taken A → N.Keeps A') ∧
  ∀ m q, A.Calls (Top.mark SeedEngine.Setting.Call.reads) m → A.Calls (fun | .inr (.stream ..) => true | _ => false) q →
    A'.Calls KCall.reads (m + q)

/-- **The calls of a solver for a seed or a key for covers.** It asks its challenge only for labels of its key, at most once for each step
and each read of the environment, and it calls the hash no more often than the bound of the engine counts. It asks for at most one new label of a seed under a
name of a batch for each start. -/
def SetCalls : Prop := ∀ (E : SeedEngine.Setting) [E.Chosen] (X : E.Profile), X.Shaped → ∀ (K : E.Keying) (P : Setting) (T : Serves E K P)
  (F : P.Dg → K.Fn) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB)
  (C : Finset E.Sets), ∀ a ∈ hiddenSets C, ∀ A : Joint K P B RB Prop,
  let D := setSolver T X F opens S C a A
  D.Calls (Sum.elim (fun _ => false) fun z => K.keyOf z.2 ≠ a) 0 ∧
  (∀ m q, A.Calls (Top.mark SeedEngine.Setting.Call.reads) m → A.Calls (fun | .inr (.stream ..) => true | _ => false) q →
    D.Calls Sum.isRight (m + q)) ∧
  (∀ N : SeedEngine.Setting.Counts, N.Under Top.mark Top.taken A → D.Calls Sum.isLeft (N.calls E)) ∧
  ∀ n, A.Calls (Top.mark SeedEngine.Setting.Call.starts) n → Keyed.Distinct (fun z => K.Seeded z.2) n D ∅

/-- **Long streams,** as in `Keyed.LongParts`. Let the label of a seed under a name have at most `c` parts, with all long base labels among
them. Then the terms are one for `F₀` under each hidden seed and key for covers, and `c` for the generator for each hidden seed and
each of at most `n` starts. -/
def SetLong : Prop := ∀ (E : SeedEngine.Setting) [E.Chosen] (X : E.Profile) (K : E.Keying) (P : Setting) (T : Serves E K P)
  (π : Keyed.Parts (P.Dg × K.Label) fun z => K.Ans z.2) (Y₀ : π.B → Type) [∀ b, Fintype (Y₀ b)] [∀ b, Nonempty (Y₀ b)]
  (F₀ : K.Key → (b : π.B) → Y₀ b) (gen : (b : π.B) → Y₀ b → π.Z b) (long : π.B → Prop) (c : ℕ),
  (∀ z i, long (π.part z i) → K.Seeded z.2) → (∀ z, K.Seeded z.2 → π.count z ≤ c) → (∀ b, ¬ long b → Keyed.expanded gen b = unif _) →
  ∀ (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (C : Finset E.Sets)
  (A : Joint K P B RB Prop) (n : ℕ), A.Calls (Top.mark SeedEngine.Setting.Call.starts) n →
  let F : P.Dg → K.Fn := fun x k l => π.joined (fun k b => gen b (F₀ k b)) k (x, l)
  setTerms T X F opens S C A =
    ∑ a ∈ hiddenSets C, Keyed.prf E.oracle F₀ (((setSolver T X F opens S C a A).via π.asking).via (Keyed.expanding gen)) +
    ∑ U ∈ C, ∑ m ∈ range (c * n), Keyed.prg gen E.oracle (Keyed.toLabel gen long m ((setSolver T X F opens S C (.inl U) A).via π.asking))

/-- **A cipher in counter mode as the generator,** with at most `b` blocks at each long label. Each term of the generator in `SetLong` lies
within `b (b - 1) / 2` over the number of values of a block of a term for the cipher. -/
def SetCipher : Prop := ∀ (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying) (P : Setting)
  (π : Keyed.Parts (P.Dg × K.Label) fun z => K.Ans z.2) (Y₀ : π.B → Type) [∀ b, Fintype (Y₀ b)] [∀ b, Nonempty (Y₀ b)]
  (gen : (b : π.B) → Y₀ b → π.Z b) (long : π.B → Prop) (Blk κ : Type) [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ]
  (enc : κ → Equiv.Perm Blk) (Ct : Keyed.Counter {l // long l} (fun l => π.Z l) Blk) (b : ℕ), (∀ l, Ct.len l ≤ b) →
  (∀ l : {l // long l}, Keyed.expanded gen l = (unif κ).map (Ct.gen enc l)) → ∀ (D : Solving K P Prop) (m : ℕ),
  let B := Keyed.toLabel gen long m (D.via π.asking)
  |Keyed.prg gen E.oracle B - Keyed.prp E.oracle enc (B.via Ct.atLong)| ≤ b * (b - 1) / 2 / Fintype.card Blk

end SeedEngine.Setup

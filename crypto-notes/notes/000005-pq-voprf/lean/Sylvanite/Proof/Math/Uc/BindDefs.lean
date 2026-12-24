import Sylvanite.Spec.Uc.Extract
import Sylvanite.Proof.Math.Uc.Defs
import Sylvanite.Proof.Math.Uc.KeyUnique
import Sylvanite.Proof.Math.Final.Setting
import Sylvanite.Proof.Math.Nizk.Key
import Sylvanite.Proof.Math.Final.LawsCost
/-! The world of keys on typed queries, with a log of all of them, and the rare events on it. -/
open ENNReal
namespace Sylvanite.Final.Uc.Bind
open Function (partialInv)
open Bridge Hash Nizk Consts
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {Leak : Type}

variable (C c k) in
abbrev ZR := (C.seeding (proofs C.hashes c k)).R
variable (C c k) in
abbrev TLog := Log (ZQ C c k) (ZR C c k)
variable (C c k) in
abbrev TQ' := TQ C (proofs C.hashes c k)
variable (C c k) in
abbrev TR' := TR C (proofs C.hashes c k)

/-- The digest in an answer, for the queries whose digests matter. -/
def out : (Σ q, ZR C c k q) → Option Digest
  | ⟨.inr (.kid0 ..), d⟩ => some d
  | ⟨.inr (.kid1 _), d⟩ => some d
  | ⟨.inr (.kid2 _), d⟩ => some d
  | ⟨.inr (.kseed ..), d⟩ => some d
  | ⟨.inr (.ktape _), t⟩ => some t.1
  | ⟨.inl (.inr (.inr (.inl _))), d⟩ => some d
  | _ => none

/-- The digests that a query mentions. -/
def refs : ZQ C c k → List Digest
  | .inr (.kid0 d d') => [d, d']
  | .inr (.kid1 pk) => [pk.seed]
  | .inr (.ktape σ) => [σ]
  | .inl (.inl (.ht kid _)) => [kid]
  | _ => []

/-- Some digest was mentioned or returned before it was returned. -/
def Late : TLog C c k → Prop
  | [] => False
  | e :: T => Late T ∨ ∃ d ∈ out e, d ∈ refs e.1 ++ T.flatMap fun e => refs e.1 ++ (out e).toList

/-- The key proof's part of the log. -/
def pkPart (T : TLog C c k) : (proofs C.hashes c k).pk.L := T.left.right.right

/-- At some time an accepted key proof was not extracted. -/
def ExtBad {lam a} (ok : k.Ok lam a) (T : TLog C c k) : Prop :=
  ∃ L, L <:+ T ∧ ∃ pk π r A, Log.get L (.inl (.inl (.expA pk.seed))) = some r ∧ C.toA r = some A ∧
    Log.evalLog (pkPart L) ((proofs C.hashes c k).pk.verify pk A π) = some true ∧
    ¬ k.Rel C.hashes pk A (KeyCfg.ext ok C.hashes (pkPart L) pk A π)

/-- Some expanded matrix is not nice. -/
def NotNice (Nice : P.MatA → Prop) (T : TLog C c k) : Prop :=
  ∃ ρ r A, T.get (.inl (.inl (.expA ρ))) = some r ∧ C.toA r = some A ∧ ¬ Nice A

/-- The simulator's view of the log. -/
def ent (T : TLog C c k) : Entries C c k :=
  T.filterMap fun e => if kept e.1 then (out e).map (e.1, ·) else none

variable (C c k) in
/-- Programs that may also read the log. -/
abbrev LProg := Comp (TQ' C c k ⊕ Unit) (SumR (TR' C c k) fun _ => TLog C c k)

variable (T : Final.Setting C (proofs C.hashes c k)) {Y : Parties C (proofs C.hashes c k) Leak}

def askT (q : ZQ C c k) : Comp (TQ' C c k) (TR' C c k) (ZR C c k q) :=
  Comp.ask (Q := TQ' C c k) (R := TR' C c k) (.inr q)

noncomputable def note (q : ZQ C c k) (r : ZR C c k q) (L : TLog C c k) : TLog C c k :=
  if L.get q = none then ⟨q, r⟩ :: L else L

/-- Logs every typed query, and the typed query behind every string. -/
noncomputable def full : ∀ x : TQ' C c k ⊕ Unit, TLog C c k →
    Comp (TQ' C c k) (TR' C c k) (SumR (TR' C c k) (fun _ => TLog C c k) x × TLog C c k)
  | .inl (.inl b), L =>
    match T.β.dec b with
    | some x => do
      let r ← askT x.1
      (·, note x.1 r L) <$> Comp.ask (Q := TQ' C c k) (R := TR' C c k) (.inl b)
    | none => (·, L) <$> Comp.ask (Q := TQ' C c k) (R := TR' C c k) (.inl b)
  | .inl (.inr q), L => (fun r => (r, note q r L)) <$> askT q
  | .inr _, L => pure (L, L)

def readLog : LProg C c k (TLog C c k) :=
  Comp.ask (Q := TQ' C c k ⊕ Unit) (R := SumR (TR' C c k) fun _ => TLog C c k) (.inr ())

variable (Y) in
/-- The scheme, with derived seeds or with fresh ones in their place. -/
noncomputable def sch (fresh : Bool) : Scheme (TQ' C c k) (TR' C c k) Leak :=
  { typed T.W Y T.Good with
    derive := fun m l => if fresh then Comp.coin uniformDigest
      else (typed T.W Y T.Good).derive m l }

variable (Y) in
/-- Parties whose key calls are the specification's, apart from what they show. -/
class Plainly : Prop where
  validate : ∃ l, ∀ b, Y.validate b = (l, ·) <$> (C.seeding _).wValidate T.W (cut b)
  load : ∃ l, ∀ b, Y.load b = (l, ·) <$> loadShort C _ b
  blindEval : ∃ l, ∀ sk t r, Y.blindEval sk t r = (l, ·) <$> (C.seeding _).wEvaluate T.W sk t (cut r)
  det : ∀ s, (Y.keyGen s).Det
  log : ∀ (L : TLog C c k) s o, L.evalLog (Y.keyGen s) = some o →
    L.evalLog ((C.seeding _).keyGen s) = some o.2
  val : ∀ H s, (Prod.snd <$> Y.keyGen s).val H = ((C.seeding _).keyGen s).val H
  costs : ∃ X cB cF cV, (typed T.W Y T.Good).Costs X (T.cKey + 1) T.cLoad cB T.cEval cF cV

abbrev SK := (C.suite (proofs C.hashes c k)).ServerKey × Bytes
abbrev CK := (C.suite (proofs C.hashes c k)).ClientKey
abbrev St := Option (C.suite (proofs C.hashes c k)).ClientState

/-- An honest key as a client holds it. -/
noncomputable def canon (sk : SK (C := C) (c := c) (k := k)) : CK (C := C) (c := c) (k := k) := ⟨sk.1.kid, sk.1.full⟩

variable (C c k) in
structure State where
  servers : Servers (SK (C := C) (c := c) (k := k)) (St (C := C) (c := c) (k := k)) := {}
  clients : Clients (CK (C := C) (c := c) (k := k)) (St (C := C) (c := c) (k := k)) := {}
  seen : List (Bytes × Option (P.Blk → P.F)) := []
  cks : List (CK (C := C) (c := c) (k := k)) := []
  stale : Prop := False
  /-- A new seed had been hashed before. -/
  hit : Prop := False

def State.Bad (s : State C c k) : Prop :=
  s.stale ∨ (∃ a ∈ s.seen, ∃ b ∈ s.seen, a.1 = b.1 ∧ a.2 ≠ b.2) ∨
    ∃ a ∈ s.cks, ∃ b ∈ s.cks, kref C a.kid = kref C b.kid ∧ a ≠ b

/-- The first key with a reference. -/
def find (keys : List (Option (SK (C := C) (c := c) (k := k) × Bytes))) (ref : Bytes) :
    Option (SK (C := C) (c := c) (k := k) × ℕ) :=
  keys.zipIdx.findSome? fun e => e.1.bind fun o => if kref C o.1.1.kid = ref then some (o.1, e.2) else none

variable (C c k Leak) in
/-- The answers of `KQ`. -/
abbrev Ans : KQ → Type
  | .srv q => q.Ans Leak
  | .load _ => (List Leak × Option Bytes) × Option (CK (C := C) (c := c) (k := k))
  | .probe _ => Option ℕ × Option (P.Blk → P.F)
  | .keys => List (Option (SK (C := C) (c := c) (k := k) × Bytes))

/-- A query that puts the key id of a reference on the log. -/
noncomputable def mark (t₀ : Tag P) (ref : Bytes) : LProg C c k Unit :=
  (partialInv (kref C) ref).elim (pure ()) fun kid =>
    (fun _ => ()) <$> liftL (askT (.inl (.inl (.ht kid t₀))))

variable (Y) in
noncomputable def foreign (ref : Bytes) : LProg C c k (Option (P.Blk → P.F)) := do
  let some pk := ((partialInv (kref C) ref).bind (ent (← readLog)).key).map T.W.pk | pure none
  let (_, some _) ← liftL ((sch T Y true).validate pk (some ref)) | pure none
  liftL (liftR ((ent (← readLog)).extract T.W pk))

variable (Y) in
noncomputable def call (fresh : Bool) (t₀ : Tag P) :
    ∀ q : KQ, State C c k → LProg C c k (Ans C c k Leak q × State C c k)
  | .srv (.key src), s => do
    let (seed, sv) ← liftL ((sch T Y fresh).newSeed src s.servers)
    let some seed := seed | pure (([], none), { s with servers := { sv with keys := sv.keys ++ [none] } })
    let L ← readLog
    let (l, key) ← liftL ((sch T Y fresh).keyGen seed)
    pure (([l], key.map fun o => (o.2, kref C o.1.1.kid)), { s with
      servers := { sv with keys := sv.keys ++ [key] }
      cks := key.toList.map (fun o => canon o.1) ++ s.cks
      stale := s.stale ∨ ∃ o ∈ key, kref C o.1.1.kid ∈ s.seen.map Prod.fst ∨
        find s.servers.keys (kref C o.1.1.kid) ≠ none
      hit := s.hit ∨ ∃ a d, encD d = seed ∧ L.get (.inr (.kseed a d)) ≠ none })
  | .srv q, s => (fun o => (o.1, { s with servers := o.2 })) <$>
      liftL ((sch T Y fresh).servers q s.servers)
  | .load l, s => do
    let (r, cl) ← liftL ((sch T Y fresh).clients ⊤ (.load l) s.clients)
    let ck : Option (CK (C := C) (c := c) (k := k)) := cl.keys.getLast?.join
    pure ((r, ck), { s with
      clients := cl, cks := ck.toList ++ s.cks
      seen := ck.toList.map (fun o => (kref C o.kid,
        (some ((C.suite (proofs C.hashes c k)).keyOf T.Good o.K) : Option (P.Blk → P.F)))) ++ s.seen })
  | .probe ref, s => do
    let r ← match find s.servers.keys ref with
      | some o => pure (some o.2, some o.1.1.coins.k)
      | none => (none, ·) <$> foreign T Y ref
    mark t₀ ref
    pure (r, { s with seen := (ref, r.2) :: s.seen })
  | .keys, s => pure (s.servers.keys, s)

variable (C c k Leak) in
abbrev Adv := (Rom Bytes Block).Adv KQ (Ans C c k Leak)

variable (Y) in
noncomputable def step (fresh : Bool) (t₀ : Tag P) : ∀ q : ((Rom Bytes Block).E ⊕ Bytes) ⊕ KQ,
    State C c k → LProg C c k
      (SumR (SumR (Rom Bytes Block).RE fun _ => Block) (Ans C c k Leak) q × State C c k)
  | .inl (.inl e), _ => e.elim
  | .inl (.inr b), s => (·, s) <$> liftL (Comp.ask (Q := TQ' C c k) (R := TR' C c k) (.inl b))
  | .inr q, s => call T Y fresh t₀ q s

/-- A program that reads the log, run on the random oracle. -/
noncomputable def law {α} (p : LProg C c k α) : PMF (α × TLog C c k) :=
  T.model.run (Model.hon (p.sim (full T) []))

variable (Y) in
noncomputable def game (fresh : Bool) (t₀ : Tag P) {α} (Z : Adv C c k Leak α) :
    PMF ((α × State C c k) × TLog C c k) := law T (Z.sim (step T Y fresh t₀) {})

/-- Counts the hash queries of a program that reads the log. -/
abbrev wL : TQ' C c k ⊕ Unit → ℕ := Sum.elim (fun _ => 1) fun _ => 0

structure Bounds {α} (Z : Adv C c k Leak α) (qH u qU qE qL qP : ℕ) : Prop where
  hash : Model.Hashes Z qH
  key : Model.Calls Z KQ.wKey u
  upkeep : Model.Calls Z KQ.wUpkeep qU
  eval : Model.Calls Z KQ.wEval qE
  other : Model.Calls Z KQ.wOther 0
  load : Model.Calls Z KQ.wLoad qL
  probe : Model.Calls Z KQ.wProbe qP

end Sylvanite.Final.Uc.Bind

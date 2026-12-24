import Sylvanite.Spec.Uc.Functionality
import Sylvanite.Spec.Final.Simulator
/-!
The classical simulator. It runs real servers and input-free clients, and it answers the last hash
of an evaluation, `H2(ref, tag, x, v)`, from the random function that the ratio of `v` to the
correct symbol names. For a key of the adversary it finds the symbol with an extracted key.
-/
namespace Sylvanite.Final.Uc
open Model
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F]

/-- The first key with reference `ref`, and its number. -/
def findRef (S : Scheme Q (fun _ => A) Leak) (keys : List (Option (S.SK × Bytes))) (ref : Bytes) :
    Option (S.SK × ℕ) :=
  keys.zipIdx.findSome? fun k => k.1.bind fun o => if S.ref o.1 = ref then some (o.1, k.2) else none

/-- What the simulator needs to know of a scheme. -/
structure Shape (S : Scheme Q (fun _ => A) Leak) (C : S.ClientSim) (O F : Type) extends S.Last where
  /-- Keys of the underlying function, whose values (symbols) lie in `F`. -/
  (Key Rest : Type)
  /-- The last query for a reference, tag, input and symbol, and its parser. -/
  last : Bytes × Bytes × Bytes × F → Q
  read : Q → Option (Bytes × Bytes × Bytes × F)
  /-- An answer holds an output and a remainder. -/
  split : A ≃ O × Rest
  key : S.SK → Key
  /-- The correct symbol, if the function has a value. -/
  symbol : Key → (ref tag input : Bytes) → Comp Q (fun _ => A) (Option F)
  dev : C.Dev → F
  enc : F → Bytes
  /-- The queries that concern public keys and their proofs. Only these are logged. -/
  keep : Q → Bool
  /-- The public key that hashes to a reference, and the key that its proof encrypts. -/
  resolve : Log Q (fun _ => A) → (ref : Bytes) → Option Bytes
  extract : Log Q (fun _ => A) → (pk : Bytes) → S.CK → Comp Q (fun _ => A) (Option Key)

variable {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} (P : Shape S C O F)

namespace Shape
abbrev L (_ : Shape S C O F) := Log Q fun _ => A

/-- Runs `c` and adds its new kept queries to the log. -/
def logged {α} (c : Comp Q (fun _ => A) α) (L : P.L) : Comp Q (fun _ => A) (α × P.L) :=
  c.sim (fun q L => (fun a => (a, if P.keep q ∧ L.get q = none then ⟨q, a⟩ :: L else L)) <$> Comp.ask q) L

/-- The key behind a reference that is not an honest key's: find the public key in the log,
validate it, extract. -/
def foreign (ref : Bytes) (L : P.L) : Comp Q (fun _ => A) (Option P.Key × P.L) :=
  match P.resolve L ref with
  | none => pure (none, L)
  | some pk => do
    let ((_, ck), L) ← P.logged (S.validate pk (some ref)) L
    ck.elim (pure (none, L)) fun ck => P.logged (P.extract L pk ck) L

/-- The label of a deviation; `none`, the key's own function, for the factor 1. -/
def label (δ : F) : Option Bytes := if δ = 1 then none else some (P.enc δ)

/-- The servers, the clients' keys and sessions, the values bought so far, and the response that
was just computed. -/
structure State (P : Shape S C O F) where
  servers : S.Servers := {}
  clients : S.Clients := {}
  sessions : ℕ → Option C.St := fun _ => none
  bought : List (Triple × O) := []
  resp : Bytes := []

/-- A call of the real servers. -/
noncomputable def server (q : Srv) (s : P.State) : Comp Q (fun _ => A) (q.Ans Leak × P.State) :=
  (fun o => (o.1, { s with servers := o.2 })) <$> S.servers q s.servers

/-- A public program on the reference of key `i`. -/
def onRef {β} (s : P.State) (i : ℕ) (d : β) (c : Bytes → Comp Q (fun _ => A) β) :
    Comp Q (fun _ => A) (β × P.State) :=
  Prod.map id (fun _ => s) <$> S.onKey s.servers i d fun sk _ => c (S.ref sk)

noncomputable def answer : ∀ q : SimQ, P.State → Comp Q (fun _ => A) (q.Ans Leak × P.State)
  | .key src, s => P.server (.key src) s
  | .corrupt i, s => P.server (.corrupt i) s
  | .upkeep i, s => P.server (.upkeep i) s
  | .accept i t req, s => (fun o => ((o.1.1, o.1.2.isSome), { o.2 with resp := o.1.2.getD [] })) <$>
      P.server (.eval i t req) s
  | .respond .., s => pure (s.resp, s)
  | .permit i t len, s => P.onRef s i ([], false) fun r => Prod.map ([·]) id <$> P.permit r t len
  | .verdict i t len n b, s => P.onRef s i [] fun r => ([·]) <$> P.verdict r t len n b
  | .load l, s => (fun o => (o.1, { s with clients := o.2 })) <$> S.clients ⊤ (.load l) s.clients
  | .start j k t lens, s =>
    match s.clients.keys[k]?.join with
    | none => pure (([], none), s)
    | some ck => (fun o => (([o.1], o.2.map Prod.fst),
        { s with sessions := Function.update s.sessions j (o.2.map Prod.snd) })) <$> C.start ck t lens
  | .finish j resp, s =>
    match s.sessions j with
    | none => pure (([], none), s)
    | some st => (fun o => (([o.1.1], o.1.2.map (·.map fun d => P.label (P.dev d))),
        { s with sessions := Function.update s.sessions j (some o.2) })) <$> C.finish st resp

variable [Fintype A] [Nonempty A] [Fintype O] [Nonempty O] (bytes : O → Bytes)

/-- Programs of the simulator. -/
abbrev Prog := (World.rom Q (fun _ => A) bytes).M.Adv Triple fun _ => Option O

/-- A program on the hash function alone. -/
noncomputable def lift {α} (c : Comp Q (fun _ => A) α) : Prog (Q := Q) (A := A) bytes α :=
  alone (c.subst (hash (W := World.rom Q (fun _ => A) bytes)))

/-- With a key `i` and no label, the value at `(i, t, x)`, remembered once bought. Otherwise, the value at `(t, x)` of
the function that `ref` and the label `l` name. -/
noncomputable def value (i : Option ℕ) (ref t x : Bytes) (l : Option Bytes) (s : P.State) :
    Prog (Q := Q) (A := A) bytes (Option O × P.State) :=
  match i, l with
  | some i, none =>
    match s.bought.lookup (i, t, x) with
    | some y => pure (some y, s)
    | none => (fun y => (y, { s with bought := y.toList.map ((i, t, x), ·) ++ s.bought })) <$>
        call (RG := fun _ => Option O) (i, t, x)
  | _, l => (some ·, s) <$> alone (Uc.read (W := World.rom Q (fun _ => A) bytes) (.other ref l, t, x))

/-- The key of a reference, and its number if it is honest. -/
noncomputable def keyFor (keys : List (Option (S.SK × Bytes))) (ref : Bytes) (L : P.L) :
    Comp Q (fun _ => A) ((Option ℕ × Option P.Key) × P.L) :=
  match findRef S keys ref with
  | some k => pure ((some k.2, some (P.key k.1)), L)
  | none => Prod.map (none, ·) id <$> P.foreign ref L

/-- A hash query of the environment. -/
noncomputable def hashCall (q : Q) (s : P.State × P.L) :
    Prog (Q := Q) (A := A) bytes (A × P.State × P.L) := do
  let (a, L) ← lift bytes (P.logged (Comp.ask q) s.2)
  let some (ref, t, x, v) := P.read q | pure (a, s.1, L)
  let ((i, k), L) ← lift bytes (P.keyFor s.1.servers.keys ref L)
  let some k := k | pure (a, s.1, L)
  let some c ← lift bytes (P.symbol k ref t x) | pure (a, s.1, L)
  let (y, s) ← P.value bytes i ref t x (P.label (v / c)) s.1
  pure (y.elim a fun y => P.split.symm (y, (P.split a).2), s, L)

noncomputable def simulator :
    Simulator (rom Q fun _ => A) (World.rom Q (fun _ => A) bytes) Leak where
  σ := P.State × P.L
  init := ({}, [])
  step
    | .inl (.inl e), _ => e.elim
    | .inl (.inr q), s => P.hashCall bytes q s
    | .inr q, s => (fun o => (o.1.1, o.1.2, o.2)) <$> lift bytes (P.logged (P.answer q s.1) s.2)

end Shape
end Sylvanite.Final.Uc

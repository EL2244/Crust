import Sylvanite.Spec.Final.Server
/-!
Honest clients against malicious servers, and the games on them: request privacy, POPRIV2,
verifiability, key soundness and binding, and simulation.
-/
open ENNReal
namespace Sylvanite.Final
open Model

/-- The two ways in which a client comes to hold a key (SPEC 9.2). -/
inductive Load
  | full (pk : Bytes) (ref : Option Bytes)
  | short (short ref : Bytes)

/-- What the adversary may ask, at any time and in any order. Keys are numbered by the calls of
`load` and sessions by those of `start`; `I` is what a session starts on. -/
inductive Cli (I : Type)
  | load (l : Load)
  | start (k : ℕ) (tag : Bytes) (inputs : I)
  | finish (j : ℕ) (resp : Bytes)

/-- The leakage of the call if it ran, and the key's reference, the request or the outputs. -/
abbrev Cli.Ans (Leak : Type) {I : Type} : Cli I → Type
  | .load _ => List Leak × Option Bytes
  | .start .. => List Leak × Option Bytes
  | .finish .. => List Leak × Option (List Bytes)

def Cli.wLoad {I} : Cli I → ℕ | .load _ => 1 | _ => 0
def Cli.wStart {I} : Cli I → ℕ | .start .. => 1 | _ => 0
def Cli.wFinish {I} : Cli I → ℕ | .finish .. => 1 | _ => 0

/-- Accepted outputs with the reference of their key, their tag and their inputs. -/
structure Accepted where
  (ref tag : Bytes)
  (inputs outputs : List Bytes)

structure Clients (CK St : Type) where
  keys : List (Option CK) := []
  /-- Each session with the reference of its key, its tag and its inputs. -/
  sessions : List (Option ((Bytes × Bytes × List Bytes) × St)) := []
  /-- Keys accepted with their proof and in short form, oldest first, each with its reference. -/
  valid : List (Bytes × Bytes) := []
  short : List (Bytes × Bytes) := []
  /-- For each key accepted under a given reference, that reference and the one that the client got. -/
  pinned : List (Bytes × Bytes) := []
  accepted : List Accepted := []
  /-- The calls of Finalize that returned an error. -/
  rejected : ℕ := 0

namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {α : Type}

abbrev Clients := Final.Clients S.CK S.St

/-- The clients. A short key is loaded only under a reference that some client has validated.
Finalize is not called after `lim` errors of all clients together; the caller of Finalize keeps this
limit (SPEC 10). -/
def clients (lim : ℕ∞) : ∀ q : Cli (List Bytes), S.Clients → Comp Q R (q.Ans Leak × S.Clients)
  | .load (.full pk ref), s => do
    let (l, k) ← S.validate pk ref
    pure (([l], k.map S.cref), { s with
      keys := s.keys ++ [k], valid := s.valid ++ k.toList.map fun k => (S.cref k, pk)
      pinned := s.pinned ++ ref.toList ×ˢ k.toList.map S.cref })
  | .load (.short sh ref), s =>
    if ref ∉ s.valid.map Prod.fst then pure (([], none), { s with keys := s.keys ++ [none] }) else do
    let (l, k) ← S.stored sh ref
    pure (([l], k.map S.cref), { s with
      keys := s.keys ++ [k], short := s.short ++ k.toList.map fun k => (S.cref k, sh)
      pinned := s.pinned ++ k.toList.map fun k => (ref, S.cref k) })
  | .start k t xs, s =>
    match s.keys[k]? with
    | some (some ck) => do
      let (l, o) ← S.blind ck t xs
      pure (([l], o.map Prod.fst),
        { s with sessions := s.sessions ++ [o.map fun o => ((S.cref ck, t, xs), o.2)] })
    | _ => pure (([], none), { s with sessions := s.sessions ++ [none] })
  | .finish j resp, s =>
    match s.sessions[j]? with
    | some (some (a, st)) => if lim ≤ s.rejected then pure (([], none), s) else do
      let ((l, out), st) ← S.finalize st resp
      pure (([l], out), { s with
        sessions := s.sessions.set j (some (a, st))
        accepted := s.accepted ++ out.toList.map fun y => ⟨a.1, a.2.1, a.2.2, y⟩
        rejected := s.rejected + if out.isSome then 0 else 1 })
    | _ => pure (([], none), s)

abbrev Env (M : Model Q R) (Leak : Type) := M.Adv (Cli (List Bytes)) (Cli.Ans Leak)

/-- The output of `A` against the clients. -/
noncomputable def withClients (lim : ℕ∞) (A : Env M Leak α) : PMF α :=
  M.run (Prod.fst <$> serve (S.clients lim) A {})

/-! ### Request privacy -/

/-- The references of the keys loaded so far. -/
abbrev Refs := List (Option Bytes)

def loadRef (l : Load) (s : Refs) : Env M Leak ((List Leak × Option Bytes) × Refs) :=
  (fun r => (r, s ++ [r.2])) <$> call (RG := Cli.Ans Leak) (.load l)

/-- The two sides of a challenge: keys with one reference, however loaded, and equal lengths. -/
def Fair (s : Refs) (k₀ k₁ : ℕ) (x₀ x₁ : List Bytes) : Prop :=
  (s.getD k₀ none).isSome ∧ s.getD k₀ none = s.getD k₁ none ∧ SameLengths x₀ x₁
instance (s k₀ k₁ x₀ x₁) : Decidable (Fair s k₀ k₁ x₀ x₁) := inferInstanceAs (Decidable (_ ∧ _))

/-- The left inputs, and the right key and inputs. -/
abbrev Sides := List Bytes × ℕ × List Bytes

/-- Each session runs on `x_b` under key `k_b`. Finalize shows its verdict and no output. Sessions
are numbered by the fair calls of `start`. -/
def leftRight (b : Bool) : ∀ q : Cli Sides, Refs → Env M Leak (q.Ans Leak × Refs)
  | .load l, s => loadRef l s
  | .start k₀ t (x₀, k₁, x₁), s => if ¬ Fair s k₀ k₁ x₀ x₁ then pure (([], none), s) else
      (·, s) <$> call (RG := Cli.Ans Leak) (.start (if b then k₁ else k₀) t (if b then x₁ else x₀))
  | .finish j r, s => (fun o => ((o.1, o.2.map fun _ => []), s)) <$>
      call (RG := Cli.Ans Leak) (.finish j r)

noncomputable def privAdv (A : M.Adv (Cli Sides) (Cli.Ans Leak) Bool) : ℝ≥0∞ :=
  adv (S.withClients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
    (S.withClients ⊤ (Prod.fst <$> wrap (leftRight true) A []))

/-! ### POPRIV2 -/

inductive Pop2
  | load (l : Load)
  | req (k₀ k₁ : ℕ) (tag : Bytes) (x₀ x₁ : List Bytes)
  /-- A response to the first or the second request of pair `j`. -/
  | fin (j : ℕ) (second : Bool) (resp : Bytes)

/-- `fin` returns the leakage, the verdict and, once both clients have accepted, the outputs. -/
abbrev Pop2.Ans (Leak : Type) : Pop2 → Type
  | .load _ => List Leak × Option Bytes
  | .req .. => (List Leak × Option Bytes) × (List Leak × Option Bytes)
  | .fin .. => List Leak × Bool × Option (List Bytes × List Bytes)

def Pop2.wLoad : Pop2 → ℕ | .load _ => 1 | _ => 0
def Pop2.wReq : Pop2 → ℕ | .req .. => 1 | _ => 0
def Pop2.wFin : Pop2 → ℕ | .fin .. => 1 | _ => 0

/-- The first request is that of `x_b`. Pairs are numbered by the fair calls of `req`. The state
holds the outputs accepted in each session. -/
def pairs (b : Bool) : ∀ q : Pop2, Refs × (ℕ → Option (List Bytes)) →
    Env M Leak (Pop2.Ans Leak q × (Refs × (ℕ → Option (List Bytes))))
  | .load l, s => (fun o => (o.1, o.2, s.2)) <$> loadRef l s.1
  | .req k₀ k₁ t x₀ x₁, s =>
    if ¬ Fair s.1 k₀ k₁ x₀ x₁ then pure ((([], none), ([], none)), s) else do
    let r ← call (RG := Cli.Ans Leak) (.start (if b then k₁ else k₀) t (if b then x₁ else x₀))
    let r' ← call (RG := Cli.Ans Leak) (.start (if b then k₀ else k₁) t (if b then x₀ else x₁))
    pure ((r, r'), s)
  | .fin j second r, s => do
    let o ← call (RG := Cli.Ans Leak) (.finish (2 * j + second.toNat) r)
    let y := if o.2.isSome then Function.update s.2 (2 * j + second.toNat) o.2 else s.2
    pure ((o.1, o.2.isSome, inOrder b (y (2 * j)) (y (2 * j + 1))), s.1, y)

noncomputable def popriv2Adv (lim : ℕ∞) (A : M.Adv Pop2 (Pop2.Ans Leak) Bool) : ℝ≥0∞ :=
  adv (S.withClients lim (Prod.fst <$> wrap (pairs false) A ([], fun _ => none)))
    (S.withClients lim (Prod.fst <$> wrap (pairs true) A ([], fun _ => none)))

/-! ### Verifiability -/

/-- The outputs are the values of the function of the first key validated under the reference. -/
def agrees (valid : List (Bytes × Bytes)) (a : Accepted) : Comp Q R Bool :=
  match valid.lookup a.ref with
  | some pk => if a.outputs.length ≠ a.inputs.length then pure false else
    every ((a.inputs.zip a.outputs).map fun io => (decide <| · = some io.2) <$> S.fn pk a.ref a.tag io.1)
  | none => pure false

/-- The probability that some accepted output is not the one that its reference defines. -/
noncomputable def verifAdv (lim : ℕ∞) (A : Env M Leak α) : ℝ≥0∞ :=
  M.run (do
    let (_, s) ← serve (S.clients lim) A {}
    hon (every (s.accepted.map (S.agrees s.valid)))) false

/-- Uniqueness (POUNIQ): the probability that clients accept two outputs for one reference, tag and
input. -/
noncomputable def uniqAdv (lim : ℕ∞) (A : Env M Leak α) : ℝ≥0∞ :=
  Pr (M.run (serve (S.clients lim) A {})) fun o => ∃ a ∈ o.2.accepted, ∃ b ∈ o.2.accepted,
    a.ref = b.ref ∧ a.tag = b.tag ∧ ∃ x y y', (x, y) ∈ a.inputs.zip a.outputs ∧
      (x, y') ∈ b.inputs.zip b.outputs ∧ y ≠ y'

/-! ### Key soundness and binding -/

/-- The probability that an accepted key has another reference than the client asked for, that a
validated key is not `good`, that two validated keys share a reference, or that a short key is not
the short form of the key validated under its reference. -/
noncomputable def keyAdv (good : (pk ref : Bytes) → Comp Q R Bool) (A : Env M Leak α) : ℝ≥0∞ :=
  M.run (do
    let (_, s) ← serve (S.clients ⊤) A {}
    hon (every (s.pinned.map (fun v => pure (v.1 == v.2)) ++ s.valid.map (fun v => (· && s.valid.lookup v.1 == some v.2) <$> good v.2 v.1) ++
      s.short.map fun v => (s.valid.lookup v.1).elim (pure false) fun pk =>
        (· == some v.2) <$> S.shorten pk))) false

/-! ### Simulation -/

/-- A simulator for clients. It sees the key, the tag, the input lengths and the response, and it
does not program the hash oracle. For an accepted response it names, for each output, a deviation
of the server. -/
structure ClientSim where
  (St Dev : Type)
  start : S.CK → Bytes → List ℕ → Comp Q R (Leak × Option (Bytes × St))
  finish : St → Bytes → Comp Q R ((Leak × Option (List Dev)) × St)
  /-- No deviation. -/
  one : Dev
  /-- The function that a key and a deviation define. -/
  fn : S.CK → Dev → (tag input : Bytes) → Comp Q R (Option Bytes)

/-- The scheme with simulated clients. The inputs are used only for the outputs, after the
verdict; a value that is not defined shows as the empty string. If `exact`, deviations are
ignored. -/
def simulated (X : S.ClientSim) (exact : Bool) : Scheme Q R Leak :=
  { S with
    St := (S.CK × Bytes × List Bytes) × X.St
    blind := fun ck t xs => Prod.map id (Option.map fun o => (o.1, (ck, t, xs), o.2)) <$>
      X.start ck t (xs.map List.length)
    finalize := fun (a, st) resp => do
      let ((l, d), st) ← X.finish st resp
      let some d := d | pure ((l, none), a, st)
      let out ← (a.2.2.zip d).mapM fun xd =>
        (·.getD []) <$> X.fn a.1 (if exact then X.one else xd.2) a.2.1 xd.1
      pure ((l, some out), a, st) }

/-- Under `H`, `X.fn` is a function, and without deviation it is the function of the key. -/
structure ClientSim.Names {S : Scheme Q R Leak} (X : S.ClientSim) (H : ∀ q, R q) : Prop where
  det : ∀ ck d t x, ∃ y, (X.fn ck d t x).eval H = PMF.pure y
  full : ∀ pk r l ck, (l, some ck) ∈ ((S.validate pk r).eval H).support →
    ∀ t x, (X.fn ck X.one t x).eval H = (S.fn pk (S.cref ck) t x).eval H

/-- The same for a key loaded from the short form of a validated key. -/
def ClientSim.NamesShort {S : Scheme Q R Leak} (X : S.ClientSim) (H : ∀ q, R q) : Prop :=
  ∀ pk r l ck sh l' ck', (l, some ck) ∈ ((S.validate pk r).eval H).support →
    some sh ∈ ((S.shorten pk).eval H).support →
    (l', some ck') ∈ ((S.stored sh (S.cref ck)).eval H).support →
    ∀ t x, (X.fn ck' X.one t x).eval H = (S.fn pk (S.cref ck) t x).eval H

noncomputable def simAdv (X : S.ClientSim) (exact : Bool) (lim : ℕ∞) (A : Env M Leak Bool) : ℝ≥0∞ :=
  adv (S.withClients lim A) ((S.simulated X exact).withClients lim A)

end Scheme
end Sylvanite.Final

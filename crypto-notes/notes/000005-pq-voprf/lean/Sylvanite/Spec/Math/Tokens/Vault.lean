import Meta.Num
import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Math.Tokens.Machine
/-!
The secrets of the token clients behind an interface of handles. A handle names a nonce and, once its session has
succeeded, the authenticator. The vault runs over the oracles of the left-or-right game, and `toVerif` is the
adversary against verifiability built from it.
-/
open ENNReal
namespace Sylvanite.Tok.Vault
open Final Final.Model Final.Scheme Client

def zero : Bytes := List.replicate 32 0

noncomputable def law : PMF Bytes := (PMF.uniformOfFintype (Fin 32 → Byte)).map List.ofFn

/-- A fresh nonce for each `true`, and `zero` for each `false`. -/
noncomputable def draw : List Bool → PMF (List Bytes)
  | [] => PMF.pure []
  | b :: l => (if b then law else PMF.pure zero).bind fun a => (draw l).map (a :: ·)

def inpBytes (x : Inp ℕ) (ν : Bytes) : Bytes := be 2 x.kind ++ ν ++ x.digest ++ x.keyId

/-- Zeros of the length of the input. -/
def dummy (x : Inp ℕ) : Bytes := List.replicate (inpBytes x zero).length 0

inductive VQ
  /-- A public key with its proof, or a short one. -/
  | load (full : Bool) (data ref : Bytes)
  | alloc (m : ℕ)
  | start (k : ℕ) (tag : Bytes) (xs : List (Inp ℕ))
  | finish (j : ℕ) (resp : Bytes)
  | reveal (i : ℕ)
  | pair (i i' : ℕ)

/-- `finish` gives the number of outputs; `reveal` gives nonce and authenticator. -/
abbrev VQ.Ans (Leak : Type) : VQ → Type
  | .load .. => List Leak × Option Bytes
  | .alloc _ => Unit
  | .start .. => List Leak × Option Bytes
  | .finish .. => List Leak × Option ℕ
  | .reveal _ => Option (Bytes × Bytes)
  | .pair .. => Option ((Bytes × Bytes) × (Bytes × Bytes))

structure Rec where
  (ref tag : Bytes)
  inp : Inp ℕ
  out : Bytes

structure Sess where
  (ref tag : Bytes)
  xs : List (Inp ℕ)
  alive : Bool

structure V where
  ν : List Bytes := []
  /-- For each handle, whether it is still hidden. -/
  live : List Bool := []
  refs : List (Option Bytes) := []
  valid : List (Bytes × Bytes) := []
  sess : List Sess := []
  recs : ℕ → Option Rec := fun _ => none
  rej : ℕ := 0

def V.real (v : V) (x : Inp ℕ) : Bytes := inpBytes x (v.ν.getD x.nonce zero)

def V.note (v : V) (s : Sess) (ys : List Bytes) : ℕ → Option Rec := fun h =>
  match (s.xs.zip ys).find? (·.1.nonce = h) with
  | some p => some ⟨s.ref, s.tag, p.1, p.2⟩
  | none => v.recs h

def V.close (v : V) (i : ℕ) : V := { v with ν := v.ν.set i zero, live := v.live.set i false }

def V.hidden (v : V) (i : ℕ) : Option Rec := if v.live[i]? = some true then v.recs i else none

def Rec.Same (r r' : Rec) : Prop :=
  r.ref = r'.ref ∧ r.tag = r'.tag ∧ r.inp.kind = r'.inp.kind ∧ r.inp.digest = r'.inp.digest ∧
    r.inp.keyId = r'.inp.keyId
instance (r r' : Rec) : Decidable (r.Same r') := inferInstanceAs (Decidable (_ ∧ _))

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- The value of the function of the first key validated under the reference. -/
def ideal (valid : List (Bytes × Bytes)) (r : Rec) (ν : Bytes) : Comp Q R (Option Bytes) :=
  match valid.lookup r.ref with
  | some pk => S.fn pk r.ref r.tag (inpBytes r.inp ν)
  | none => pure none

section generic
variable {Q' : Type} {R' : Q' → Type} {τ : Type}
  (be : ∀ q : Cli Sides, τ → Comp Q' R' (q.Ans Leak × τ)) (hn : Comp Q R (Option Bytes) → Comp Q' R' (Option Bytes))

/-- The authenticator: as received, or by `ideal`. -/
def auth (useFn : Bool) (v : V) (r : Rec) (ν : Bytes) : Comp Q' R' (Bytes × Bytes) :=
  if useFn then (fun y => (ν, y.getD [])) <$> hn (ideal S v.valid r ν) else pure (ν, r.out)

/-- Finishes session `j` with the response: notes the outputs under the session's handles and counts a failed live
session. Once `gate` failures are counted, a live session gets no answer. -/
def finish (useFn : Bool) (gate : ℕ∞) (j : ℕ) (resp : Bytes) (v : V) (t : τ) :
    Comp Q' R' ((List Leak × Option ℕ) × V × τ) :=
  match v.sess[j]? with
  | none => pure (([], none), v, t)
  | some s => if s.alive ∧ gate ≤ v.rej then pure (([], none), v, t) else
    (fun o => let ys := if useFn then o.1.2.map fun _ => s.xs.map fun _ => [] else o.1.2
      ((o.1.1, if useFn then ys.map List.length else ys.bind fun l => if ∀ y ∈ l, y.length = num(digestBytes) then some l.length else none),
        { v with recs := ys.elim v.recs (v.note s), rej := v.rej + if s.alive ∧ ys.isNone then 1 else 0 }, o.2)) <$>
      be (.finish j resp) t

def load (full : Bool) (data ref : Bytes) (v : V) (t : τ) : Comp Q' R' ((List Leak × Option Bytes) × V × τ) :=
  (fun o => (o.1, { v with
    refs := v.refs ++ [o.1.2.map fun _ => ref]
    valid := v.valid ++ if full ∧ o.1.2.isSome then [(ref, data)] else [] }, o.2)) <$>
    be (.load (if full then .full data (some ref) else .short data ref)) t

def start (k : ℕ) (tag : Bytes) (xs : List (Inp ℕ)) (v : V) (t : τ) : Comp Q' R' ((List Leak × Option Bytes) × V × τ) :=
  match v.refs.getD k none with
  | some ref => if ∀ x ∈ xs, x.nonce < v.live.length then
      (fun o => (o.1, { v with sess := v.sess ++ [⟨ref, tag, xs, o.1.2.isSome⟩] }, o.2)) <$>
        be (.start k tag (xs.map v.real, k, xs.map dummy)) t
    else pure (([], none), v, t)
  | none => pure (([], none), v, t)

/-- The vault that draws each nonce when its handle is made. -/
noncomputable def eager (useFn : Bool) (gate : ℕ∞) (b : Bool) :
    ∀ q : VQ, V × τ → Comp Q' R' (q.Ans Leak × V × τ)
  | .load full data ref, (v, t) => load be full data ref v t
  | .alloc m, (v, t) => (fun l => ((), { v with ν := v.ν ++ l, live := v.live ++ List.replicate m true }, t)) <$>
      Comp.coin (draw (List.replicate m true))
  | .start k tag xs, (v, t) => start be k tag xs v t
  | .finish j resp, (v, t) => finish be useFn gate j resp v t
  | .reveal i, (v, t) =>
    match v.hidden i with
    | some r => (fun o => (some o, v.close i, t)) <$> auth S hn useFn v r (v.ν.getD i zero)
    | none => pure (none, v, t)
  | .pair i i', (v, t) =>
    match v.hidden i, v.hidden i' with
    | some r, some r' => if i ≠ i' ∧ r.Same r' then do
        let o ← auth S hn useFn v (if b then r' else r) (v.ν.getD (if b then i' else i) zero)
        let o' ← auth S hn useFn v (if b then r else r') (v.ν.getD (if b then i else i') zero)
        pure (some (o, o'), (v.close i).close i', t)
      else pure (none, v, t)
    | _, _ => pure (none, v, t)
end generic

/-- The vault over the oracles of the left-or-right game. -/
noncomputable def vault (useFn : Bool) (gate : ℕ∞) (b : Bool) :
    ∀ q : VQ, V × Unit → M.Adv (Cli Sides) (Cli.Ans Leak) (q.Ans Leak × V × Unit) :=
  eager S (fun q u => (·, u) <$> call q) (fun c => alone (hon c)) useFn gate b

def leftH : ∀ q : Cli Sides, Unit → Env M Leak (q.Ans Leak × Unit)
  | .load l, u => (·, u) <$> call (RG := Cli.Ans Leak) (.load l)
  | .start k t x, u => (·, u) <$> call (RG := Cli.Ans Leak) (.start k t x.1)
  | .finish j r, u => (·, u) <$> call (RG := Cli.Ans Leak) (.finish j r)

abbrev VAdv (M : Model Q R) (Leak : Type) := M.Adv VQ (VQ.Ans Leak)

/-- The adversary against verifiability: the vault with the real outputs. -/
noncomputable def toVerif (b : Bool) (A : VAdv M Leak Bool) : Env M Leak Bool :=
  Prod.fst <$> wrap leftH (Prod.fst <$> wrap (vault S false ⊤ b) A ({}, ())) ()

end Sylvanite.Tok.Vault

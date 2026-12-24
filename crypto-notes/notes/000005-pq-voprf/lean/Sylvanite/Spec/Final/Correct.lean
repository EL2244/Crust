import Sylvanite.Spec.Final.Client
/-! Liveness and correctness: honest parties return, and the client's outputs are the server's. -/
namespace Sylvanite.Final
namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak)

/-- A session, then Evaluate at each input. `true` means that every call returned a value and that
the outputs of Finalize are those of Evaluate. -/
def checked (sk : S.SK) (pk tag : Bytes) (xs : List Bytes) : Comp Q R Bool := do
  let some ys := (← S.session sk pk tag xs).2.2.2 | pure false
  let vs ← xs.mapM fun x => Prod.snd <$> S.evaluate sk tag x
  pure (decide (vs = ys.map some))

open Classical in
/-- KeyGen on a fresh seed, then a checked session on the choice of `A`, which is given the seed and
the public key. `false` means that KeyGen failed, or that the choice was `ok` and the check failed. -/
noncomputable def honest (ok : Bytes → List Bytes → Prop)
    (A : (seed pk : Bytes) → Comp Q R (Bytes × List Bytes)) : Comp Q R Bool := do
  let seed ← Comp.coin S.seed
  let some (sk, pk) := (← S.keyGen seed).2 | pure false
  let (tag, xs) ← A seed pk
  if ok tag xs then S.checked sk pk tag xs else pure true

open Classical in
/-- A key is loaded, with its proof or in short form, and Blind runs under it, all on the choice of
`A`. `false` means that the key loaded, the choice was `ok` and Blind returned an error. -/
noncomputable def blinds (ok : Bytes → List Bytes → Prop) (A : Comp Q R (Load × Bytes × List Bytes)) :
    Comp Q R Bool := do
  let (l, tag, xs) ← A
  let k ← match l with
    | .full pk ref => S.validate pk ref
    | .short sh ref => S.stored sh ref
  let some ck := k.2 | pure true
  if ok tag xs then (·.2.isSome) <$> S.blind ck tag xs else pure true

end Scheme

/-- The lengths that SPEC 9.3 and 9.4 allow, for `n` inputs per request. -/
def Allowed (n : ℕ) (tagged : Bool) (tag : Bytes) (xs : List Bytes) : Prop :=
  tag.length < 65535 ∧ (tagged = false → tag = []) ∧ xs.length = n ∧ ∀ x ∈ xs, x.length < 65535

end Sylvanite.Final

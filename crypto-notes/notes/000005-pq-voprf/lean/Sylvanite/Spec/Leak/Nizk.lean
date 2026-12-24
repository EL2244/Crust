import Sylvanite.Spec.Instance
/-!
What the samplers and the provers declassify (SPEC 10), in the order of the code. Each entry of
`Words` is the argument of one call of `sylvanite_ct::public_*`.
-/
namespace Sylvanite
open Classical

abbrev Words := List (List ℕ)

namespace Words
/-- A verdict. -/
noncomputable def bit (p : Prop) : Words := [[if p then 1 else 0]]
def digest (d : Digest) : Words := [List.ofFn fun i => (d i).toNat]
end Words

namespace Sampler
variable {α : Type}

/-- `tries`, with one entry per word: 1 if it is accepted. -/
def triesL (f : Word → Option α) : ℕ → Sampler (Words × Option α)
  | 0 => pure ([], none)
  | t + 1 => word fun w => match f w with
    | some a => pure ([[1]], some a)
    | none => (triesL f t).bind fun r => pure ([0] :: r.1, r.2)

/-- `many`, with the entries of the calls that ran. -/
def manyL (p : Sampler (Words × Option α)) : ℕ → Sampler (Words × Option (List α))
  | 0 => pure ([], some [])
  | n + 1 => p.bind fun
    | (l, none) => pure (l, none)
    | (l, some a) => (manyL p n).bind fun r => pure (l ++ r.1, r.2.map (a :: ·))

def uniformL (q bits : ℕ) : Sampler (Words × Option ℕ) :=
  triesL (fun w => if low bits w < q then some (low bits w) else none) cap

/-- Which words `Unif(s, n)` rejects. -/
def rejects (q bits n : ℕ) (s : ℕ → Word) : Words := ((manyL (uniformL q bits) n).run s).1.1

/-- The values that `fresh` tries. -/
def freshL (logN : ℕ) (v : List ℕ) : ℕ → Sampler (Words × Option ℕ)
  | 0 => pure ([], none)
  | t + 1 => word fun w => if low logN w ∈ v then
      (freshL logN v t).bind fun r => pure ([low logN w] :: r.1, r.2)
    else pure ([[low logN w]], some (low logN w))

/-- The values that `positionsFrom` tries. -/
def positionsL (logN : ℕ) : ℕ → List ℕ → Sampler Words
  | 0, _ => pure []
  | l + 1, v => (freshL logN v cap).bind fun
    | (s, none) => pure s
    | (s, some c) => (positionsL logN l (v.orderedInsert (· ≤ ·) c)).bind fun r => pure (s ++ r)

end Sampler

namespace Nizk

/-- `Query` on a stream that passes the grinding test: the verdict and the values tried. -/
def Raw.tried {B : ℕ} (logN l : ℕ) (x : Raw B) : Words :=
  [1] :: ((Sampler.positionsL logN l []).run fun n => x.stream 0 (n + 1)).1

/-- The words of a `Bin_1` matrix. -/
def Raw.binWords {B : ℕ} (J c : ℕ) (x : Raw B) (sid : Fin 2) : Words :=
  [(List.range (J / 4 * (c / 8))).map fun n => (x.stream sid n).toNat]

namespace Iop
variable {St Wit Coins Msg Part Leaf X : Type} {m : Type → Type*} [Monad m]
  (P : Iop St Wit Coins Msg Part Leaf X) (shown : St → List Msg → List X → Words)
  (tried : X → Words) (O : Oracle m St Msg Leaf Digest X)

/-- `rounds`. Each round that runs shows `shown`. -/
def roundsL (st : St) (w : Wit) (c : Coins) :
    ℕ → Digest → List Msg → List X → m (Words × Option (Digest × List Msg × List X))
  | 0, h, ms, xs => pure ([], some (h, ms, xs))
  | r + 1, h, ms, xs => do
    let x ← O.xof (.chal xs.length h)
    let mi := P.msg st w c (xs ++ [x])
    let l := shown st (ms ++ [mi]) (xs ++ [x])
    if P.ok st (ms ++ [mi]) (xs ++ [x]) then
      let h' ← O.hash (.absorb xs.length h mi)
      let o ← roundsL st w c r h' (ms ++ [mi]) (xs ++ [x])
      pure (l ++ o.1, o.2)
    else pure (l, none)

/-- `findNonce`, with the verdict on each nonce. -/
def findNonceL (h : Digest) : ℕ → ℕ → m (Words × Option (ℕ × X))
  | 0, _ => pure ([], none)
  | r + 1, s => do
    let x ← O.xof (.query h s)
    if P.grind x then pure ([[1]], some (s, x)) else
    let o ← findNonceL h r (s + 1)
    pure ([0] :: o.1, o.2)

/-- `prove`, with what it shows whether or not it restarts. -/
def proveL (st : St) (w : Wit) (c : Coins) : m (Words × Option (Proof Msg Part Digest)) := do
  let h₀ ← O.hash (.init st)
  let ds ← P.hashLeaves O (P.leaf st w c)
  let t ← Merkle.build (fun i a b => O.hash (.node i a b)) P.logN (fun x => ds.getD x default)
  let h₁ ← O.hash (.root h₀ (t 1))
  let o ← P.roundsL shown O st w c P.n h₁ [] []
  match o.2 with
  | none => pure (o.1, none)
  | some (h, ms, _) =>
    let g ← P.findNonceL O h P.maxNonce 0
    match g.2 with
    | none => pure (o.1 ++ g.1, none)
    | some (nonce, x) =>
      pure (o.1 ++ g.1 ++ tried x, (P.pos x).map fun S =>
        { rt := t 1, msgs := ms, nonce := nonce
          parts := S.map fun i => P.part (P.leaf st w c i)
          sibs := Merkle.siblings P.logN t S })

end Iop

variable {P : Params} {H : Hashes P}

/-- A round of the client proof: the rejected words of its challenge and whether `r_j` is 0 or 1;
in round 1 the two matrices, the verdict on `z₀` and, if that passes, the verdict on `z₁`. -/
noncomputable def ClientCfg.shown {K : Type} [Field K] [Algebra (ZMod P.q) K] (c : ClientCfg P K)
    (_ : ClSt H) (ms : List (TailA.Msg (ZMod P.q) K (c.k + c.l) c.η (c.J₀ + c.J₁)))
    (xs : List (Raw c.B)) : Words :=
  let x := xs.getLastD default
  let unif n := Sampler.rejects P.q c.bits n (x.stream 0)
  let z₀ := (c.proj₀ (H := H)).zok fun i => TailA.getZ ms (Fin.castAdd _ i)
  let z₁ := (c.proj₁ (H := H)).zok fun i => TailA.getZ ms (Fin.natAdd _ i)
  if xs.length = 1 then unif (c.η * (c.nr + c.e + c.e))
  else if xs.length = 2 then x.binWords c.J₀ (Client.n₀ P * P.N) 0 ++
    x.binWords c.J₁ (Client.n₁ P * P.N) 1 ++
    Words.bit z₀ ++ if z₀ then Words.bit z₁ else []
  else if xs.length = 3 then unif (c.e * (c.J₀ + c.J₁))
  else unif c.e ++ ((c.tail H).decr x).elim [] fun r => Words.bit (r = 0 ∨ r = 1)

/-- A round of the key proof. -/
noncomputable def KeyCfg.shown (k : KeyCfg P) (_ : PubKey H)
    (ms : List (TailB.Msg (ZMod P.q) (k.k + k.l) k.η (k.J + 0) k.ρ k.dq)) (xs : List (Raw k.B)) :
    Words :=
  let x := xs.getLastD default
  let unif n := Sampler.rejects P.q k.bits n (x.stream 0)
  if xs.length = 1 then unif (k.η * (k.nr + k.ρ * k.nb + k.ρ))
  else if xs.length = 2 then x.binWords k.J (KeyLayout.ne P * P.N) 0 ++
    Words.bit ((k.guard (St := PubKey H × P.MatA)).zok fun i => TailB.getZ ms (Fin.castAdd _ i))
  else unif (k.ρ * (k.J + 0 + k.nc))

end Nizk

/-- What the two provers show, and what the streams of their coins show. -/
structure Proofs.Shows {P : Params} {H : Hashes P} (N : Proofs P H) where
  proveCl : ClSt H → P.FullKey → P.ClWit → N.cl.Mask → N.CCl →
    Comp N.cl.Q N.cl.R (Words × Option N.cl.Proof)
  provePk : PubKey H → P.MatA → P.PkWit → N.pk.Mask → N.CPk →
    Comp N.pk.Q N.pk.R (Words × Option N.pk.Proof)
  coinsCl : (ℕ → Word) → Words
  coinsPk : (ℕ → Word) → Words

open Nizk in
noncomputable def shows {P : Params} (H : Hashes P) {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] (c : ClientCfg P K) (k : KeyCfg P) : (proofs H c k).Shows where
  proveCl st key w y r :=
    ((c.tail H).iop.comap (·, key)).proveL c.shown (Raw.tried c.logN c.l) romOracle st (c.tab w y) r
  provePk st A w y r :=
    ((k.tail H).iop.comap (·, A)).proveL k.shown (Raw.tried k.logD k.l) romOracle st (k.table w y) r
  coinsCl := Sampler.rejects P.q c.bits c.nCoins
  coinsPk := Sampler.rejects P.q k.bits k.nCoins

end Sylvanite

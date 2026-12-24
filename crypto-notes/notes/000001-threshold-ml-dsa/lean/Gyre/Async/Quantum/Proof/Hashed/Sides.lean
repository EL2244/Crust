import Gyre.Async.Proof.Signing.LuckGame
import Gyre.Async.Quantum.Proof.Hashed.Steps
/-! # Gyre with real digests: the simulator's run beside one run of the game

This module places the run of the simulator beside one run of the game with digests. In that game the digests are real
hash values and are not taken as ideal. The module states how the keys from the two runs relate. -/
open Gyre.Async.Coupling Common
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L}

structure Pairing (I : Idx L) where
  (S : Scene L) (dims : S.p.Dims) (f : Forgery) (ω ω' : Ω I) (Δ : Shift L) (g g' : In (V L) → Ans L)
  (τ : Place (V L) → V L)
namespace Pairing
variable (Z : Pairing I)
abbrev E : Coupling.Env L := ⟨Z.S.q, Z.S.u, Z.dims⟩
abbrev n : ℕ := Z.S.l.length
abbrev a : Foe L := script Z.f (Z.S.acts Z.n)
abbrev m : ℕ := (Z.S.acts Z.n).length
def moved : In (V L) → In (V L)
  | .leaf z d => .leaf ((Digests.mv Z.S.q Z.S.t).leaf z) d
  | .vec y e => .vec y ((Z.E.move Z.ω Z.Δ).entry y.1 y.2.1 y.2.2.1 y.2.2.2 e)
  | x => x
def step (y : Act ℕ (V L) × Way (V L)) (z : Rec L × Coupling.ISt) : Option (View L) × Rec L × Coupling.ISt :=
  let r := evalQ (plain Z.E Z.ω') ((none, z.1) : Option (View L) × Rec L)
    (answer Z.S.p Z.S.u Z.S.H Z.g Z.g' Z.τ Z.ω'.τ' Z.ω'.ς Z.ω'.π (.act y.1 y.2) z.1) z.2
  (r.1.1, r.1.2, r.2)
def at' (k : ℕ) : Rec L × Coupling.ISt := (Z.S.l.take k).foldl (fun z y => (Z.step y z).2) (rec0, ist0)
structure Ok : Prop where
  ok : Z.S.Ok
  hash : I.H = Z.S.H
  tabs : (∀ x ∈ I.S, Z.ω.τ x = Z.S.τN x) ∧ (∀ x ∈ I.M, Z.ω.υ x = Z.S.υN x) ∧ Z.ω.ς = Z.S.ς ∧ Z.ω.π = Z.S.π
  covers : Covers Z.E I Z.a ∧ CoversSim Z.E I Z.a
  luck : Z.S.cN.NoLuck (Z.S.N Z.S.last)
  linked : Linked Z.E Z.ω Z.ω' (realAt Z.E Z.ω Z.a Z.m).st (made Z.E Z.ω Z.a Z.m) Z.Δ
  open' : ∀ x, ¬ Veiled Z.S.p x → Z.g x = Z.S.h x
  veiled : ∀ x ∈ (Z.S.at' Z.n).2, Veiled Z.S.p x → Z.g' (Z.moved x) = Z.S.h x
  lies : Lies sidOf Z.τ
  keys : ∀ s b i l, Z.τ (.key s b i l) = Z.ω'.τ (.key s b i l)
  streams : ∀ s b i l key v, ¬ Z.S.p.pair s i l → Z.τ (.stream s b i l key v) = Z.ω'.τ (.stream s b i l key v)
end Pairing
variable (L)
def Follows : Prop := ∀ (I : Idx L) (Z : Pairing I), Z.Ok → (∀ k y, Z.S.l[k]? = some y → (Z.step y (Z.at' k)).1 =
    (reply Z.S.p Z.S.u Z.S.H Z.S.h Z.S.τ Z.S.ς Z.S.π (.act y.1 y.2) (Z.S.at' k).1).1) ∧
  (Z.at' Z.n).2 = (simAt Z.E Z.ω' Z.a Z.m).st.2
def Fixed : Prop := ∀ (I : Idx L) (Z Z' : Pairing I), Z.Ok → Z'.Ok → Z.S.p = Z'.S.p → Z.S.u = Z'.S.u → Z.S.l = Z'.S.l →
  Z.g = Z'.g → Z.g' = Z'.g' → Z.τ = Z'.τ → Z.ω'.τ' = Z'.ω'.τ' → Z.ω'.ς = Z'.ω'.ς → Z.ω'.π = Z'.ω'.π → Z.ω'.2 = Z'.ω'.2 →
  Z.S.q = Z'.S.q ∧ Z.S.acts Z.n = Z'.S.acts Z'.n ∧ Z.S.υN = Z'.S.υN ∧ ∀ x, Luck.IsChain x → Z.S.τN x = Z'.S.τN x
/-- `Keyed` states a property of every scene `S` with `S.Ok` in which no lucky pass occurs at the last step
(`S.cN.NoLuck`). In such a scene, the keys that `keysIn` reads from the scene at `S.last` equal the keys that
`S.q.keysIn` derives from the counted headers. So the points of honest members give exactly the keys that those
headers bind. -/
def Keyed : Prop := ∀ S : Scene L, S.Ok → S.cN.NoLuck (S.N S.last) → keysIn S.p S.u S.c S.last = S.q.keysIn S.u S.cN (S.N S.last)
end Gyre.Async.Hashed

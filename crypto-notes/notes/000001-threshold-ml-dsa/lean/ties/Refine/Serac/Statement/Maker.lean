import Refine.Serac.Statement.Keygen
/-! # Key generation in the sealed form

Section 10 of specs/serac.md. The steps between start and end are those of Statement/Keygen. -/
noncomputable section
namespace Refine.Serac.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open seed_engine (keys.Keys name.Salt)
open Refine.NunatakCores.Keygen (polys)
open Common (Bytes)

/-- The share is that of the plain form, but for k_j, which comes from the keys k, and for the digest that it keeps. -/
def IsSealed (g : keygen.Keygen) (k : keys.Keys) (d : Bytes) (x : Made) (sh : key.Share) : Prop :=
  ∃ plain, IsShare g d x plain ∧ sh = { plain with own := sh.own, keys := sh.keys } ∧
    bytes sh.own.val = (sealedOwn sh k).getD (bytes plain.own.val) ∧ bytes sh.keys.val = boundOf sh (Seal.delta k)

variable [X : serac.Ext]
/-- **The start.** On a list with FewKeys it refuses keys whose origin is a dealer or that do not serve the holders of the ML-KEM keys h, and a plain profile. Else it goes on as
the program and the sealed salt answer, on the digest that stands for kid. Plain keys give no salt. -/
def Begins : Prop := Words64 → ∀ p k h (fresh : Array U8 64#usize), Either k ∨ Valid k.terms ∧ k.«seal» = none ∧ k.tag.digest.val = [] → NunatakCores.FewKeys h →
  let call := keygen.Keygen.sealed p (k, h) fresh
  (¬ NunatakCores.OnRecord k none h ∨ p.sealed = false → call ⦃ r k' => r = .Err .Order ∧ k' = k ⦄) ∧
  ∀ l, NunatakCores.OnRecord k none h → p.sealed → program p k.terms = .ok l → call ⦃ r k' => match l with
    | .Err e => r = .Err e ∧ k' = k
    | .Ok l => ∃ kid x, bytes kid.val = standIn p k.terms ∧ name.Salt.sealed k kid kid fresh = .ok (x, k') ∧ match x, r with
      | .Ok s, .Ok a => a.1.shut ∧ Holds a.1 ⟨[], [], polys 5 [], polys 6 []⟩ ∧ a.1.profile = p ∧ a.1.me = k.me ∧ a.1.setup = k.«name» ∧
          bytes a.1.keys.val = Seal.delta k ∧ a.1.layout = l.1 ∧ bytes a.1.fresh.val = List.replicate 32 0 ∧ a.1.run = none ∧
          a.1.waiting = some (s, l.2) ∧ a.2.val = s.bytes.val
      | .Err e, .Err e' => e = e'
      | _, _ => False ⦄

/-- **The end** reads all bytes as finish does. It refuses a run of the plain form and other keys than those of the start (Order), and a
kid on the caller's list (Used). -/
def Ends : Prop := Words64 → ∀ g y k (held : Slice (Array U8 64#usize)) (b : Slice U8), Holds g y → Either k →
  let call := keygen.Keygen.finish_sealed g k held b
  (g.shut = false ∨ Seal.delta k ≠ bytes g.keys.val ∨ g.run = none → call ⦃ r => r = .Err .Order ⦄) ∧
  ∀ x a, g.shut → Seal.delta k = bytes g.keys.val → g.run = some x → pass (made g.profile g.me.val g.layout) x b = .ok (some a) →
    call ⦃ r => match a with
      | .error e => r = .Err e
      | .ok v => if digest "seed-engine/keyname" (bytes v.1.val) ∈ held.val.map (bytes ·.val) then r = .Err .Used
        else ∃ sh, r = .Ok sh ∧ IsSealed g k (bytes v.1.val) v.2 sh ⦄

end Refine.Serac.Keygen

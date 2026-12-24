import Rime.Model.Protocol
/-! # Rime: primitives that work at the values of one run

A signer with a cap on its passes gives up on some inputs, and ML-KEM fails to decapsulate some of its own ciphertexts.
So no premise on all inputs holds for them. The claims that use this file record the calls of a run with their answers,
and ask that the primitives work at the digests, coins and seeds in the record. -/
noncomputable section
namespace Rime.Recorded
open Classical Common
/-- Calls with their answers. -/
abbrev Record (Z : Type) (V : Z → Type) := List ((z : Z) × V z)
/-- The program that also returns its calls with their answers. -/
def noted {Z α : Type} {V : Z → Type} : Prog Z V α → Prog Z V (α × Record Z V)
  | .ret a => .ret (a, [])
  | .draw q k => .draw q fun b => noted (k b)
  | .ask z k => .ask z fun v => (fun o => (o.1, ⟨z, v⟩ :: o.2)) <$> noted (k v)
variable {G : Setting} {T : Signer G} (L : (z : Ora T) → z.Ans → Prop)
/-- The digest 0, or one that L holds for a round or a certification. -/
def Digest (m : Dig) : Prop := m = 0 ∨ (∃ V k j e, L (.h (.round V k j e)) m) ∨ ∃ gid j b, L (.h (.certify gid j b)) m
/-- The coins 0, or coins that L holds for a signature or an encapsulation. -/
def Coins (r : Key) : Prop := r = 0 ∨ (∃ σ V, L (.h (.draw σ V .sig)) r) ∨ ∃ σ V j ek, L (.h (.draw σ V (.m j ek))) r
/-- The seed 0, or one that L holds for a key of the KEM. -/
def KemSeed (d : Dig) : Prop := d = 0 ∨ ∃ σ V, L (.h (.draw σ V .kem)) d
/-- Under each identity key, in the two contexts of key generation, the signer returns on these digests and coins, and
under the keys of these seeds the KEM decapsulates the ciphertexts of these coins. Both may fail elsewhere. -/
structure WorksOn : Prop where
  signs : ∀ y c m r, c = "round" ∨ c = "certify" → Digest L m → Coins L r →
    (G.W.identity.sign (G.W.identity.gen y).2 (context c) m.bytes r).isSome
  opens : ∀ d r, KemSeed L d → Coins L r →
    G.W.kem.dec (G.W.kem.gen d).2 (G.W.kem.enc (G.W.kem.gen d).1 r).1 = (G.W.kem.enc (G.W.kem.gen d).1 r).2
/-- The primitives work at the values of a record. -/
def WorksAt (l : Record (Ora T) Ora.Ans) : Prop := WorksOn (T := T) fun z v => ⟨z, v⟩ ∈ l
end Rime.Recorded

import SpongeEnd.Kem
import Moulin.Wire
/-! The oracle of ML-KEM as an implicit argument, and the points that ML-KEM reads. -/
namespace Threshold.Moulin.Ora
open E2E
open Lang (Oracle)

structure KitR where
  O : Oracle
abbrev Kit := Inhabited KitR
def Kit.O [k : Kit] : Oracle := k.default.O
abbrev kit (O : Oracle) : Kit := ⟨⟨O⟩⟩
/-- First chunks of PRF and J. -/
def JPt (p : XQ) : Prop := p.1 = .shake256 ∧ p.2.2 = 0 ∧ IsBytes p.2.1 ∧ (p.2.1.length = 33 ∨ p.2.1.length = 1120)
/-- XOF, H and G, among further points of SHAKE128, and the second chunk of PRF. -/
def TPt (p : XQ) : Prop :=
  IsBytes p.2.1 ∧ (p.1 = .shake128 ∧ p.2.1.length < 1800 ∧ p.2.2 < 16 ∨ p.1 = .shake256 ∧ p.2.1.length = 33 ∧ p.2.2 = 1)
/-- O has the values of the oracle of ML-KEM there. -/
def Near [Kit] (O : Oracle) : Prop := ∀ p, JPt p ∨ TPt p → O p = Kit.O p
variable [Kit]
def encI (ek : Bytes) (m : Fin 32 → Fin 256) : Bytes × (Fin 32 → Fin 256) := Perm.encAt Kit.O ek m
def decK (dk c : Bytes) : Fin 32 → Fin 256 := key32 (Kem.Ora.decaps Kit.O dk c)
def keyGen (seed : Bytes) : Bytes × Bytes := Kem.Ora.keyGen Kit.O seed
end Threshold.Moulin.Ora

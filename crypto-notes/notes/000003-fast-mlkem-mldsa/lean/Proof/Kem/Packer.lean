import Proof.Kem.Claims
namespace PQ.Kem
open Lanes Spec.Kem

def packs (s d x : Nat) : Bool := Small.eval (packer s d 0) [2 ^ s * (x : Int) % 3329] == compress d (Fin.ofNat q x)

set_option maxHeartbeats 0 in
theorem pack_right : ∀ p ∈ [(0, 1), (1, 1), (4, 4), (5, 5), (10, 10), (11, 11)], ∀ x < 3329,
    Small.eval (packer p.1 p.2 0) [2 ^ p.1 * (x : Nat) % 3329] = compress p.2 (Fin.ofNat q x) := by
  have : ∀ p ∈ [(0, 1), (1, 1), (4, 4), (5, 5), (10, 10), (11, 11)], ∀ a < 53, ∀ b < 64, packs p.1 p.2 (64 * a + b) = true := by
    decide +kernel
  intro p hp x hx
  have := this p hp (x / 64) (by omega) (x % 64) (by omega)
  rw [Nat.div_add_mod] at this
  exact eq_of_beq this

end PQ.Kem

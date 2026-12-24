import OnProgram.Fast
import OnProgram.Val
import Routines.Proof.Arith
/-! Contracts of the products and of the loops in lanes. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

theorem mont.spec (p : Nat) (h : p < 4294967296 * 8380417) :
    mont.Does O [p] [] fun r _ => r < 16760834 ∧ r * 4294967296 % 8380417 = p % 8380417 := by
  vc_start; vc
  all_goals omega
theorem low_val (x : Nat) (h : x < 16760834) : ((x + 4294967296 - 8380417) % 4294967296 +
    (8380417 &&& (0 + 4294967296 - (x + 4294967296 - 8380417) % 4294967296 / 2 ^ 30) % 4294967296)) % 4294967296 = x % 8380417 := by
  by_cases c : x < 8380417
  · rw [show (x + 4294967296 - 8380417) % 4294967296 / 2 ^ 30 = 3 by omega,
      show 8380417 &&& (0 + 4294967296 - 3) % 4294967296 = 8380417 by decide]; omega
  · rw [show (x + 4294967296 - 8380417) % 4294967296 / 2 ^ 30 = 0 by omega,
      show 8380417 &&& (0 + 4294967296 - 0) % 4294967296 = 0 by decide]; omega
theorem lower.spec (a : Vec) (h : Bnd a 16760834) : lower.Does O [] [a] fun _ out => Is (out 0) a.size fun i => rd a i % 8380417 := by
  vc_start
  vc_for Fill a a₀ (fun i => rd a₀ i % 8380417) i
  · exact Fill.start
  · have e := inv.here
    vc
    exact inv.wr (by omega) (by rw [e]; exact low_val _ (h i))
  · vc; exact inv.is (by omega)
theorem fold.spec (a : Vec) (h : Bnd a (2 ^ 28)) : fold.Does O [] [a] fun _ out =>
    Bnd (out 0) 16760834 ∧ ∀ i, i < a.size → rd (out 0) i % 8380417 = rd a i % 8380417 := by
  vc_start
  vc_for Fill a a₀ (fun i => rd a₀ i % 8388608 + rd a₀ i / 8388608 * 8191) i
  · exact Fill.start
  · have e := inv.here
    have := h i
    vc
    exact inv.wr (by omega) (by show _ = _ + _; omega)
  · vc
    have k := inv.is sz_a
    exact ⟨k.bnd (by decide) fun i _ => by have := h i; omega, fun i hi => by rw [k.2 i hi]; show (_ + _) % _ = _; omega⟩
theorem plus.spec (a b : Vec) (h : a.size = b.size) (ha : Bnd a (2 ^ 31)) (hb : Bnd b (2 ^ 31)) :
    plus.Does O [] [a, b] fun _ out => Is (out 0) a.size fun i => rd a i + rd b i := by
  vc_start
  vc_for Fill a a₀ (fun i => rd a₀ i + rd b i) i
  · exact Fill.start
  · have e := inv.here
    have := ha i; have := hb i
    vc
    exact inv.wr (by omega) (by rw [e])
  · vc; exact (inv.cast (by omega)).is (by omega)
theorem minus.spec (a b : Vec) (h : a.size = b.size) (ha : Bnd a 8380417) (hb : Bnd b 8380417) :
    minus.Does O [] [a, b] fun _ out => Is (out 0) a.size fun i => rd a i + 8380417 - rd b i := by
  vc_start
  vc_for Fill a a₀ (fun i => rd a₀ i + 8380417 - rd b i) i
  · exact Fill.start
  · have e := inv.here
    have := ha i; have := hb i
    vc
    exact inv.wr (by omega) (by rw [e])
  · vc; exact (inv.cast (by omega)).is (by omega)
theorem turn.spec (a : Vec) (x : Nat) (ha : Bnd a 8380417) (hx : x < 8380417) :
    turn.Does O [x] [a] fun _ out => Is (out 0) a.size fun i => x + 8380417 - rd a i := by
  vc_start
  vc_for Fill a a₀ (fun i => x + 8380417 - rd a₀ i) i
  · exact Fill.start
  · have e := inv.here
    have := ha i
    vc
    exact inv.wr (by omega) (by rw [e])
  · vc; exact inv.is (by omega)
theorem is_mod {a b : Vec} {n : Nat} {f : Nat → Nat} (h : Is a n f) (k : Is b a.size fun i => rd a i % 8380417) :
    Is b n fun i => f i % 8380417 := ⟨k.1.trans h.1, fun i hi => (k.2 i (h.1 ▸ hi)).trans (congrArg (· % 8380417) (h.2 i hi))⟩
theorem fadd.spec (a b : Vec) (h : a.size = b.size) (ha : Bnd a 8380417) (hb : Bnd b 8380417) :
    fadd.Does O [] [a, b] fun _ out => Is (out 0) a.size fun i => (rd a i + rd b i) % 8380417 := by
  vc_start
  vc_call plus.spec O _ _ h (ha.mono (by decide)) (hb.mono (by decide))
  vc_call lower.spec O _ (h_plus.bnd (by decide) fun i _ => by have := ha i; have := hb i; omega)
  vc
  exact is_mod h_plus h_lower
theorem ffrom.spec (a : Vec) (x : Nat) (ha : Bnd a 8380417) (hx : x < 8380417) :
    ffrom.Does O [x] [a] fun _ out => Is (out 0) a.size fun i => (x + 8380417 - rd a i) % 8380417 := by
  vc_start
  vc_call turn.spec O _ _ ha hx
  vc_call lower.spec O _ (h_turn.bnd (by decide) fun i _ => by omega)
  vc
  exact is_mod h_turn h_lower
end MlDsa.PCode

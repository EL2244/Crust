import MoulinHelped.Adaptive.Counted.Proof.PlanTop
import MoulinHelped.Adaptive.Counted.Proof.LowerEnd
import MoulinHelped.Adaptive.Counted.Proof.LowerLend
import MoulinHelped.Counted.Proof.Forgery.AnsDefs
/-! # The layers below the simulator, and what the library lends -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 2100
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open MoulinHelped.Counted (Below.Every ev_lent size_two size_list)
variable {G : Setup} (k : Kit G)

theorem each_of {s claim} (h : Below.Every G.caps s claim) : Each k true s claim :=
  h.imp fun _ h => ⟨h.1, fun E β π L δ g => have := L.caps; have := g rfl
    have : MoulinHelped.Counted.Programs.Box.Bounded G.caps :=
      ⟨by change G.maxKeys ≤ _; omega, rfl, by change 8 * G.maxBatches ≤ _; omega, by change G.maxAttempts ≤ _; omega⟩
    h.2 E β π δ L.large.1 L.large.2.1⟩
open MoulinHelped.Counted.Below in
theorem lower : Lower k := ⟨fun r hr => each_of k (oneCert G.caps r hr), each_of k (coreCert G.caps), each_of k (coreOfCert G.caps),
  each_of k (handCert G.caps), each_of k (findCert G.caps), MoulinHelped.Counted.Forgery.Route.oraCode,
  fun E β π L _ _ g ζ hg f h => ora_routes L.mat hg (by have := L.large; simp only [MoulinHelped.Counted.Programs.Lin.at] at h; omega),
  Sized.out.trans (by decide +kernel)⟩
theorem lent : Lent := by
  intro G D S x pre y ⟨fit, cut, smp, c, home, thr, _⟩ E
  have ok : G.Ok := by
    have : Bad.of (G := G) ∅ = Bad.none := congrArg Bad.mk (by simp)
    exact this ▸ fit
  have num {n b : ℕ} (h : n < 2 ^ b) := MoulinHelped.Counted.size_num h
  have seat (j : Party G) : (code j).size ≤ 257 := num (n := j.val) (by have := j.isLt; omega)
  refine ⟨@Lends.mk _ _ _ _ _ ⟨fun _ => ⟨rfl, rfl⟩⟩ ⟨fun _ => ⟨rfl, rfl⟩⟩ ⟨ok, trivial⟩ (by simp only [price, MoulinHelped.Counted.bits]; omega) (by omega)
      (fun _ => ⟨rfl, by change 7680 * 25 ≤ _; norm_num⟩) (fun j => ?_) (fun ρ e => ?_) (fun ρ e => ?_) home,
    MoulinHelped.Counted.Below.gauss_of smp (fun _ => ⟨rfl, by change y.γ + 2 ≤ _; unfold price; omega⟩) cut,
    let T := MoulinHelped.Counted.Forgery.tolls (E := E) (y := y); ⟨T.bits, T.mat, T.hash⟩⟩
  · refine ev_lent (f := fun j : Party G => (G.committee j, G.point j, ())) rfl ?_ ⟨rfl, ?_⟩
    · have := seat j
      change y.σ + (code j).size + 1 ≤ _; simp only [price, MoulinHelped.Counted.bits]; omega
    · have := num (home j); have := num (n := G.point j) (b := 8) (by have := (ok.1 j).2; omega)
      have : (code ()).size ≤ 2 := by decide
      simp only [size_two]; omega
  · refine ev_lent (f := fun ρ => (G.threshold ρ, G.params ρ, (G.members ρ).sort (· ≤ ·))) rfl ?_ ⟨rfl, ?_⟩
    · change y.σ + (code ρ).size + 1 ≤ _; unfold price; omega
    · have := num (thr ρ)
      have : (code (G.params ρ)).size ≤ 2 := by cases G.params ρ <;> decide
      have a := size_list (l := (G.members ρ).sort (· ≤ ·)) fun j _ => seat j
      have : #(G.members ρ) ≤ 128 := by
        simpa using card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => by simpa using ok.1 j) (ok.2 ρ).1.injOn
      rw [length_sort] at a
      simp only [size_two]; omega
  · refine ev_lent (f := fun ρ => G.f ρ % 256) rfl ?_ ⟨rfl, num (b := 8) (Nat.mod_lt _ (by decide))⟩
    change y.σ + (code ρ).size + 1 ≤ _; unfold price; omega
end MoulinHelped.Adaptive.Code

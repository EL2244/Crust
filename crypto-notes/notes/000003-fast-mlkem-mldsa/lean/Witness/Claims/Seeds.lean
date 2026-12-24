import Witness.Claims.Tells
import Proof.Twin.KemApi
import Proof.Twin.DsaSame
import Proof.Math.KemSample
import Witness.Claims.Determined
/-! # A key generation whose trace tells a bit of the seed does not satisfy the claims -/
namespace PQ.Tells
open Spec Spec.Keccak

/-- π in the first round, and then the identity on states of 25 lanes. -/
@[reducible] def rounds (π : State → State) (h : ∀ a, (π a).length = 25) : Perm :=
  ⟨fun a rc => if rc = 1 then π a else (a ++ zero).take 25, fun a rc => by split <;> simp [h, zero]⟩

/-- The claims cover every function on states in the place of Keccak-p[1600, 24]. -/
theorem permute_rounds (π h) (a : State) : @permute (rounds π h) a = π a := by
  simp [permute, roundConstants, Perm.round, List.take_left' (h a)]

/-- All hashes are zero. -/
@[reducible] def nought : Perm := rounds (fun _ => zero) fun _ => rfl

theorem sponge_zero [Perm] (h : ∀ a, permute a = zero) (rate suffix m) : sponge rate suffix m = fun _ => 0 := funext fun i => by
  have a : absorb rate (pad rate suffix m) = zero := by
    rw [absorb]; generalize (pad rate suffix m).length / rate = c
    cases c with
    | zero => rfl
    | succ c => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, absorbBlock, h]
  have r : ∀ n, Nat.repeat permute n zero = zero := fun n => by
    cases n with
    | zero => rfl
    | succ n => exact h _
  rw [sponge, squeeze, a, r, byte, zero, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

theorem sponge_nought (rate suffix m) : @sponge nought rate suffix m = fun _ => 0 := @sponge_zero nought (permute_rounds _ _) rate suffix m

def zeros (n : Nat) : Bytes := List.replicate n 0

/-- Two results, and a seed that is zero or has a bit set. -/
def seeded (a b n o : Nat) : List (Bytes × Bool) := [(zeros a, true), (zeros b, true), ((zeros n).set o 1, false)]

theorem seed_refuted {P api f o a b n} {μ : Meaning} (claim : Claimed P api) (t : Tells P f 2 o) (k : api nought f μ)
    (hg : μ.sig.params = [.output a, .output b, .input n]) (hn : 0 < n) (ho : o < n) (s : ∀ x, Succeeds μ [x])
    (seen : ∀ x y, μ.shows [x] = μ.shows [y]) : False :=
  refuted (b := seeded a b n n) (b' := seeded a b n o) claim t k k (by simp [hg, seeded, param, zeros]) rfl (by simp [seeded, param])
    ⟨rfl, rfl, fun x hx => by
      simp only [hg, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> rw [ite_eq_right] <;> unfold isFree <;> split <;> simp_all [Param.output, Param.input]⟩
    (s _) (s _) (by simp [Meaning.seen, Sig.inPublic, hg, Param.output, Param.input, inputs, seeded, seen _ (zeros n)]) rfl (by simp [seeded])
    (by simpa [seeded, zeros] using ho) (by simp [seeded]) (by simp [seeded, zeros, ho, Nat.ne_of_gt ho])

variable {P : NistP.Edge.Program} {t : String} {o : Nat}

theorem kem_keygen {K} : ∀ s ∈ [("512", Kem.p512), ("768", Kem.p768), ("1024", Kem.p1024)], o < 64 →
    Tells P ("fastpq_mlkem" ++ s.1 ++ "_" ++ "keygen" ++ "_" ++ t) 2 o → ¬Claimed P fun _ : Perm => Kem.api K t := by
  intro s hs ho tells claim
  refine seed_refuted (μ := @Kem.keygen nought s.2) claim tells ⟨s, hs, _, List.mem_cons_self .., rfl, rfl⟩ rfl (by decide) ho
    (fun x => ⟨⟨fun _ _ => (Math.Kem.accepted (fun _ => 0) 256).take 256, fun _ _ _ _ => ?_⟩, id, nofun⟩) fun x y => by simp only [Kem.keygen, Kem.seeds, Kem.G, sha3, sponge_nought]
  unfold Kem.SampleNTT shake128
  rw [sponge_nought]
  exact Math.Kem.sample_of (by decide +kernel)

theorem Claimed.back {K} (h : Claimed P fun _ : Perm => MlDsa.api K t) : ∃ K, Claimed P fun _ : Perm => Dsa.api K t :=
  let ⟨K', k⟩ := Twin.Dsa.keys_down K; ⟨K', h.imp fun _ h => ⟨h.1, h.2.matches (Twin.Dsa.matching k t).2⟩⟩

theorem dsa_keygen {K} : ∀ s ∈ [("44", Dsa.mldsa44), ("65", Dsa.mldsa65), ("87", Dsa.mldsa87)], o < 32 →
    Tells P ("fastpq_mldsa" ++ s.1 ++ "_" ++ "keygen" ++ "_" ++ t) 2 o → ¬Claimed P fun _ : Perm => MlDsa.api K t := by
  intro s hs ho tells claim
  obtain ⟨K, claim⟩ := claim.back
  refine seed_refuted (μ := @Dsa.keygen nought s.2) claim tells (.inr ⟨s, hs, _, List.mem_cons_self .., rfl, rfl⟩) rfl (by decide) ho
    (fun x => ⟨trivial, id, fun r l p _ z => ?_⟩) fun x y => by
      simp only [Dsa.keygen, Dsa.generating, Dsa.seeds, Dsa.H, shake256Take, shake256, sponge_nought]
  obtain ⟨a, b, c, rfl, -⟩ := lengths3 l
  refine p.elim (fun p => by cases p.1.symm.trans z) fun p => p.2.1 ⟨fun _ _ _ _ => ?_, fun _ _ => ?_⟩
  · unfold shake128; rw [sponge_nought]; decide +kernel
  · unfold shake256; rw [sponge_nought]
    exact (by decide +kernel : ∀ s ∈ [("44", Dsa.mldsa44), ("65", Dsa.mldsa65), ("87", Dsa.mldsa87)],
      256 ≤ (Math.Dsa.halves s.2.η (take (fun _ => 0) 544)).length) s hs

end PQ.Tells

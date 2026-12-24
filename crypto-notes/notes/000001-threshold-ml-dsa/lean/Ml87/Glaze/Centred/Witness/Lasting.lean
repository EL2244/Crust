import Ml87.Glaze.Centred.Statement.Runs
import Ml87.Glaze.Gyre.Links.Proof.ServiceBase
import Ml87.Glaze.Common.Tools.Steady
-- A copy of `Glaze.Centred.Witness.Lasting` at the constants of ML-DSA-87.
/-! # Primitives that never fail and do not let each signature pass

`Completes`, `SignsAfter` and two controls on key generation ask for primitives that never fail (`Sure`). ML-DSA-87 with a cap on its passes is no instance. The same keys and verifier are one with a signer that answers on the
nonce 0 at the cap, which shows the key, beside hashed Diffie–Hellman as the KEM, on whose security nothing is claimed. All calls in these games are classical. -/
noncomputable section
namespace Glaze.Game.Generated
open Common Common.Steady Function Gyre.Links

/-- Hashed Diffie–Hellman in the group of `g`, with exponents under `n + 1` and a function `K` of the ciphertext and the shared element. -/
def exchange {G : Type} [CommGroup G] (g : G) (n : ℕ) (K : G → G → Key) : Kem Empty Nil Key :=
  ⟨G, Fin (n + 1), G, (fun x => (g ^ x.val, x)) <$> sample (Common.unif (Fin (n + 1))),
    fun k => (fun y => (g ^ y.val, K (g ^ y.val) (k ^ y.val))) <$> sample (Common.unif (Fin (n + 1))), fun x c => pure (K c (c ^ x.val))⟩
/-- ML-DSA-87 on the functions `H` and `E` for the hash and ExpandA, whose signer answers on the nonce 0 after `L` refused passes, and this KEM. -/
def lasting (H : Bytes → Out) (E : Rho → Mat) (L : ℕ) {G : Type} [CommGroup G] (g : G) (n : ℕ) (K : G → G → Key) : Primitives where
  sig := steady (.plain H E) L
  kem := exchange g n K
  checks k m s := Steady.Passes H (.of k.1 k.2) m s
  opens x (c : G) := K c (c ^ x.val)
  verify_eq _ _ _ := rfl
  decaps_eq _ _ := rfl
/-- **The premise can be met by primitives that do not let each signature pass.** For all functions, caps and groups with an element of order 25 or more: these primitives never fail, give keys that differ, and refuse some
signature under each key and string, so `NeedsSignatures` does not speak of them. Their signatures are forged at most as often as those of ML-DSA-87, beside the chance that its signer gives up, which no claim bounds. With this
signer itself no primitives meet `Sure`. -/
def LastingMet : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat),
  (∀ L (G : Type) [CommGroup G] (g : G) n K, orderOf g = n + 1 → 24 ≤ n → let π := lasting H E L g n K
    Sure π ∧ (∀ N ≤ 25, 0 < apartRate π N) ∧ ∀ k m, ¬ π.checks k m tooLong) ∧
  Binds (.plain H E) ∧ ∀ L (π : Primitives), π.sig = capped (.plain H E) L → ¬ Sure π

theorem apart_pos (π : Primitives) (N : ℕ) (v : Fin N → π.sig.PK × π.sig.SK) (w : Fin N → π.kem.EK × π.kem.DK) (hv : ∀ i, v i ∈ (dist π.sig.keygen).support)
    (hw : ∀ i, w i ∈ (dist π.kem.keygen).support) (iv : Injective (v · |>.1)) (iw : Injective (w · |>.1)) : 0 < apartRate π N := by
  have all {α : Type} {p : Prog Empty Nil α} {v : Fin N → α} (h : ∀ i, v i ∈ (dist p).support) : v ∈ (dist (each N fun _ => p)).support := by
    rw [dist_each, PMF.mem_support_iff, each_apply]
    exact Finset.prod_ne_zero_iff.2 fun i _ => h i
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff, apart, Env.closed, Env.law_fixed]
  show True ∈ (dist _).support
  rw [dist_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨v, all hv, ?_⟩
  rw [dist_bind]
  exact (PMF.mem_support_bind_iff ..).2 ⟨w, all hw, (PMF.mem_support_pure_iff ..).2 (eq_true ⟨iv, iw⟩).symm⟩
theorem lastingMet : LastingMet := by
  intro H E
  have e (x : Bytes) : fixed (V := (World.plain H E).R) (fun _ => ()) ((World.plain H E).hash x) = .pure (H x) := rfl
  refine ⟨fun L G _ g n K o h => ⟨⟨fun k hk m s hs => ?_, ?_⟩, fun N hN => ?_, fun k m => tooLong_fails H _ m⟩, binds _, ?_⟩
  · rw [Env.closed, Env.law_fixed] at hk hs
    obtain ⟨σ, rfl, p⟩ := signs (W := .plain H E) e L k hk m s hs
    exact ⟨σ, rfl, p⟩
  · have c (x y : ℕ) : (g ^ y) ^ x = (g ^ x) ^ y := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [Primitives.failure, pr_closed]
    simp only [lasting, exchange]
    simp [dist_map, dist_bind, mean_map, mean_bind, ind, c]
  · obtain ⟨s, hs⟩ := PMF.support_nonempty Common.Stock.key
    let r (i : Fin N) : Rho := fun _ => i.castLE (by omega)
    refine apart_pos _ N (fun i => (((r i, E (r i)), shown false (image (E (r i)) s)), (r i, E (r i)), s))
      (fun i => (g ^ i.val, i.castLE (by omega))) (fun i => ?_) (fun i => ?_) (fun i j c => ?_) fun i j c => ?_
    · exact (PMF.mem_support_bind_iff ..).2 ⟨r i, PMF.mem_support_uniformOfFintype _,
        (PMF.mem_support_bind_iff ..).2 ⟨s, hs, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
    · exact (PMF.mem_support_bind_iff ..).2 ⟨i.castLE (by omega), PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
    · exact Fin.castLE_injective (show N ≤ 256 by omega) (congrFun (congrArg (·.1.1) c) 0)
    · exact Fin.ext (pow_injOn_Iio_orderOf (x := g) (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) c)
  · rintro L ⟨sig, kem, checks, opens, v, d⟩ rfl ⟨h, -⟩
    obtain ⟨k, hk⟩ := PMF.support_nonempty (dist (capped (.plain H E) L).keygen)
    have h := h k (by rw [Env.closed, Env.law_fixed]; exact hk) [] none
      (by rw [Env.closed, Env.law_fixed]; exact givesUp (W := .plain H E) e L k hk [])
    obtain ⟨_, n, -⟩ := h
    exact nomatch n

end Glaze.Game.Generated

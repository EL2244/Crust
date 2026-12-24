import Refine.Seed.Witness.PlayBatchEnd
import Refine.Seed.Witness.PlayBatchOdds

/-! # The game of the keys can be played to its end

In the game of Refine.Seed.Statement.BatchTop, with no party left out and all tails held, the adversary that delivers the
code's replies gets a final root of keys. The game has no call for the end of a batch with keys, so the event Out is the
state on which FalseRoot and the challenger's values rest. The bound has no term Forge, since the run forges nothing. -/

noncomputable section
namespace Refine.Seed.Witness.PlayBatch

open Aeneas Aeneas.Std varve Classical Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (share)

variable {st : setup.Setup} {G : BatchTop.Given st}

/-- A call of ML-DSA or ML-KEM in the run fails: a key for the phase, one of the 10n signatures, or a decapsulation. -/
def Fails (z : CDraws G) : Prop := ¬ (Keyed G (keysOf G z.2.1) ∧ (∀ k < 10, ∀ j ∈ committee st, (signWith G z.2.1
  (toSign z.1.2.2.1 z.2.2.1 z.2.2.2 [] (σ z.1 k) j (σ z.1 (k + 1)) ((goes z.1).postAt k j))).isSome) ∧ (goes z.1).Exact)

/-- The keys come out with a chance of at least 9/10, less the chance that a call fails and the terms on digests and
ciphertexts. The tenth is a loose bound on the chance that no view gets a key. -/
theorem keys_come (ok : Ok G) (hp : Passes G) (h0 : G.first = ∅) (h1 : committee st ⊆ G.holds) {δ : ℝ} (hδ : Scattered G δ) :
    Counted (deliverer G) (10 * st.n.val + 1) (10 * st.n.val) st.n.val ∧
    9 / 10 - share (Fails (G := G)) - st.n.val ^ 4 * δ - (rare st.n.val (10 * st.n.val + 1) (10 * st.n.val) st.n.val +
      twins st.n.val (10 * st.n.val + 1) (10 * st.n.val) δ) ≤ cPlay (deliverer G) Out := by
  have a := (share_or (D := fun z : CDraws G => ¬ Lucky z) (E := Fails) (E' := fun z => ¬ Distinct z.1 ∨
    ranks (st := st) (goes z.1).y = []) fun z h => by_contra fun c => by
      simp only [not_or, Fails, not_not] at c
      exact h ⟨c.1.1, c.1.2.1, c.1.2.2, c.2.1, c.2.2⟩).trans (add_le_add le_rfl (share_or fun _ => id))
  have b := distinct_odds ok hδ h0
  have c := key_odds ok h0
  have d := keys_out ok hp h0 h1 hδ
  exact ⟨counted ok.2.1.2.1, by linarith⟩

open Aeneas.Std.WP in
/-- The code's ML-KEM and ML-DSA, with lasting keys from lasting_pair and lasting_key, meet all premises of keys_come but
Scattered. -/
theorem passes_met (kem : varve_keys.Ext) (hk : @KemReturns kem.toExt) (hs : Streams) (ha : Apart) (big : 2 ^ 63 ≤ Usize.max)
    (hst : SetupOk st) (hkeys : keys st ≠ 0) (hl : Lengths st) (x : table.Table) (root)
    (hx : @table.Table.root (running kem).toExt x = .ok root) (sx : x.head.sid = st.sid) (tail) (ht : _root_.Seed.Phase.Low st.f.val tail) :
    ∃ H : Setup.Calls, @Setup.CallsAre (running kem).toExt H ∧ ∃ G : BatchTop.Given st, G.base.S = H.toSession ∧
      @Batch.CallsAre (running kem) G.base ∧ G.table = x ∧ G.tail = tail ∧
      (∀ s, ∀ y ∈ H.lastingPair s, ∃ v ∈ H.lastingKey y.2, G.lasting s = (y.1, v)) ∧
      Ok G ∧ Passes G ∧ G.first = ∅ ∧ committee st ⊆ G.holds := by
  obtain ⟨⟨H, hc, hL, hC, B, eB, hB, -⟩, -⟩ := bodies_meet kem hk hs ha
  letI X := (running kem).toExt
  obtain ⟨s0, r, e0, hr⟩ := (pair_some .MlDsa65).imp fun _ h => spec_imp_exists h
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 hr
  have hy0 : (a.1, Rust.nats a.2.val) ∈ H.lastingPair (key s0) := by rw [← post (hc.2.2.2.2.1 s0) e0]; rfl
  obtain ⟨v0, hv0, p0⟩ := hC.1 _ _ hy0
  obtain ⟨ext, he⟩ := BatchTop.Proof.ext_exists (running kem) B hB
  have pair : ∀ s, ∃ s', ∃ y ∈ H.lastingPair s', ∃ v ∈ H.lastingKey y.2, (∀ c m r, ∀ σ ∈ H.sign y.1 c m r,
      σ.length = 3309 ∧ H.verify v c m σ) ∧ (∀ y' ∈ H.lastingPair s, y' = y) ∧
      ((H.lastingPair s).bind fun y => (H.lastingKey y.2).map (y.1, ·)).getD (a.1, v0) = (y.1, v) := fun s => by
    rcases e : H.lastingPair s with _ | y
    · exact ⟨_, _, hy0, v0, hv0, p0, nofun, rfl⟩
    · obtain ⟨v, hv, p⟩ := hC.1 _ _ e
      exact ⟨s, y, e, v, hv, p, fun _ h => (Option.some.inj h).symm, by
        rw [Option.bind_some, show H.lastingKey y.2 = some v from hv]; rfl⟩
  refine ⟨H, hc, ⟨B, fun s => ((H.lastingPair s).bind fun y => (H.lastingKey y.2).map (y.1, ·)).getD (a.1, v0),
    fun _ _ _ => 0, ext, x, dig root, ∅, tail, committee st, st.f.val⟩, eB, hB, rfl, rfl, fun s y hy => ?_,
    ⟨big, hst, hkeys, hl, eB ▸ hL.1, eB ▸ hL.2.1, fun K hK => ⟨(he K hK).1, ?_, sx⟩, fun s => ?_, Finset.empty_subset _,
      Nat.zero_le _, le_rfl, ht⟩, ⟨fun s => ?_, ?_⟩, rfl, Finset.Subset.refl _⟩
  · obtain ⟨_, y', -, v, hv, -, e, w⟩ := pair s
    exact ⟨v, e y hy ▸ hv, e y hy ▸ w⟩
  · dsimp only
    rw [(he K hK).2, hx]
    exact (spec_ok _).2 rfl
  · obtain ⟨_, y, hy, v, hv, -, -, w⟩ := pair s
    dsimp only
    rw [w]
    exact ⟨hL.2.2.2 _ _ hy, (hL.2.2.1 _ _ hv).2⟩
  · obtain ⟨_, y, -, v, -, p, -, w⟩ := pair s
    dsimp only
    rw [w, eB]
    exact p
  · dsimp only
    rw [eB]
    exact hC.2

/-- For each setup in range with a keyed view that Lengths admits, stand-ins meet Premises and all premises of keys_come
at δ = 2^-256, and the keys come out with a chance of 4/5 at least. The stand-ins accept each signature and hash each
root to zeros. -/
theorem stand_in_keys (big : 2 ^ 63 ≤ Usize.max) (hst : SetupOk st) (hk : keys st ≠ 0) (hl : Lengths st) :
    ∃ X : varve_keys.Ext, @Premises X ∧ ∃ G : BatchTop.Given st, @Batch.CallsAre X G.base ∧ Ok G ∧ Passes G ∧ G.first = ∅ ∧
      committee st ⊆ G.holds ∧ Scattered G (1 / 2 ^ 256) ∧ 4 / 5 ≤ cPlay (deliverer G) Out := by
  obtain ⟨X, hX, G, hc, ok, h0, h1, hp, hδ, sure⟩ := stand_in big hst hk hl
  refine ⟨X, hX, G, hc, ok, hp, h0, h1, hδ, le_trans ?_ (keys_come ok hp h0 h1 hδ).2⟩
  have f : share (Fails (G := G)) ≤ 0 := (share_imp (E' := fun _ => False) fun z h =>
    h ⟨(sure z).1, fun _ _ _ _ => (sure z).2.2 _, (sure z).2.1⟩).trans (by simp [share])
  have n : (st.n.val : ℝ) ≤ 128 := by exact_mod_cast hst.2.1
  have a : (st.n.val : ℝ) ^ 4 * (1 / 2 ^ 256) ≤ 128 ^ 4 * (1 / 2 ^ 256) := by gcongr
  have b : rare st.n.val (10 * st.n.val + 1) (10 * st.n.val) st.n.val ≤
      ((128 + 2) * (10 * 128 + 1) + (200 * (128 + 2) ^ 2 + 50 * 128) * (10 * 128) + 5) ^ 2 / 2 ^ 384 := by
    unfold rare; push_cast; gcongr
  have c : twins st.n.val (10 * st.n.val + 1) (10 * st.n.val) (1 / 2 ^ 256) ≤
      ((10 * 128 + 1) + 128 ^ 2 * (10 * 128)) * 128 * (1 / 2 ^ 256) +
        ((10 * 128 + 1) + 128 * (10 * 128)) ^ 2 * 128 ^ 2 / 3329 ^ 36 := by
    unfold twins; push_cast; gcongr
  have a' := a.trans (show _ ≤ (1 : ℝ) / 100 by norm_num)
  have b' := b.trans (show _ ≤ (1 : ℝ) / 100 by
    rw [show (2 : ℝ) ^ 384 = 2 ^ 128 * 2 ^ 256 from pow_add (2 : ℝ) 128 256]; norm_num)
  have c' := c.trans (show _ ≤ (1 : ℝ) / 100 by norm_num)
  linarith only [f, a', b', c']

end Refine.Seed.Witness.PlayBatch

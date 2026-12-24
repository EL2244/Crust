import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import MoulinHelped.Witness.Runs.BatchNfRun
open MoulinMajority MoulinMajority.Check MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (lq lateAt lateGot lateView lateSpread batchQ batchQ_shape listSent spreadRest loadTail lq_zero_of_fly lq_succ_of_fly spreadRest_fly fitted_some servedLog)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (key : KeyInfo) (D₀ : Transcript G)
  (told : ℕ → Option (ℕ → Moulin.Fp))

theorem load_oneC (hS : ∃ j ∈ S, True) {A : ℕ → Vals}
    (hA : ∀ j ∈ t.parties, own j .key - own j .keyMask = curve t.f A (G.point j)) (j : Party G) :
    ∃ c k, fit G.point t.parties t.f (lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 0) j) = some c ∧
      (∀ i ∈ t.parties, lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 0) j i =
        codeword t.f (cut (2816, 0) (curve t.f A (G.point i))) (G.point j)) ∧
      lq g t S own (fun j => batchQ t key D₀ told j) 1 j = .send (Witness.listSent t j (2816, 0) c) k ∧
      ∀ r l, k r l = some <$> ((fitted t.parties t.f l >>= fun c' =>
        pure (cut (2816, 0) fun k => c' (k % (t.f + 1)) (k / (t.f + 1)),
          skip (ceilDiv 2816 (t.f + 1), ceilDiv 0 (t.f + 1)) (c' 0))) >>=
        loadTail t key (D₀.reply 4).word told) := by
  have hsh := fun i => batchQ_shape t key D₀ told i
  choose F K hFK hFs hFb hFk using hsh
  have h0 : ∀ i, lq g t S own (fun j => batchQ t key D₀ told j) 0 i = .send (F i) (K i) :=
    fun i => lq_zero_of_fly g _ _ _ _ (hFK i)
  obtain ⟨j₀, hj₀, -⟩ := hS
  have hspread : lateSpread S (lq g t S own (fun j => batchQ t key D₀ told j) 0) := ⟨j₀, hj₀, F j₀, K j₀, h0 j₀, hFs j₀⟩
  have hL : ∀ i ∈ t.parties, lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 0) j i =
      codeword t.f (cut (2816, 0) (curve t.f A (G.point i))) (G.point j) := by
    intro i hi
    simp only [lateGot, if_pos hspread, lateView, honest, formReply, decide_eq_true hspread, if_true, h0 i, hFb i]
    rw [hA i hi]
  have hLc : ∀ i ∈ t.parties, lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 0) j i =
      curve t.f (fun m => codeword t.f (cut (2816, 0) (A m)) (G.point j)) (G.point i) := by
    intro i hi; rw [hL i hi, symbols_curve]
  obtain ⟨c, hc⟩ := fit_of_curve hLc
  obtain ⟨k, hk, hk2⟩ := spreadRest_fly t j (2816, 0) c (loadTail t key (D₀.reply 4).word told)
  refine ⟨c, fun r l => some <$> k r l, hc, hL, ?_, fun r l => by show some <$> k r l = _; rw [hk2]⟩
  rw [lq_succ_of_fly g _ _ _ _ (h0 j), hFk j, fitted_some hc]
  show (servedLog g (some <$> (spreadRest t j (2816, 0) 0 c >>= loadTail t key (D₀.reply 4).word told))).2 = _
  rw [hk]; rfl

theorem load_twoC (hG : G.Ok) (ht : t.Ok) (hcard : t.f + 1 ≤ #t.parties) (hS : ∃ j ∈ S, True) {A : ℕ → Vals}
    (hA : ∀ j ∈ t.parties, own j .key - own j .keyMask = curve t.f A (G.point j)) (j : Party G) :
    lq g t S own (fun j => batchQ t key D₀ told j) 2 j ≠ .fail := by
  have hone := load_oneC g t S own key D₀ told hS hA
  choose c k hc hL h1 hk using hone
  have hinj : Set.InjOn G.point (t.parties : Set (Party G)) := (point_injOn hG t.committee).mono ht.1
  have hle : ∀ a ∈ t.parties, G.point a ≤ 128 := fun a _ => (point_le hG a).2
  have hnsp : ¬ lateSpread S (lq g t S own (fun j => batchQ t key D₀ told j) 1) := by
    rintro ⟨i, -, m, k', hm, hs⟩
    rw [h1 i] at hm; obtain ⟨rfl, -⟩ := PartySteps.send.inj hm; exact absurd hs (by simp [Witness.listSent])
  have hc0 : ∀ i, c i 0 = codeword t.f (cut (2816, 0) (A 0)) (G.point i) := fun i =>
    spread_own hinj hle (hc i) (K := t.parties) subset_rfl hcard (2816, 0) A (G.point i) (fun j' hj' => hL i j' hj')
  have hL2 : ∀ i ∈ t.parties, lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 1) j i =
      cat (ceilDiv 2816 (t.f + 1), ceilDiv 0 (t.f + 1))
        (codeword t.f (cut (2816, 0) (A 0)) (G.point i)) 0 := by
    intro i hi
    simp only [lateGot, if_neg hnsp, lateView, honest, formReply, decide_eq_false hnsp, h1 i, Witness.listSent]
    simp [hc0 i, hi]
  have hL2c : ∀ i ∈ t.parties, lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 1) j i =
      curve t.f (fun m => cat (ceilDiv 2816 (t.f + 1), ceilDiv 0 (t.f + 1))
        (groups t.f (cut (2816, 0) (A 0)) m) ((fun _ => (0 : Vals)) m)) (G.point i) := by
    intro i hi
    rw [hL2 i hi, ← cat_curve, ← symbols_eq, curve_zero_vals]
  obtain ⟨c₂, hc₂⟩ := fit_of_curve hL2c
  rw [lq_succ_of_fly g _ _ _ _ (h1 j), hk j, fitted_some hc₂]
  intro h
  cases h
end MoulinHelped.Fast.Witness

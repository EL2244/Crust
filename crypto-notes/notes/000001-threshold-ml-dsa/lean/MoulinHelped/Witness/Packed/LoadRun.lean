import MoulinHelped.Witness.Packed.LoadHalf
import MoulinHelped.Witness.Packed.LoadLine
import MoulinHelped.Witness.Packed.LoadPlan
open MoulinMajority MoulinMajority.Check MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {g : Oracles} {z : Play five} {key : KeyInfo} {T : Table five} {δ : Row → ℕ → Pair}

theorem ta_old (key : KeyInfo) : (ta key).parties = three := rfl
theorem ta_f (hhome : key.committee = 0) : (ta key).f = 1 := by
  show five.f key.committee = 1; rw [hhome]; rfl
theorem five_point_inj : Set.InjOn five.point (three : Set (Party five)) := fun i _ j _ h => by
  have : i.val + 1 = j.val + 1 := h
  exact Fin.ext (by omega)
theorem five_point_le (j : Party five) : five.point j ≤ 128 := by
  show j.val + 1 ≤ 128; have := j.2; simp [five] at this; omega

theorem loadOne (hk : KeyFive g five z key) {y₀ y z' : Play five} {x : Move five} (ha : AtLock g key z T δ y₀ y z' x) :
    ∃ A : ℕ → Vals, ∀ j ∈ three, ∃ c k, fit five.point three 1
      (lateGot (ta key) three (loadOwn z key T δ) (lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 0) j) = some c ∧
      (∀ i ∈ three, lateGot (ta key) three (loadOwn z key T δ)
        (lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 0) j i =
          codeword 1 (cut (2816, 0) (curve 1 A (five.point i))) (five.point j)) ∧
      lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 1 j = .send (Witness.listSent (ta key) j (2816, 0) c) k ∧
      ∀ r l, k r l = some <$> ((fitted (ta key).parties (ta key).f l >>= fun c' =>
        pure (cut (2816, 0) fun k => c' (k % ((ta key).f + 1)) (k / ((ta key).f + 1)),
          skip (ceilDiv 2816 ((ta key).f + 1), ceilDiv 0 ((ta key).f + 1)) (c' 0))) >>=
        loadTail (ta key) key ((loadD₀ z key T δ).reply 4).word (κK key z.1.runs.length T δ).revealed) := by
  have hhome : key.committee = 0 := hk.2.1
  obtain ⟨A, hA⟩ := keep_line hk ha
  refine ⟨A, fun j hj => ?_⟩
  have hsh := fun i => loadQ_fly (z := z) (key := key) (T := T) (δ := δ) i
  choose F K hFK hFs hFb hFk using hsh
  have h0 : ∀ i, lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 0 i = .send (F i) (K i) :=
    fun i => by rw [lq_zero, hFK]
  have hspread : lateSpread three (lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 0) :=
    ⟨j, hj, F j, K j, h0 j, hFs j⟩
  have hL : ∀ i ∈ three, lateGot (ta key) three (loadOwn z key T δ)
      (lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 0) j i =
      codeword 1 (cut (2816, 0) (curve 1 A (five.point i))) (five.point j) := by
    intro i hi
    simp only [lateGot, if_pos hspread, lateView, honest, formReply, decide_eq_true hspread, if_true, h0 i, hFb i]
    rw [hA i hi, ta_f hhome]
  have hLc : ∀ i ∈ three, lateGot (ta key) three (loadOwn z key T δ)
      (lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 0) j i =
      curve 1 (fun m => codeword 1 (cut (2816, 0) (A m)) (five.point j)) (five.point i) := by
    intro i hi; rw [hL i hi, symbols_curve]
  obtain ⟨c, hc⟩ := fit_of_curve hLc
  obtain ⟨k, hk', hk2⟩ := spreadRest_fly (ta key) j (2816, 0) c
    (loadTail (ta key) key ((loadD₀ z key T δ).reply 4).word (κK key z.1.runs.length T δ).revealed)
  refine ⟨c, fun r l => some <$> k r l, hc, hL, ?_, fun r l => by show some <$> k r l = _; rw [hk2]⟩
  rw [lq_succ_of_fly g _ _ _ _ (h0 j), hFk j, ta_f hhome, ta_old, fitted_some hc]
  show (servedLog g (some <$> (spreadRest (ta key) j (2816, 0) 0 c >>=
    loadTail (ta key) key ((loadD₀ z key T δ).reply 4).word (κK key z.1.runs.length T δ).revealed))).2 = _
  rw [hk']; rfl

theorem three_card : 1 + 1 ≤ #three := by decide

theorem loadPool (hk : KeyFive g five z key) {y₀ y z' : Play five} {x : Move five} (ha : AtLock g key z T δ y₀ y z' x)
    {j : Party five} (hj : j ∈ three) : ∃ d, lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 2 j =
      .done (some ⟨key, g (Ora.a key.rho), d, loadImage g z key T δ⟩) := by
  have hhome : key.committee = 0 := hk.2.1
  obtain ⟨A, hone⟩ := loadOne hk ha
  choose! c k hc hL h1 hk' using hone
  have hnsp : ¬ lateSpread three (lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 1) := by
    rintro ⟨i, hi, m, k'', hm, hs⟩
    rw [h1 i hi] at hm; obtain ⟨rfl, -⟩ := PartySteps.send.inj hm; exact absurd hs (by simp [Witness.listSent])
  have hc0 : ∀ i ∈ three, c i 0 = codeword 1 (cut (2816, 0) (A 0)) (five.point i) := fun i hi =>
    spread_own (x := five.point) (s := three) five_point_inj (fun a _ => five_point_le a) (hc i hi) (K := three) subset_rfl
      three_card (2816, 0) A (five.point i) (fun j' hj' => hL i hi j' hj')
  have hL2 : ∀ i ∈ three, lateGot (ta key) three (loadOwn z key T δ)
      (lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 1) j i =
      cat (ceilDiv 2816 2, ceilDiv 0 2)
        (codeword 1 (cut (2816, 0) (A 0)) (five.point i)) 0 := by
    intro i hi
    simp only [lateGot, if_neg hnsp, lateView, honest, formReply, decide_eq_false hnsp, h1 i hi, Witness.listSent]
    simp only [hc0 i hi, ta_f hhome]
    have hi' : i ∈ (ta key).parties := hi
    simp [hi']
  have hL2c : ∀ i ∈ three, lateGot (ta key) three (loadOwn z key T δ)
      (lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 1) j i =
      curve 1 (fun m => cat (ceilDiv 2816 2, ceilDiv 0 2)
        (groups 1 (cut (2816, 0) (A 0)) m) ((fun _ => (0 : Vals)) m)) (five.point i) := by
    intro i hi
    rw [hL2 i hi, ← cat_curve, ← symbols_eq, curve_zero_vals]
  obtain ⟨c₂, hc₂⟩ := fit_of_curve hL2c
  rw [lq_succ_of_fly g _ _ _ _ (h1 j hj), hk' j hj, ta_f hhome, ta_old, fitted_some hc₂]
  exact ⟨_, rfl⟩
end MoulinHelped.Packed.Wit

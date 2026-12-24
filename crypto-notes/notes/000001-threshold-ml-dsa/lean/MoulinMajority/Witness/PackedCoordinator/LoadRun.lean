import MoulinMajority.Witness.PackedCoordinator.LoadHalf
open MoulinMajority.Check MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {t : Task G} {key : KeyInfo} {L : ℕ} {T : Table G} {δ : Row → ℕ → Pair}
  {P : List (SessionId G × (Party G → OutputShares))} {s₀ : State G}

abbrev lqH (g : Oracles) (t : Task G) (key : KeyInfo) (L : ℕ) (T : Table G) (δ : Row → ℕ → Pair) (P : List (SessionId G × (Party G → OutputShares)))
    (s₀ : State G) (n : ℕ) : Party G → PostCommit G (Option ReadyBatch) :=
  lq g (ta t key) t.signers (ldOwn g t key L T δ P s₀) (ldQ' g t key L T δ) n

theorem lq_zeroH {j : Party G} (hj : j ∈ t.signers) : ∃ F k, lqH g t key L T δ P s₀ 0 j = .send F k ∧ F.spread = true ∧
    (∀ o, F.body o = { toCoordinator := cut (2816, 0) (o Output.key - o Output.keyMask), entry := (fun j' => if j' ∈ (ta t key).parties then codeword (ta t key).f (cut (2816, 0) (o Output.key - o Output.keyMask)) (G.point j') else 0) }) ∧
    ∀ r l, k r l = some <$> ((fitted (ta t key).parties (ta t key).f l >>= spreadRest (ta t key) j (2816, 0) 0) >>=
      loadTail (ta t key) key ((ldD₀ g t key L T δ).reply 4).word (κF g t key L T δ).revealed) := by
  obtain ⟨F, k, h, hs, hb, hk⟩ := ldQ_fly g t key L T δ j
  refine ⟨F, k, ?_, hs, hb, hk⟩
  show lq g (ta t key) t.signers (ldOwn g t key L T δ P s₀) (ldQ' g t key L T δ) 0 j = _
  rw [lq_zero' g t key L T δ P s₀ hj, h]

theorem ldOne (A : ℕ → Vals)
    (hA : ∀ j ∈ t.signers, ldOwn g t key L T δ P s₀ j .key - ldOwn g t key L T δ P s₀ j .keyMask = curve (ta t key).f A (G.point j)) :
    ∀ j ∈ t.signers, ∃ c k, fit G.point t.signers (ta t key).f
      (lateGot (ta t key) t.signers (ldOwn g t key L T δ P s₀) (lqH g t key L T δ P s₀ 0) j) = some c ∧
      (∀ i ∈ t.signers, lateGot (ta t key) t.signers (ldOwn g t key L T δ P s₀) (lqH g t key L T δ P s₀ 0) j i =
        codeword (ta t key).f (cut (2816, 0) (curve (ta t key).f A (G.point i))) (G.point j)) ∧
      lqH g t key L T δ P s₀ 1 j = .send (Witness.listSent (ta t key) j (2816, 0) c) k ∧
      ∀ r l, k r l = some <$> ((fitted (ta t key).parties (ta t key).f l >>= fun c' =>
        pure (cut (2816, 0) fun k => c' (k % ((ta t key).f + 1)) (k / ((ta t key).f + 1)),
          skip (ceilDiv 2816 ((ta t key).f + 1), ceilDiv 0 ((ta t key).f + 1)) (c' 0))) >>=
        loadTail (ta t key) key ((ldD₀ g t key L T δ).reply 4).word (κF g t key L T δ).revealed) := by
  intro j hj
  have hsh := fun i (hi : i ∈ t.signers) => lq_zeroH (g := g) (key := key) (L := L) (T := T) (δ := δ) (P := P) (s₀ := s₀) hi
  choose F K hFK hFs hFb hFk using hsh
  have hspread : lateSpread t.signers (lqH g t key L T δ P s₀ 0) := ⟨j, hj, F j hj, K j hj, hFK j hj, hFs j hj⟩
  have hL : ∀ i ∈ t.signers, lateGot (ta t key) t.signers (ldOwn g t key L T δ P s₀) (lqH g t key L T δ P s₀ 0) j i =
      codeword (ta t key).f (cut (2816, 0) (curve (ta t key).f A (G.point i))) (G.point j) := by
    intro i hi
    simp only [lateGot, if_pos hspread, lateView, honest, formReply, decide_eq_true hspread, if_true, hFK i hi, hFb i hi]
    rw [hA i hi]
  have hLc : ∀ i ∈ t.signers, lateGot (ta t key) t.signers (ldOwn g t key L T δ P s₀) (lqH g t key L T δ P s₀ 0) j i =
      curve (ta t key).f (fun m => codeword (ta t key).f (cut (2816, 0) (A m)) (G.point j)) (G.point i) := by
    intro i hi; rw [hL i hi, symbols_curve]
  obtain ⟨c, hc⟩ := fit_of_curve hLc
  obtain ⟨k, hk', hk2⟩ := spreadRest_fly (ta t key) j (2816, 0) c
    (loadTail (ta t key) key ((ldD₀ g t key L T δ).reply 4).word (κF g t key L T δ).revealed)
  refine ⟨c, fun r l => some <$> k r l, hc, hL, ?_, fun r l => by show some <$> k r l = _; rw [hk2]⟩
  show lq g (ta t key) t.signers (ldOwn g t key L T δ P s₀) (ldQ' g t key L T δ) (0 + 1) j = _
  rw [lq_succ_of_fly g _ _ _ _ (hFK j hj), hFk j hj, show (ta t key).parties = t.signers from rfl, fitted_some hc]
  show (servedLog g (some <$> (spreadRest (ta t key) j (2816, 0) 0 c >>=
    loadTail (ta t key) key ((ldD₀ g t key L T δ).reply 4).word (κF g t key L T δ).revealed))).2 = _
  rw [hk']; rfl

theorem ldPool (hinj : Set.InjOn G.point (t.signers : Set (Party G))) (hle : ∀ a ∈ t.signers, G.point a ≤ 128)
    (hcard : (ta t key).f + 1 ≤ #t.signers) (A : ℕ → Vals)
    (hA : ∀ j ∈ t.signers, ldOwn g t key L T δ P s₀ j .key - ldOwn g t key L T δ P s₀ j .keyMask = curve (ta t key).f A (G.point j))
    {j : Party G} (hj : j ∈ t.signers) : ∃ p, lqH g t key L T δ P s₀ 2 j = .done (some p) := by
  have hone := ldOne (g := g) (L := L) (T := T) (δ := δ) (P := P) (s₀ := s₀) A hA
  choose! c k hc hL h1 hk' using hone
  have hnsp : ¬ lateSpread t.signers (lqH g t key L T δ P s₀ 1) := by
    rintro ⟨i, hi, m, k'', hm, hs⟩
    rw [h1 i hi] at hm; obtain ⟨rfl, -⟩ := PartySteps.send.inj hm; exact absurd hs (by simp [Witness.listSent])
  have hc0 : ∀ i ∈ t.signers, c i 0 = codeword (ta t key).f (cut (2816, 0) (A 0)) (G.point i) := fun i hi =>
    spread_own (x := G.point) (s := t.signers) hinj hle (hc i hi) (K := t.signers) subset_rfl hcard (2816, 0) A (G.point i)
      (fun j' hj' => hL i hi j' hj')
  have hL2 : ∀ i ∈ t.signers, lateGot (ta t key) t.signers (ldOwn g t key L T δ P s₀) (lqH g t key L T δ P s₀ 1) j i =
      cat (ceilDiv 2816 ((ta t key).f + 1), ceilDiv 0 ((ta t key).f + 1))
        (codeword (ta t key).f (cut (2816, 0) (A 0)) (G.point i)) 0 := by
    intro i hi
    simp only [lateGot, if_neg hnsp, lateView, honest, formReply, decide_eq_false hnsp, h1 i hi, Witness.listSent]
    simp only [hc0 i hi]
    have hi' : i ∈ (ta t key).parties := hi
    simp [hi']
  have hL2c : ∀ i ∈ t.signers, lateGot (ta t key) t.signers (ldOwn g t key L T δ P s₀) (lqH g t key L T δ P s₀ 1) j i =
      curve (ta t key).f (fun m => cat (ceilDiv 2816 ((ta t key).f + 1),
        ceilDiv 0 ((ta t key).f + 1))
        (groups (ta t key).f (cut (2816, 0) (A 0)) m) ((fun _ => (0 : Vals)) m)) (G.point i) := by
    intro i hi
    rw [hL2 i hi, ← cat_curve, ← symbols_eq, curve_zero_vals]
  obtain ⟨c₂, hc₂⟩ := fit_of_curve hL2c
  show ∃ p, lq g (ta t key) t.signers (ldOwn g t key L T δ P s₀) (ldQ' g t key L T δ) (1 + 1) j = _
  rw [lq_succ_of_fly g _ _ _ _ (h1 j hj), hk' j hj, show (ta t key).parties = t.signers from rfl, fitted_some hc₂]
  exact ⟨_, rfl⟩
end MoulinMajority.Packed.CoordinatorWitness.Run

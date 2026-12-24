import Common.Hops.Proof.On
import Common.Hops.Proof.ToolsHold
import MoulinHelped.Adaptive.OnBytes.Proof.LinkJoin
import MoulinHelped.Adaptive.OnBytes.Proof.SharpPlan
/-! # The steps joined -/
open Common.Hop Moulin.Proof.Box
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss MoulinHelped.Adaptive.OnBytes.Linking.Join
open Moulin.Proof.Box (Ora X)
/-- All steps but the one for ML-KEM. -/
structure Steps : Prop where
  (seeded : Seeded) (named : Named) (paired : Paired) (hidePair : HidePair) (guessed : Guessed) (hideName : HideName) (deferred : Deferred)
  (joined : Joined) (placing : Placing) (stepped : Stepped) (kept : Kept) (clash : Clash) (hit : Hit) (counts : Counts)
/-- The chance after the step on sources, over the real or the ideal ring. -/
def overRing {G : Setup} (k : Kit G) {α : Type} (last : α → Stand G → Box.X Bool) (A : ByteAdversary G α) (ideal : Bool) : ℝ :=
  (ring k ideal).chance ((safe k false).run ((above k last).run A))
/-- For any gains, the game on bytes is near the game over ideal channels, given the step for ML-KEM. -/
theorem near_of (S : Steps) {G : Setup} {k : Kit G} {α : Type} {last : α → Stand G → Box.X Bool} (ok : k.Ok) (out : Outward last)
    {A : ByteAdversary G α} {v : Gains} {M : ℕ} (hv : v.Bounds ByteMove.isOra A) (hM : Common.Sends ByteMove.isOra A M) {x e : ℝ} (x0 : 0 ≤ x) (e0 : 0 ≤ e)
    (kem : Near (overRing k last A false) (overRing k last A true) x e) : let n := calls M
    Near ((onBytes k last).chance A) ((gameFalls last).chance (reduced (k := k) A)) (x + 3 * max 0 (v.hideX 2 n (n / 2 ^ 512)))
      (e + 3 * max 0 (v.hideE 2 n (n / 2 ^ 512)) + max 0 (v.collide 2 n (1 / 2 ^ 512)) + (n / 2 ^ 256 + 3 * n ^ 2 / 2 ^ 512)) := by
  obtain ⟨-, -, u, s2⟩ := S.counts G k α last ok A v M hv hM
  have low := lower_part k last S.joined S.placing S.stepped S.kept S.clash S.hit S.counts ok out hv hM
  unfold overRing at kem
  unfold onBytes
  rw [chance_comp (above k last)]
  generalize (above k last).run A = C at *
  have n1 : 2 ^ 7 * (2 ^ 30 * (M + 2) + 2) ≤ calls M - 2 ^ 3 * (M + 2) := by unfold calls; omega
  have n2 : 2 ^ 7 * (2 ^ 30 * (M + 2) + 2) ≤ calls M := by unfold calls; omega
  have e1 : calls M - 2 ^ 3 * (M + 2) + 1 * (2 ^ 3 * (M + 2)) = calls M := by unfold calls; omega
  have h0 := S.seeded G k C _ _ _ _ u s2 n1 n2
  have h2 := S.named G k C
  have h4 := S.paired G k C
  have h5 := S.hidePair G k C _ _ _ _ u s2 n1 n2
  have h6 := S.guessed G k C _ s2
  have h7 := S.hideName G k C _ _ _ _ u s2 n1 n2
  have h8 := S.deferred G k C _ s2
  simp only [Gains.under, max_self, id, mul_zero, add_zero, e1, mul_one] at h0 h5 h7
  rw [chance_comp] at h2; rw [chance_comp (safe k false)] at h0
  have z {I Q β : Type} {R : Q → Type} (Γ : Game I R β) (D) := chance_nonneg Γ D
  have m0 (y : ℝ) : 0 ≤ max 0 y := le_max_left ..
  have d (x : ℝ) (n : ℕ) (h : 0 ≤ x) : 0 ≤ x / 2 ^ n := div_nonneg h (pow_nonneg zero_le_two _)
  have all := assemble h0 kem h2 h4 h5 h6 h7 h8 low (z ..) (z ..) (z ..) (z ..) (z ..) (z ..) x0 (m0 _) e0 (m0 _)
    (d _ _ (sq_nonneg _)) (m0 _) (d _ _ (Nat.cast_nonneg _)) (d _ _ (Nat.cast_nonneg _))
  have sum := MoulinHelped.Linking.Join.sums M 0
  rw [zero_pow two_ne_zero, zero_div, zero_add, zero_add] at sum
  refine all.trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl)
  generalize (2 : ℝ) ^ 3000 = p₃ at *; generalize (2 : ℝ) ^ 513 = p₄ at *; generalize (2 : ℝ) ^ 512 = p₂ at *
  generalize (2 : ℝ) ^ 256 = p₁ at *
  linarith
theorem places_nonneg {G : Setup} (k : Kit G) : 0 ≤ placeTerms k := by
  have f : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have c : 0 ≤ k.K.clash := ENNReal.toReal_nonneg
  unfold placeTerms; positivity
theorem kemTerm_nonneg {G : Setup} (k : Kit G) {α : Type} (last) (A : ByteAdversary G α) {c : ℝ} (c0 : 0 ≤ c) : 0 ≤ kemTerm k last A c :=
  sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (by positivity)
theorem hashes_le {c n : ℝ} (n0 : 0 ≤ n) (h : n ≤ c) :
    3 * max 0 (c * (n / 2 ^ 512)) + max 0 (c * (c - 1) / 2 * (1 / 2 ^ 512)) + 3 * n ^ 2 / 2 ^ 512 ≤ 7 * c ^ 2 / 2 ^ 512 := by
  have c0 : 0 ≤ c := n0.trans h
  have p : max 0 (c * (c - 1) / 2 * (1 / 2 ^ 512)) ≤ c ^ 2 / 2 / 2 ^ 512 := by
    refine max_le (by positivity) ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  rw [max_eq_right (by positivity : (0 : ℝ) ≤ c * (n / 2 ^ 512))]
  have a : c * n ≤ c ^ 2 := by nlinarith
  have b : n ^ 2 ≤ c ^ 2 := by nlinarith
  have p' : (0 : ℝ) < (2 ^ 512)⁻¹ := by positivity
  generalize max 0 (c * (c - 1) / 2 * (1 / 2 ^ 512)) = m at *
  simp only [div_eq_mul_inv] at *
  generalize ((2 : ℝ) ^ 512)⁻¹ = w at *
  nlinarith [mul_le_mul_of_nonneg_right a p'.le, mul_le_mul_of_nonneg_right b p'.le, mul_nonneg (sq_nonneg c) p'.le]
theorem last_step {a g p K u w m t s : ℝ} (h : Near a g 0 (p + K + u + w + (m + t))) (l : u + w + t ≤ s) (g0 : 0 ≤ g) (p0 : 0 ≤ p) (K0 : 0 ≤ K)
    (m0 : 0 ≤ m) (s0 : 0 ≤ s) : a ≤ g + (m + s + p) + K := by
  unfold Near at h
  rw [add_zero] at h
  exact (Real.sqrt_le_sqrt_iff (by positivity)).1 (h.trans (Real.sqrt_le_sqrt (by linarith)))
theorem channels_of (S : Steps) (ringed : Ringed) (safeFair : SafeFair) (wireFair : WireFair) (above' : CallsAbove) : ChannelsIdeal :=
  fun G k α last A n M ok out ⟨hA, hM⟩ => by
  intro c
  have hv := (tools.meets _ _ _ _ ByteMove.isOra).1 A n hA
  obtain ⟨-, -, -, s2⟩ := S.counts G k α last ok A _ M hv hM
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ calls M := Nat.cast_nonneg _
  have cp : 0 ≤ c := by positivity
  have r := ringed G k ((safe k false).run ((above k last).run A)) (2 * n + calls M) ok.2.2.2 ((safeFair G k _).1 ok.2.2.2 (wireFair G k α last A ok))
    fun pk => Law.calls_mono ((safeFair G k _).2 _ _ (above' G k α last ok A n M ⟨hA, hM⟩) s2 pk) (by unfold calls; omega)
  have kem : overRing k last A false ≤ overRing k last A true + (placeTerms k + kemTerm k last A c) := by
    refine r.trans_eq ?_
    simp only [overRing, kemTerm, advantageAt, c, add_assoc]; push_cast; rfl
  have e0 := add_nonneg (places_nonneg k) (kemTerm_nonneg k last A cp)
  have h := near_of S ok out hv hM le_rfl e0 (MoulinHelped.Linking.Join.near_of_le kem)
  simp only [Gains.counted, Nat.cast_ofNat, max_self, mul_zero, add_zero] at h
  exact last_step h (hashes_le (c := c) c0 (by simp only [c]; linarith)) (chance_nonneg ..) (places_nonneg k) (kemTerm_nonneg k last A cp)
    (by positivity) (by positivity)
end MoulinHelped.Adaptive.OnBytes.Linking

import MoulinMajority.Proof.SharpFairAll
import MoulinMajority.Proof.SharpHop
open Common.Hop Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.Sharp
open Classical Finset Function Shared.Games Moulin.Proof Common
theorem sums {n' : ℕ} (M : ℕ) (l : n' ≤ calls M) : 2 * (n' : ℝ) / 2 ^ 256 + (((2 ^ 30 * (M + 2) : ℕ) : ℝ) / 2 ^ 256 +
    (2 ^ 30 * (M + 2) : ℕ) / 2 ^ 3000) + 4 * ((calls M : ℝ) ^ 2 / 2 ^ 513) ≤ 3 * calls M / 2 ^ 256 + 3 * (calls M : ℝ) ^ 2 / 2 ^ 512 := by
  have a := Linking.Join.sums M 0
  have b : 2 * (n' : ℝ) / 2 ^ 256 ≤ 2 * calls M / 2 ^ 256 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 l) zero_le_two) (pow_nonneg zero_le_two _)
  generalize (2 : ℝ) ^ 3000 = p₃ at *; generalize (2 : ℝ) ^ 513 = p₄ at *; generalize (2 : ℝ) ^ 512 = p₂ at *
  generalize (2 : ℝ) ^ 256 = p at *
  have c : 3 * (calls M : ℝ) / p = 2 * calls M / p + calls M / p := by ring
  rw [zero_pow two_ne_zero, zero_div, zero_add, zero_add] at a
  linarith
end MoulinMajority.Sharp
namespace MoulinMajority.Linking
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss Shared.Gauss.Tool MoulinMajority.Linking.Join
open Moulin.Proof.Box (Ora X)
variable (seeded : Seeded) (ringed : Ringed) (named : Named) (paired : Paired) (hidePair : HidePair) (guessed : Guessed)
  (hideName : HideName) (deferred : Deferred)
include seeded ringed named paired hidePair guessed hideName deferred
theorem near_of_hops {G : Setup} {k : Kit G} (ok : k.Ok) {C : Caller G} (fair : ∀ pk, Fair [] (C pk)) {v : Gains} {M : ℕ}
    (u : (((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).Bounds Sec.isOra C)
    (s2 : Sends Sec.isOra C (2 ^ 30 * (M + 2))) {g : ℝ} (g0 : 0 ≤ g)
    (low : (shut k).chance C ≤ g + (max 0 (v.collide 2 (calls M) (1 / 2 ^ 512)) + (calls M : ℝ) ^ 2 / 2 ^ 513)) : let n := calls M
    Near (Game.chance ((safe k true).comp (kemGame k)) C)
      (g + (k.m * #{h | k.host h = h} * (k.K.fail + k.m * (#{h | k.host h = h} + 1) * k.K.clash) +
        ∑ n ∈ range k.m, ∑ h with k.host h = h, k.K.cca ((toKem k n h).run ((safe k false).run C))))
      (max 0 (v.hideX 2 n (2 / 2 ^ 256)) + 3 * max 0 (v.hideX 2 n (n / 2 ^ 512)))
      (max 0 (v.hideE 2 n (2 / 2 ^ 256)) + 3 * max 0 (v.hideE 2 n (n / 2 ^ 512)) + max 0 (v.collide 2 n (1 / 2 ^ 512)) +
        3 * n / 2 ^ 256 + 3 * n ^ 2 / 2 ^ 512) := by
  have n1 : 2 ^ 7 * (2 ^ 30 * (M + 2) + 2) ≤ calls M - 2 ^ 3 * (M + 2) := by unfold calls; omega
  have n2 : 2 ^ 7 * (2 ^ 30 * (M + 2) + 2) ≤ calls M := by unfold calls; omega
  have e1 : calls M - 2 ^ 3 * (M + 2) + 1 * (2 ^ 3 * (M + 2)) = calls M := by unfold calls; omega
  have h0 := seeded G k C _ _ _ _ u s2 n1 n2
  have h1 := ringed G k ((safe k false).run C)
  have h2 := named G k C
  have h3 := hideKemSharp G k C _ _ _ ok.2.2.2 fair u s2 n1
  have h4 := paired G k C
  have h5 := hidePair G k C _ _ _ _ u s2 n1 n2
  have h6 := guessed G k C _ s2
  have h7 := hideName G k C _ _ _ _ u s2 n1 n2
  have h8 := deferred G k C _ s2
  simp only [Gains.under, max_self, id, mul_zero, add_zero, e1, mul_one] at h0 h3 h5 h7
  rw [chance_comp] at h2; rw [chance_comp (safe k false)] at h0
  have z {I Q β : Type} {R : Q → Type} (Γ : Game I R β) (D) := chance_nonneg Γ D
  have m0 (y : ℝ) : 0 ≤ max 0 y := le_max_left ..
  have d (x : ℝ) (n : ℕ) (h : 0 ≤ x) : 0 ≤ x / 2 ^ n := div_nonneg h (pow_nonneg zero_le_two _)
  have c0 : 0 ≤ k.K.clash := ENNReal.toReal_nonneg
  have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have cca : 0 ≤ ∑ n ∈ range k.m, ∑ h with k.host h = h, k.K.cca ((toKem k n h).run ((safe k false).run C)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  rw [add_assoc] at h3
  have all := assemble h0 h1 h2 h3 h4 h5 h6 h7 h8 low (z ..) (z ..) (z ..) (z ..) (z ..) (z ..) g0 (by positivity) (m0 _) (m0 _)
    (m0 _) (m0 _) (add_nonneg (d _ _ (by positivity)) (by positivity)) (d _ _ (sq_nonneg _)) (m0 _) (d _ _ (Nat.cast_nonneg _))
    (d _ _ (Nat.cast_nonneg _)) le_rfl
  have sum := Sharp.sums M (Nat.sub_le (calls M) (2 ^ 3 * (M + 2)))
  refine all.trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl)
  generalize (2 : ℝ) ^ 3000 = p₃ at *; generalize (2 : ℝ) ^ 513 = p₄ at *; generalize (2 : ℝ) ^ 512 = p₂ at *
  generalize (2 : ℝ) ^ 256 = p₁ at *
  linarith
theorem close_of (counts : Counts) {G : Setup} {k : Kit G} {α : Type} {last : α → State G → Box.X Bool}
    (ok : k.Ok) {A : ByteAdversary G α} {v : Gains} {M : ℕ} (hv : v.Bounds ByteMove.isOra A) (hM : Sends ByteMove.isOra A M) {g : ℝ} (g0 : 0 ≤ g)
    (low : (shut k).chance ((above k last).run A) ≤ g + (max 0 (v.collide 2 (calls M) (1 / 2 ^ 512)) + (calls M : ℝ) ^ 2 / 2 ^ 513)) :
    Close (k := k) last v M A g := by
  obtain ⟨-, -, u, s2⟩ := counts G k α last ok A v M hv hM
  unfold Close onBytes
  rw [chance_comp (above k last)]
  exact near_of_hops seeded ringed named paired hidePair guessed hideName deferred ok (wireFair G k α last A ok) u s2 g0 low
theorem linked_sharp_of (joined : Joined) (placing : Placing) (stepped : Stepped)
    (kept : Kept) (clash : Clash) (hit : Hit) (counts : Counts) : ChannelsIdeal := fun G k α last ok => by
  have h A v M (hv : Gains.Bounds v ByteMove.isOra A) (hM : Sends ByteMove.isOra A M) :
      Close (k := k) last v M A ((game last).chance (reduced (k := k) A)) :=
    close_of seeded ringed named paired hidePair guessed hideName deferred counts ok hv hM (chance_nonneg ..)
      (lower_part k last joined placing stepped kept clash hit counts ok hv hM)
  exact ⟨h, fun A n M c s => h A _ M ((tools.meets _ _ _ _ _).1 A n c) s,
    fun A n d h' M c s => h _ _ M ((tools.meets _ _ _ _ _).2 A n d h' c) s⟩
omit seeded ringed named paired hidePair guessed hideName deferred in
theorem fair_last {G : Setup} (k : Kit G) {α β : Type} (l : α → Wires G → Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) β)
    (hl : ∀ a s m, Fairly.Obeys (Fairly.onVault.side Nothing) m (l a s) fun _ _ => True) (last : β → State G → Box.X Bool) (A : ByteAdversary G α) (pk) :
    Fair [] ((Layer.comp { wire k α with last := l } ((vault false _ β).comp (core last))).run A pk) := by
  rw [tools.composes, tools.composes]
  exact Fairly.fair_of (Fairly.core_run last (Fairly.vault_run fun _ => Fairly.obeys_run (w := Fairly.idle _) (m := ())
    { wire k α with last := l } (fun _ L s => Fairly.Inv L s) (fun _ m => (List.not_mem_nil m).elim)
    (fun x s _ _ i _ => ((Fairly.answer_obeys x s i).mono fun _ _ r => ⟨trivial, r⟩).inl) hl fun _ => Fairly.obeys_idle _) pk)
end MoulinMajority.Linking

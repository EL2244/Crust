import MoulinHelped.Proof.ByteJoin
import MoulinHelped.Proof.KemSeeded
import MoulinHelped.Proof.LinkCountAll
import MoulinHelped.Proof.LinkDeferAll
import MoulinHelped.Proof.LinkGuessAll
import MoulinHelped.Proof.LinkHideAll
import MoulinHelped.Proof.LinkHpairAll
import MoulinHelped.Proof.LinkKept
import MoulinHelped.Proof.LinkMachClash
import MoulinHelped.Proof.LinkMachJoin
import MoulinHelped.Proof.LinkNameAll
import MoulinHelped.Proof.LinkPairAll
import MoulinHelped.Proof.LinkPlaceAll
import MoulinHelped.Proof.LinkStepAll
import MoulinHelped.Proof.ManyKeys.Hop
import MoulinHelped.Proof.SharpJoin
open Common.Hop
noncomputable section
namespace MoulinHelped.ManyKeys
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss Shared.Gauss.Tool MoulinHelped.Linking MoulinHelped.Linking.Join
open Moulin.Proof.Box (Ora X)

theorem near_of_hops {G : Setup} {k : Kit G} (ok : k.Ok) {C : Linking.Caller G} (fair : ∀ pk, Fair [] (C pk)) {v : Gains} {M : ℕ}
    (u : (((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).Bounds Sec.isOra C)
    (s2 : Sends Sec.isOra C (2 ^ 30 * (M + 2))) {g : ℝ} (g0 : 0 ≤ g)
    (low : (shut k).chance C ≤ g + (max 0 (v.collide 2 (calls M) (1 / 2 ^ 512)) + (calls M : ℝ) ^ 2 / 2 ^ 513)) : let n := calls M
    Near (Game.chance ((safe k true).comp (kemGame k)) C)
      (g + (k.m * #{h | k.host h = h} * (k.K.fail + k.m * (#{h | k.host h = h} + 1) * k.K.clash) + advantage k ((safe k false).run C)))
      (max 0 (v.hideX 2 n (2 / 2 ^ 256)) + 3 * max 0 (v.hideX 2 n (n / 2 ^ 512)))
      (max 0 (v.hideE 2 n (2 / 2 ^ 256)) + 3 * max 0 (v.hideE 2 n (n / 2 ^ 512)) + max 0 (v.collide 2 n (1 / 2 ^ 512)) +
        3 * n / 2 ^ 256 + 3 * n ^ 2 / 2 ^ 512) := by
  have n1 : 2 ^ 7 * (2 ^ 30 * (M + 2) + 2) ≤ calls M - 2 ^ 3 * (M + 2) := by unfold calls; omega
  have n2 : 2 ^ 7 * (2 ^ 30 * (M + 2) + 2) ≤ calls M := by unfold calls; omega
  have e1 : calls M - 2 ^ 3 * (M + 2) + 1 * (2 ^ 3 * (M + 2)) = calls M := by unfold calls; omega
  have h0 := seeded G k C _ _ _ _ u s2 n1 n2
  have h1 := ringed k ((safe k false).run C)
  have h2 := named G k C
  have h3 := hideKemSharp G k C _ _ _ ok.2.2.2 fair u s2 n1
  have h4 := Linking.paired G k C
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
  have adv : 0 ≤ advantage k ((safe k false).run C) := abs_nonneg _
  rw [add_assoc] at h3
  have all := assemble h0 h1 h2 h3 h4 h5 h6 h7 h8 low (z ..) (z ..) (z ..) (z ..) (z ..) (z ..) g0 (by positivity) (m0 _) (m0 _)
    (m0 _) (m0 _) (add_nonneg (d _ _ (by positivity)) (by positivity)) (d _ _ (sq_nonneg _)) (m0 _) (d _ _ (Nat.cast_nonneg _))
    (d _ _ (Nat.cast_nonneg _)) le_rfl
  have sum := Sharp.sums M (Nat.sub_le (calls M) (2 ^ 3 * (M + 2)))
  refine all.trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl)
  generalize (2 : ℝ) ^ 3000 = p₃ at *; generalize (2 : ℝ) ^ 513 = p₄ at *; generalize (2 : ℝ) ^ 512 = p₂ at *
  generalize (2 : ℝ) ^ 256 = p₁ at *
  linarith

theorem against {G : Setup} {α : Type} {claim : Gains → ℕ → ByteAdversary G α → Prop}
    (h : ∀ A v M, Gains.Bounds v ByteMove.isOra A → Sends ByteMove.isOra A M → claim v M A) : Against claim :=
  ⟨h, fun A n M c s => h A _ M ((tools.meets _ _ _ _ _).1 A n c) s,
    fun A n d h' M c s => h _ _ M ((tools.meets _ _ _ _ _).2 A n d h' c) s⟩

theorem linked : ChannelsIdeal' := fun G k α last ok un => against fun A v M hv hM => by
  obtain ⟨-, -, u, s2⟩ := Linking.counts G k α last ok A v M hv hM
  unfold Close' onBytes
  rw [chance_comp (above k last)]
  exact near_of_hops ok (wireFair G k α last A ok) u s2 (chance_nonneg ..)
    (lower_part k last joined placing stepped Linking.kept clash hit Linking.counts ok un hv hM)

theorem close_mono {G : Setup} {α : Type} {k : Kit G} {last : α → State G → Box.X Bool} {v : Gains} {M : ℕ} {A : ByteAdversary G α} {x y : ℝ}
    (h : Close' (k := k) last v M A x) (l : x ≤ y) : Close' (k := k) last v M A y := by
  unfold Close' Near at *
  refine h.trans ?_
  gcongr

theorem bound_of (rc : Byte.ReducedCounts) (bound : Bound) : Bound' := fun G k a hk ha1 ha2 => against fun A v M hv hM => by
  obtain ⟨hu, hs⟩ := rc G k Win hk A v M hv hM
  obtain ⟨U1, U2⟩ := (bound G a hk.1 ha1 ha2).1 (reduced (k := k) A) _ (2 ^ 30 * (M + 2)) hu hs
  exact ⟨close_mono ((linked G k Win (adversaryWins true) hk (Byte.unpadded_verdict _)).1 A v M hv hM) U1,
    close_mono ((linked G k Win (adversaryWins false) hk (Byte.unpadded_verdict _)).1 A v M hv hM) U2⟩

theorem keyWhole_of (keyWhole : KeyConsistent) : KeyConsistent' := fun G k hk => against fun A v M hv hM =>
  close_mono ((linked G k Unit inconsistent hk Byte.unpadded_broken).1 A v M hv hM) (keyWhole G _ hk.1)
end MoulinHelped.ManyKeys

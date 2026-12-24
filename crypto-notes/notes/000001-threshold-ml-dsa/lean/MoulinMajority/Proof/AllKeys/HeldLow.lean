import MoulinMajority.Proof.AllKeys.HeldNum
import MoulinMajority.Proof.Combined.Fine
import MoulinMajority.Proof.Combined.Low
open Common MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.OnBytes.Pool
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals MoulinMajority.Approvals.Join MoulinMajority.Linking
open MoulinMajority.AllKeys (Slight term toBare)
open Common (Gains)
open Common.Hop (tools)
set_option exponentiation.threshold 6000
variable {G : Setup} {k : Kit G}

abbrev gain (k : Kit G) (A : ByteAdversary G Win) : ℝ := AllKeys.forging G.caps ((toBare G.caps).run ((simulator G).run (reduced (k := k) A)))

theorem ideal_le (bound : AllKeys.Bound) (pooled : AllKeys.Pooled) (ok : G.Ok) (A : Adversary G Win) (v : Gains) (M : ℕ)
    (hv : v.Bounds Move.isOra A) (hs : Common.Sends Move.isOra A M) :
    (MoulinMajority.game (adversaryWins false)).chance A ≤ checkError G + samplerFactor G * AllKeys.bound G.caps Chain.law21 (v.under id (1024 * (M + 2)))
      (AllKeys.forging G.caps ((toBare G.caps).run ((simulator G).run A))) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  obtain ⟨⟨ans, r⟩, Inv, w, -⟩ := profiles G
  have p := tools.passes _ _ _ _ _ _ _ _ (simulator G) _ _ id (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
  have o := (tools.owns _ _ _ _ _ _ _ _ (simulator G) _ _ A M hs).1 _ _ (Chain.steps_below w)
  exact (clashes G A v M hv hs).trans (add_le_add ((pooled G A ok).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (bound _ _ Chain.met.1 Chain.met.2 _ _ (p.1 ⟨GameState.init⟩ A v _ o hv)) (Real.exp_pos _).le))) le_rfl)

theorem reduced_le (bound : AllKeys.Bound) (pooled : AllKeys.Pooled) (ok : k.Ok) {A : ByteAdversary G Win} {v : Gains} {M M' : ℕ}
    {q d h Y : ℝ} (caps : Caps k M') (hM : M ≤ 2 ^ 81) (hv : v.Bounds ByteMove.isOra A) (hs : Common.Sends ByteMove.isOra A M)
    (fine : Fine v q d h) (slight : Slight v) (hY : gain k A ≤ Y) :
    (MoulinMajority.game (adversaryWins false)).chance (reduced (k := k) A) ≤ 1 / 2 ^ 89 + term Y + 1 / 2 ^ 100 := by
  obtain ⟨hnb, hB, hN, hR, -⟩ := caps
  obtain ⟨hu, hm⟩ := Byte.reduced_counts G k Win ok A v M hv hs
  obtain ⟨e, x0, x⟩ := slight (34 * G.maxAttempts + 7 + 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2)) G.maxAttempts (by omega) hN
  have s := Byte.staged_fresh v (2 ^ 3 * (M + 2)) (1024 * (2 ^ 30 * (M + 2) + 2)) (34 * G.maxAttempts + 7)
  rw [← s.1] at e; rw [← s.2] at x0 x
  have c (n : ℕ) (l : n ≤ 2 ^ 170) : (((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).collide 1 n (1 / 2 ^ 512) ≤
      1 / 2 ^ 100 := by
    rw [Byte.staged_collide]; exact (le_max_right ..).trans (fine.collide _ (by omega))
  exact (ideal_le bound pooled ok.1 _ _ _ hu hm).trans (add_le_add (add_le_add (floor_le hnb)
    (AllKeys.bound_le (C := G.caps) hR (show 8 * G.maxBatches ≤ 2 ^ 67 by omega) hN (Real.exp_pos _).le (AllKeys.ratio_near hR hB)
      (c (34 * G.maxAttempts + 7 + 1 * (1024 * (2 ^ 30 * (M + 2) + 2))) (by omega)) e x0 x (Hop.chance_nonneg ..) hY)) (c _ (by omega)))

theorem low_keys (ok : k.Ok) {D : (Party G → Bytes) → Prog (Call G) Approvals.Reply (End G)} {v : Gains} {M : ℕ} {x : ℝ}
    (hv : v.Bounds Approvals.isOra D) (hM : Common.Sends Approvals.isOra D M)
    (win : (MoulinMajority.game (adversaryWins false)).chance (reduced (k := k) fun i => (·.2.1.2) <$> (approvalLayer k fun o => tested o.1).run D i) ≤ x) :
    let w := v.under id (2 ^ 5 * (M + 2))
    (shut k).chance ((above k (lost 0)).run ((approvalLayer k fun o => tested o.1).run D)) ≤ x + (checkError G + G.maxKeys / 2 ^ 146) +
      w.collide 2 (calls (M + 2)) (1 / 2 ^ 512) + slack w (M + 2) := by
  intro w
  obtain ⟨c, m⟩ := gate_counts k _ D small_tested v M hv hM
  have low := Join.lower_part k (lost 0) Linking.joined Linking.placing Linking.stepped Linking.kept Linking.clash Linking.hit
    Linking.counts ok c m
  have two := reduced_union (k := k) ((approvalLayer k fun o => tested o.1).run D) (last := lost 0) (l₁ := gated') (fun _ => ()) (l₂ := inconsistent)
    (fun _ _ => drawless_map _ (drawless_wins ..)) (fun _ s => drawless_broken s) fun g o s t => by
      have := told_zero g o s
      rw [lost_iff] at t; rw [gated_iff]; tauto
  have one := split_le k True small_tested (gated_ends (wired cored) ok) D hM
  rw [if_pos trivial] at one
  have key := security.2.1 G (reduced (k := k) fun i => (fun _ => ()) <$> (approvalLayer k fun o => tested o.1).run D i) ok.1
  have cl := Join.clash_le k ok _ w M c m
  exact low.trans (add_le_add (two.trans ((add_le_add (one.trans (add_le_add win cl)) key).trans_eq (add_right_comm ..))) le_rfl)
end MoulinMajority.OnBytes.Pool

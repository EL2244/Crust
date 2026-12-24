import MoulinMajority.Proof.ManyKeys.Link
import MoulinMajority.Proof.MixTop
import MoulinMajority.WithoutKeyFile.Proof.Approvals.JoinPath
import MoulinMajority.WithoutKeyFile.Proof.Combined.Fine
import MoulinMajority.WithoutKeyFile.Proof.Combined.Plan
open Common.Hop MoulinMajority.Linking MoulinMajority.ManyKeys MoulinMajority.OnBytes MoulinMajority.WithoutKeyFile.Approvals
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.Approvals
open Common (Gains)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000
variable {G : Setup} {k : Kit G} {α : Type}

theorem big_le {M : ℕ} (hM : M ≤ 2 ^ 80 + 2 ^ 9) : calls (big M) ≤ 2 ^ 171 + 2 ^ 130 ∧ calls M ≤ 2 ^ 171 + 2 ^ 130 := by
  have m : M ^ 2 ≤ (2 ^ 80 + 2 ^ 9) ^ 2 := Nat.pow_le_pow_left hM 2
  unfold calls big; omega

theorem figure_of (split : Split) (counted : Counted) (union : Union) (probe : ProbeLow) (ok : k.Ok) {last : α → State G → X Bool}
    {B : ByteAdversary G α} {w : Gains} {M M' : ℕ} (hv : w.Bounds ByteMove.isOra B) (hs : Sends ByteMove.isOra B M) (caps : Caps k M')
    (hM : M ≤ 2 ^ 80 + 2 ^ 9) {q d h e Y Z : ℝ} (fine : Fine w q d h)
    (hZ : advantage k ((safe k false).run ((probedOf k last).run B)) ≤ Z)
    (low : (shut k).chance ((above k last).run B) ≤ lattice G Y + e + 1 / 2 ^ 85) {c : ℝ} (c1 : 0 ≤ c)
    (hc : c ≤ (gameOf k last).chance B + 1 / 2 ^ 92) : c ≤ bound q d h G.maxKeys e Y Z := by
  obtain ⟨n1, n2⟩ := big_le hM
  have sp := split G k α last B w M ok hv hs
  obtain ⟨fair, u, s2⟩ := counted G k α last B w M ok hv hs
  obtain ⟨p1, p2⟩ := probe G k α last B w M ok hv hs
  have l0 := chance_nonneg (shut k) ((above k last).run B)
  have t0 := chance_nonneg (shut k) ((ByteMove.aboveTied k α).run B)
  have hops := ManyKeys.near_of_hops ok fair u s2 (add_nonneg l0 t0) (((union G k α B).1 last).trans (by
    unfold slack at p1; linarith))
  dsimp only at sp hops
  rw [chance_comp (probedOf k last)] at sp
  have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have c0 : 0 ≤ k.K.clash := ENNReal.toReal_nonneg
  have a0 : 0 ≤ advantage k ((safe k false).run ((probedOf k last).run B)) := abs_nonneg _
  have m0 (y : ℝ) : 0 ≤ max 0 y := le_max_left ..
  have κ0 (m H a b : ℝ) (_ : 0 ≤ m) (_ : 0 ≤ H) (_ : 0 ≤ a) (_ : 0 ≤ b) : 0 ≤ m * H * (a + m * (H + 1) * b) := by positivity
  have e0 (a b c n : ℝ) (_ : 0 ≤ n) : 0 ≤ max 0 a + 3 * max 0 b + max 0 c + 3 * n / 2 ^ 256 + 3 * n ^ 2 / 2 ^ 512 := by positivity
  have all := Join.near_trans sp hops (add_nonneg (m0 _) (by norm_num)) (add_nonneg (m0 _) (mul_nonneg (by norm_num) (m0 _)))
    (add_nonneg (add_nonneg (add_nonneg l0 t0) (add_nonneg (κ0 _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) f0 c0) a0))
      (e0 _ _ _ _ (Nat.cast_nonneg _)))
  have x0 := add_nonneg (m0 (w.freshX 2 (calls (big M)) 1 (1 / 2 ^ 512))) (add_nonneg (m0 (w.hideX 2 (calls (big M)) (2 / 2 ^ 256)))
    (mul_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (m0 (w.hideX 2 (calls (big M)) (calls (big M) / 2 ^ 512)))))
  replace all := Join.near_trans (Join.near_of_le hc) all (by norm_num) x0 (add_nonneg (add_nonneg (add_nonneg l0 t0)
    (add_nonneg (κ0 _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) f0 c0) a0))
    (add_nonneg (add_nonneg (m0 _) (by norm_num)) (e0 _ _ _ _ (Nat.cast_nonneg _))))
  rw [← add_assoc ((shut k).chance _ + _), zero_add] at all
  have inner := fine.inner n1
  have kem := kem_small caps
  have tied := p2.trans (fine.slack n2)
  refine (near_le (B := h / 2 ^ 254 + 1 / 2 ^ 82 + e + lattice G Y) all c1 (fine.outer n1) ?_ hZ).trans_eq ?_
  · linarith [show (1 : ℝ) / 2 ^ 85 + 1 / 2 ^ 99 + 1 / 2 ^ 114 + 1 / 2 ^ 92 + 21 / 2 ^ 87 ≤ 1 / 2 ^ 82 by norm_num]
  · unfold bound lattice; simp only [add_assoc]

def Low (level : ℕ) : Prop := ∀ (G : Setup) (k : Kit G) (n M M' : ℕ) (A : CombinedAdversary G) (v : Gains) (q d h Y : ℝ), k.Ok → Caps k M' →
  M + 2 ≤ 2 ^ 80 + 2 ^ 9 → v.Bounds Approvals.isOra (met k n A) → Sends Approvals.isOra (met k n A) M →
  Fine (v.under id (2 ^ 5 * (M + 2))) q d h → Solved k (fun i => (·.2.1.2) <$> front k n A i) Y →
  (shut k).chance ((above k (lost level)).run (front k n A)) ≤
    lattice G Y + (if level < 2 then 0 else (n : ℝ) / 2 ^ (22.88 : ℝ)) + 1 / 2 ^ 85

theorem held_of (small : ∀ G, Approvals.Small (G := G) fun o : End G => tested o.1) (met : Met) (split : Split) (counted : Counted)
    (union : Union) (probe : ProbeLow) (watched : Watched) {level : ℕ} (low : Low level) : Combined level := by
  intro G k n M ok caps
  have hM : M ≤ 2 ^ 73 := by unfold Caps at caps; tauto
  have each (A : CombinedAdversary G) (v : Gains) (q d h : ℕ) (hv : v.Bounds Play.isOra A) (hs : Sends Play.isOra A M)
      (top : Fine v q d h) (fine : ∀ s t, s + t ≤ 2 ^ 161 → Fine ((v.under id s).under id t) q d h) : BoundAt k level n A q d h := by
    obtain ⟨s1, g1, -⟩ := met G k n M A ok hs
    obtain ⟨a, b⟩ := Join.gate_counts k _ _ (small G) _ _ (g1 v hv) s1
    have f := fine (2 ^ 22 * (M + 2)) (2 ^ 5 * (2 ^ 7 * (M + 2) + 2)) (by omega)
    have o := top.odd (calls (2 ^ 10 * (M + 2))) (by unfold calls; omega)
    exact fun Y Z hZ hY => figure_of split counted union probe ok a b caps (by omega) f hZ
      (low G k n _ M A _ q d h Y ok caps (by omega) (g1 v hv) s1 f hY) (chance_nonneg ..)
      ((watched G k level n M A v ok hv hs).trans (add_le_add le_rfl (by
        linarith [show (2 : ℝ) * (1 / 2 ^ 93) = 1 / 2 ^ 92 by norm_num])))
  refine ⟨fun A q d h c hq hd hh hs => each _ _ q d h (Mix.claim _ _ _ _ _ A q d h c) hs
      (fine_mixed (s := 0) hq hd hh (Nat.zero_le _)) fun s t l => ?_,
    fun A h c hh hs => each A _ 0 0 h ((tools.meets _ _ _ _ _).1 A h c) hs
      (fine_counted (s := 0) hh (Nat.zero_le _)) fun s t l => ?_⟩
  · rw [mixed_under, mixed_under, add_assoc]; exact fine_mixed hq hd hh l
  · rw [counted_under, counted_under, add_assoc]; exact fine_counted hh l
end MoulinMajority.WithoutKeyFile.OnBytes

import Common.Hops.Proof.On
import Rime.Estimates.Proof.KeyGeneration.CountTac
import Rime.Estimates.Proof.KeyGeneration.Join
import Rime.Estimates.Repair.Proof.OverTerms
open Common.Hop Rime.Estimates.Keygen Rime.Estimates.Keygen.Join
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Keygen
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Moves
open Rime.Estimates.Keygen.Join (near_add near_fin hop_pos near_hop pos_under sq_le)
variable {G : Setting} {T : Signer G} [M : Caps]
theorem hops_pos {v : Gains} (p : Pos v) (n : ℕ) : 0 ≤ ((hops G).map fun x => v.hideX 1 n (x.1 / 2 ^ x.2.2)).sum :=
  List.sum_nonneg fun y hy => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact (hop_pos p n x.1 0 x.2.2).1
theorem low_hops_pos {v : Gains} (p : Pos v) (C' : PieceSet G) (n : ℕ) :
    0 ≤ ((Still.Keygen.hops G C').map fun x => v.hideX 1 n (x.1 / 2 ^ x.2.2)).sum :=
  List.sum_nonneg fun y hy => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact (hop_pos p n x.1 0 x.2.2).1
theorem low_grows (S : Still.Keygen.Solvers) : Still.Keygen.Grows S := by
  intro G T c C' ld w A v N x x' p h
  have := sum_le_sum (s := range G.W.qG) fun r hr =>
    show S.run T c C' ld A (v.under id (Still.Keygen.calls G w N)) (Still.Keygen.calls G w N)
        (Still.Keygen.calls G w (Still.Keygen.calls G w N)) r (x r) ≤
      S.run T c C' ld A (v.under id (Still.Keygen.calls G w N)) (Still.Keygen.calls G w N)
        (Still.Keygen.calls G w (Still.Keygen.calls G w N)) r (x' r) from
      Join.sq_le (by linarith [h r (mem_range.1 hr)]) (low_hops_pos (pos_under p _ _) _ _)
  simp only [Still.Keygen.Solvers.terms]
  linarith
theorem grows (S : Solvers) : Grows S := by
  intro G T c C' ld w A v N x x' p h
  refine Join.sq_le ?_ (hops_pos p _)
  have := low_grows S.low G T c C' ld w ((toStill T).run A) (v.under id ((8 * G.n + 16) * (N + 2))) (2 * (N + 2)) x x'
    (pos_under p _ _) h
  linarith
theorem passed (tl : Tools) (h : Moves.Counts) {A : Attacker T} {v : Gains} {N : ℕ} (hv : v.Bounds Call.isOra A)
    (hN : Sends Call.isOra A N) : (v.under id ((8 * G.n + 16) * (N + 2))).Bounds Still.Call.isOra ((toStill T).run A) ∧
      Sends Still.Call.isOra ((toStill T).run A) (2 * (N + 2)) := by
  obtain ⟨rd, st, msg, -, -, -⟩ := h G T 7
  have pro := (tl.solves _ _ _ _ _ _ _ _ _ (toStill T) _ _ _ _ _ rd).1
  have any (c) : (toStill T).Steps Call.isOra c (fun _ => True) (8 * G.n + 16) :=
    ⟨fun i => spends_of (Cost.any (Law.calls_iff.2 (st.first i)) c) (leaves_true _),
      fun x s o _ => spends_of (Cost.any (Law.calls_iff.2 (st.host x s o trivial)) c) (leaves_true _),
      fun a s _ => Cost.any (st.last a s trivial) c⟩
  have ne : Nonempty (toStill T).σ := ⟨⟨fun _ => none, none, [], 0, [], [], [], [], 0, [], [], [], [], [], false⟩⟩
  have ps := tl.passes _ _ _ _ _ _ _ _ (toStill T) _ _ _ pro
  exact ⟨ps.1 ne A v _ ((tl.owns _ _ _ _ _ _ _ _ (toStill T) _ _ A N hN).1 _ _ (any _)) hv,
    ps.2.1 A _ ((tl.owns _ _ _ _ _ _ _ _ (toStill T) _ _ A N hN).1 _ _ msg)⟩
theorem joins : Joins := by
  intro S tl seeds clashes kems wraps zeros macs lids counts low G T c C' ld w A v N fit p hv hN
  have nn (lv : ℕ) : 0 ≤ (opened T c).chance ((moves lv T).run A) := chance_nonneg ..
  obtain ⟨hB, hM⟩ := passed tl counts hv hN
  have s₀ := seeds G T c C' ld w A v N fit hv hN
  have c₁ := clashes G T c C' ld w A v N fit hv hN
  have k₂ := kems G T c C' ld w A v N fit hv hN
  obtain ⟨w₃, w₄⟩ := wraps G T c C' ld w A v N fit hv hN
  have z₅ := zeros G T c C' ld w A v N fit hv hN
  have m₆ := macs G T c C' ld w A v N fit hv hN
  have l₇ := lids G T c C' ld w A v N fit hv hN
  have b₈ := low G T c C' ld w _ _ _ fit (pos_under p _ _) hB hM
  dsimp only at s₀ c₁ k₂ w₃ w₄ z₅ m₆ l₇ b₈
  have kp : 0 ≤ ∑ i ∈ range M.keys, ∑ j ∈ range M.perKey, (cca G.W.kem ((toLast G.W.kem _ _ M.keys M.perKey i j).run ((S.toLasting T c).run A)) +
      slip G.W.kem ((toSlip G.W.kem _ _ M.keys M.perKey i j).run ((S.toLasting T c).run A))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have e₀ := (hop_pos p (calls G w N) (G.n + M.devices) (G.n + M.devices) 256).2
  have cp := ((p 1 (calls G w N)).1 (1 / 2 ^ 512) (by positivity)).2.2
  have a₂ := near_add (near_add s₀ c₁) k₂
  obtain ⟨a₃, e₃⟩ := near_hop p a₂ w₃ (nn _) (nn _) (add_nonneg (add_nonneg e₀ cp) kp)
  obtain ⟨a₄, -⟩ := near_hop p a₃ w₄ (nn _) (nn _) e₃
  have a₈ := near_add (near_add (near_add (near_add a₄ z₅) m₆) l₇) (le_of_le_of_eq b₈ (add_zero _).symm)
  have hd (r : ℕ) : (S.toDealt T C' ld r).run A = (S.low.toDealt T C' ld r).run ((toStill T).run A) := by
    simp only [Solvers.toDealt, Still.Keygen.Solvers.toDealt, upper]
    repeat rw [tl.composes]
  have hg : ((M.messages + M.restores : ℕ) : ℝ) / 2 ^ 256 = (M.messages : ℝ) / 2 ^ 256 + (M.restores : ℝ) / 2 ^ 256 := by push_cast; ring
  simp only [Solvers.terms, hd]
  refine near_fin (chance_nonneg ..) a₈ ?_ ?_
  · simp only [hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linarith
  · simp only [hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linarith
end Rime.Estimates.Repair.Keygen

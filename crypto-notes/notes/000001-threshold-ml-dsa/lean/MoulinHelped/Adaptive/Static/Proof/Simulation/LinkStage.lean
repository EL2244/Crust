-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.LinkStage`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkSays
open Common Moulin MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Stage)
open Shared.Gauss (Chal)
variable {G : Setup} {g : Oracles} {s : State G} {C : Crowd G} {key : KeyInfo} {σ : OutputShares} {τ : ℕ} {x : Pair} {T : Box.Attempt} {t : Task G}
  {e : ℕ → Fp} {c : Chal}

def addW (τ : ℕ) (w : Vec 6 Fq) : OutputShares := Pi.single (.nonce τ) (ofQ (flat (0, w)))
def addGv (τ : ℕ) (y : Fp) : OutputShares := Pi.single (.noise τ) (ofP (Pi.single 0 y))
def addZ (r : Row) (τ : ℕ) (y : Fp) (z : Vec 5 Fq) : OutputShares :=
  Pi.single (.nonce τ) (ofQ (nth z)) + Pi.single (.noise τ) (ofP (Pi.single (1 + (List.range 120).findIdx (Admitted r y ·)) 1))
theorem coin_ne_nx : Output.noise τ ≠ .nonce τ := nofun
theorem onTry_zero : OnTry τ 0 := fun _ _ _ => rfl
theorem onTry_addW (w) : OnTry τ (addW τ w) := fun _ h _ => Pi.single_eq_of_ne h _
theorem onTry_addGv (y) : OnTry τ (addGv τ y) := fun _ _ h => Pi.single_eq_of_ne h _
theorem onTry_addZ (r y z) : OnTry τ (addZ r τ y z) := fun _ h h' => by
  rw [addZ, Pi.add_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h', add_zero]
theorem gvPoint_less {v : OutputShares} (hv : OnTry τ v) (h : ∀ k, (v (.nonce τ) k).1 = 0) :
    testShare t e c τ (σ - v) = testShare t e c τ σ - (v (.noise τ) 0).1 := by
  rw [(half_gvPoint t e c τ).sub]
  have s0 (b k) : slot (fun g => (v (.nonce τ) g).1) b k = 0 := by
    rw [funext h]; simp only [slot, ntt, smul_zero, sum_const_zero]
  simp only [testShare, hv (.cross τ) nofun nofun, hv .key nofun nofun, s0, Pi.zero_apply, Prod.fst_zero, mul_zero, sum_const_zero,
    add_zero, zero_add]
theorem imageOf_sub (A : Mat) (a b : OutputShares) : imageOf A (fun n => ((a - b) (.nonce τ) n).2) =
    imageOf A (fun n => (a (.nonce τ) n).2) - imageOf A (fun n => (b (.nonce τ) n).2) :=
  funext fun k => (half_imageOf A (fun n => Half.snd (.nonce τ) n) k).sub a b
theorem imageOf_flat (A : Mat) (w : Vec 6 Fq) : imageOf A (flat (0, w)) = w := by
  funext k; simp [imageOf, both_flat, Mat.app, ringMul]
theorem modq_scale (c : Chal) (v : Vec 5 ℤ) : modq (scale c v) = scale c (modq v) := by
  funext k; simp only [modq, scale, ringMul, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_neg, Int.cast_id]
theorem plain_q (r : Row) (k : Pair) (n : Fin (5 * 256)) : (keyAndGram r k n).2 = modq k.1 n := by
  have := n.2
  simp only [keyAndGram, cut, show n.val < 1280 from n.2, show n.val < 2816 by omega, if_true, flat, nth_fin]; rfl
theorem HidesTry.sent_le (H : HidesTry g s C key σ τ x T) {n : ℕ} (h : level T.stage ≤ n) : ∀ j d, s.Tagged j d → C.Under d →
    (C.at d = 4 → τ ∈ C.ts d → 1 ≤ n) ∧ (C.at d = 6 → τ ∈ C.live g d key → 2 ≤ n) ∧ (C.at d = 7 → τ ∈ C.live g d key → 3 ≤ n) :=
  fun j d a b => let ⟨h1, h2, h3⟩ := H.sent j d a b
    ⟨fun p q => (h1 p q).trans h, fun p q => (h2 p q).trans h, fun p q => (h3 p q).trans h⟩

theorem HidesTry.toOpened (H : HidesTry g s C key σ τ x T) (h : T.stage = .made) {mu p}
    (cm : (s.Came C τ 4 fun d => p = C.pick g d key τ) ∨ s.Shut C τ 3 fun d => p = C.pick g d key τ) :
    let w := Common.image (g (.a key.rho)) T.y
    HidesTry g s C key (σ - addW τ w) τ x { T with stage := .opened mu w p } := by
  intro w
  have l3 : level T.stage < 3 := by rw [h]; decide
  have c0 : addW τ w (.noise τ) = 0 := Pi.single_eq_of_ne coin_ne_nx _
  have n0 : addW τ w (.nonce τ) = ofQ (flat (0, w)) := Pi.single_eq_same ..
  refine ⟨H.gvTrue, H.hotTrue, fun _ => ⟨fun n => ?_, fun j => ?_⟩, fun _ => ?_, fun _ c => ?_, fun _ _ _ e => ?_, nofun, nofun,
    H.sent_le (by rw [h]; exact Nat.zero_le _)⟩
  · rw [← (H.low l3).1 n, Pi.sub_apply, n0]
    show _ - flat (0, w) n = _
    rw [flat, if_pos n.2, nth_of_zero rfl, sub_zero]
  · rw [Pi.sub_apply, c0, sub_zero]; exact (H.low l3).2 j
  · rw [imageOf_sub, H.image l3, h, n0]
    exact sub_eq_zero.2 (imageOf_flat _ w).symm
  · rw [gvPoint_less (onTry_addW w) fun k => by rw [n0]; rfl, c0]
    exact (sub_zero _).trans (H.gv (by rw [h]; decide) c)
  · cases e; exact cm
theorem HidesTry.toGated (H : HidesTry g s C key σ τ x T) {mu w p} (h : T.stage = .opened mu w p)
    (cm : (s.Came C τ 6 fun d => p = C.pick g d key τ ∧ C.c g d key τ = some c) ∨
      s.Shut C τ 4 fun d => p = C.pick g d key τ ∧ C.c' g d key τ = some c) :
    let y : Fp := (logRatio C.t.row T.x x c : ℤ) + T.gn + T.gr
    HidesTry g s C key (σ - addGv τ y) τ x { T with stage := .gated mu w p c y } := by
  intro y
  have l3 : level T.stage < 3 := by rw [h]; exact (by decide : 1 < 3)
  have n0 : addGv τ y (.nonce τ) = 0 := Pi.single_eq_of_ne coin_ne_nx.symm _
  have c0 : addGv τ y (.noise τ) = ofP (Pi.single 0 y) := Pi.single_eq_same ..
  refine ⟨H.gvTrue, H.hotTrue, fun _ => ⟨fun n => ?_, fun j => ?_⟩, fun _ => ?_, fun h => absurd h (lt_irrefl 2), nofun,
    fun _ _ _ _ _ e => ?_, nofun, H.sent_le (by rw [h]; exact (by decide : 1 ≤ 2))⟩
  · rw [Pi.sub_apply, n0, sub_zero]; exact (H.low l3).1 n
  · rw [← (H.low l3).2 j, Pi.sub_apply, c0]
    show _ - Pi.single (M := fun _ => Fp) 0 y (1 + j) = _
    rw [Pi.single_eq_of_ne (by omega), sub_zero]
  · rw [show (σ - addGv τ y) (.nonce τ) = σ (.nonce τ) by rw [Pi.sub_apply, n0, sub_zero]]
    exact ((H.image l3).trans (if_neg (by rw [h]; exact one_ne_zero))).trans (if_neg two_ne_zero).symm
  · cases e
    refine ⟨rfl, ?_, cm⟩
    rw [gvPoint_less (onTry_addGv y) fun k => by rw [n0]; rfl, c0, H.gv (by rw [h]; exact (by decide : 1 < 2)) c]
    show _ - Pi.single (M := fun _ => Fp) 0 y 0 = 0
    rw [Pi.single_eq_same]; exact sub_self y
theorem HidesTry.toDone (H : HidesTry g s C key σ τ x T) {mu w p y} (h : T.stage = .gated mu w p c y) {r : Row}
    (hk : σ .key = keyAndGram r x) (cm : s.Came C τ 7 fun d => C.c g d key τ = some c) :
    HidesTry g s C key (σ - if Accepts C.t.row y T.gr then addZ C.t.row τ y (modq (T.y.1 + scale c x.1)) else 0) τ x
      { T with stage := .done } := by
  have l3 : level T.stage < 3 := by rw [h]; exact (by decide : 2 < 3)
  obtain ⟨hy, h0, -⟩ := H.gated _ _ _ _ _ h
  refine ⟨H.gvTrue, H.hotTrue, fun h => absurd h (lt_irrefl 3), fun h => absurd h (lt_irrefl 3), fun h => absurd h (by decide : ¬ 3 < 2),
    nofun, nofun, fun _ => ?_, H.sent_le l3.le⟩
  obtain ⟨j, d, h1, h2, h3, h4⟩ := cm
  refine .inl ⟨j, d, h1, h2, h3, c, h4, ?_⟩
  dsimp only
  rw [← hy]
  have hot : ∑ j ∈ range 120 with Admitted C.t.row y j, (σ (.noise τ) (1 + j)).1 = if Accepts C.t.row y T.gr then 1 else 0 := by
    rw [← sum_hot]; exact sum_congr rfl fun j _ => (H.low l3).2 j
  by_cases a : Accepts C.t.row y T.gr
  · rw [if_pos a] at hot ⊢
    generalize hz : modq (T.y.1 + scale c x.1) = z
    set i := (List.range 120).findIdx (Admitted C.t.row y ·) with hi
    have n0 : addZ C.t.row τ y z (.nonce τ) = ofQ (nth z) := by
      rw [addZ, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne coin_ne_nx.symm, add_zero]
    have c0 : addZ C.t.row τ y z (.noise τ) = ofP (Pi.single (1 + i) 1) := by
      rw [addZ, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne coin_ne_nx, zero_add]
    have lt : i < (List.range 120).length :=
      List.findIdx_lt_length_of_exists ⟨_, List.mem_range.2 (cell_lt T.gr), decide_eq_true a⟩
    have ad : Admitted C.t.row y i := by
      have := List.findIdx_getElem (w := lt)
      rwa [List.getElem_range, decide_eq_true_eq] at this
    refine ⟨?_, ?_, fun _ => funext fun k => ?_⟩
    · rw [gvPoint_less (onTry_addZ _ _ _) fun k => by rw [n0]; rfl, c0, h0]
      show 0 - Pi.single (M := fun _ => Fp) (1 + i) 1 0 = 0
      rw [Pi.single_eq_of_ne (by omega), sub_zero]
    · simp only [Pi.sub_apply, c0, Prod.fst_sub, sum_sub_distrib, hot, ofP, Pi.single_apply, add_right_inj]
      rw [sum_ite_eq', if_pos (mem_filter.2 ⟨mem_range.2 (by simpa using lt), ad⟩), sub_self]
    · have k0 : (σ - addZ C.t.row τ y z) .key = keyAndGram r x := by rw [Pi.sub_apply, onTry_addZ _ _ _ .key nofun nofun, sub_zero, hk]
      show ((σ - _) (.nonce τ) k).2 + scale c (fun k => ((σ - _) .key k).2) k = 0
      rw [k0, funext (plain_q r x), ← modq_scale, Pi.sub_apply, n0]
      show (σ (.nonce τ) k).2 - nth z k + _ = 0
      rw [(H.low l3).1 k, nth_fin, ← hz]
      simp only [modq, Pi.add_apply, Int.cast_add]; ring
  · rw [if_neg a] at hot ⊢
    rw [sub_zero]; exact ⟨h0, hot, fun h => absurd h a⟩
end MoulinHelped.Adaptive

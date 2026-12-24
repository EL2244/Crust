import GyreHelped.Engine.Proof.Check.Lanes
import GyreHelped.Engine.Proof.Check.Combination
/-! # One fold of the check is sound

In one lane, the fold's kept values interpolate a polynomial `H'` of the same degree as the true `h = ∑ₚ fₚ gₚ`. If the claim
before the fold is false in that lane, `H' ≠ h`, so the claim after the fold's coin is false unless the coin is one of the at
most `2K` roots of `H' - h`. The bad set of the fold's coin is this set of roots in the first lane whose claim is false. -/
noncomputable section
namespace GyreHelped.Engine
open Common Classical Finset Polynomial Function
set_option linter.constructorNameAsVariable false

variable {κ : ℕ} {α : Type}

/-- The polynomial through the chunks' entries `p` in lane `s`, at the base nodes from `lo` to `K`. -/
def chunkPoly (K lo len : ℕ) (w : ℕ → Ext (Fin κ → Fq)) (mask : Ext (Fin κ → Fq)) (s : Fin κ) (p : ℕ) : F16[X] :=
  Lagrange.interpolate (Ico lo (lo + (K + 1 - lo))) (Nat.cast : ℕ → F16) fun c => ((chunk K len w mask c p).lane s).ev

theorem nodes_injOn {lo n : ℕ} (h : lo + n ≤ q) : Set.InjOn (Nat.cast : ℕ → F16) (Ico lo (lo + n) : Finset ℕ) :=
  cast_F16_injOn fun i hi => by simp at hi; omega

theorem ev_chunk_at (K lo len : ℕ) (w : ℕ → Ext (Fin κ → Fq)) (mask : Ext (Fin κ → Fq)) (x : Ext Fq) (p : ℕ) (s : Fin κ) :
    ((interp lo (K + 1 - lo) (fun c => chunk K len w mask c p) x).lane s).ev = (chunkPoly K lo len w mask s p).eval x.ev :=
  ev_lane_interp _ _ _ _ _

theorem chunkPoly_natDegree {K lo len : ℕ} (hK : K + 1 ≤ q) (hlo : lo ≤ K + 1) (w : ℕ → Ext (Fin κ → Fq))
    (mask : Ext (Fin κ → Fq)) (s : Fin κ) (p : ℕ) : (chunkPoly K lo len w mask s p).natDegree ≤ K - lo := by
  have h1 := Lagrange.degree_interpolate_le (fun c => ((chunk K len w mask c p).lane s).ev)
    (nodes_injOn (lo := lo) (n := K + 1 - lo) (by omega))
  have h2 : (#(Ico lo (lo + (K + 1 - lo))) - 1 : ℕ) = K - lo := by rw [Nat.card_Ico]; omega
  rw [h2] at h1
  exact natDegree_le_of_degree_le h1

theorem chunkPoly_node {K lo len c : ℕ} (hK : K + 1 ≤ q) (hlo : lo ≤ c) (hc : c ≤ K) (w : ℕ → Ext (Fin κ → Fq))
    (mask : Ext (Fin κ → Fq)) (s : Fin κ) (p : ℕ) :
    (chunkPoly K lo len w mask s p).eval (c : F16) = ((chunk K len w mask c p).lane s).ev :=
  Lagrange.eval_interpolate_at_node _ (nodes_injOn (by omega)) (by simp; omega)

/-- The chunks at the nodes `1, …, K` hold every entry once. -/
theorem sum_chunks {K lo len m : ℕ} (hK : 1 ≤ K) (hKq : K + 1 ≤ q) (hlo : lo ≤ 1) (hlen : len ≤ m * K)
    (u v : ℕ → Ext (Fin κ → Fq)) (a b : Ext (Fin κ → Fq)) (s : Fin κ) :
    ∑ c ∈ Ico 1 (K + 1), ∑ p ∈ range m, (chunkPoly K lo len u a s p).eval (c : F16) * (chunkPoly K lo len v b s p).eval (c : F16) =
      ∑ i ∈ range len, ((u i).lane s).ev * ((v i).lane s).ev := by
  have e1 : ∀ c ∈ Ico 1 (K + 1), ∀ p, (chunkPoly K lo len u a s p).eval (c : F16) * (chunkPoly K lo len v b s p).eval (c : F16) =
      if p * K + (c - 1) < len then ((u (p * K + (c - 1))).lane s).ev * ((v (p * K + (c - 1))).lane s).ev else 0 := by
    intro c hc p
    simp only [mem_Ico] at hc
    rw [chunkPoly_node hKq (by omega) (by omega), chunkPoly_node hKq (by omega) (by omega)]
    simp only [chunk, if_neg (show c ≠ 0 by omega), show p * K + c - 1 = p * K + (c - 1) by omega]
    split_ifs <;> simp
  rw [sum_congr rfl fun c hc => sum_congr rfl fun p _ => e1 c hc p, sum_comm]
  have e2 : ∀ p, ∑ c ∈ Ico 1 (K + 1), (if p * K + (c - 1) < len then ((u (p * K + (c - 1))).lane s).ev *
      ((v (p * K + (c - 1))).lane s).ev else 0) = ∑ c ∈ range K, (fun i => if i < len then ((u i).lane s).ev *
        ((v i).lane s).ev else 0) (p * K + c) := fun p => by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun c _ => by simp only [show 1 + c - 1 = c by omega]
  rw [sum_congr rfl fun p _ => e2 p]
  have e3 : ∀ m' : ℕ, ∑ p ∈ range m', ∑ c ∈ range K, (fun i => if i < len then ((u i).lane s).ev * ((v i).lane s).ev else 0)
      (p * K + c) = ∑ i ∈ range (m' * K), (fun i => if i < len then ((u i).lane s).ev * ((v i).lane s).ev else 0) i := by
    intro m'
    induction m' with
    | zero => simp
    | succ m' ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]
  rw [e3, sum_ite, sum_const_zero, add_zero]
  congr 1
  ext i; simp; omega

/-- The new claim in a lane is the test of `h = H'` at the coin. -/
theorem laneClaim_fold_iff (K lo len m : ℕ) (u v : ℕ → Ext (Fin κ → Fq)) (a b : Ext (Fin κ → Fq)) (Hv : ℕ → Ext (Fin κ → Fq))
    (r : Ext Fq) (s : Fin κ) :
    LaneClaim s m (fun p => interp lo (K + 1 - lo) (fun c => chunk K len u a c p) r)
        (fun p => interp lo (K + 1 - lo) (fun c => chunk K len v b c p) r) (interp lo (2 * K + 1 - 2 * lo) Hv r) ↔
      (∑ p ∈ range m, chunkPoly K lo len u a s p * chunkPoly K lo len v b s p).eval r.ev =
        (Lagrange.interpolate (Ico lo (lo + (2 * K + 1 - 2 * lo))) (Nat.cast : ℕ → F16)
          fun c => ((Hv c).lane s).ev).eval r.ev := by
  simp only [LaneClaim, ev_lane_interp, eval_finset_sum, eval_mul, chunkPoly]

theorem foldH_natDegree {K lo : ℕ} (hK16 : K ≤ 16) (hlo : lo ≤ 1) (Hv : ℕ → Ext (Fin κ → Fq)) (s : Fin κ) :
    (Lagrange.interpolate (Ico lo (lo + (2 * K + 1 - 2 * lo))) (Nat.cast : ℕ → F16) fun c => ((Hv c).lane s).ev).natDegree ≤
      2 * K := by
  have h1 := Lagrange.degree_interpolate_le (fun c => ((Hv c).lane s).ev)
    (nodes_injOn (lo := lo) (n := 2 * K + 1 - 2 * lo) (by unfold q; omega))
  have h2 : (#(Ico lo (lo + (2 * K + 1 - 2 * lo))) - 1 : ℕ) ≤ 2 * K := by rw [Nat.card_Ico]; omega
  exact (natDegree_le_of_degree_le h1).trans h2

theorem foldh_natDegree {K lo len m : ℕ} (hK16 : K ≤ 16) (hlo : lo ≤ 1) (u v : ℕ → Ext (Fin κ → Fq)) (a b : Ext (Fin κ → Fq))
    (s : Fin κ) : (∑ p ∈ range m, chunkPoly K lo len u a s p * chunkPoly K lo len v b s p).natDegree ≤ 2 * K := by
  refine natDegree_sum_le_of_forall_le _ _ fun p _ => natDegree_mul_le.trans ?_
  have := chunkPoly_natDegree (K := K) (lo := lo) (len := len) (by unfold q; omega) (by omega) u a s p
  have := chunkPoly_natDegree (K := K) (lo := lo) (len := len) (by unfold q; omega) (by omega) v b s p
  omega

/-- If the claim before the fold is false in a lane, the fold's kept values give another polynomial than the true one. -/
theorem foldH_ne {K lo len m : ℕ} (hK : 1 ≤ K) (hK16 : K ≤ 16) (hlo : lo ≤ 1) (hlen : len ≤ m * K)
    (u v : ℕ → Ext (Fin κ → Fq)) (a b z : Ext (Fin κ → Fq)) (Hv : ℕ → Ext (Fin κ → Fq)) (hHv : Hv K = z - ∑ c ∈ Ico 1 K, Hv c)
    (s : Fin κ) (hs : ¬ LaneClaim s len u v z) :
    Lagrange.interpolate (Ico lo (lo + (2 * K + 1 - 2 * lo))) (Nat.cast : ℕ → F16) (fun c => ((Hv c).lane s).ev) ≠
      ∑ p ∈ range m, chunkPoly K lo len u a s p * chunkPoly K lo len v b s p := by
  intro he
  apply hs
  have h1 := sum_chunks (m := m) (lo := lo) hK (by unfold q; omega) hlo hlen u v a b s
  simp only [← eval_mul, ← eval_finset_sum] at h1
  rw [LaneClaim, ← h1, sum_congr rfl fun c hc => by rw [← he]]
  have node : ∀ c ∈ Ico 1 (K + 1), (Lagrange.interpolate (Ico lo (lo + (2 * K + 1 - 2 * lo))) (Nat.cast : ℕ → F16)
      (fun c => ((Hv c).lane s).ev)).eval (c : F16) = ((Hv c).lane s).ev := fun c hc =>
    Lagrange.eval_interpolate_at_node _ (nodes_injOn (by unfold q; omega)) (by simp at hc ⊢; omega)
  rw [sum_congr rfl node, sum_Ico_succ_top (by omega), hHv]
  simp

/-- The coins at which a polynomial vanishes. -/
def rootsOf (P : F16[X]) : Finset (Ext Fq) := univ.filter fun δ : Ext Fq => P.eval δ.ev = 0
theorem mem_rootsOf {P : F16[X]} {δ : Ext Fq} : δ ∈ rootsOf P ↔ P.eval δ.ev = 0 := by simp [rootsOf]
theorem card_rootsOf {P : F16[X]} (hP : P ≠ 0) : #(rootsOf P) ≤ P.natDegree := card_roots_ext hP

theorem safe_fold_coin {off : ℕ} (K lo len m f j : ℕ) (u v : ℕ → Ext (Fin κ → Fq)) (a b z : Ext (Fin κ → Fq))
    (Hv : ℕ → Ext (Fin κ → Fq)) (hHv : Hv K = z - ∑ c ∈ Ico 1 K, Hv c)
    (k : ℕ → Ext Fq → (ℕ → Ext (Fin κ → Fq)) → (ℕ → Ext (Fin κ → Fq)) → Ext (Fin κ → Fq) → Plan κ (Fin κ → Fq) α)
    (P : α → Prop) (hK : 1 ≤ K) (hK16 : K ≤ 16) (hlo : lo ≤ 1) (hlen : len ≤ m * K)
    (hk : ∀ r, Safe off (fun a' => P a' ∧ ∀ s, LaneClaim s m (fun p => interp lo (K + 1 - lo) (fun c => chunk K len u a c p) r)
        (fun p => interp lo (K + 1 - lo) (fun c => chunk K len v b c p) r) (interp lo (2 * K + 1 - 2 * lo) Hv r))
      (k j r (fun p => interp lo (K + 1 - lo) (fun c => chunk K len u a c p) r)
        (fun p => interp lo (K + 1 - lo) (fun c => chunk K len v b c p) r) (interp lo (2 * K + 1 - 2 * lo) Hv r))) :
    Safe off (fun a' => P a' ∧ ∀ s, LaneClaim s len u v z)
      (.coin (.coin (f + 1)) fun r => if IsNode lo (2 * K + 1 - 2 * lo) r then .stop else
        k j r (fun p => interp lo (K + 1 - lo) (fun c => chunk K len u a c p) r)
          (fun p => interp lo (K + 1 - lo) (fun c => chunk K len v b c p) r) (interp lo (2 * K + 1 - 2 * lo) Hv r)) := by
  let hP (s : Fin κ) : F16[X] := ∑ p ∈ range m, chunkPoly K lo len u a s p * chunkPoly K lo len v b s p
  let HP (s : Fin κ) : F16[X] :=
    Lagrange.interpolate (Ico lo (lo + (2 * K + 1 - 2 * lo))) (Nat.cast : ℕ → F16) fun c => ((Hv c).lane s).ev
  let B : Finset (Ext Fq) := if hs : ∃ s, ¬ LaneClaim s len u v z then rootsOf (HP hs.choose - hP hs.choose) else ∅
  refine safe_coin (Q := fun r a' => P a' ∧ ¬ IsNode lo (2 * K + 1 - 2 * lo) r ∧
      ∀ s, LaneClaim s m (fun p => interp lo (K + 1 - lo) (fun c => chunk K len u a c p) r)
        (fun p => interp lo (K + 1 - lo) (fun c => chunk K len v b c p) r) (interp lo (2 * K + 1 - 2 * lo) Hv r))
    B ?_ (fun r => ?_) ?_
  · show #B ≤ 32
    by_cases hs : ∃ s, ¬ LaneClaim s len u v z
    · have hne : HP hs.choose - hP hs.choose ≠ 0 :=
        sub_ne_zero.2 (foldH_ne hK hK16 hlo hlen u v a b z Hv hHv _ hs.choose_spec)
      rw [show B = rootsOf (HP hs.choose - hP hs.choose) from dif_pos hs]
      refine (card_rootsOf hne).trans ((natDegree_sub_le _ _).trans ?_)
      have h1 : (HP hs.choose).natDegree ≤ 2 * K := foldH_natDegree hK16 hlo Hv hs.choose
      have h2 : (hP hs.choose).natDegree ≤ 2 * K := foldh_natDegree hK16 hlo u v a b hs.choose
      exact max_le (by omega) (by omega)
    · rw [show B = ∅ from dif_neg hs, card_empty]; exact Nat.zero_le _
  · by_cases hn : IsNode lo (2 * K + 1 - 2 * lo) r
    · rw [if_pos hn]; exact safe_stop _ _
    · rw [if_neg hn]; exact (hk r).mono fun a' h => ⟨h.1, hn, h.2⟩
  · rintro r hr a' ⟨hPa, -, hcl⟩
    refine ⟨hPa, ?_⟩
    by_contra hall
    push_neg at hall
    have hs : ∃ s, ¬ LaneClaim s len u v z := hall
    have hr' : (HP hs.choose - hP hs.choose).eval r.ev ≠ 0 := by
      intro h0; apply hr; rw [show B = rootsOf (HP hs.choose - hP hs.choose) from dif_pos hs, mem_rootsOf]; exact h0
    apply hr'
    have := (laneClaim_fold_iff K lo len m u v a b Hv r hs.choose).1 (hcl hs.choose)
    rw [eval_sub, ← this, sub_self]
end GyreHelped.Engine

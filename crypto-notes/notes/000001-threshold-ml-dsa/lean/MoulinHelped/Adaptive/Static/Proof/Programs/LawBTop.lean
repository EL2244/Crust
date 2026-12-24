-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.LawBTop`.
import Moulin.Proof.Links.Name.RedrawCount
import Moulin.Proof.Signer.Whole.FrameMean
import MoulinHelped.Adaptive.Static.Proof.Programs.LawB
import MoulinHelped.Adaptive.Static.Proof.Programs.LawBKeep
open Common Moulin Moulin.Base MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

theorem map_val_true {inst : Fintype {b : SpaceB // True}} {ne : Nonempty {b : SpaceB // True}} :
    (@unif {b : SpaceB // True} inst ne).map Subtype.val = unif SpaceB := by
  refine PMF.ext fun c => ?_
  rw [PMF.map_apply, tsum_eq_single (⟨c, trivial⟩ : {b : SpaceB // True}) (fun a ha => by
    rw [if_neg fun e => ha (Subtype.ext e.symm)])]
  rw [if_pos rfl]
  simp only [unif, unif, PMF.uniformOfFintype_apply]
  have hc : ∀ inst : Fintype {b : SpaceB // True}, @Fintype.card _ inst = Fintype.card SpaceB :=
    fun inst => @Fintype.card_congr _ _ inst _ (Equiv.subtypeUnivEquiv fun _ => trivial)
  rw [hc]
theorem batch_rhs (r : Row) (K : ℕ) (ys : List (List Fp)) :
    ((nth <$> unif (Fin 2816 → Fp)) >>= fun m => (each 8 fun _ => unif (Block × (Fin 4 → Coin × Fp))) >>= fun z => pure (batchFirst r (toldOf K ys) m z)) = (unif SpaceB).map (fun b : SpaceB => batchFirst r (toldOf K ys) (nth b.1) b.2) := by
  refine Up.ext_mean fun g => ?_
  simp only [Up.mean_bind', Up.mean_map', Up.mean_pure', Up.each_unif, Up.mean_map]
  rw [Up.mean_unif_prod]
theorem batch_try {K : ℕ} {ys : List (List Fp)} {E : ℕ → Fp} {b : SpaceB} (hK32 : K ≤ 32) (hdiv : 4 ∣ K) (hP : PartsB K ys E b) (τ : ℕ)
    (ht : toldOf K ys τ) : (zOf K ys E (.ofNat 8 (τ / 4))).1 = (b.2 (.ofNat 8 (τ / 4))).1 ∧
      (zOf K ys E (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ) = (b.2 (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ) := by
  have hτ := ht.1
  have e1 : ((Fin.ofNat 8 (τ / 4) : Fin 8) : ℕ) = τ / 4 := by simp; omega
  have e2 : ((Fin.ofNat 4 τ : Fin 4) : ℕ) = τ % 4 := by simp
  have e3 : 4 * (τ / 4) + τ % 4 = τ := by omega
  refine ⟨?_, ?_⟩
  · show blockOf E ((Fin.ofNat 8 (τ / 4) : Fin 8) : ℕ) = _
    rw [e1, hP.1 _ (by omega)]; rfl
  · show (coinOf K E (4 * ((Fin.ofNat 8 (τ / 4) : Fin 8) : ℕ) + ((Fin.ofNat 4 τ : Fin 4) : ℕ)), _) = _
    rw [e1, e2, e3]
    obtain ⟨k, hs⟩ := Option.isSome_iff_exists.1 ht.2
    refine Prod.ext (hP.2.1 τ hτ) ?_
    show ((((selOf ys τ).elim 0 (gateVal K E)) : ℕ) : Fp) = (tryB b τ).2
    rw [hs]
    show ((gateVal K E k : ℕ) : Fp) = (tryB b τ).2
    rw [hP.2.2 τ hτ k hs, ZMod.natCast_zmod_val]
theorem batch_joined {r : Row} {y : Vals} {K : ℕ} {live : ℕ → ℕ} {ys : List (List Fp)} {Fr : Bool → ℕ → Prop}
    {base : Dealt} (hK32 : K ≤ 32) (hdiv : 4 ∣ K) :
    ∀ a b, FibB K live ys y Fr base a b → (SqB K y (mergeWith Fr base a) ∧
      CondB K live ys (progSignAt y (mergeWith Fr base a)) (mergeWith Fr base a)) ∧ True ∧
      batchFirst r (toldOf K ys) (mOf K (mergeWith Fr base a)) (zOf K ys (progSignAt y (mergeWith Fr base a))) =
        batchFirst r (toldOf K ys) (nth b.1) b.2 := by
  intro a b h
  refine ⟨⟨h.1, h.2.1⟩, trivial, ?_⟩
  obtain ⟨-, -, hmv, hP⟩ := h
  refine batchFirst_congr r _ (funext fun k => ?_) (batch_try hK32 hdiv hP)
  unfold mOf
  split_ifs with hk
  · rw [hmv k hk]
  · simp only [nth, dif_neg hk]
set_option linter.constructorNameAsVariable false in
theorem batch_left {r : Row} {y : Vals} {K : ℕ} {live : ℕ → ℕ} {ys : List (List Fp)} {Fr : Bool → ℕ → Prop} {base : Dealt}
    (hK4 : 4 ≤ K) (hK32 : K ≤ 32) (hdiv : 4 ∣ K) (hlive : ∀ i < K, live i < 2 * K)
    (hinj : ∀ i < K, ∀ j < K, live i = live j → i = j) (hFs : ∀ n < 62716 * K, Fr false n)
    (hFl : ∀ i < K, ∀ g < 2816, Fr true (2816 * live i + g)) (hFm : ∀ k < 2816, Fr true (5632 * K + k))
    (hy : ∀ n < 62716 * K, (y n).1 ≠ 0) {x₀ : Fresh} (hx₀ : SqB K y (mergeWith Fr base x₀) ∧
      CondB K live ys (progSignAt y (mergeWith Fr base x₀)) (mergeWith Fr base x₀)) :
    ∀ a, (SqB K y (mergeWith Fr base a) ∧ CondB K live ys (progSignAt y (mergeWith Fr base a)) (mergeWith Fr base a)) →
      #{b : SpaceB | FibB K live ys y Fr base a b} = #{b : SpaceB | FibB K live ys y Fr base x₀ b} := by
  intro a ha
  refine Finset.card_nbij' (setB K ys (progSignAt y (mergeWith Fr base x₀)) (mvOf K Fr base x₀))
    (setB K ys (progSignAt y (mergeWith Fr base a)) (mvOf K Fr base a)) ?_ ?_ ?_ ?_
  · intro b hb; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢; exact setB_fib hK32 hx₀ b
  · intro b hb; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢; exact setB_fib hK32 ha b
  · intro b hb; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb; exact setB_setB hK32 hb _ _
  · intro b hb; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb; exact setB_setB hK32 hb _ _
set_option linter.constructorNameAsVariable false in
theorem batch_right {r : Row} {y : Vals} {K : ℕ} {live : ℕ → ℕ} {ys : List (List Fp)} {Fr : Bool → ℕ → Prop} {base : Dealt}
    (hK4 : 4 ≤ K) (hK32 : K ≤ 32) (hdiv : 4 ∣ K) (hlive : ∀ i < K, live i < 2 * K)
    (hinj : ∀ i < K, ∀ j < K, live i = live j → i = j) (hFs : ∀ n < 62716 * K, Fr false n)
    (hFl : ∀ i < K, ∀ g < 2816, Fr true (2816 * live i + g)) (hFm : ∀ k < 2816, Fr true (5632 * K + k))
    (hy : ∀ n < 62716 * K, (y n).1 ≠ 0) (b₀ : SpaceB) :
    ∀ b : SpaceB, True → #{a : Fresh | FibB K live ys y Fr base a b} = #{a : Fresh | FibB K live ys y Fr base a b₀} := by
  intro b _
  refine Finset.card_nbij' (moveB K live ys b b₀) (moveB K live ys b₀ b) ?_ ?_ ?_ ?_
  · intro a ha; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    exact move_fib hK4 hK32 hdiv hlive hinj hFs hFl hFm hy ha
  · intro a ha; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    exact move_fib hK4 hK32 hdiv hlive hinj hFs hFl hFm hy ha
  · intro a _; exact moveB_moveB K live ys b b₀ a
  · intro a _; exact moveB_moveB K live ys b₀ b a

set_option linter.constructorNameAsVariable false in
theorem lawBatch' : LawBatch := by
  intro r y K live ys Fr base hK4 hK32 hdiv hlive hinj hFs hFl hFm _ hy hne
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nonempty {a : Fresh // SqB K y (mergeWith Fr base a) ∧
      CondB K live ys (progSignAt y (mergeWith Fr base a)) (mergeWith Fr base a)} := ⟨⟨x₀, hx₀⟩⟩
  have e1 : ∀ p : Fresh → Prop, given (unif Fresh) p = given (unif Fresh) p :=
    fun p => rfl
  rw [e1, Names.given_flat, batch_rhs]
  obtain ⟨b₀⟩ : Nonempty SpaceB := ⟨(0, fun _ => ((fun _ => false, fun _ => (fun _ => false, fun _ => false)),
    fun _ => ((fun _ => ⟨0, by positivity⟩, fun _ => false), 0)))⟩
  have : Nonempty {b : SpaceB // True} := ⟨⟨b₀, trivial⟩⟩
  have hm : #{b : SpaceB | FibB K live ys y Fr base x₀ b} ≠ 0 := Finset.card_ne_zero.2
    ⟨setB K ys (progSignAt y (mergeWith Fr base x₀)) (mvOf K Fr base x₀) b₀, by simpa using setB_fib hK32 hx₀ b₀⟩
  exact (Names.law_of_joint (A := Fresh) (B := SpaceB)
    (p := fun a => SqB K y (mergeWith Fr base a) ∧ CondB K live ys (progSignAt y (mergeWith Fr base a)) (mergeWith Fr base a))
    (p' := fun _ => True) (FibB K live ys y Fr base) (f := fun a => batchFirst r (toldOf K ys) (mOf K (mergeWith Fr base a)) (zOf K ys (progSignAt y (mergeWith Fr base a))))
    (f' := fun b : SpaceB => batchFirst r (toldOf K ys) (nth b.1) b.2)
    (batch_joined (r := r) hK32 hdiv) hm (batch_left (r := r) hK4 hK32 hdiv hlive hinj hFs hFl hFm hy hx₀)
    (batch_right (r := r) hK4 hK32 hdiv hlive hinj hFs hFl hFm hy b₀)).trans (congrArg _ map_val_true)
end MoulinHelped.Adaptive.Prog

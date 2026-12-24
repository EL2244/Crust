import Block.Signer.Proof.Chain.DitherEval
/-! # One call on an attempt, with the dither drawn late and with the response drawn first -/
open Common Shared.Gauss Moulin.Proof.Lines Moulin.Proof.Lines.Chain Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain.Dither
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit] [BlockSigner.Chain.Steer]
noncomputable section
namespace BlockSigner.Chain.Dith
open Classical Function Shared.Games
open scoped ENNReal
open Shared.Gauss (Chal)
open Moulin (Fp)
variable {r : Row} (s : Pair) {A : Mat} (hF : Fitted r)

include hF in
theorem block_le (G : Smooth A) (p : Kit.Pub) (a : Slot → Both Fp) (Ψ : (Slot → Attempt) → ℝ≥0∞) : mean (realBlock r p a) Ψ ≤
    .ofReal dithered ^ Kit.m * mean (made p a) fun τ => mean (each Kit.m fun k => unseen r s A k (τ k)) Ψ := by
  let one (b : Kit.Sec) (i : Slot) (u : Coin × Fp) (d : Pair) : Attempt :=
    let e := residue r (modP (Kit.src.nonce p b i) - a i) d
    ⟨Kit.src.nonce p b i, u.1.gn, u.2, a i, e, d + e, .made⟩
  have l : mean (realBlock r p a) Ψ = mean (unif Kit.Sec) fun b =>
      mean (each Kit.m fun i => (unif (Coin × Fp)).bind fun u => (dither r).map (one b i u)) Ψ := by
    rw [realBlock, mean_bind, mean_unif_prod]
    refine congrArg _ (funext fun b => ?_)
    rw [Core.Late.mean_each_two, Core.unif_each]
    exact congrArg _ (funext fun u => mean_map ..)
  have e : (mean (made p a) fun τ => mean (each Kit.m fun k => unseen r s A k (τ k)) Ψ) = mean (unif Kit.Sec) fun b =>
      mean (each Kit.m fun i => (unif (Both Fp)).bind fun e => unseen r s A i (blank (Kit.src.nonce p b i) (a i) e)) Ψ := by
    rw [made, mean_map, mean_unif_prod]
    refine congrArg _ (funext fun b => ?_)
    rw [Core.each_bind, mean_bind, Core.unif_each]
    rfl
  rw [l, e, ← mean_mul]
  refine mean_mono _ fun b _ => mean_each_le (fun i F => ?_) Ψ
  rw [mean_bind, mean_bind]
  calc _ ≤ mean (unif (Coin × Fp)) fun u => _ := mean_mono _ fun u _ => (mean_map ..).trans_le
        (try_le hF (Kit.src.nonce p b i) (a i) G fun e y => F ⟨Kit.src.nonce p b i, u.1.gn, u.2, a i, e, y, .made⟩)
    _ = _ := by
      rw [mean_mul, mean_comm]
      refine congrArg _ (congrArg _ (funext fun e => ?_))
      rw [mean_made F rfl, mean_comm]
      rfl
section
variable {C : Caps} {g : Bytes → Out} {pk : PK} {n : ℕ} {i : Slot}
include hF in
theorem split_first (f m aw sh) : LocLe (unseen r s pk.A i) (stripped i) (ditherWeight C n)
    (first1 C (muOf g pk m) (real1 g pk f m aw sh)) (first1 C (muOf g pk m) (split1 g pk f m aw sh)) := by
  refine le_first (keeps_unseen _ _ _ i) (keeps_stripped i) fun Ψ Ψ' H τ mus set h _ => ?_
  rw [mean_made _ h, stripped, mean_pure, split1, mean_map, ← mean_mul]
  refine mean_mono _ fun w _ => ?_
  have := H (some w) { τ with stage := .opened (muOf g pk m set) w (pickOf g f pk.A set (muOf g pk m set) (digits w aw sh)) }
    (muOf g pk m set :: mus) set
  rw [mean_opened _ rfl, stripped, mean_pure] at this
  refine le_of_eq_of_le (mean_congr _ fun u _ => mean_congr _ fun y hy => ?_) this
  have e : image pk.A (back r τ y) = w := (image_back ..).trans (by_contra fun n => hy (blur_off hF n))
  simp only [real1, mean_pure, e]
  rfl
theorem split_second (c) : LocLe (unseen r s A i) (stripped i) (ditherWeight C n)
    (second c (real2 s r c)) (second c fun _ => unif Fp) := by
  refine le_second (keeps_unseen _ _ _ i) (keeps_stripped i) fun Ψ Ψ' H τ mus set mu w p h => ?_
  rw [mean_opened _ h, stripped, mean_pure, ← mean_mul, mean_unif_prod]
  refine le_of_eq_of_le (mean_congr _ fun u _ =>
    (mean_unif_equiv (Equiv.subRight (logRatio r τ.x s c + u.gn : Fp)) _).symm) ?_
  rw [mean_comm]
  refine mean_mono _ fun gv _ => ?_
  have := H (some gv) { τ with stage := .gated mu w p c gv } mus set
  rw [mean_gated _ rfl, stripped, mean_pure] at this
  refine le_of_eq_of_le (mean_congr _ fun u _ => mean_congr _ fun y _ => ?_) this
  simp only [real2, mean_pure, Equiv.subRight_apply, add_sub_cancel]
  rfl
include hF in
theorem split_third : LocLe (unseen r s pk.A i) (stripped i) (ditherWeight C n)
    (third (real3 s r)) (third (split3 s r pk (image pk.A s))) := by
  refine le_third (keeps_unseen _ _ _ i) (keeps_stripped i) fun Ψ Ψ' H τ mus set mu w p gv h => ?_
  rw [mean_gated _ h, stripped, mean_pure, split3, mean_bind, ← mean_mul, ← Numbers.image_scale]
  refine mean_mono _ fun u _ => ?_
  rw [mean_map, blur_shift hF (v := (scale p.c s.1, scale p.c s.2)), mean_map, ← mean_mul]
  refine mean_mono _ fun y _ => ?_
  have e : modq ((back r τ y).1 + scale p.c s.1) = modq (y + (scale p.c s.1, scale p.c s.2)).1 := funext fun k =>
    (Int.cast_add ..).trans ((congrArg (· + _) (cast_back ..)).trans (Int.cast_add ..).symm)
  have := H (some (if Accepts r gv (gv - (logRatio r τ.x s p.c + u.gn)) then
    some (modq (y + (scale p.c s.1, scale p.c s.2)).1) else none))
    { τ with gn := u.gn, gr := gv - (logRatio r τ.x s p.c + u.gn), y := back r τ y, stage := .done } mus set
  rw [mean_done _ rfl, stripped, mean_pure] at this
  simp only [real3, mean_pure, e]
  exact this
end

theorem points_injective {f A wt} (h : Injective (Steer.high f A wt)) (mu) : Injective (points f A mu wt) := fun _ _ e =>
  h (w1Encode_injective (List.append_cancel_left e))
theorem point_ne_take (f A mu wt j) (o : Out) : points f A mu wt j ≠ take 48 o := fun e => by
  have := congrArg List.length e
  rw [points, List.length_append, w1Encode_form, bitPack_length, take, List.length_take] at this
  omega
theorem pick_put (G : Good A) (g f set mu wt) (o : Fin 16 → Out) :
    pickOf g f A (Chain.written set f A mu wt o) mu wt = pickAt g f A set wt o := by
  by_cases h : Steer.Refuses f A wt
  · simp only [pickOf, pickAt, chosen, if_pos h]
  have at_point (j) : rd g (set.put (points f A mu wt) o) (points f A mu wt j) = o j := by
    rw [rd, Cover.put, writes_at o (points_injective (G.2 f wt h) mu) _ (List.mem_finRange j)]; rfl
  have at_take (v) : rd g (set.put (points f A mu wt) o) (take 48 v) = rd g set (take 48 v) := by
    rw [rd, Cover.put, writes_off o _ fun j _ => point_ne_take f A mu wt j v]; rfl
  simp only [pickOf, pickAt, Chain.written, if_neg h, at_point, at_take]
include hF in
theorem swap_first (G : Good A) (C : Caps) (g rho t1 i f m aw sh n) :
    LocLe (stripped i) (drawn r s A i) (swapWeight C n)
      (first1 C (muOf g ⟨rho, A, t1⟩ m) (set1 g ⟨rho, A, t1⟩ f m aw sh))
      (first1 C (muOf g ⟨rho, A, t1⟩ m) (early1 g r ⟨rho, A, t1⟩ (image A s) f m aw sh)) := by
  refine le_first (keeps_stripped i) (keeps_drawn _ s A i) fun Ψ Ψ' H τ mus set e l => ?_
  simp only [stripped, drawn_made _ s A e, set1, early1, mean_pure, mean_map, mean_bind, pick_put G]
  rw [mean_comm, ← mean_mul, weight_succ n l]
  refine mean_mono _ fun o _ => ?_
  generalize muOf g ⟨rho, A, t1⟩ m set = mu
  have after (w Z) := H (some w) { τ with y := Z, stage := .opened mu w (pickAt g f A set (digits w aw sh) o) }
    (mu :: mus) (Chain.written set f A mu (digits w aw sh) o)
  cases pick : first fun j => sampleInBall (rd g set (take 48 (o j))) with
  | none =>
    simp only [stripped, drawn, pickAt, chosen, pick, Option.map_none, ite_self, mean_pure, List.length_cons, Option.elim_none] at after ⊢
    refine le_trans ?_ (mul_le_mul_left (le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 one_le_swapped)) _)
    rw [← mean_mul]
    refine (mean_const _ _).symm.trans_le (mean_mono _ fun Z _ => ?_)
    rw [← mean_mul]
    exact mean_mono _ fun w _ => after w Z
  | some j =>
    simp only [Option.elim_some, mean_pure]
    have one (w) : Ψ (some w, { strip τ with stage := .opened mu w (pickAt g f A set (digits w aw sh) o) }, mu :: mus,
        Chain.written set f A mu (digits w aw sh) o) ≤ swapWeight C n (mus.length + 1) *
        mean (blur r A (centre r τ) (w + scale (sampleInBall (rd g set (take 48 (o j)))) (image A s))) fun Z =>
          Ψ' (some w, { τ with y := Z, stage := .opened mu w (pickAt g f A set (digits w aw sh) o) }, mu :: mus,
            Chain.written set f A mu (digits w aw sh) o) := by
      by_cases h : Steer.Refuses f A (digits w aw sh)
      · rw [← mean_mul]
        refine (mean_const _ _).symm.trans_le (mean_mono _ fun Z _ => ?_)
        have := after w Z
        simp only [stripped, drawn, pickAt, chosen, if_pos h, mean_pure, List.length_cons] at this ⊢
        exact this
      · have := after w 0
        simp only [stripped, drawn, pickAt, chosen, if_neg h, pick, Option.map_some, mean_pure, mean_map, List.length_cons] at this ⊢
        exact this
    refine (mean_mono _ fun w _ => one w).trans ?_
    rw [mean_mul, mul_assoc]
    exact mul_le_mul_right (swap_le hF (μ := centre r τ) G.1 _ _) _
end BlockSigner.Chain.Dith

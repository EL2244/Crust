import Moulin.Proof.Chain.DitherSwap
import Moulin.Proof.Signer.U.Spec
open Shared.Games.Lifted Moulin.Proof.Chain.Dither
noncomputable section
namespace Moulin.Proof.Firm.Swap
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Chain.Dither
open Shared.Gauss (Chal)
open Shared.Gauss.Numbers (RealPair gaussAt coin)
open scoped ENNReal
attribute [local irreducible] least moved first

section Kernel
variable (r : Row) (s : Pair) (A : Mat)
def zLaw (i : Fin 4) (μ : RealPair) (w : Vec 6 Fq) (p : Option Pick) (acc : Bool) : PMF Pair :=
  (if acc then p else none).elim (gaussAt (width r.d1) (width r.d2) μ) fun p => blur r A i μ (w + scale p.c (image A s))
def coins (i : Fin 4) (τ : Attempt) (w : Vec 6 Fq) (p : Option Pick) (gv : Fp) : PMF Attempt := (coin (rate r gv)).bind fun acc =>
  (zLaw r s A i (centre r τ) w p acc).map fun Z => { τ with gn := acc.toNat, gr := gv, y := Z }
def ahead : Kernel := fun i τ => match τ.stage with
  | .made => PMF.pure (strip τ)
  | .opened _ w p => (unif Fp).bind (coins r s A i τ w p)
  | .gated _ w p _ gv => coins r s A i τ w p gv
  | .done => PMF.pure τ
theorem coins_stage {i τ w p gv b} (h : b ∈ (coins r s A i τ w p gv).support) : b.stage = τ.stage := by
  obtain ⟨acc, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨Z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; rfl
theorem keeps_ahead (i) : Keeps (ahead r s A i) := fun τ b h => by
  unfold ahead at h
  split at h
  · exact (PMF.mem_support_pure_iff _ _).1 h ▸ rfl
  · obtain ⟨gv, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact coins_stage r s A h
  · exact coins_stage r s A h
  · exact (PMF.mem_support_pure_iff _ _).1 h ▸ rfl
theorem ahead_made {i τ} (h : τ.stage = .made) : ahead r s A i τ = PMF.pure (strip τ) := by simp only [ahead, h]
end Kernel

section Form
variable (C : Caps) (g : Bytes → Out) (r : Row) (pk : PK) (T : Vec 6 Fq)
def soon1 (m : Bytes) (aw : Fin 768 → Fp) (sh : Digits) (τ : Attempt) (set : Cover) : PMF (Vec 6 Fq × Attempt × Cover) :=
  let mu := muOf g pk m set
  (unif Fp).bind fun gv => (coin (rate r gv)).bind fun acc => (unif (Fin 16 → Out)).bind fun o =>
    let c j := sampleInBall (rd g set (take 48 (o j)))
    (gaussAt (width r.d1) (width r.d2) (centre r τ)).bind fun Z =>
      ((if acc then first c else none).elim (unif _) fun j => PMF.pure (image pk.A Z - scale (c j) T)).map fun w =>
        (w, { τ with gn := acc.toNat, gr := gv, y := Z, stage := .opened mu w (pickAt g r pk.A set (digits w aw sh) o) },
          set.put (points r pk.A mu (digits w aw sh)) o)
def soon3 (τ : Attempt) (_ : Vec 6 Fq) (_ : Chal) (_ : Fp) : PMF (Option (Vec 5 Fq)) :=
  PMF.pure (if τ.gn = 1 then some (modq τ.y.1) else none)
theorem early_form (u : Use) (x : Attempts × Cover) (k : (keys x.1.blocks).Nodup) : ans (early C r pk T) g u x =
    form C g pk made (soon1 g r pk T) (fun _ τ => PMF.pure τ.gr) (fun _ => soon3) u x := by
  obtain ⟨⟨l, mus⟩, set⟩ := x
  have back {no i τ} (h : getL l no i = some τ) : putL l no i τ = l := put_get k h
  refine ext_mean fun F => ?_
  cases u <;> simp only [ans, early, Chain.simulate, form, onBlock, onTry, get_eq, put_eq]
  case block => split_ifs <;> simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure']
  case commit no i m aw sh =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> simp only [first1] <;> (try split_ifs) <;>
      simp only [fixed_bind', fixed_sample', fixed_pure', fixed_digest, fixed_balls, fixed_elim, mean_map, mean_bind,
        mean_pure, mean_pure', soon1, pickAt, back, h]
  case test no i c =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;>
      simp only [fixed_pure', mean_map, mean_pure, mean_pure', second, back, h]
  case release no i =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | ⟨_, _, _ | p, c, gv⟩ | _⟩ <;> simp only [third, soon3] <;>
      (try split_ifs) <;> simp only [fixed_pure', mean_map, mean_pure, mean_pure', back, h]
end Form

variable (r : Row) (s : Pair) (A : Mat)
theorem ahead_block (C : Caps) (no a) :
    Dither.Step stripped (ahead r s A) (swapWeight C) (onBlock C no (made a)) (onBlock C no (made a)) := by
  refine step_block (c := 1) (fun Ψ => ?_) (fun k τ b hb => ?_)
    (fun τ hτ k => (ahead_made r s A (made_blank hτ k).2).trans (congrArg _ (made_blank hτ k).1)) fun n m _ => (one_mul _).le
  · rw [one_mul]
    refine mean_mono _ fun τ hτ => le_of_eq ?_
    simp only [stripped, Shared.Gauss.Core.each_pmf_pure, mean_pure, (made_blank hτ _).1]
  · exact (PMF.mem_support_pure_iff _ _).1 hb ▸ rfl
theorem ahead_second (w : ℕ → ℝ≥0∞) (i c) :
    LocLe (stripped i) (ahead r s A i) w (second c fun _ => unif Fp) (second c fun τ => PMF.pure τ.gr) := by
  refine le_second (keeps_stripped i) (keeps_ahead r s A i) fun Ψ Ψ' H τ mus set mu x p e => ?_
  simp only [stripped, ahead, e, coins, mean_pure, mean_bind, mean_map]
  rw [← mean_mul]
  refine mean_mono _ fun gv _ => ?_
  have := H (some gv) { τ with stage := .gated mu x p c gv } mus set
  simp only [stripped, ahead, coins, mean_pure, mean_bind, mean_map] at this
  exact this
theorem ahead_third (w : ℕ → ℝ≥0∞) (rho t1 i) : LocLe (stripped i) (ahead r s A i) w
    (third (set3 r ⟨rho, A, t1⟩ (image A s) i)) (third soon3) := by
  refine le_third (keeps_stripped i) (keeps_ahead r s A i) fun Ψ Ψ' H τ mus set mu x p gv e => ?_
  simp only [stripped, ahead, e, coins, set3, soon3, mean_pure, mean_map, mean_bind]
  rw [← mean_mul]
  refine mean_mono _ fun acc _ => ?_
  have h (v Z) := H v { τ with gn := acc.toNat, gr := gv, y := Z, stage := .done } mus set
  simp only [stripped, ahead, mean_pure] at h
  rw [← mean_mul]
  cases acc
  · exact mean_le _ fun _ _ => (mean_const _ _).ge.trans (mean_mono _ fun Z _ => h (some none) Z)
  · exact mean_mono _ fun Z _ => h _ Z
theorem mean_four {α β γ δ : Type} (p : PMF α) (q : PMF β) (u : PMF γ) (v : γ → PMF δ) (X : α → β → γ → δ → ℝ≥0∞) :
    mean p (fun a => mean q fun b => mean u fun c => mean (v c) fun d => X a b c d) =
      mean u fun c => mean (v c) fun d => mean q fun b => mean p fun a => X a b c d :=
  calc _ = mean q fun b => mean u fun c => mean (v c) fun d => mean p fun a => X a b c d :=
      (mean_comm p q _).trans (mean_congr _ fun _ _ => (mean_comm p u _).trans (mean_congr _ fun c _ => mean_comm p (v c) _))
    _ = _ := (mean_comm q u _).trans (mean_congr _ fun c _ => mean_comm q (v c) _)
theorem law_le {cls : Class} {A : Mat} (G : Good cls A) (i μ) (b : Fin 16 → Vec 6 Fq) (J : Option (Fin 16))
    (Φ : Vec 6 Fq → Pair → ℝ≥0∞) : mean (unif (Vec 6 Fq)) (fun w =>
      mean (J.elim (gaussAt (width cls.row.d1) (width cls.row.d2) μ) fun j => blur cls.row A i μ (w + b j)) (Φ w)) ≤
    .ofReal swapped * mean (gaussAt (width cls.row.d1) (width cls.row.d2) μ) fun Z =>
      mean (J.elim (unif _) fun j => PMF.pure (image A Z - b j)) fun w => Φ w Z := by
  cases J with
  | none => exact (mean_comm _ _ _).trans_le (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 one_le_swapped))
  | some j => simp only [Option.elim_some, mean_pure]; exact Dither.swap_le G _ _
theorem zLaw_pick (g i μ w set wt o acc) : zLaw r s A i μ w (pickAt g r A set wt o) acc =
    (if acc then first fun j => sampleInBall (rd g set (take 48 (o j))) else none).elim (gaussAt (width r.d1) (width r.d2) μ)
      fun j => blur r A i μ (w + scale (sampleInBall (rd g set (take 48 (o j)))) (image A s)) := by
  unfold zLaw pickAt
  cases acc
  · rfl
  · simp only [if_true]
    generalize first (fun j => sampleInBall (rd g set (take 48 (o j)))) = J
    cases J <;> simp only [Option.map, Option.elim]
theorem ahead_first {cls : Class} {A : Mat} (G : Good cls A) (C : Caps) (g s rho t1 i m aw sh n) :
    LocLe (stripped i) (ahead cls.row s A i) (swapWeight C n)
      (first1 C (muOf g ⟨rho, A, t1⟩ m) (set1 g cls.row ⟨rho, A, t1⟩ m aw sh))
      (first1 C (muOf g ⟨rho, A, t1⟩ m) (soon1 g cls.row ⟨rho, A, t1⟩ (image A s) m aw sh)) := by
  refine le_first (keeps_stripped i) (keeps_ahead _ s A i) fun Ψ Ψ' H τ mus set e l => ?_
  simp only [stripped, ahead_made _ s A e, set1, soon1, mean_pure, mean_map, mean_bind, pick_put G.2]
  generalize muOf g ⟨rho, A, t1⟩ m set = mu
  have next (w o) := H (some w) { strip τ with stage := .opened mu w (pickAt g cls.row A set (digits w aw sh) o) }
    (mu :: mus) (set.put (points cls.row A mu (digits w aw sh)) o)
  have hc (X : Stage) : centre cls.row { strip τ with stage := X } = centre cls.row (strip τ) := rfl
  simp only [stripped, ahead, coins, mean_pure, mean_bind, mean_map, List.length_cons, zLaw_pick, hc] at next
  generalize centre cls.row (strip τ) = μ at next ⊢
  refine (mean_mono _ fun w _ => mean_mono _ fun o _ => next w o).trans ?_
  rw [weight_succ n l, mul_assoc]
  refine le_of_eq_of_le ((mean_congr _ fun w _ => mean_mul ..).trans (mean_mul ..)) (mul_le_mul_right ?_ _)
  refine (mean_four ..).trans_le (le_of_le_of_eq (mean_mono _ fun gv _ => ?_) (mean_mul ..))
  refine le_of_le_of_eq (mean_mono _ fun acc _ => ?_) (mean_mul ..)
  refine le_of_le_of_eq (mean_mono _ fun o _ => ?_) (mean_mul ..)
  exact law_le G i μ (fun j => scale (sampleInBall (rd g set (take 48 (o j)))) (image A s)) _ fun w Z =>
    Ψ' (some w, ⟨τ.x, acc.toNat, gv, τ.a, τ.e, Z, .opened mu w (pickAt g cls.row A set (digits w aw sh) o)⟩, mu :: mus,
      set.put (points cls.row A mu (digits w aw sh)) o)
theorem ahead_step (C : Caps) (g) (cls : Class) (rho A s u) (G : Good cls A) :
    Dither.Step stripped (ahead cls.row s A) (swapWeight C) (ans (code C .set s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u)
      (ans (early C cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u) :=
  step_form (a := ans (code C .set s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g)
    (a' := ans (early C cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g)
    (set_form C g s _ _ _) (early_form C g _ _ _) (ahead_block _ s A C)
    (fun i m aw sh n => ahead_first G C g s rho _ i m aw sh n) (fun i c _ => ahead_second _ s A _ i c)
    (fun i _ => ahead_third _ s A _ rho _ i) u
end Moulin.Proof.Firm.Swap

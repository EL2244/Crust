import Aggregate.Circuit.Proof.Fidelity.BoolFlow
import Aggregate.Circuit.Proof.Fidelity.BoolMap
import Aggregate.Circuit.Proof.Fidelity.BoolSkip
open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.BoolHalf

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.Fidelity.Tree

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K} {lb : R → ℕ → R} {C : Cn R} {B : Bool8 K E} {y : R}

def Has (φ : R →ₐ[K] E) (σ : ℕ → K) (l : List (Lc R)) (n : ℕ) (f : ℕ → E) : Prop :=
  l.length = n ∧ ∀ k < n, vals φ σ l k = f k

structure ZOk (φ : R →ₐ[K] E) (σ : ℕ → K) (C : Cn R) (n : ℕ) (Z : Zerocheck R) (z : R)
    (rt zo zt zy : ℕ → E) : Prop where
  what : Tab σ Z.what 7 (whatV C z)
  rt : Has φ σ Z.rt 8 rt
  zo : Has φ σ Z.zo n zo
  zt : Has φ σ Z.zt 8 zt
  zy : Has φ σ Z.zy 5 zy
  f : Z.f.length = 4
  moved : Z.moved.length = 3

theorem v_carried (a b c zo ub moved : List (Lc R)) (h : Lc R) : Spec X σ (do
    let t ← each X.O (List.range 3) fun j => do
      let q ← eqEval X.O ([a, b, c].getD j []) zo
      mul X.O q (nth ub j)
    let t ← dot X.O t moved
    assertEq X.O h t) fun _ => Walk.val φ σ h =
      vals φ σ ub 0 * eqPt a.length (vals φ σ a) (vals φ σ zo) * vals φ σ moved 0 +
      vals φ σ ub 1 * eqPt b.length (vals φ σ b) (vals φ σ zo) * vals φ σ moved 1 +
      vals φ σ ub 2 * eqPt c.length (vals φ σ c) (vals φ σ zo) * vals φ σ moved 2 := by
  refine (spec_each _ (fun j t => Walk.val φ σ t = eqPt ([a, b, c].getD j []).length
    (vals φ σ ([a, b, c].getD j [])) (vals φ σ zo) * vals φ σ ub j) _ fun j _ =>
      (v_eqEval (φ := φ) _ _).bind fun q => (v_mul (φ := φ) _ _).mono fun _ _ h hq => by
        rw [h, hq.2]; rfl).bind fun t => (v_dot (φ := φ) _ _).bind fun d =>
    (v_assertEq (φ := φ) _ _).mono fun _ _ h hd ht => ?_
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at ht
  obtain ⟨t0, _, h0, ⟨t1, _, h1, ⟨t2, _, h2, rfl, rfl⟩, rfl⟩, rfl⟩ := ht
  rw [h, hd.2]
  simp only [List.length_cons, List.length_nil, sum_range_succ, sum_range_zero]
  rw [show vals φ σ [t0, t1, t2] 0 = _ from h0, show vals φ σ [t0, t1, t2] 1 = _ from h1,
    show vals φ σ [t0, t1, t2] 2 = _ from h2]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

theorem v_final (L : Laws X lb) (F : FitsR X C (B.pull y)) (hy : φ y = B.Y) (zy f : List (Lc R))
    (c : Lc R) : Spec X σ (do
      let k ← zkAt X.O C zy
      let a ← mul X.O (nth f 0) (nth f 1)
      let b ← mul X.O (nth f 2) (nth f 3)
      assertMul k (add X.O a b) c) fun _ => zy.length = 5 →
      (∑ v ∈ range 32, eqv 5 (vals φ σ zy) v * B.zk v) *
        (vals φ σ f 0 * vals φ σ f 1 + vals φ σ f 2 * vals φ σ f 3) = Walk.val φ σ c :=
  (spec_zkAt L F zy).bind fun k => (v_mul (φ := φ) _ _).bind fun a => (v_mul (φ := φ) _ _).bind fun b =>
    (v_assertMul (φ := φ) _ _ _).mono fun _ _ h hb ha hk hl => by
      rw [← h, val_add, ha, hb, Walk.val, hk hl, map_sum]
      simp only [map_mul, Inner.map_eqv, Bool8.map_zk hy]
      rfl

variable [Fintype E]

theorem t_zerocheck (H : Steps X σ) (L : Laws X lb) (F : FitsR X C (B.pull y)) (hy : φ y = B.Y)
    (n lr0 : ℕ) (l0 l1 : Link R) (tau : List (Lc R)) (value : Lc R) :
    SpecT X σ (zerocheck X.O C n l0 l1 tau value) fun m Z m' => Z.zo.length = n ∧
      ∀ (l₀ l₁ : Inner.Link E) (p₁ : ℕ → E), Has φ σ l0.tau n l₀.pl → Has φ σ l1.tau n l₁.pl →
        Has φ σ tau n p₁ → l₀.val = Walk.val φ σ l0.value → l₁.val = Walk.val φ σ l1.value →
        ∃ z rt zo zt zy, ZOk φ σ C n Z z rt zo zt zy ∧ ∀ o m₂,
          Runs X (B.closing n lr0 l₀ l₁ (drop n p₁) (φ z) rt zo zt zy (vec 4 (vals φ σ Z.f))
            (Walk.val φ σ Z.cb) fun i => vals φ σ Z.moved i) (closingSteps X φ) m' o m₂ →
          Runs X (B.boolean n lr0 l₀ l₁ p₁ (Walk.val φ σ value)) (steps X φ n).tail m o m₂ := by
  refine monoT (bindT (t_chals H n) fun ro => bindT (t_chals H 7) fun rt =>
    bindT (t_readList (φ := φ) H 63) fun gs => bindT (t_chal H) fun z =>
    bindT (liftT (spec_whatAt z)) fun what => bindT (liftT (spec_skipEval L F gs what)) fun claim =>
    bindT (t_chals H 3) fun ub => bindT (liftT (v_dot (φ := φ) ub _)) fun h =>
    bindT (t_rounds (φ := φ) H 4 _ (fun c : Lc R × Lc R => (Walk.val φ σ c.1, Walk.val φ σ c.2)) pairs
      (fun k (c : E × E) (m : (E × E) × E × E) x =>
        (eqStep (vals φ σ ro) k c.1 m.1 x, Inner.plainStep k c.2 m.2 x)) _
      (fun k _ c m x => (v_gruen (φ := φ) _ _ _ _ _).bind fun a => (v_interp (φ := φ) _ _ _ _).bind
        fun b => .pure fun _ hb ha => Prod.ext ha hb) _) fun s1 =>
    bindT (t_readE H) fun cb => bindT (t_readEs H 3) fun moved =>
    bindT (liftT (v_carried (φ := φ) _ _ _ _ _ _ _)) fun _ =>
    bindT (t_rounds (φ := φ) H 2 _ (Walk.val φ σ) pair (eqStep (vals φ σ (cst X.O C.r0 :: rt))) _
      (fun k _ c m x => v_gruen (φ := φ) _ _ _ _ _) _) fun s2 =>
    bindT (t_rounds (φ := φ) H 3 _ (Walk.val φ σ) triple laneStep _
      (fun k _ c m x => v_cubic (φ := φ) _ _ _ _ _) _) fun s3 =>
    bindT (t_readEs H 4) fun f => bindT (liftT (v_final L F hy _ f _)) fun _ => pureT _) ?_
  rintro h1 m _ _ ⟨ro, m1, ⟨lro, dro⟩, rt, m2, ⟨lrt, drt⟩, gs, m3, ⟨-, rgs⟩, z, m4, dz, what, _,
    ⟨hw, rfl⟩, claim, _, ⟨⟨-, hc⟩, rfl⟩, ub, m5, ⟨lub, dub⟩, h, _, ⟨⟨-, hh⟩, rfl⟩, s1, m6, ⟨l1', r1⟩,
    cb, m7, rcb, moved, m8, ⟨lmv, rmv⟩, _, _, ⟨car, rfl⟩, s2, m9, ⟨l2, r2⟩, s3, m10, ⟨l3, r3⟩,
    f, m11, ⟨lf, rf⟩, _, _, ⟨fin, rfl⟩, rfl, rfl⟩
  simp only [List.length_reverse, List.length_range] at l1' l2 l3 r1 r2 r3
  refine ⟨by simp [l1'], fun l₀ l₁ p₁ a0 a1 a2 v0 v1 => ?_⟩
  let ro' := vals φ σ (ro ++ rt)
  let rt' : ℕ → E := fun k => if k = 0 then B.r0 else ro' (n + k - 1)
  have hrt : ∀ k < 8, vals φ σ (cst X.O C.r0 :: rt) k = rt' k := by
    intro k hk
    cases k with
    | zero => show φ (ev σ (cst X.O C.r0)) = B.r0; rw [ev_cst h1, F.r0, Bool8.map_r0]
    | succ k =>
      show vals φ σ rt k = vals φ σ (ro ++ rt) (n + (k + 1) - 1)
      rw [show n + (k + 1) - 1 = ro.length + k by omega, vals_right]
  let zo := upd (List.range n).reverse (s1.2.map (Walk.val φ σ)) ro'
  let zy := upd (List.range 5).reverse (s3.2.map (Walk.val φ σ)) 0
  have hzo : ∀ k < n, vals φ σ s1.2.reverse k = zo k := fun k hk => (upd_down l1' _ hk).symm
  have hzy : ∀ k < 5, vals φ σ s3.2.reverse k = zy k := fun k hk => (upd_down l3 _ hk).symm
  refine ⟨ev σ z, rt', zo, upd (List.range 8).reverse (s2.2.map (Walk.val φ σ)) rt', zy,
    ⟨hw, ⟨by simp [lrt], hrt⟩, ⟨by simp [l1'], hzo⟩, ⟨by simp [l2], fun k hk => (upd_down l2 _ hk).symm⟩,
      ⟨by simp [l3], hzy⟩, lf, lmv⟩, fun o m₂ hk => ?_⟩
  have len : (ro ++ rt).length = n + 7 := by simp [lro, lrt]
  refine (dro.append drt).runs len ?_
  rw [point_vec len]
  refine rgs _ _ _ _ ((dz.append dub).runs (by simp [lub]) ?_)
  have e1 : B.skip (fun i : Fin 63 => vals φ σ gs i) (Walk.val φ σ z) = Walk.val φ σ claim := by
    rw [Walk.val, Walk.val, hc _ hw, Bool8.map_skip]; rfl
  have e2 : vals φ σ ub 0 * l₀.val + vals φ σ ub 1 * l₁.val + vals φ σ ub 2 * Walk.val φ σ value =
      Walk.val φ σ h := by
    rw [hh, lub, v0, v1]; simp only [sum_range_succ, sum_range_zero, zero_add]; rfl
  have r1' := r1 ro'
  rw [boolRounds_congr (g := fun k (c : E × E) (m : (E × E) × E × E) x =>
    (eqStep ro' k c.1 m.1 x, Inner.plainStep k c.2 m.2 x)) (fun k hk => by
      funext c m x
      have : vals φ σ ro k = ro' k := (vals_left (by simpa [lro] using hk)).symm
      simp only [eqStep, this]), ← e1, ← e2] at r1'
  refine runs_bind r1' ((rcb.append rmv).runs (by simp [lmv]) (runs_chk ?_ ?_))
  · rw [a0.1, a1.1, a2.1, eqPt_congr a0.2 hzo, eqPt_congr a1.2 hzo, eqPt_congr a2.2 hzo] at car
    exact car
  have r2' := r2 rt'
  rw [boolRounds_congr (g := eqStep rt') (fun k hk => by
      funext c m x
      simp only [eqStep, hrt k (by simpa using hk)]), val_add] at r2'
  refine runs_bind r2' (runs_bind (r3 0) (rf.runs lf (runs_chk ?_ hk)))
  have := fin (by simp [l3])
  rw [eqv_ext hzy] at this
  exact this

end Aggregate.Iop.Fidelity.BoolHalf

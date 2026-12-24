import Aggregate.Circuit.Proof.Fidelity.BoolClosing
import Aggregate.Circuit.Proof.Fidelity.BoolZero
import Aggregate.Unregistered.Statement.Fidelity.Bool
open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.BoolHalf.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.Fidelity.Tree

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K} {lb : R → ℕ → R} {C : Cn R} {B : Bool8 K E} {y : R}

theorem t_seqSum {ι : Type} (f : ι → T R Unit) (c : ι → ℕ) (l : List ι)
    (h : ∀ i ∈ l, SpecT X σ (f i) fun m _ m' => Skips X (c i) m m') :
    SpecT X σ (seqT f l) fun m _ m' => Skips X (l.map c).sum m m' := by
  induction l with
  | nil => exact monoT (pureT _) fun _ _ _ _ h => ⟨[], by simp, h.2⟩
  | cons i l ih =>
    refine monoT (bindT (h i List.mem_cons_self) fun _ =>
      bindT (ih fun j hj => h j (List.mem_cons_of_mem _ hj)) fun _ => pureT _) ?_
    rintro - m _ _ ⟨_, _, h1, _, _, h2, -, rfl⟩
    exact h1.trans h2

theorem t_links (L : Laws X lb) (H : Steps X σ) (ls : List (Link R)) :
    SpecT X σ (eachT X.O ls (absorbLink X.O lb)) fun m _ m' =>
      Skips X (ls.map fun l => 6 + 4 * l.tau.length).sum m m' := by
  refine monoT (bindT (t_seqSum _ (fun l => 6 + 4 * l.tau.length) ls fun l _ =>
    monoT (bindT (liftT spec_flush) fun _ => t_absorbLink L H l) ?_) fun _ =>
    bindT (liftT spec_flush) fun _ => pureT _) ?_
  · rintro - m _ _ ⟨_, _, ⟨-, rfl⟩, h⟩
    exact h
  · rintro - m _ _ ⟨_, _, h, _, _, ⟨-, rfl⟩, -, rfl⟩
    exact h

structure ZOk (φ : R →ₐ[K] E) (σ : ℕ → K) (C : Cn R) (n : ℕ) (Z : Zerocheck R) (z : R)
    (rt zo zt zy : ℕ → E) : Prop where
  what : Tab σ Z.what 7 (whatV C z)
  rt : Has φ σ Z.rt 12 rt
  zo : Has φ σ Z.zo n zo
  zt : Has φ σ Z.zt 12 zt
  zy : Has φ σ Z.zy 5 zy
  f : Z.f.length = 4
  moved : Z.moved.length = 5

theorem v_carried (ts : List (List (Lc R))) (zo ub moved : List (Lc R)) (h : Lc R) : Spec X σ (do
    let t ← each X.O (List.range 5) fun j => do
      let q ← eqEval X.O (ts.getD j []) zo
      mul X.O q (nth ub j)
    let t ← dot X.O t moved
    assertEq X.O h t) fun _ => Walk.val φ σ h = ∑ j ∈ range 5,
      vals φ σ ub j * eqPt (ts.getD j []).length (vals φ σ (ts.getD j [])) (vals φ σ zo) * vals φ σ moved j := by
  refine (spec_each _ (fun j t => Walk.val φ σ t = eqPt (ts.getD j []).length
    (vals φ σ (ts.getD j [])) (vals φ σ zo) * vals φ σ ub j) _ fun j _ =>
      (v_eqEval (φ := φ) _ _).bind fun q => (v_mul (φ := φ) _ _).mono fun _ _ h hq => by
        rw [h, hq.2]; rfl).bind fun t => (v_dot (φ := φ) _ _).bind fun d =>
    (v_assertEq (φ := φ) _ _).mono fun _ _ h hd ht => ?_
  obtain ⟨hl, ht⟩ := rows_of_range [] ht
  rw [h, hd.2, hl]
  exact sum_congr rfl fun j hj => by rw [vals, ht j (mem_range.1 hj)]; ring

variable [Fintype E]

theorem t_zerocheck (H : Steps X σ) (L : Laws X lb) (F : FitsR X C (B.pull y)) (hy : φ y = B.Y)
    (n lr0 : ℕ) (a : Fin 4 → Link R) (tau : List (Lc R)) (value : Lc R) :
    SpecT X σ (zerocheck X.O C n (a 0) (a 1) (a 2) (a 3) tau value) fun m Z m' => Z.zo.length = n ∧
      ∀ (l : Fin 4 → Inner.Link E) (p₁ : ℕ → E), (∀ q, Has φ σ (a q).tau n (l q).pl) →
        Has φ σ tau n p₁ → (∀ q, (l q).val = Walk.val φ σ (a q).value) →
        ∃ z rt zo zt zy, ZOk φ σ C n Z z rt zo zt zy ∧ ∀ o m₂,
          Runs X (Inner.Any.closing B n lr0 l (drop n p₁) (φ z) rt zo zt zy (vec 4 (vals φ σ Z.f))
            (Walk.val φ σ Z.cb) fun i => vals φ σ Z.moved i) (closingSteps X φ) m' o m₂ →
          Runs X (Inner.Any.boolean B n lr0 l p₁ (Walk.val φ σ value)) (steps X φ n).tail m o m₂ := by
  refine monoT (bindT (t_chals H n) fun ro => bindT (t_chals H 11) fun rt =>
    bindT (t_readList (φ := φ) H 63) fun gs => bindT (t_chal H) fun z =>
    bindT (liftT (spec_whatAt z)) fun what => bindT (liftT (spec_skipEval L F gs what)) fun claim =>
    bindT (t_chals H 5) fun ub => bindT (liftT (v_dot (φ := φ) ub _)) fun h =>
    bindT (t_rounds (φ := φ) H 4 _ (fun c : Lc R × Lc R => (Walk.val φ σ c.1, Walk.val φ σ c.2)) pairs
      (fun k (c : E × E) (m : (E × E) × E × E) x =>
        (eqStep (vals φ σ ro) k c.1 m.1 x, Inner.plainStep k c.2 m.2 x)) _
      (fun k _ c m x => (v_gruen (φ := φ) _ _ _ _ _).bind fun a => (v_interp (φ := φ) _ _ _ _).bind
        fun b => .pure fun _ hb ha => Prod.ext ha hb) _) fun s1 =>
    bindT (t_readE H) fun cb => bindT (t_readEs H 5) fun moved =>
    bindT (liftT (v_carried (φ := φ) _ _ _ _ _)) fun _ =>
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
  refine ⟨by simp [l1'], fun l p₁ a0 a2 v0 => ?_⟩
  let ro' := vals φ σ (ro ++ rt)
  let rt' : ℕ → E := fun k => if k = 0 then B.r0 else ro' (n + k - 1)
  have hrt : ∀ k < 12, vals φ σ (cst X.O C.r0 :: rt) k = rt' k := by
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
  refine ⟨ev σ z, rt', zo, upd (List.range 12).reverse (s2.2.map (Walk.val φ σ)) rt', zy,
    ⟨hw, ⟨by simp [lrt], hrt⟩, ⟨by simp [l1'], hzo⟩, ⟨by simp [l2], fun k hk => (upd_down l2 _ hk).symm⟩,
      ⟨by simp [l3], hzy⟩, lf, lmv⟩, fun o m₂ hk => ?_⟩
  have len : (ro ++ rt).length = n + 11 := by simp [lro, lrt]
  refine (dro.append drt).runs len ?_
  rw [point_vec len]
  refine rgs _ _ _ _ ((dz.append dub).runs (by simp [lub]) ?_)
  have e1 : B.skip (fun i : Fin 63 => vals φ σ gs i) (Walk.val φ σ z) = Walk.val φ σ claim := by
    rw [Walk.val, Walk.val, hc _ hw, Bool8.map_skip]; rfl
  have e2 : ∑ q : Fin 4, vals φ σ ub q * (l q).val + vals φ σ ub 4 * Walk.val φ σ value = Walk.val φ σ h := by
    rw [hh, lub, Fin.sum_univ_four, v0, v0, v0, v0]; simp only [sum_range_succ, sum_range_zero, zero_add]; rfl
  have r1' := r1 ro'
  rw [boolRounds_congr (g := fun k (c : E × E) (m : (E × E) × E × E) x =>
    (eqStep ro' k c.1 m.1 x, Inner.plainStep k c.2 m.2 x)) (fun k hk => by
      funext c m x
      have : vals φ σ ro k = ro' k := (vals_left (by simpa [lro] using hk)).symm
      simp only [eqStep, this]), ← e1, ← e2] at r1'
  refine runs_bind r1' ((rcb.append rmv).runs (by simp [lmv]) (runs_chk ?_ ?_))
  · simp only [sum_range_succ, sum_range_zero, zero_add, List.getD_cons_zero, List.getD_cons_succ] at car
    rw [(a0 0).1, (a0 1).1, (a0 2).1, (a0 3).1, a2.1, eqPt_congr (a0 0).2 hzo, eqPt_congr (a0 1).2 hzo,
      eqPt_congr (a0 2).2 hzo, eqPt_congr (a0 3).2 hzo, eqPt_congr a2.2 hzo] at car
    rw [Fin.sum_univ_four]
    exact car
  have r2' := r2 rt'
  rw [boolRounds_congr (g := eqStep rt') (fun k hk => by
      funext c m x
      simp only [eqStep, hrt k (by simpa using hk)]), val_add] at r2'
  refine runs_bind r2' (runs_bind (r3 0) (rf.runs lf (runs_chk ?_ hk)))
  have := fin (by simp [l3])
  rw [eqv_ext hzy] at this
  exact this

end Aggregate.Iop.Fidelity.BoolHalf.Any

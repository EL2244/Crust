import GyreHelped.Engine.Proof.Hide.Moves
/-! # The first fold's moves

At the joining coin, the check's vectors and right side at a helper move by polynomials read at its point: the moves of the
program's log, joined by the coin. And the lanes, through all helpers' points, of the claims' difference are the lanes of the right
side's move, since each show's change of value has zero lanes. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
set_option linter.constructorNameAsVariable false

namespace Hide

/-! ## A log and its move, as one log of pairs -/

section Lists
variable {κ : ℕ}

/-- The log of pairs of a log and its move by `d` at the point `x`. -/
def movedPairs (x : Fq) (l : List (Show Fq × (Fin κ → Fq))) (d : List (Show Fq[X])) :
    List (Show (Fq × Fq) × (Fin κ → Fq)) :=
  pairLog l (l.zipWith (fun y s => (moveShow x y.1 s, y.2)) d)

theorem movedPairs_cons (x : Fq) (y : Show Fq × (Fin κ → Fq)) (l : List (Show Fq × (Fin κ → Fq))) (s : Show Fq[X])
    (d : List (Show Fq[X])) :
    movedPairs x (y :: l) (s :: d) = (pairShow y.1 (moveShow x y.1 s), y.2) :: movedPairs x l d := rfl

theorem getD_map_zero {A B : Type} [Zero A] [Zero B] (f : A → B) (hf : f 0 = 0) (l : List A) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | none => exact hf.symm
  | some a => rfl

/-- A function of the pairs of a show and its move is a function of the move, when it is so at each pair. -/
theorem map_movedPairs_pairs {B : Type} (x : Fq) (F : (Fq × Fq) × (Fq × Fq) → B) (G : Fq[X] × Fq[X] → B)
    (h : ∀ (p : Fq × Fq) (q : Fq[X] × Fq[X]), F ((p.1, p.1 + q.1.eval x), (p.2, p.2 + q.2.eval x)) = G q) :
    ∀ (ps : List (Fq × Fq)) (qs : List (Fq[X] × Fq[X])), ps.length = qs.length →
      (List.zipWith (fun p q => ((p.1, q.1), (p.2, q.2))) ps
        ((ps.zip qs).map fun p => (p.1.1 + p.2.1.eval x, p.1.2 + p.2.2.eval x))).map F = qs.map G
  | [], [], _ => rfl
  | p :: ps, q :: qs, hl => by
    simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons, h p q]
    rw [map_movedPairs_pairs x F G h ps qs (by simpa using hl)]
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

theorem length_pairShow_move (x : Fq) (y : Show Fq) (s : Show Fq[X]) (h : y.pairs.length = s.pairs.length) :
    (pairShow y (moveShow x y s)).pairs.length = s.pairs.length := by
  simp [pairShow, moveShow, h]

theorem movedPairs_lengths (x : Fq) : ∀ (l : List (Show Fq × (Fin κ → Fq))) (d : List (Show Fq[X])),
    l.map (·.1.pairs.length) = d.map (·.pairs.length) →
      (movedPairs x l d).map (·.1.pairs.length) = d.map (·.pairs.length)
  | [], [], _ => rfl
  | y :: l, s :: d, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [movedPairs_cons, List.map_cons, List.map_cons, movedPairs_lengths x l d h.2, length_pairShow_move x y.1 s h.1]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem movedPairs_u (x : Fq) : ∀ (l : List (Show Fq × (Fin κ → Fq))) (d : List (Show Fq[X])) (c : ℕ → Ext Fq),
    l.map (·.1.pairs.length) = d.map (·.pairs.length) →
      (((movedPairs x l d).mapIdx fun t y => y.1.pairs.map fun p => (c t).scale p.1).flatten).map
          (fun z => sndE z - fstE z) =
        (((d.map fun s => (s, (0 : Fin κ → Fq))).mapIdx fun t y => y.1.pairs.map fun p => (c t).scale p.1).flatten).map
          (evalE x)
  | [], [], _, _ => rfl
  | y :: l, s :: d, c, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [movedPairs_cons, List.map_cons, List.mapIdx_cons, List.mapIdx_cons, List.flatten_cons, List.flatten_cons,
      List.map_append, List.map_append, movedPairs_u x l d (fun t => c (t + 1)) h.2, List.map_map, List.map_map]
    congr 1
    refine map_movedPairs_pairs x _ _ (fun p q => ?_) y.1.pairs s.pairs h.1
    funext k
    simp only [Function.comp_apply, sndE, fstE, evalE, Ext.scale, Pi.sub_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      eval_smul]
    ring
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem movedPairs_v (x : Fq) : ∀ (l : List (Show Fq × (Fin κ → Fq))) (d : List (Show Fq[X])),
    l.map (·.1.pairs.length) = d.map (·.pairs.length) →
      (((movedPairs x l d).map fun y => y.1.pairs.map fun p => Ext.of p.2).flatten).map (fun z => sndE z - fstE z) =
        (((d.map fun s => (s, (0 : Fin κ → Fq))).map fun y => y.1.pairs.map fun p => Ext.of p.2).flatten).map (evalE x)
  | [], [], _ => rfl
  | y :: l, s :: d, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [movedPairs_cons, List.map_cons, List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons,
      List.map_append, List.map_append, movedPairs_v x l d h.2]
    refine congrArg₂ (· ++ ·) ?_ rfl
    rw [List.map_map, List.map_map]
    refine map_movedPairs_pairs x _ _ (fun p q => ?_) y.1.pairs s.pairs h.1
    funext k
    simp only [Function.comp_apply, sndE, fstE, evalE, Ext.of, Pi.sub_apply]
    split_ifs <;> simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem movedPairs_z (x : Fq) (pub : (Fin κ → Fq) →ₗ[Fq] Fq) :
    ∀ (l : List (Show Fq × (Fin κ → Fq))) (d : List (Show Fq[X])) (c : ℕ → Ext Fq), l.length = d.length →
      sndE (((movedPairs x l d).mapIdx fun t y => (c t).scale ((pub.prod pub) y.2 - y.1.lin)).sum) -
        fstE (((movedPairs x l d).mapIdx fun t y => (c t).scale ((pub.prod pub) y.2 - y.1.lin)).sum) =
        evalE x (-∑ t ∈ range d.length, (c t).scale (d.getD t ⟨[], 0⟩).lin)
  | [], [], _, _ => by funext k; simp [movedPairs, pairLog, sndE, fstE, evalE]
  | y :: l, s :: d, c, h => by
    have ih := movedPairs_z x pub l d (fun t => c (t + 1)) (by simpa using h)
    rw [movedPairs_cons, List.mapIdx_cons, List.sum_cons, List.length_cons, sum_range_succ']
    funext k
    have ihk := congrFun ih k
    simp only [sndE, fstE, evalE, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Prod.snd_add, Prod.fst_add, eval_neg, eval_add,
      List.getD_cons_succ, List.getD_cons_zero] at ihk ⊢
    have e1 : ((c 0).scale ((pub.prod pub) y.2 - (pairShow y.1 (moveShow x y.1 s)).lin) k).2 -
        ((c 0).scale ((pub.prod pub) y.2 - (pairShow y.1 (moveShow x y.1 s)).lin) k).1 =
        -((c 0).scale s.lin k).eval x := by
      simp only [Ext.scale, pairShow, moveShow, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
        smul_eq_mul, eval_smul]
      rw [show ((pub.prod pub) y.2).1 = pub y.2 from rfl, show ((pub.prod pub) y.2).2 = pub y.2 from rfl]
      ring
    linear_combination ihk + e1
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem movedPairs_getD (x : Fq) : ∀ (l : List (Show Fq × (Fin κ → Fq))) (d : List (Show Fq[X])) (t : ℕ),
    l.map (·.1.pairs.length) = d.map (·.pairs.length) → t < d.length →
      ((movedPairs x l d).getD t (⟨[], 0⟩, 0)).1 =
          pairShow (l.getD t (⟨[], 0⟩, 0)).1 (moveShow x (l.getD t (⟨[], 0⟩, 0)).1 (d.getD t ⟨[], 0⟩)) ∧
        (l.getD t (⟨[], 0⟩, 0)).1.pairs.length = (d.getD t ⟨[], 0⟩).pairs.length
  | _, [], _, _, ht => by simp at ht
  | [], _ :: _, _, h, _ => by simp at h
  | y :: l, s :: d, 0, h, _ => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨rfl, h.1⟩
  | y :: l, s :: d, t + 1, h, ht => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [movedPairs_cons]
    simp only [List.getD_cons_succ]
    exact movedPairs_getD x l d t h.2 (by simpa using ht)

/-- The products of a show of pairs differ by the two shows' values, their low parts aside. -/
theorem pairShow_diff (y y' : Show Fq) (h : y.pairs.length = y'.pairs.length) :
    ((pairShow y y').pairs.map fun p => p.1.2 * p.2.2 - p.1.1 * p.2.1).sum = (y'.value - y'.lin) - (y.value - y.lin) := by
  have key : ∀ ps qs : List (Fq × Fq), ps.length = qs.length →
      ((List.zipWith (fun p q : Fq × Fq => ((p.1, q.1), (p.2, q.2))) ps qs).map
        fun p => p.1.2 * p.2.2 - p.1.1 * p.2.1).sum = (qs.map fun p => p.1 * p.2).sum - (ps.map fun p => p.1 * p.2).sum := by
    intro ps
    induction ps with
    | nil => intro qs hq; cases qs with
      | nil => simp
      | cons _ _ => simp at hq
    | cons p ps ih => intro qs hq; cases qs with
      | nil => simp at hq
      | cons q qs =>
        simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, ih qs (by simpa using hq)]
        ring
  simp only [pairShow, Show.value, key _ _ h]
  ring

theorem length_joinUP (c : ℕ → Ext Fq) : ∀ log : List (Show (Fq × Fq) × (Fin κ → Fq)),
    ((log.mapIdx fun t x => x.1.pairs.map fun p => (c t).scale p.1).flatten).length = (log.map (·.1.pairs.length)).sum := by
  intro log
  induction log generalizing c with
  | nil => simp
  | cons x log ih => rw [List.mapIdx_cons, List.flatten_cons, List.length_append, ih]; simp

theorem length_joinVP : ∀ log : List (Show (Fq × Fq) × (Fin κ → Fq)),
    ((log.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten).length = (log.map (·.1.pairs.length)).sum := by
  intro log
  induction log with
  | nil => simp
  | cons x log ih => rw [List.map_cons, List.flatten_cons, List.length_append, ih]; simp

theorem fstE_scale (r : Ext Fq) (p : Fq × Fq) : fstE (r.scale p) = r.scale p.1 := rfl
theorem sndE_scale (r : Ext Fq) (p : Fq × Fq) : sndE (r.scale p) = r.scale p.2 := rfl
theorem fstE_of (p : Fq × Fq) : fstE (Ext.of p) = Ext.of p.1 := by
  funext k; simp only [fstE, Ext.of]; split_ifs <;> rfl
theorem sndE_of (p : Fq × Fq) : sndE (Ext.of p) = Ext.of p.2 := by
  funext k; simp only [sndE, Ext.of]; split_ifs <;> rfl

/-- The joined claims' difference, show by show. -/
theorem join_zip_pairs : ∀ (log : List (Show (Fq × Fq) × (Fin κ → Fq))) (c : ℕ → Ext Fq),
    (List.zipWith (fun x y => (sndE x).ev * (sndE y).ev - (fstE x).ev * (fstE y).ev)
      (log.mapIdx fun t x => x.1.pairs.map fun p => (c t).scale p.1).flatten
      (log.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten).sum =
    (log.mapIdx fun t x => (c t).ev * algebraMap Fq F16 ((x.1.pairs.map fun p => p.1.2 * p.2.2 - p.1.1 * p.2.1).sum)).sum
  | [], c => by simp
  | x :: log, c => by
    rw [List.mapIdx_cons, List.flatten_cons, List.map_cons, List.flatten_cons, List.zipWith_append (by simp),
      List.sum_append, join_zip_pairs log (fun t => c (t + 1)), List.mapIdx_cons, List.sum_cons]
    refine congrArg (· + _) ?_
    rw [List.zipWith_map, List.zipWith_self, map_list_sum, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp_apply, fstE_scale, sndE_scale, fstE_of, sndE_of, Ext.ev_scale, Ext.ev_of, map_mul, map_sub]
    ring
end Lists

namespace CD
variable {g : Geometry} (D : CD g)

/-- The move of the first claim's right side, at the coin `γ`. -/
def ΔZ0 (γ : Ext Fq) : Ext Fq[X] := -∑ t ∈ range D.d.length, (γ.pow (t + 1)).scale (D.d.getD t ⟨[], 0⟩).lin

/-- All helpers' vectors, by one component of their pairs (`false` the first, `true` the second), zero at the corrupt ones. -/
def allU (ι : Bool) (w : Fin g.M → ℕ → Ext (Fq × Fq)) : ℕ → Ext (Fin g.M → Fq) :=
  fun i k a => if a ∈ D.Ch then 0 else if ι then (w a i k).2 else (w a i k).1

/-- The check of pairs counts the program's pairs. -/
theorem logP_pairs {j : Fin g.M} (hlen : (D.log j).map (·.1.pairs.length) = D.d.map (·.pairs.length)) :
    ((D.logP j).map (·.1.pairs.length)).sum = D.pairs ∧ (D.logP j).length = (D.log j).length := by
  have h := movedPairs_lengths (helperPt j) (D.log j) D.d hlen
  refine ⟨congrArg List.sum h, ?_⟩
  have h1 := congrArg List.length h
  have h2 := congrArg List.length hlen
  simp only [List.length_map] at h1 h2
  exact h1.trans h2.symm

/-- The first vectors move by the program's moves, joined by the coin. -/
theorem uv0_move {j : Fin g.M} (hlen : (D.log j).map (·.1.pairs.length) = D.d.map (·.pairs.length)) (γ : Ext Fq) (i : ℕ) :
    sndE ((D.uv0 j γ).1 i) - fstE ((D.uv0 j γ).1 i) = evalE (helperPt j)
        (((D.dLog.mapIdx fun t x => x.1.pairs.map fun p => (γ.pow (t + 1)).scale p.1).flatten).getD i 0) ∧
      sndE ((D.uv0 j γ).2 i) - fstE ((D.uv0 j γ).2 i) = evalE (helperPt j)
        (((D.dLog.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten).getD i 0) := by
  have h0 : (fun z : Ext (Fq × Fq) => sndE z - fstE z) 0 = 0 := by funext k; simp [sndE, fstE]
  refine ⟨?_, ?_⟩
  · have h := congrArg (fun l => l.getD i 0) (movedPairs_u (helperPt j) (D.log j) D.d (fun t => γ.pow (t + 1)) hlen)
    exact (getD_map_zero (fun z : Ext (Fq × Fq) => sndE z - fstE z) h0 _ i).symm.trans
      (h.trans (getD_map_zero (evalE (helperPt j)) (evalE_zero _) _ i))
  · have h := congrArg (fun l => l.getD i 0) (movedPairs_v (helperPt j) (D.log j) D.d hlen)
    exact (getD_map_zero (fun z : Ext (Fq × Fq) => sndE z - fstE z) h0 _ i).symm.trans
      (h.trans (getD_map_zero (evalE (helperPt j)) (evalE_zero _) _ i))

/-- The first right side moves by `ΔZ0`. -/
theorem z0_move {j : Fin g.M} (hlen : (D.log j).map (·.1.pairs.length) = D.d.map (·.pairs.length)) (γ : Ext Fq) :
    sndE (((D.logP j).mapIdx fun t x => (γ.pow (t + 1)).scale
        ((((At g.κ (helperPt j)).prod (At g.κ (helperPt j))) x.2) - x.1.lin)).sum) -
      fstE (((D.logP j).mapIdx fun t x => (γ.pow (t + 1)).scale
        ((((At g.κ (helperPt j)).prod (At g.κ (helperPt j))) x.2) - x.1.lin)).sum) = evalE (helperPt j) (D.ΔZ0 γ) := by
  have h2 := congrArg List.length hlen
  simp only [List.length_map] at h2
  exact movedPairs_z (helperPt j) (At g.κ (helperPt j)) (D.log j) D.d (fun t => γ.pow (t + 1)) h2

/-- The lanes of the first claims' difference are the lanes of `ΔZ0`. -/
theorem lanesInv_init (hg : g.Ok) (hCh : D.Ch ⊆ D.C')
    (hd : ∀ s ∈ D.d, LowMove g D.C' s.lin ∧ ∀ p ∈ s.pairs, LowMove g D.C' p.1 ∧ LowMove g D.C' p.2)
    (hlen : ∀ j ∉ D.Ch, (D.log j).map (·.1.pairs.length) = D.d.map (·.pairs.length))
    (hlanes : ∀ t < D.d.length, throughLanes g.κ univ (fun j => if j ∈ D.Ch then 0 else
      (moveShow (helperPt j) ((D.log j).getD t (⟨[], 0⟩, 0)).1 (D.d.getD t ⟨[], 0⟩)).value -
        ((D.log j).getD t (⟨[], 0⟩, 0)).1.value) = 0) (γ : Ext Fq) :
    LanesInv g.κ D.pairs (D.allU false fun a => (D.uv0 a γ).1) (D.allU false fun a => (D.uv0 a γ).2)
      (D.allU true fun a => (D.uv0 a γ).1) (D.allU true fun a => (D.uv0 a γ).2) (D.ΔZ0 γ) := by
  intro s
  have hlin : ∀ t < D.d.length, LowMove g D.C' (D.d.getD t ⟨[], 0⟩).lin := fun t ht => by
    rw [List.getD_eq_getElem _ _ ht]; exact (hd _ (List.getElem_mem ht)).1
  -- each helper's claims' difference, show by show
  have hc : ∀ a, claimDiff D.pairs (D.allU false fun a => (D.uv0 a γ).1) (D.allU false fun a => (D.uv0 a γ).2)
      (D.allU true fun a => (D.uv0 a γ).1) (D.allU true fun a => (D.uv0 a γ).2) a =
      ∑ t ∈ range D.d.length, (γ.pow (t + 1)).ev * algebraMap Fq F16 ((if a ∈ D.Ch then 0 else
        (moveShow (helperPt a) ((D.log a).getD t (⟨[], 0⟩, 0)).1 (D.d.getD t ⟨[], 0⟩)).value -
          ((D.log a).getD t (⟨[], 0⟩, 0)).1.value) - (D.d.getD t ⟨[], 0⟩).lin.eval (helperPt a)) := by
    intro a
    by_cases ha : a ∈ D.Ch
    · have e0 : ∀ (ι : Bool) (w : Fin g.M → ℕ → Ext (Fq × Fq)) (i : ℕ), (D.allU ι w i).lane a = 0 := fun ι w i => by
        funext k; simp [Ext.lane, allU, ha]
      simp only [claimDiff, e0, Ext.ev_zero, mul_zero, sub_self, sum_const_zero, if_pos ha]
      refine (sum_eq_zero fun t ht => ?_).symm
      rw [(hlin t (mem_range.1 ht)).2 a (hCh ha), sub_self, map_zero, mul_zero]
    · have e1 : ∀ (w : Fin g.M → ℕ → Ext (Fq × Fq)) (i : ℕ), (D.allU false w i).lane a = fstE (w a i) := fun w i => by
        funext k; simp [Ext.lane, allU, ha, fstE]
      have e2 : ∀ (w : Fin g.M → ℕ → Ext (Fq × Fq)) (i : ℕ), (D.allU true w i).lane a = sndE (w a i) := fun w i => by
        funext k; simp [Ext.lane, allU, ha, sndE]
      have hp := D.logP_pairs (hlen a ha)
      have hl2 := congrArg List.length (hlen a ha)
      simp only [List.length_map] at hl2
      have hU := length_joinUP (fun t => γ.pow (t + 1)) (D.logP a)
      have hV := length_joinVP (D.logP a)
      have hsum := sum_range_getD (fun x y : Ext (Fq × Fq) => (sndE x).ev * (sndE y).ev - (fstE x).ev * (fstE y).ev) 0
        _ _ (hU.trans hV.symm)
      rw [hU, hp.1, join_zip_pairs, sum_mapIdx (⟨[], 0⟩, 0), hp.2, hl2] at hsum
      simp only [claimDiff, e1, e2, if_neg ha]
      refine hsum.trans (sum_congr rfl fun t ht => ?_)
      obtain ⟨g1, g2⟩ := movedPairs_getD (helperPt a) (D.log a) D.d t (hlen a ha) (mem_range.1 ht)
      have g1' : ((D.logP a).getD t (⟨[], 0⟩, 0)).1 = _ := g1
      rw [g1', pairShow_diff _ _ (by simp only [moveShow, List.length_map, List.length_zip, g2, min_self])]
      congr 2
      simp only [moveShow]
      ring
  have hM : g.M ≤ 1024 := hg.2.2.2
  have hD : g.D₀ < g.M := by have := hg.2.2.1; omega
  -- the lanes of each show's terms
  have hw : ∀ t ∈ range D.d.length, ∑ a, laneW g.κ s a * algebraMap Fq F16 ((if a ∈ D.Ch then 0 else
        (moveShow (helperPt a) ((D.log a).getD t (⟨[], 0⟩, 0)).1 (D.d.getD t ⟨[], 0⟩)).value -
          ((D.log a).getD t (⟨[], 0⟩, 0)).1.value) - (D.d.getD t ⟨[], 0⟩).lin.eval (helperPt a)) =
      -algebraMap Fq F16 ((D.d.getD t ⟨[], 0⟩).lin.eval (lanePt s)) := by
    intro t ht
    have ht := mem_range.1 ht
    have h1 := congrFun (hlanes t ht) s
    have h2 := congrFun (Deal.throughLanes_toHelpers hM g.κ univ (D.d.getD t ⟨[], 0⟩).lin
      (Deal.degree_lt_of_natDegree_le (hlin t ht).1 (by simpa using hD))) s
    simp only [throughLanes, toHelpers, toLanes, evalAt, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, Pi.zero_apply, Polynomial.leval_apply] at h1 h2
    simp only [laneW, ← map_mul, ← map_sum, ← map_neg, mul_sub, sum_sub_distrib]
    rw [h1, h2, zero_sub]
  simp only [hc, mul_sum]
  rw [sum_comm, ΔZ0, show -∑ t ∈ range D.d.length, (γ.pow (t + 1)).scale (D.d.getD t ⟨[], 0⟩).lin =
    0 - ∑ t ∈ range D.d.length, (γ.pow (t + 1)).scale (D.d.getD t ⟨[], 0⟩).lin from (zero_sub _).symm,
    polyLane_sub, polyLane_sum, show polyLane g.κ 0 s = 0 by
      simp only [polyLane, Pi.zero_apply, eval_zero]; exact Ext.ev_zero, zero_sub, ← sum_neg_distrib]
  refine sum_congr rfl fun t ht => ?_
  have e : polyLane g.κ ((γ.pow (t + 1)).scale (D.d.getD t ⟨[], 0⟩).lin) s =
      (γ.pow (t + 1)).ev * algebraMap Fq F16 ((D.d.getD t ⟨[], 0⟩).lin.eval (lanePt s)) := by
    rw [← Ext.ev_scale]
    exact congrArg Ext.ev (evalE_scale (lanePt s) _ _)
  rw [e, ← mul_neg, ← hw t ht, mul_sum]
  exact sum_congr rfl fun a _ => by ring
end CD
end Hide
end GyreHelped.Engine

import MoulinProg.CValBase
/-! The check of a packed batch in the terms of rows. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
noncomputable section
def segP (T : Index.Task) : List (Nat × Nat) :=
  [(2 * T.R, 1), (T.b, 9), (T.b, 4), (T.b + 356 * T.G, 1), (T.b, 10), (T.b + 346 * T.G, 1), (64 * T.G, 8), (766 * T.G, 1), (28 * T.G, 64), (82 * T.G, 1),
    (2 * T.G, 0), (246 * T.G, 2)]
/-- The first row at place i: the products, then the pair of the linear terms and the c pairs of the mixed relations. -/
def rowP (R : Par) (i : Place) (cs : List Common) (a : Nat → FP) : RowD :=
  let L := R.lay cs; let T := R.task
  { n := 2 * T.R + 25 * T.b + 4346 * T.G, nt := T.c + 1, w0 := 0, m := T.M2
    l := segP T
    u := fun t => ((prods1 L a).getD t (0, 0)).1
    v := fun t => ((prods1 L a).getD t (0, 0)).2
    tx := fun r => if r = 0 then lsum (List.range T.nrel) fun k => L.γ ^ (k + 1) * XP.emb (evA a (L.relOf k).2)
      else -L.γ ^ (T.n4 + 1 - r) * lsum (List.range (15 * T.K)) fun u => L.γ ^ (T.c * u) * XP.emb (evA a (Packed.Layout.mxA T (T.c * u + (r - 1))))
    ty := fun r => if r = 0 then 1 else (L.P.log (Par.upE a) (Par.upE a)).ups L.γ L.ς (r - 1) (XP.emb (ptP i)) }
def rowQ (R : Par) (cs : List Common) (b : Nat → FP) : RowD :=
  let L := R.lay cs; let T := R.task
  { n := 9720 * T.K, nt := 0, w0 := T.nrel, m := 330
    l := [(648 * T.K, 15)]
    u := fun t => ((prods2 L b).getD t (0, 0)).1
    v := fun t => ((prods2 L b).getD t (0, 0)).2
    tx := fun _ => 0, ty := fun _ => 0 }
end
theorem c_task_eq {R : Par} (h : R.Ok) (k : R.pk) :
    R.task.m = R.places.length ∧ R.task.f = R.f ∧ R.task.κ = R.kap ∧ R.task.k = R.K / 4 ∧ R.task.w = R.S.length := by
  have := (h.K_ok k.1).1
  have p := h.P_ok k
  unfold Par.task
  rw [dif_pos ⟨h.f_pos, p.1, p.2.1, h.S_len, by omega⟩]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem c_sorted128 : ∀ (l : List Place) (b : Nat), l.Pairwise (· < ·) → (∀ i ∈ l, b ≤ i.val ∧ i.val < 128) → l.length ≤ 128 - b
  | [], _, _, _ => Nat.zero_le _
  | a :: l, b, hp, hb => by
    have p := List.pairwise_cons.1 hp
    have := c_sorted128 l (a.val + 1) p.2 fun i hi => ⟨p.1 i hi, (hb i (List.mem_cons_of_mem _ hi)).2⟩
    have := hb a List.mem_cons_self
    simp only [List.length_cons]; omega
theorem c_m_le {R : Par} (h : R.Ok) (k : R.pk) : R.task.m ≤ 128 := by
  rw [(c_task_eq h k).1]
  exact c_sorted128 _ 0 (h.P_ok k).2.2.1 fun i hi => ⟨Nat.zero_le _, (List.mem_append.1 hi).elim (h.S_old i) ((h.P_ok k).2.2.2 i)⟩
theorem ent_all {n : Nat} {g : Nat → (EP → EP) × (EP → EP)} (z : ∀ t, n ≤ t → g t = (fun _ => 0, fun _ => 0)) (x : EP) (t : Nat) :
    Packed.ent1 ((List.range n).map g) x t = (g t).1 x ∧ Packed.ent2 ((List.range n).map g) x t = (g t).2 x := by
  by_cases c : t < n
  · exact Packed.ent_range n g x c
  · rw [z t (by omega), Packed.ent1, Packed.ent2, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; exact ⟨rfl, rfl⟩
/-- The entries of the two lists, at all places. -/
theorem lists_all (L : Packed.Log EP) (h0 : 0 < L.M2) (h1 : L.c < L.M1) (γ ς x : EP) (t : Nat) :
    (Packed.ent1 (L.first γ ς) x t = (L.at1 γ ς t).1 x ∧ Packed.ent2 (L.first γ ς) x t = (L.at1 γ ς t).2 x) ∧
    Packed.ent1 (L.second γ) x t = (Packed.Log.wgt γ L.n1 (Grid.place L.M1 L.M2 L.seg' L.prods' t)).1 x ∧
    Packed.ent2 (L.second γ) x t = (Packed.Log.wgt γ L.n1 (Grid.place L.M1 L.M2 L.seg' L.prods' t)).2 x := by
  have f : ∀ t, L.M2 * L.M1 ≤ t → ¬ t / L.M2 < L.M1 := fun t h => Nat.not_lt.2 ((Nat.le_div_iff_mul_le h0).2 (Nat.mul_comm .. ▸ h))
  refine ⟨ent_all (fun t h => ?_) x t, ent_all (fun t h => by rw [Grid.place, if_neg (f t h)]; rfl) x t⟩
  have := f t h
  rw [Packed.Log.at1, Packed.Log.tail, Grid.place, if_neg this, if_neg (show ¬ t / L.M2 = 0 by omega), if_neg (show ¬ t / L.M2 ≤ L.c by omega)]
  split <;> rfl
theorem segP_length (T : Index.Task) : ((segP T).map fun s => s.1 * s.2).sum = 2 * T.R + 25 * T.b + 4346 * T.G := by
  rw [segP]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem c_lsum_range_add {F : Type} [Lean.Grind.CommRing F] (n m : Nat) (f : Nat → F) :
    lsum (List.range (n + m)) f = lsum (List.range n) f + lsum (List.range m) fun x => f (n + x) := by
  rw [List.range_add, lsum_append, lsum_map]
theorem ups_congr (L L' : Packed.Log EP) (h1 : L.sl = L'.sl) (h2 : L.κ = L'.κ) (h3 : L.lg = L'.lg) (h4 : L.c0 = L'.c0) (h5 : L.c = L'.c)
    (γ ς : EP) (r : Nat) : L.ups γ ς r = L'.ups γ ς r := by
  unfold Packed.Log.ups Packed.Log.upsEnt
  rw [h1, h2, h3, h4, h5]
section
variable {T : Index.Task} (L : Packed.Layout FP EP Place T) (hX : L.Xe = XP) (a b : Nat → FP) (x : EP)
include hX
theorem em_gen (φ : Packed.Aff FP) : (L.em φ).fn (Par.upE a) x = XP.emb (evA a φ) := by
  rw [evA, Packed.Aff.fn, Packed.Aff.fn, XP.hom.add, XP.hom.lsum, Packed.Layout.em, hX, lsum_map]
  exact congrArg (· + _) (lsum_congr fun p _ => (XP.hom.mul _ _).symm)
theorem elt_gen (o : Nat) : (L.elt fun k => o + k).fn (Par.upE a) x = eltAt XP a o := by
  rw [Packed.Aff.fn, Packed.Layout.elt, hX, lsum_map, Lean.Grind.Semiring.add_zero, eltAt, Ext.ofCoords]
  exact lsum_congr fun p _ => Lean.Grind.CommSemiring.mul_comm (XP.Z ^ p) (XP.emb (a (o + p)))
theorem iel_gen (e : Nat) : (L.elt (Packed.Layout.iel T e)).fn (Par.upE a) x = eltAt XP a (Packed.Lay.oE T + 12 * e) := by
  rw [show Packed.Layout.iel T e = fun k => Packed.Lay.oE T + 12 * e + k from funext fun k => (Nat.add_assoc ..).symm]; exact elt_gen L hX a x _
theorem wgt_em (γ : EP) (o m n : Nat) (seg) (t : Nat) (pr : Nat → List (Packed.Aff FP × Packed.Aff FP)) :
    ∀ w, w = Packed.Log.wgt γ o (Grid.place m n seg (fun k => ((pr k).map fun p => (L.em p.1, L.em p.2)).map fun p =>
      (p.1.fn (Par.upE a), p.2.fn (Par.upE a))) t) →
    w.1 x = (Grid.place m n seg pr t).elim 0 (fun p => γ ^ (o + p.1 + 1) * XP.emb (evA a p.2.1)) ∧
    w.2 x = (Grid.place m n seg pr t).elim 0 fun p => XP.emb (evA a p.2.2) := by
  rintro _ rfl
  rw [Grid.place_map, Grid.place_map]
  cases Grid.place m n seg pr t with
  | none => exact ⟨rfl, rfl⟩
  | some p => exact ⟨congrArg (γ ^ (o + p.1 + 1) * ·) (em_gen L hX a x _), em_gen L hX a x _⟩
theorem tail_gen (γ ς : EP) (j : Nat) : ((L.P.log (Par.upE a) (Par.upE b)).tail γ ς j).1 x = (if j < T.c + 1 then
      if j = 0 then lsum (List.range T.nrel) fun k => γ ^ (k + 1) * XP.emb (evA a (L.relOf k).2) else
      -γ ^ (T.n4 + 1 - j) * lsum (List.range (15 * T.K)) fun u => γ ^ (T.c * u) * XP.emb (evA a (Packed.Layout.mxA T (T.c * u + (j - 1)))) else 0) ∧
    ((L.P.log (Par.upE a) (Par.upE b)).tail γ ς j).2 x =
      if j < T.c + 1 then if j = 0 then 1 else (L.P.log (Par.upE a) (Par.upE a)).ups γ ς (j - 1) x else 0 := by
  have mx : ∀ p, p < T.b → (L.P.log (Par.upE a) (Par.upE b)).mixed p x = XP.emb (evA a (Packed.Layout.mxA T p)) := fun p hp => by
    show (if p < T.b then L.em (Packed.Layout.mxA T p) else Packed.Layout.zr0).fn _ _ = _
    rw [if_pos hp]; exact em_gen L hX a x _
  rw [Packed.Log.tail]
  by_cases c : j = 0
  · simp only [c, if_true, Nat.succ_pos]
    exact ⟨lsum_congr fun k _ => congrArg (γ ^ (k + 1) * ·) (em_gen L hX a x (L.relOf k).2), trivial⟩
  · rw [if_neg c, if_neg c, if_neg c]
    by_cases d : j < T.c + 1
    · rw [if_pos d, if_pos d, if_pos (show j ≤ (L.P.log (Par.upE a) (Par.upE b)).c from Nat.le_of_lt_succ d)]
      exact ⟨congrArg (-γ ^ (T.n4 + 1 - j) * ·) (lsum_congr fun u hu => congrArg (γ ^ (T.c * u) * ·)
          (mx _ (T.b_eqc ▸ Index.divmod_lt (show j - 1 < T.c by omega) (List.mem_range.1 hu)))),
        congrFun (ups_congr (L.P.log (Par.upE a) (Par.upE b)) (L.P.log (Par.upE a) (Par.upE a)) rfl rfl rfl rfl rfl γ ς _) x⟩
    · rw [if_neg d, if_neg d, if_neg (show ¬ j ≤ (L.P.log (Par.upE a) (Par.upE b)).c from fun e => d (Nat.lt_succ_of_le e))]
      exact ⟨rfl, rfl⟩
theorem target_gen (γ ς : EP) (n : Nat) (hn : n = 2 * T.R + 5 * T.b + 1642 * T.G) : (L.P.log (Par.upE a) (Par.upE b)).target γ ς x =
    lsum (List.range (648 * T.K)) (fun t => γ ^ (n + 248 * T.G + t + 1) * XP.emb (b (Packed.Lay.oU T + t) + L.us t)) +
    lsum (List.range T.κ) fun g => (lsum (List.range T.b) (fun p => γ ^ (n - T.b - 1127 * T.G + p + 1) * XP.emb (evA b (L.ncA p g))) +
      lsum (List.range (248 * T.G)) fun j => γ ^ (n + j + 1) * XP.emb (evA b (L.tdA j g))) * ς ^ (g + 1) := by
  have nu := Packed.Layout.nums T
  have pm : Packed.Lay.PM T = 3 * T.b + 1642 * T.G := rfl
  have z4 : T.zr 4 = 3 * T.b + 356 * T.G := rfl
  have nB : Packed.Layout.nB T = n := by omega
  have nA : Packed.Layout.nA T = n - T.b - 1127 * T.G := by unfold Packed.Layout.nA; omega
  have nr : T.nrel = n + 248 * T.G := by omega
  have up : ∀ t, t < 648 * T.K → (L.P.up t).fn (Par.upE b) x = XP.emb (b (Packed.Lay.oU T + t) + L.us t) := fun t ht => by
    show (if t < 648 * T.K then L.em ⟨[(1, Packed.Lay.oU T + t)], L.us t⟩ else Packed.Layout.zr0).fn _ _ = _
    rw [if_pos ht, em_gen L hX]
    simp only [evA, Packed.Aff.fn, lsum_cons, lsum_nil]
    exact congrArg XP.emb (by grind)
  have nc : ∀ p g, p < T.b → g < T.κ → (L.P.nc p g).fn (Par.upE b) x = XP.emb (evA b (L.ncA p g)) := fun p g h1 h2 => by
    show (if p < T.b ∧ g < T.κ then L.em (L.ncA p g) else Packed.Layout.zr0).fn _ _ = _
    rw [if_pos ⟨h1, h2⟩, em_gen L hX]
  have td : ∀ p g, p < 248 * T.G → g < T.κ → (L.P.td p g).fn (Par.upE b) x = XP.emb (evA b (L.tdA p g)) := fun p g h1 h2 => by
    show (if p < 248 * T.G ∧ g < T.κ then L.em (L.tdA p g) else Packed.Layout.zr0).fn _ _ = _
    rw [if_pos ⟨h1, h2⟩, em_gen L hX]
  have pw : ∀ (m p : Nat) (y : EP), γ ^ m * (γ ^ (p + 1) * y) = γ ^ (m + p + 1) * y := fun m p y => by
    rw [Nat.add_assoc, Lean.Grind.Semiring.pow_add γ m, Lean.Grind.Semiring.mul_assoc]
  show lsum (List.range (648 * T.K)) (fun t => γ ^ (T.nrel + (t + 1)) * (L.P.up t).fn (Par.upE b) x) + lsum (List.range T.κ) (fun g => ς ^ (g + 1) *
    (γ ^ Packed.Layout.nA T * lsum (List.range (T.c * (15 * T.K))) (fun p => γ ^ (p + 1) * (L.P.nc p g).fn (Par.upE b) x) +
      γ ^ Packed.Layout.nB T * lsum (List.range (248 * T.G)) fun j => γ ^ (j + 1) * (L.P.td j g).fn (Par.upE b) x)) = _
  rw [← T.b_eqc, nA, nB, nr, lsum_congr fun t ht => by rw [up t (List.mem_range.1 ht), ← Nat.add_assoc]]
  refine congrArg (_ + ·) (lsum_congr fun g hg => ?_)
  rw [← lsum_mul_left, ← lsum_mul_left, Lean.Grind.CommSemiring.mul_comm,
    lsum_congr (l := List.range T.b) fun p hp => by rw [nc p g (List.mem_range.1 hp) (List.mem_range.1 hg), pw],
    lsum_congr (l := List.range (248 * T.G)) fun p hp => by rw [td p g (List.mem_range.1 hp) (List.mem_range.1 hg), pw]]
theorem masks_gen : (∀ j, j < 2 * T.M1 - 2 → (L.P.h1 (j + 1)).fn (Par.upE a) x = eltAt XP a (Packed.Lay.oE T + 12 * (4 + j))) ∧
    ∀ j, j < 2 * T.M2 → (L.P.h2 (if j = 0 then 0 else j + 1)).fn (Par.upE a) x = eltAt XP a (Packed.Lay.oE T + 12 * (2 * T.M1 + 4 + j)) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · show (if 1 ≤ j + 1 ∧ j + 1 < 2 * T.M1 - 1 then L.elt (Packed.Layout.iel T (3 + (j + 1))) else Packed.Layout.zr0).fn _ _ = _
    rw [if_pos ⟨by omega, by omega⟩, iel_gen L hX, show 3 + (j + 1) = 4 + j by omega]
  · generalize he : (if j = 0 then 0 else j + 1) = e
    have h : e ≠ 1 ∧ e < 2 * T.M2 + 1 ∧ Packed.Layout.e2 T e = 2 * T.M1 + 4 + j := by
      unfold Packed.Layout.e2; split at he <;> subst he
      · simp only [if_true]; omega
      · rw [if_neg (by omega)]; omega
    show (if e ≠ 1 ∧ e < 2 * T.M2 + 1 then L.elt (Packed.Layout.iel T (Packed.Layout.e2 T e)) else Packed.Layout.zr0).fn _ _ = _
    rw [if_pos ⟨h.1, h.2.1⟩, iel_gen L hX, h.2.2]
end
end Threshold.JPf

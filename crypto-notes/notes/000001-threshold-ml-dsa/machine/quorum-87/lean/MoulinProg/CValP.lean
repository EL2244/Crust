import MoulinProg.CValPA
/-! The check of a packed batch in the terms of rows: the task of a run. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
theorem f1_zero (Φ : Packed.Fold EP) (X : Nat → EP) (ε : EP) (e : Nat) (h : ∀ j, X (Φ.M2 * j + e) = 0) : Φ.f1 X ε e = 0 := by
  unfold Packed.Fold.f1 interp
  exact lsum_eq_zero fun j _ => by dsimp only; rw [h, Lean.Grind.Semiring.mul_zero]
section
variable {T : Index.Task} (L : Packed.Layout FP EP Place T) (hX : L.Xe = XP) (a b : Nat → FP) (x : EP)
include hX
theorem first_gen (γ ς : EP) (D : RowD) (sh : (List.range T.nrel).map (fun k => (L.relOf k).1.length) = Grid.spread (segP T)) (m2 : 0 < T.M2)
    (c1 : T.c < T.M1) (en : D.n = 2 * T.R + 25 * T.b + 4346 * T.G ∧ D.nt = T.c + 1 ∧ D.w0 = 0 ∧ D.m = T.M2 ∧ D.l = segP T)
    (eu : ∀ t, D.u t = ((prods1 L a).getD t (0, 0)).1 ∧ D.v t = ((prods1 L a).getD t (0, 0)).2)
    (ex : ∀ j, ((L.P.log (Par.upE a) (Par.upE b)).tail γ ς j).1 x = (if j < T.c + 1 then D.tx j else 0) ∧
      ((L.P.log (Par.upE a) (Par.upE b)).tail γ ς j).2 x = if j < T.c + 1 then D.ty j else 0) (t : Nat) :
    Packed.ent1 ((L.P.log (Par.upE a) (Par.upE b)).first γ ς) x t = D.x γ t ∧ Packed.ent2 ((L.P.log (Par.upE a) (Par.upE b)).first γ ς) x t = D.y t := by
  obtain ⟨en, nt, w0, em, el⟩ := en
  have l := (lists_all (L.P.log (Par.upE a) (Par.upE b)) m2 c1 γ ς x t).1
  have md := Nat.mod_lt t m2
  have b1 : bit (D.nt ≠ 0) = 1 := bit_pos (by omega)
  rw [l.1, l.2, RowD.x, RowD.y, RowD.tl, RowD.tl, em, nt, Packed.Log.at1, show (L.P.log (Par.upE a) (Par.upE b)).M2 = T.M2 from rfl]
  by_cases c : t % T.M2 + 1 = T.M2
  · have z : ∀ f j, D.get f (t % T.M2) j = 0 := fun f j => if_neg fun x => by
      rw [RowD.col, if_neg (by omega)] at x; exact Nat.not_lt_zero _ x.1
    rw [if_pos c, z, z, XP.hom.zero, Lean.Grind.Semiring.mul_zero, Lean.Grind.AddCommMonoid.zero_add, Lean.Grind.AddCommMonoid.zero_add]
    simpa only [c, true_and] using ex _
  · have k := c_row_at D γ (pr := fun k => (L.relOf k).1) (fun p => (evA a p.1, evA a p.2)) (el ▸ sh) (by rw [el, en, segP_length]) rfl eu
      (n := T.M2) (t := t) (e := t % T.M2) (if_pos (by omega))
    have w := wgt_em L hX a x γ 0 972 T.M2 (segP T) t (fun k => (L.relOf k).1) (Packed.Log.wgt γ 0 (Grid.place
      (L.P.log (Par.upE a) (Par.upE b)).M1 T.M2 (L.P.log (Par.upE a) (Par.upE b)).seg (L.P.log (Par.upE a) (Par.upE b)).prods t)) rfl
    rw [el, w0] at k
    rw [if_neg c, if_neg fun x => c x.1, if_neg fun x => c x.1, Lean.Grind.Semiring.add_zero, Lean.Grind.Semiring.add_zero]
    exact ⟨w.1.trans k.1, w.2.trans k.2⟩
theorem second_gen (γ : EP) (D : RowD) (sh : ∀ t, (L.uprods t).length = 15) (c1 : T.c < T.M1)
    (en : D.n = 9720 * T.K ∧ D.nt = 0 ∧ D.w0 = T.nrel ∧ D.m = 330 ∧ D.l = [(648 * T.K, 15)])
    (eu : ∀ t, D.u t = ((prods2 L b).getD t (0, 0)).1 ∧ D.v t = ((prods2 L b).getD t (0, 0)).2) (j e : Nat) (he : e < T.M2) :
    Packed.ent1 ((L.P.log (Par.upE a) (Par.upE b)).second γ) x (T.M2 * j + e) = (if e < 330 then D.x γ (330 * j + e) else 0) ∧
    Packed.ent2 ((L.P.log (Par.upE a) (Par.upE b)).second γ) x (T.M2 * j + e) = if e < 330 then D.y (330 * j + e) else 0 := by
  obtain ⟨en, nt, w0, em, el⟩ := en
  have eK := T.K_eq
  have l := (lists_all (L.P.log (Par.upE a) (Par.upE b)) (show 0 < T.M2 by omega) c1 γ 0 x (T.M2 * j + e)).2
  have w := wgt_em L hX b x γ T.nrel 972 T.M2 [(648 * T.K, 15)] (T.M2 * j + e) L.uprods
    (Packed.Log.wgt γ (L.P.log (Par.upE a) (Par.upE b)).n1 (Grid.place (L.P.log (Par.upE a) (Par.upE b)).M1 (L.P.log (Par.upE a) (Par.upE b)).M2
      (L.P.log (Par.upE a) (Par.upE b)).seg' (L.P.log (Par.upE a) (Par.upE b)).prods' (T.M2 * j + e))) rfl
  have u := Packed.div_mod_unit j he
  have b0 : bit (D.nt ≠ 0) = 0 := bit_neg fun x => x nt
  have k := c_row_at D γ (pr := L.uprods) (fun p => (evA b p.1, evA b p.2)) (R := 648 * T.K)
    (by rw [el, Packed.Real.range_const fun t _ => sh t]; exact (List.append_nil _).symm) (by rw [el, en]; show 648 * T.K * 15 + 0 = _; omega) rfl eu
    (n := T.M2) (t := T.M2 * j + e) (e := e) (by
      rw [u.2, RowD.col]
      split
      · rfl
      · rw [el, colOf, if_neg (by dsimp only; omega), colOf])
  rw [u.1, el, w0] at k
  rw [l.1.trans (w.1.trans k.1), l.2.trans (w.2.trans k.2)]
  by_cases c : e < 330
  · have z : ∀ f e j, D.tl f e j = 0 := fun f e j => if_neg (by omega)
    rw [if_pos c, if_pos c, RowD.x, RowD.y, z, z, em, Lean.Grind.Semiring.add_zero, Lean.Grind.Semiring.add_zero,
      show (330 * j + e) % 330 = e by omega, show (330 * j + e) / 330 = j by omega]
    exact ⟨rfl, rfl⟩
  · have z : ∀ f, D.get f e j = 0 := fun f => if_neg fun x => by
      rw [RowD.col, if_neg (by omega)] at x; exact Nat.not_lt_zero _ x.1
    rw [if_neg c, if_neg c, z, z, XP.hom.zero, Lean.Grind.Semiring.mul_zero]
    exact ⟨rfl, rfl⟩
end
section
variable {R : Par} (hp : R.pk) (ok : R.Ok) (i : Place) (cs : List Common) (a b : Nat → FP)
include hp ok
theorem sizesP : let T := R.task
    T.m = R.places.length ∧ T.f = R.f ∧ T.κ = R.kap ∧ T.K = R.K ∧ T.w = R.S.length ∧ T.k = R.K / 4 ∧ R.K ≤ 32 ∧ R.kap ≤ 63 ∧ T.c ≤ 256 ∧
    T.c * R.kap ≤ 318 ∧ 256 ≤ T.c * R.kap ∧ T.G ≤ 80 ∧ T.b ≤ 122880 ∧ T.M1 = 972 ∧ T.K = 32 ∧ T.b = 480 * T.c ∧ 1 ≤ T.M2 ∧ T.M2 ≤ 6655 ∧
    2 * T.R + 25 * T.b + 4346 * T.G < 2 ^ 30 ∧ 330 ≤ T.M2 ∧ T.nrel = 2 * T.R + 5 * T.b + 1890 * T.G ∧
    T.n4 = 2 * T.R + 3 * T.b + 356 * T.G ∧ R.k = 10 ∧ ((segP T).map fun s => s.1 * s.2).sum = 2 * T.R + 25 * T.b + 4346 * T.G := by
  intro T
  obtain ⟨e1, e2, e3, e4, e5⟩ := c_task_eq ok hp
  have hm := c_m_le ok hp
  obtain ⟨s1, _, _, s4, s5, s6, _, s8, s9, _⟩ := T.sizes hm
  have k0 := (ok.K_ok hp.1).1
  have f := T.M2_le hm
  have eR : T.R = 5600 * T.c + 356 * T.G := rfl
  have eb := T.b_eq
  have cv := T.cover
  have nu := Packed.Layout.nums T
  have c1 : T.c * R.kap = T.κ * T.c := by rw [← e3, Nat.mul_comm]
  refine ⟨e1, e2, e3, by omega, e5, e4, by omega, e3 ▸ s1, s4, by omega, by omega, by omega, s8, rfl, s6, eb, by omega, by omega,
    by omega, by omega, ?_, ?_, if_pos hp, segP_length T⟩
  · simp only [Packed.Lay.PM] at nu; omega
  · simp only [Index.Task.n4, Index.Task.zr]; omega
/-- The shape of the two lists. -/
theorem shapeP : (List.range R.task.nrel).map (fun k => ((R.lay cs).relOf k).1.length) = Grid.spread (segP R.task) := by
  generalize hL : R.lay cs = L
  have e1 : L.msk = fun i => Packed.Real.at' R.task (Packed.Real.rm R.task i) (Packed.Real.jOf R.task i) := by rw [← hL]; rfl
  have e2 : L.mxd = Packed.Real.at' R.task 5 := by rw [← hL]; rfl
  have e3 : L.non = Packed.Real.at' R.task 6 := by rw [← hL]; rfl
  have e4 : L.fin = Packed.Real.at' R.task 11 := by rw [← hL]; rfl
  exact Packed.Real.shape_of L e1 e2 e3 e4
omit hp ok in
theorem shapeQ (t : Nat) : ((R.lay cs).uprods t).length = 15 := (List.length_map _).trans (Packed.Less.uspReal_ok R.task om t).1
theorem headP (h : Nat) (hh : h < R.task.R) : let s := a (Packed.Lay.isrc R.task h); let ρ := a (Packed.Lay.iρ R.task h)
    (prods1 (R.lay cs) a).getD (2 * h) (0, 0) = (s - ρ, s + ρ) ∧ (prods1 (R.lay cs) a).getD (2 * h + 1) (0, 0) = (a (Packed.Lay.iρb R.task h), ρ) := by
  intro s ρ
  have e : ∀ t, t < 2 * R.task.R → (prods1 (R.lay cs) a).getD t (0, 0) =
      ((((R.lay cs).relOf t).1.map fun p => (evA a p.1, evA a p.2)).headD (0, 0)) := fun t ht => by
    have n : R.task.nrel = 2 * R.task.R + (R.task.nrel - 2 * R.task.R) := by have := (sizesP hp ok).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
    rw [prods1, n, List.range_add, List.flatMap_append, flatMap_congr' (g := fun k =>
      [(((R.lay cs).relOf k).1.map fun p => (evA a p.1, evA a p.2)).headD (0, 0)]) fun k hk => by
        unfold Packed.Layout.relOf; rw [if_pos (List.mem_range.1 hk)]; split <;> rfl, ← List.map_eq_flatMap, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa using ht), List.getElem?_map, List.getElem?_range ht]; rfl
  rw [e _ (by omega), e _ (by omega)]
  unfold Packed.Layout.relOf
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), show 2 * h / 2 = h by omega, show (2 * h + 1) / 2 = h by omega]
  simp only [List.map_cons, List.headD_cons, evA, Packed.Aff.fn, lsum_cons, lsum_nil, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind
theorem linP : (rowP R i cs a).tx 0 = 0 - lsum (List.range R.task.R) (fun h => ((R.lay cs).γ * (R.lay cs).γ) ^ (h + 1)) +
    lsum (List.range (5 * R.task.b + 1890 * R.task.G)) fun t =>
      (R.lay cs).γ ^ (2 * R.task.R + t + 1) * XP.emb (evA a ((R.lay cs).relOf (2 * R.task.R + t)).2) := by
  have n := (sizesP hp ok).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have key : ∀ m, m ≤ R.task.R → lsum (List.range (2 * m)) (fun k => (R.lay cs).γ ^ (k + 1) * XP.emb (evA a ((R.lay cs).relOf k).2)) =
      0 - lsum (List.range m) fun h => ((R.lay cs).γ * (R.lay cs).γ) ^ (h + 1) := fun m hm => by
    induction m with
    | zero => show (0 : EP) = 0 - 0; grind
    | succ m ih =>
      have e0 : XP.emb (evA a ((R.lay cs).relOf (2 * m)).2) = 0 := by
        unfold Packed.Layout.relOf; rw [if_pos (by omega), if_pos (by omega), ← XP.hom.zero]
        exact congrArg XP.emb (Lean.Grind.Semiring.add_zero _)
      have e1 : XP.emb (evA a ((R.lay cs).relOf (2 * m + 1)).2) = -1 := by
        unfold Packed.Layout.relOf; rw [if_pos (by omega), if_neg (by omega), ← XP.hom.one, ← XP.hom.neg]
        exact congrArg XP.emb (by show (0 : FP) + -1 = -1; grind)
      have p : ∀ g : EP, ∀ n, g ^ (2 * n) = (g * g) ^ n := fun g n => by
        induction n with
        | zero => rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero]
        | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ,
            Lean.Grind.Semiring.pow_succ, ih]; grind
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, lsum_range_succ, lsum_range_succ, lsum_range_succ, ih (by omega), e0, e1,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega, p]
      grind
  show lsum (List.range R.task.nrel) _ = _
  rw [show R.task.nrel = 2 * R.task.R + (5 * R.task.b + 1890 * R.task.G) by omega, c_lsum_range_add, key _ (Nat.le_refl _)]
theorem first_eq (t : Nat) : let L := R.lay cs; let v := (L.P.log (Par.upE a) (Par.upE b)).first L.γ L.ς
    Packed.ent1 v (XP.emb (ptP i)) t = (rowP R i cs a).x L.γ t ∧ Packed.ent2 v (XP.emb (ptP i)) t = (rowP R i cs a).y t := by
  obtain ⟨-, -, -, -, -, -, -, -, c1, -, -, -, -, m1, -, -, m2, -⟩ := sizesP hp ok
  exact first_gen _ rfl a b _ _ _ _ (shapeP hp ok cs) m2 (by omega) (by dsimp only [rowP]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (fun _ => by dsimp only [rowP]; exact ⟨rfl, rfl⟩) (fun j => by dsimp only [rowP]; exact tail_gen _ rfl a b _ _ _ j) t
theorem second_eq (j e : Nat) (he : e < R.task.M2) : let L := R.lay cs; let v := (L.P.log (Par.upE a) (Par.upE b)).second L.γ
    Packed.ent1 v (XP.emb (ptP i)) (R.task.M2 * j + e) = (if e < 330 then (rowQ R cs b).x L.γ (330 * j + e) else 0) ∧
    Packed.ent2 v (XP.emb (ptP i)) (R.task.M2 * j + e) = if e < 330 then (rowQ R cs b).y (330 * j + e) else 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, c1, -, -, -, -, m1, -⟩ := sizesP hp ok
  exact second_gen _ rfl a b _ _ _ (shapeQ cs) (by omega) (by dsimp only [rowQ]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (fun _ => by dsimp only [rowQ]; exact ⟨rfl, rfl⟩) j e he
theorem second_f1 (ε : EP) (e : Nat) (he : e < R.task.M2) : let L := R.lay cs; let v := (L.P.log (Par.upE a) (Par.upE b)).second L.γ
    L.Φ.f1 (Packed.ent1 v (XP.emb (ptP i))) ε e = (if e < 330 then (trueFold 330).f1 ((rowQ R cs b).x L.γ) ε e else 0) ∧
    L.Φ.f1 (Packed.ent2 v (XP.emb (ptP i))) ε e = if e < 330 then (trueFold 330).f1 (rowQ R cs b).y ε e else 0 := by
  intro L v
  have h := fun j => second_eq hp ok i cs a b j e he
  have key : ∀ X X' : Nat → EP, (∀ j, X (R.task.M2 * j + e) = if e < 330 then X' (330 * j + e) else 0) →
      (trueFold R.task.M2).f1 X ε e = if e < 330 then (trueFold 330).f1 X' ε e else 0 := fun X X' h => by
    split
    · next c => exact interp_congr (fun j _ => (h j).trans (if_pos c)) ε
    · next c => exact f1_zero _ X ε e fun j => (h j).trans (if_neg c)
  exact ⟨key _ _ fun j => (h j).1, key _ _ fun j => (h j).2⟩
theorem second_in1 (ε : EP) : let L := R.lay cs
    Packed.Prog.in1 L.Φ ((L.P.log (Par.upE a) (Par.upE b)).second L.γ) ε (XP.emb (ptP i)) = ip1 330 ((rowQ R cs b).x L.γ) (rowQ R cs b).y ε := by
  intro L
  have m2 := (sizesP hp ok).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := second_f1 hp ok i cs a b ε
  have key : ∀ F G F' G' : Nat → EP, (∀ e, e < R.task.M2 → F e = (if e < 330 then F' e else 0) ∧ G e = if e < 330 then G' e else 0) →
      lsum (List.range R.task.M2) (fun e => F e * G e) = lsum (List.range 330) fun e => F' e * G' e := fun F G F' G' h => by
    rw [show R.task.M2 = 330 + (R.task.M2 - 330) by omega, c_lsum_range_add, lsum_eq_zero (l := List.range (R.task.M2 - 330)) fun e he => by
      rw [(h _ (by have := List.mem_range.1 he; omega)).2, if_neg (by omega), Lean.Grind.Semiring.mul_zero], Lean.Grind.Semiring.add_zero]
    exact lsum_congr fun e he => by
      have he := List.mem_range.1 he
      rw [(h e (by omega)).1, (h e (by omega)).2, if_pos he, if_pos he]
  exact key _ _ _ _ h
/-- The claim, in the order in which j_target forms it. -/
theorem target_eq : let L := R.lay cs; let T := R.task; let n := 2 * T.R + 5 * T.b + 1642 * T.G
    (L.P.log (Par.upE a) (Par.upE b)).target L.γ L.ς (XP.emb (ptP i)) =
      lsum (List.range (648 * T.K)) (fun t => L.γ ^ (n + 248 * T.G + t + 1) * XP.emb (b (Packed.Lay.oU T + t) + Par.uSum cs t)) +
      lsum (List.range R.kap) fun g => (lsum (List.range T.b) (fun p => L.γ ^ (n - T.b - 1127 * T.G + p + 1) * XP.emb (evA b (L.ncA p g))) +
        lsum (List.range (248 * T.G)) fun j => L.γ ^ (n + j + 1) * XP.emb (evA b (L.tdA j g))) * L.ς ^ (g + 1) := by
  intro L T n
  rw [← (c_task_eq ok hp).2.2.1]
  exact target_gen L rfl a b _ L.γ L.ς n rfl
/-- The elements of the check among the values. -/
theorem elts_eq (x : EP) : let L := R.lay cs; let T := R.task; let A := Par.upE a; let B := Par.upE b; let o := Packed.Lay.oE T
    L.P.x0.fn A x = eltAt XP a (T.n0 - 36) ∧ L.P.y0.fn A x = eltAt XP a (T.n0 - 24) ∧
    L.P.x0'.fn B x = eltAt XP b (o + 12 * (2 * T.M1 + 2)) ∧ L.P.y0'.fn B x = eltAt XP b (o + 12 * (2 * T.M1 + 3)) ∧
    (∀ j, j < 2 * T.M1 - 2 → (L.P.h1 (j + 1)).fn B x = eltAt XP b (o + 12 * (4 + j))) ∧
    (∀ j, j < 2 * T.M2 → (L.P.h2 (if j = 0 then 0 else j + 1)).fn B x = eltAt XP b (o + 12 * (2 * T.M1 + 4 + j))) ∧
    o + 12 * (2 * T.M1 + 4 + 2 * T.M2) ≤ Packed.Lay.nW T ∧ T.n0 - 12 + 2 * T.R ≤ Packed.Lay.nS T ∧ T.wd * T.nmx + T.R + 36 ≤ T.n0 := by
  intro L T A B o
  have w := Packed.Layout.baseW_eq (T := T)
  have n0 := Packed.Lay.n0_eq T
  have m := masks_gen L rfl b x
  have o' : o = Packed.Lay.oE T := rfl
  refine ⟨elt_gen L rfl a x _, elt_gen L rfl a x _, iel_gen L rfl b x _, iel_gen L rfl b x _, m.1, m.2, by omega, ?_, by omega⟩
  simp only [Packed.Lay.nS, Packed.Lay.base]; omega
end
end Threshold.JPf

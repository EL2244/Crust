import Model.PE.Rounds
import Moulin.ValBase
import Moulin.ValSeg
/-! The log of a run as a list of entries: shapes, segments, Reveal and the opened values. -/
namespace Threshold.Moulin.Val
open E2E hiding Vec Head
open Lean.Grind Fields MM MM.Pg Threshold.JPf
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] keygen Pg.Circ.run keygenShape
variable {R : Par} (cs : List Common) (s : Val → FP)

/-- The entries of the log, and the shares by use. -/
noncomputable def ents (R : Par) (cs : List Common) : List (Ent FP) := (R.rounds cs).flatten
noncomputable def uses (R : Par) (cs : List Common) (s : Val → FP) : Pl → FP := fun p => s (R.plc cs p)
theorem toLog_at (φ : Pl → Val) (L : List (Ent FP)) (z : Nat → FP) (t : Nat) :
    (toLog φ L z).rel t = (L[t]?.map fun e => mapR φ e.rel).getD ⟨[], ⟨0, []⟩⟩ := by
  simp only [toLog]
  cases L[t]? <;> rfl
theorem rel_eq (t : Nat) : (R.log cs).rel t = ((ents R cs)[t]?.map fun e => mapR (R.plc cs) e.rel).getD ⟨[], ⟨0, []⟩⟩ := by
  rw [Par.log, toLog_at, ents]
theorem linAt_eq (t : Nat) : linAt s R cs t = LV (ents R cs) (uses R cs s) t := by
  rw [linAt, rel_eq, LV]
  cases (ents R cs)[t]? with
  | some e => exact mapA_eval (R.plc cs) e.rel.lin s
  | none => simp only [Option.map_none, Option.getD_none, Aff.eval, lsum_nil]; grind
theorem flatMap_range {α β : Type} (L : List α) (f : Option α → List β) :
    (List.range L.length).flatMap (fun t => f L[t]?) = L.flatMap fun a => f (some a) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons, ← ih]; rfl
theorem prodsOf_eq : prodsOf (R.log cs) s = pvs (ents R cs) (uses R cs s) := by
  have := flatMap_range (ents R cs) fun o => ((o.map fun e => mapR (R.plc cs) e.rel).getD ⟨[], ⟨0, []⟩⟩ : Rel Val FP).prods.map
    fun p => (p.1.eval s, p.2.eval s)
  simp only [prodsOf, Layout.rows, List.map_flatMap, List.map_map, pvs, rel_eq, Function.comp_def]
  refine Eq.trans this (congrArg (List.flatMap · _) (funext fun e => ?_))
  simp only [Option.map_some, Option.getD_some, mapR, List.map_map, Function.comp_def, mapA_eval, Ent.rel_prods]; rfl
theorem prodAt_eq (n : Nat) : prodNo s R cs n = PV (ents R cs) (uses R cs s) (nsq R + n) := by rw [prodNo, prodsOf_eq]; rfl
/-- The shapes of the rounds. -/
theorem shapes (_ : KB R) (_ : R.Ok) : (R.rounds cs).map (List.map Ent.sh) = keygenShape := by
  rw [PE.rounds_eq]; exact ((good_keygen realC).run _ 0).1
theorem sh_counts {L : List (List (Ent FP))} (e : L.map (List.map Ent.sh) = keygenShape) : L.flatten.length = 42646 ∧ pc L.flatten = 45475 := by
  have e : L.flatten.map Ent.sh = _ := List.map_flatten.trans (congrArg List.flatten e)
  have a := congrArg List.length e
  have b := congrArg (fun l => (l.map (·.2)).sum) e
  rw [List.length_map] at a
  simp only [List.map_map, Function.comp_def, Ent.sh] at b
  exact ⟨a.trans keygen_counts.2.1, b.trans keygen_counts.2.2.1⟩
theorem toLog_R (φ : Pl → Val) (L : List (Ent FP)) (z : Nat → FP) : (toLog φ L z).R = L.length ∧ (toLog φ L z).zp = z := ⟨rfl, rfl⟩
theorem log_R (h : KB R) (ok : R.Ok) : (R.log cs).R = nrel R ∧ (prodsOf (R.log cs) s).length = nprod R ∧ (R.log cs).zp = R.zp cs := by
  have e := sh_counts (shapes cs h ok)
  refine ⟨?_, ?_, ?_⟩
  · rw [Par.log, (toLog_R ..).1, e.1, nrel]
  · rw [prodsOf_eq, length_pvs, ents, e.2, nprod]
  · rw [Par.log, (toLog_R ..).2]

/-- The value of relation t, whose products start at number P and are m. -/
theorem rel_val (L : List (Ent FP)) (σ : Pl → FP) {t : Nat} {e : Ent FP} (he : L[t]? = some e) : e.rel.eval σ =
    lsum (List.range e.gate.prods.length) (fun k => (PV L σ (pc (L.take t) + k)).1 * (PV L σ (pc (L.take t) + k)).2) + LV L σ t := by
  obtain ⟨ht, e1⟩ := List.getElem?_eq_some_iff.1 he
  have d : L = L.take t ++ (e :: L.drop (t + 1)) := by rw [← e1, ← List.drop_eq_getElem_cons ht, List.take_append_drop]
  have p : ∀ k, k < e.gate.prods.length → PV L σ (pc (L.take t) + k) =
      ((e.gate.prods.getD k default).1.eval σ, (e.gate.prods.getD k default).2.eval σ) := fun k hk => by
    have l := length_pvs (L.take t) σ
    conv => lhs; arg 1; rw [d]
    simp only [PV, pvs, List.flatMap_append, List.flatMap_cons, List.getD_eq_getElem?_getD] at l ⊢
    rw [List.getElem?_append_right (by omega), l, Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [hk])]
    simp [hk]
  rw [Rel.eval, LV, he, Ent.rel_prods, lsum_congr (l := List.range _) fun k hk => by rw [p k (List.mem_range.1 hk)]]
  congr 1
  generalize e.gate.prods = l
  induction l with
  | nil => rfl
  | cons a l ih => rw [lsum_cons, ih, List.length_cons, List.range_succ_eq_map, lsum_cons, lsum_map]; rfl
/-- The numbers of products of all relations. -/
def counts (_ : Par) : List Nat := keygenShape.flatten.map (·.2)
theorem rel_seg (h : KB R) (ok : R.Ok) {a b : List Nat} {cnt m j : Nat} (e : counts R = a ++ (List.replicate cnt m ++ b)) (hj : j < cnt) :
    relAt s R cs (a.length + j) = lsum (List.range m) (fun k => (PV (ents R cs) (uses R cs s) (a.sum + m * j + k)).1 *
      (PV (ents R cs) (uses R cs s) (a.sum + m * j + k)).2) + linAt s R cs (a.length + j) := by
  have c : (ents R cs).map (·.gate.prods.length) = a ++ (List.replicate cnt m ++ b) := by
    rw [← e, counts, ← shapes cs h ok, ← List.map_flatten, List.map_map]; rfl
  have g := congrArg (·[a.length + j]?) c
  simp only [List.getElem?_map] at g
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hj),
    List.getElem?_replicate, if_pos hj] at g
  obtain ⟨x, hx, hm⟩ := Option.map_eq_some_iff.1 g
  have p : pc ((ents R cs).take (a.length + j)) = a.sum + m * j := by
    rw [pc, List.map_take, c, List.take_length_add_append, List.take_append_of_le_length (by simp; omega), List.take_replicate,
      List.sum_append, List.sum_replicate_nat, Nat.min_eq_left (by omega), Nat.mul_comm]
  rw [relAt, rel_eq, hx, linAt_eq, ← p, ← hm]
  exact (mapR_eval ..).trans (rel_val _ _ hx)
theorem seg_of (h : KB R) (ok : R.Ok) {a b : List Nat} {t p cnt m : Nat} (e : counts R = a ++ (List.replicate cnt m ++ b))
    (ht : a.length = t) (hp : a.sum = nsq R + p) : Seg R t p cnt m := fun cs s j hj => by
  rw [← ht, rel_seg cs s h ok e hj, hp]
  simp only [prodAt_eq, Nat.add_assoc]

theorem lens_eq (h : KB R) (ok : R.Ok) : (R.rounds cs).map List.length = R.lens := by
  rw [Par.lens, if_neg (by rw [h.key ok]; decide), ← shapes cs h ok]; simp [Function.comp_def]
theorem k_eq (h : KB R) : R.k = R.lens.length + 1 := if_neg fun c => by
  rcases h with h | h
  · rw [c.1] at h; cases h
  · exact c.2 h.2
theorem get_flatten {α : Type} (l : List (List α)) (r j : Nat) (hj : j < (l.getD r []).length) :
    l.flatten[((l.map List.length).take r).sum + j]? = (l.getD r [])[j]? := by
  induction l generalizing r with
  | nil => simp at hj
  | cons a l ih =>
    cases r with
    | zero => simpa using List.getElem?_append_left (by simpa using hj)
    | succ r =>
      rw [List.flatten_cons, List.map_cons, List.take_succ_cons, List.sum_cons, List.getElem?_append_right (by omega),
        show a.length + _ + j - a.length = ((l.map List.length).take r).sum + j by omega]
      exact ih r hj
theorem reveal_gen (L : List (List (Ent FP))) (φ : Pl → Val) (r : Nat) (c : FP) :
    (L.getD r []).map (fun e => c * (mapR φ e.rel).eval s) = tab ((L.map List.length).getD r 0) fun j =>
      c * ((L.flatten[((L.map List.length).take r).sum + j]?.map fun e => mapR φ e.rel).getD ⟨[], ⟨0, []⟩⟩ : Rel Val FP).eval s := by
  have l : (L.map List.length).getD r 0 = (L.getD r []).length := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases L[r]? <;> rfl
  rw [l]
  refine List.ext_getElem (by simp [tab]) fun j a b => ?_
  have hj : j < (L.getD r []).length := by simpa using a
  have g := get_flatten L r j hj
  rw [List.getElem?_eq_getElem hj] at g
  simp only [tab, List.getElem_map, List.getElem_range, g, Option.map_some, Option.getD_some]
/-- Reveal on r replies lists the relations of its round. -/
theorem reveal_eq (h : KB R) (ok : R.Ok) (v : View) (i : Place) (_ : 1 ≤ cs.length) (_ : cs.length < R.k) :
    R.reveal v i cs s = addPad v.s.p (.show (cs.length + 2)) R.D i
      (tab (R.lens.getD (cs.length - 1) 0) fun j => R.wt ptP i * relAt s R cs (rel0 R cs.length + j)) := by
  rw [Par.reveal, reveal_gen, lens_eq cs h ok]
  refine congrArg (addPad v.s.p (.show (cs.length + 2)) R.D i) (congrArg (tab _) (funext fun j => ?_))
  rw [relAt, rel_eq, rel0, ents]
theorem rowOf_get (ns : List Nat) (xs : List (Nat → FP)) (r j : Nat) (hj : j < ns.getD r 0) :
    rowOf ns xs ((ns.take r).sum + j) = xs.getD r (fun _ => 0) j := by
  induction r generalizing ns xs with
  | zero => cases ns <;> cases xs <;> simp_all [rowOf]
  | succ r ih =>
    cases ns with
    | nil => simp at hj
    | cons n ns => cases xs with
      | nil => rfl
      | cons x xs =>
        rw [List.take_succ_cons, List.sum_cons, rowOf, if_neg (by omega), show n + _ + j - n = (ns.take r).sum + j by omega]
        exact ih ns xs hj
/-- The opened values of the round whose Sum stands in common part r. -/
theorem zp_at (h : KB R) {r j : Nat} (h1 : 1 ≤ r) (h2 : r < R.k) (hj : j < R.lens.getD (r - 1) 0) :
    R.zp cs (rel0 R r + j) = (cs.getD r .nil).sum.p.getD j 0 := by
  rw [Par.zp, rel0, rowOf_get _ _ _ _ hj]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop, show 1 + (r - 1) = r by omega]
  cases cs[r]? <;> rfl
/-- The round of the squares opens every log. -/
theorem squares_at {α : Type} {n : Nat} {f : (Nat → FP) → Pg.Circ FP α} {L zp o} (h : CAt L zp ((Pg.squares n).then f) ⟨0, 0, 0, 0, 0⟩ o)
    (σ : Pl → FP) : (∀ i, i < n → LV L σ i = 0 ∧ PV L σ i = (σ (.src i), σ (.src i))) ∧
    ∃ sq, (∀ i, i < n → sq i = zp i) ∧ CAt L zp (f sq) ⟨n, n, 0, 0, 0⟩ o := by
  obtain ⟨w, a, b⟩ := h.then
  have z := fun (i : Nat) (_ : i < n) => sz_reveal [((var (.src i) : A FP), (var (.src i) : A FP))] (cst 0)
  have key : ∀ i, i < n → (LV L σ i = 0 ∧ PV L σ i = (σ (.src i), σ (.src i))) ∧ (Pg.squares n).k w i = zp i := fun i hi => by
    obtain ⟨w', c, d⟩ := At.forU (a := ⟨1, 1, 0, 0, 0⟩) a z hi
    have e := At.reveal c σ
    have e3 := e.2.2 0 (by simp)
    simp only [Cur.add_def, Cur.mul, List.length_singleton, Nat.mul_one, Nat.zero_add, Nat.add_zero, eval_cst, List.getD_cons_zero,
      eval_var] at e e3
    exact And.intro (And.intro e.1 e3) (d.trans e.2.1)
  exact ⟨fun i hi => (key i hi).1, _, fun i hi => (key i hi).2, b.cast (by rw [Pg.squares, sz_forN (a := ⟨1, 1, 0, 0, 0⟩) z]; simp [Cur.add_def, Cur.mul])⟩
theorem squares_log {α : Type} (P : Pg.Circ FP α) {n : Nat} {f} (e : P = (Pg.squares n).then f) (zp : Nat → FP) (σ : Pl → FP) {i : Nat}
    (hi : i < n) : LV (P.run zp 0 (cnt3 0 0 0)).1.flatten σ i = 0 ∧ PV (P.run zp 0 (cnt3 0 0 0)).1.flatten σ i = (σ (.src i), σ (.src i)) := by
  subst e; exact (squares_at (CAt.start _ zp) σ).1 i hi
theorem squares_key (zp : Nat → FP) (σ : Pl → FP) {i : Nat} (hi : i < 22628) :
    LV ((keygen realC).run zp 0 (cnt3 0 0 0)).1.flatten σ i = 0 ∧ PV ((keygen realC).run zp 0 (cnt3 0 0 0)).1.flatten σ i = (σ (.src i), σ (.src i)) :=
  squares_log (n := 22628) _ (by unfold keygen; rfl) zp σ hi
theorem counts_head : ∃ b, counts R = [] ++ (List.replicate 22628 1 ++ b) :=
  ⟨_, by rw [counts, keygenShape, List.flatten_cons, List.map_append, List.map_replicate, List.nil_append]⟩
theorem one_prod (X : Nat → FP × FP) (n : Nat) {a : FP} (h : X n = (a, a)) : lsum (List.range 1) (fun k =>
    (X (([] : List Nat).sum + 1 * n + k)).1 * (X (([] : List Nat).sum + 1 * n + k)).2) + 0 = a * a := by
  simp only [List.sum_nil, Nat.zero_add, Nat.one_mul, List.range_one, lsum_cons, lsum_nil, Nat.add_zero, h]; grind
theorem squares (h : KB R) (ok : R.Ok) {n : Nat} (hn : n < nsq R) : (prodsOf (R.log cs) s).getD n (0, 0) = (s (.inl n), s (.inl n)) ∧
    linAt s R cs n = 0 ∧ relAt s R cs n = s (.inl n) * s (.inl n) := by
  rw [nsq] at hn
  have u : uses R cs s (.src n) = s (.inl n) := rfl
  have k : LV (ents R cs) (uses R cs s) n = 0 ∧ PV (ents R cs) (uses R cs s) n = (s (.inl n), s (.inl n)) := by
    rw [← u, ents, PE.rounds_eq]
    exact squares_key _ _ hn
  obtain ⟨b, c⟩ := counts_head (R := R)
  have r := rel_seg cs s h ok c hn
  have e : ([] : List Nat).length + n = n := Nat.zero_add n
  rw [e, linAt_eq, k.1] at r
  refine ⟨?_, (linAt_eq ..).trans k.1, r.trans (one_prod (PV (ents R cs) (uses R cs s)) n k.2)⟩
  rw [prodsOf_eq, ← k.2, PV]
end Threshold.Moulin.Val

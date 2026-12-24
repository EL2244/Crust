import RecursiveNode.ReGlue
import RecursiveNode.BlockBytesStatement
import LedgerRules.EffectingWord
/-! re's glue gives the step; the riding form; the node's side pairs. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits CompiledCircuits List
theorem re_nat (n) : (reR n).Natural := fun {_ _ _ _ _ _ f A A'} h v => by
  have c : ∀ l x, chE A' (CompiledCircuits.after f v) (f.w x) l = f.w (chE A v x l) := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons o l ih => intro x; simp only [chE, ← ih, ccA, h.sel, h.H, map_cons, map_nil]; rfl
  exact ⟨by simp only [reR, lbA, ccA, map_flatMap, Chk.map, h.tt, h.H, h.n, h.cN, map_cons, map_nil]; rfl, rfl, by simp only [reR, map_cons, map_nil, h.H, ← c, h.z, map_flatMap]; rfl⟩
section
variable {W : Type} [DecidableEq W] (o : Ops W) (v : Vars W U Bool)
def raW (l : List Nat) : List ((W × W) × Bool) := l.map fun i => ((v.w i, ccA (val o) v i), v.b i)
omit [DecidableEq W] in
theorem ch_val : ∀ l x, chE (val o) v x l = (chain o x ((raW o v l).map fun x => (o.H 1051 [x.1.1, x.1.2], x.2))).1
  | [], _ => rfl | _ :: l, _ => ch_val l _
/-- R label u: a record meets the row's relation; Rec of bytes_B -/
def RecOf (D : Cs W) (R : W → W → Prop) (f u : W) : Prop := ∃ c w n, (1070, [f, c, w, (val o).n n]) ∈ D ∧ R (o.H 1070 [f, c, w, (val o).n n]) u
end
open CompiledCircuits.FrameRows Leaf in
/-- re on its rows; q = the columns of (label, u), row by row -/
theorem re_app2 {Lg : Leaf.Calls} {I : Inst} {P Hs sg lk rr d alg m q} {x : Ob} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) (s : x.Sat Lg) {ns} (k : Frm x ns) {p L D} {R : W4 → W4 → Prop}
    (c : (reR m).checkC I.cv x.1.b x.1.cap (x.1.F.take 4 ++ q) p L = true) : let v := wit L decW x.2
    (grp (q.map x.2)).map decW = (osE m).flatMap (fun i => [v.w (i + 4), v.w (i + 2), v.w (i + 5), v.w (i + 3)]) ∧
    ((∀ i ∈ osE m, R (v.w (i + 4)) (v.w (i + 2)) ∧ R (v.w (i + 5)) (v.w (i + 3)) ∧ ∀ n ∈ [1, 2], (1070, [v.w i, ccA (val I.o) v i, v.w (i + 1), (val I.o).n n]) ∈ D) → (∀ i ∈ osE m, (∀ u ∈ [v.w (i + 2), v.w (i + 3)], RecOf I.o D R (v.w i) u) → rr (v.w i) (I.o.H 1071 [v.w (i + 2), v.w (i + 3)])) →
      App2 I P Hs sg lk rr d alg x [.a (raW I.o v (osE m))]) := by
  obtain ⟨h, -, e⟩ := relC_sound hL I.real s.1 s.2.1 s.2.2 (re_nat m) c
  rw [List.map_append, List.map_take, k.2.2] at e
  have ⟨e1, e⟩ := List.cons.inj e
  refine ⟨e.symm, fun g z => one (e1.symm.trans (by rw [ch_val]; rfl)) fun _ _ => all_eq_true.2 (forall_mem_map.2 fun i n => z i n ?_)⟩
  have a := eq_of_beq (h _ (mem_flatMap.2 ⟨i, n, .head _⟩)); have b := eq_of_beq (h _ (mem_flatMap.2 ⟨i, n, .tail _ (.head _)⟩))
  exact forall_mem_cons.2 ⟨⟨_, _, 1, (g i n).2.2 _ (.head _), by have := (g i n).1; rwa [a] at this⟩, forall_mem_singleton.2 ⟨_, _, 2, (g i n).2.2 _ (.tail _ (.head _)), by have := (g i n).2.1; rwa [b] at this⟩⟩
/-- with cc read from each body, the pairs (g, cc) of bytes_B are Pack.side -/
theorem side_cc {o : Ops W4} {P : Par} (on : P.off (.slot 79) = false) {p : Pack W4} (h : ∀ y ∈ p, y.1.full P = true) :
    (cellsE o P (fun b j => b.cc.getD j (zero o)) p).flatten.map (fun x => (x.g, x.cc)) = p.side o P := by
  simp only [cellsE, Pack.side, ← flatMap_def, map_flatMap, map_map]
  refine flatMap_congr fun y m => ext_getElem (by rw [side_len o P on (h y m)]; simp) fun j a b => ?_
  simp [Hd.side] at b; simp [Hd.side, itemG, gC, hc, getElem?_eq_getElem b]
open LedgerRules.Safe CompiledCircuits.FrameRows in
/-- the riding form on bytes: every cell has its V and its unit -/
theorem ride_B {I : Inst} {P Hs sg lk rr r d g D ev Ver Vf cr fee a} {y : Body W4} {Rec : W4 → W4 → Prop} {l : List O2} {Lw : List _} (hP : P.Ok) (nj : Safe.NumInj I.o) (n : 16 < g.n) : let o := I.o; let b := (cellsE o P cr [(y, fee, a)]).flatten; let st := l.flatMap (·.2.2)
    rideE o g a ev Ver Vf b → NC o.H (zero o) D → (∀ f z, lk f z → ∃ i ∈ Lw, Link o P r d i f z ∧ [gC o i.1, cC o i] ⊆ D) → (∀ x, Ver x → ∃ us, x.cc = o.H 1071 us ∧ (1071, us) ∈ D ∧ ∀ u ∈ us, Rec x.f u) →
    (∀ i k z, Vf i k z ev → (∀ x ∈ l, GoodFrame I P Hs sg lk rr 0 1 g.ka x) ∧ Links (l.map (·.1)) ∧ ∃ y ∈ l.map (·.1), z = Leaf.d4 y.2 169) → (∀ y w, .s y w ∉ st.flatMap (·.base)) →
    (DomainTagNumber.it, [(RecursiveRows.full o false (lvE o b)).1, a]) :: (RecursiveRows.full o false (lvE o b)).2 ++ b.map (·.l) ++ (range y.As.length).flatMap (fun j => [dvC o (y.vpub o P a j), gC o (y.spub o P j)]) ++ st.flatMap (·.calls o 0 1) ⊆ D →
    LostHeader g.ka (g.n, hdr o (StampCellCheck.as g 11) true a [lvE o b] ev) l ∨ ∀ j < y.As.length, Held o P Hs box (st.flatMap (·.base)) (.v (y.vpub o P a j)) ∧ ∃ i ∈ Lw, EU.Ok o (RowB o (·.i ∈ Lw) Rec) P r d ⟨y.spub o P j, i⟩ := by
  intro o b st c nc hl hv e f s
  simp only [rideE, Bool.and_eq_true, all_eq_true] at c; simp only [cons_append, cons_subset, append_subset] at s
  obtain ⟨e1, e2, z, u, e3⟩ := e _ _ _ c.2; obtain ⟨o1, ⟨⟨o2, o3⟩, o4⟩, o5⟩ := s
  refine (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by omega)]; exact (digest_eq (g := StampCellCheck.as g 11)).symm.trans e3)).imp_right fun w j lt => ?_
  obtain ⟨t1, t2, -⟩ := soundE hP I.num nc w.1 (fun s i _ z => o5 (mem_flatMap.2 ⟨s, i, z⟩)) f o1 (by have := w.2; rwa [show Leaf.d4 _ 6 = encW _ from rfl, I.real.de] at this)
  have m : (⟨_, _, hc o (gC o (y.spub o P j)), cr y j⟩ : Ce) ∈ b := mem_append_left _ (mem_map_of_mem (mem_range.2 lt))
  have b1 := fun w i => full_op _ o2 w (mem_flatMap.2 ⟨_, m, i⟩); have cs := fun w i => o4 (a := w) (mem_flatMap.2 ⟨_, mem_range.2 lt, i⟩)
  obtain ⟨i, i1, i2, i3⟩ := hl _ _ (t2 _ _ (o3 (mem_map_of_mem m)) (b1 _ (.tail _ (.head _)))); obtain ⟨v, w1, w2, w3⟩ := hv _ (c.1.2 _ m)
  exact ⟨t1 y j (cs _ (.head _)) (b1 _ (.head _)), i, i1, jk i1 nj nc i2 w1 w3 (cons_subset.2 ⟨cs _ (.tail _ (.head _)), append_subset.2 ⟨i3, cons_subset.2 ⟨w2, nil_subset _⟩⟩⟩)⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.side_cc
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.ride_B
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.re_app2

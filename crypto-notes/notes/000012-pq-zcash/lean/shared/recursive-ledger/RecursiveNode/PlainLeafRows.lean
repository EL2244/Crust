import RecursiveNode.PlainLeafFrame
import RecursiveNode.WideJoined
import LedgerRules.KeyRowSound
/-! The recursive design: rows of lk => its header holds H_lk(item, kw) for an L witness whose checks hold and whose keys pass the AK rows. The ring region, its ties to h and t1, kd and kt are not read. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf LedgerRules.ChainCircuits
theorem lk_rows {Lg : Calls} {I : Inst} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {x : Ob} (s : x.Sat Lg) {P d id ka j p L gs G fd} {y : D Nat} (t : std I.cv 1050)
    (k : CompiledCircuits.check (tableC x.1.b) x.1.cap (lkS id ka (I.cv 1050)) fd x.1.p x.1.L = true) (c : (ordR P 2 d).checkCL I.cv G x.1.b x.1.cap j false p L gs = true) (f : x.1.F = (p.port.map (·.2)).take 4 ++ y.l) :
    let i := Tr.oin.ofVars (OIn.blankL P 2 d) (wit L decW x.2); let A := val I.o
    d4 x.2 169 = kx (fV realC) 0 10 (x.σ 0) ka ∧ decW (d4 (x.σ 0) 6) = I.o.H 1050 [itemS A i.1, decW (mapD x.2 y)] ∧ P.ok (OIn.cks A P d 1 i) ∧
      Mets realC G ((pairs (OIn.ports A i)).flatMap fun y => (encW y).l) (gs.map fun g i => ev x.2 (g.2.var i)) := by
  obtain ⟨_, _, ⟨a, rfl, rfl⟩, e, m⟩ := leaf_rows hL I.real s.1 s.2.1 s.2.2 (ord_nat P 2 d 1) c
  obtain ⟨z, u, q⟩ := check_sat hL (fun _ _ => []) s.1 s.2.1 k (tableC_holds s.2.2)
  rw [show List.map _ x.1.p.port = _ from f, List.map_append, List.map_take] at q
  rw [show x.σ 0 = fun i => (x.1.L.env x.2 realC fun _ _ => []).v (0 + i) from rfl]
  generalize hρ : x.1.L.env x.2 realC _ = ρ at z u q
  have r : realC = ρ.c := by rw [← hρ]; rfl
  simp only [lkS, List.forall_mem_cons, zip, D.l, xr_v] at z
  refine ⟨by rw [r, ← kx_v]; exact D.ext (u 0 _ rfl) (u 1 _ rfl) (u 2 _ rfl) (u 3 _ rfl), ?_, (live_ok P).1 a, m⟩
  have w : V4 ρ (v4 6) = _ := (D.ext z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1).trans (fT_v ..)
  generalize List.map x.2 (List.map _ p.port) = l at q e
  match l, q, e with
  | _ :: _ :: _ :: _ :: _, q, e =>
    simp only [lkS, v4, D.l, List.cons_append, List.nil_append, List.map_cons, List.take_succ_cons, List.take_zero, List.cons.injEq] at q
    obtain ⟨rfl, rfl, rfl, rfl, q1, q2, q3, q4, -⟩ := q
    refine Eq.trans ?_ (congrArg (I.o.H 1050 [·, _]) (List.cons.inj e).1)
    rw [show mapD x.2 y = V4 ρ (v4 24) from (D.ext q1 q2 q3 q4).symm]
    rw [v4_cs, ← r] at w
    exact (congrArg decW w).trans (I.real.H 1050 [V4 ρ (v4 20), V4 ρ (v4 24)] (by simp [short]) t).symm
theorem ra_nat (n) : (raR n).Natural := fun h v => ⟨by simp only [raR, List.map_map, Function.comp_def, Chk.map, h.tt, h.H, List.map_cons, List.map_nil]; rfl, rfl,
  by simp only [raR, List.map_cons, LedgerRules.RecursiveRows.ch_hom h, h.z, List.map_flatMap]; rfl⟩
/-- rows of ra: its header holds the list raL of the pairs (f, kw) at the columns q (rw_app2's first premise). The row region, its ties, kd and kt are not read. -/
theorem ra_rows {Lg : Calls} {I : Inst} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {x : Ob} {T fd} (s : SatT Lg T x) {id ka n q a}
    (k : CompiledCircuits.check T x.1.cap (plS id ka) fd x.1.p x.1.L = true) (c : (raR n).checkT I.cv T fd x.1.cap (x.1.F ++ q) a = true) : d4 x.2 169 = kx (fV realC) 0 10 (x.σ 0) ka ∧
    ∃ l, decW (d4 (x.σ 0) 6) = (LedgerRules.RecursiveRows.RecursiveSoundness.raL I.o l).1 ∧ (grp (q.map x.2)).map decW = l.flatMap fun y => [y.1.1, y.1.2] := by
  obtain ⟨h, -, e⟩ := relT hL s (ra_nat n) c
  obtain ⟨-, u, q⟩ := check_sat hL (fun _ _ => []) s.1 s.2.1 k s.2.2
  rw [List.map_append, Kd.F, ← q] at e
  rw [show x.σ 0 = fun i => (x.1.L.env x.2 realC fun _ _ => []).v (0 + i) from rfl]
  generalize hρ : x.1.L.env x.2 realC _ = ρ at u e
  have r : realC = ρ.c := by rw [← hρ]; rfl
  generalize wit a.2 decW x.2 = w at h e
  refine ⟨by rw [r, ← kx_v]; exact D.ext (u 0 _ rfl) (u 1 _ rfl) (u 2 _ rfl) (u 3 _ rfl), (List.range' 1 n).map fun i => ((w.w (n + 2 * i), w.w (n + 2 * i + 1)), w.b i), (List.cons.inj e).1.symm.trans ?_, (List.cons.inj e).2.symm.trans (by rw [List.flatMap_map])⟩
  rw [LedgerRules.RecursiveRows.ch_val, LedgerRules.RecursiveRows.RecursiveSoundness.raL, List.map_map]
  exact congrArg (fun l => (LedgerRules.RecursiveRows.chain I.o _ l).1) (List.map_congr_left fun i m => congrArg (·, _) (eq_of_beq (List.forall_mem_map.1 h i m)))
#print axioms ra_rows
#print axioms lk_rows
end CompiledCircuits.FrameRows

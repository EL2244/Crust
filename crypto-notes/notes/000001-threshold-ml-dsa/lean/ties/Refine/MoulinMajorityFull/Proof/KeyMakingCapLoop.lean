import Refine.MoulinMajorityFull.Proof.KeyMakingDefs
import Refine.MoulinMajorityFull.Proof.Program
import Rust.MoulinMajorityFull.Funs.Key
open Moulin moulin_majority_full.program
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

def capX (K : List (List (Fp × Fp))) (j : ℕ) : Fp := if j % 2 = 0 then (segsAt K j 0).2 else -(segsAt K j 0).2
def capY (K : List (List (Fp × Fp))) (j : ℕ) : Fp := (segsAt K j 1).1

theorem segAt_getD {ys : Ys} {L : List (List (ℕ × ℕ))} {K : List (List (Fp × Fp))} (h : m.SegsAt ys L K) (n : ℕ) :
    m.SegAt ys (L.getD n []) (K.getD n []) := by
  induction h generalizing n with
  | nil => simp [SegAt]
  | cons a _ ih => cases n with
    | zero => simpa using a
    | succ n => simpa using ih n

theorem segAt_two {ys : Ys} {l : List (ℕ × ℕ)} {k : List (Fp × Fp)} (h : m.SegAt ys l k) (hl : l.length = 2) :
    (l[0]!.1 < m.wires ∧ m.val ys l[0]!.1 = (k.getD 0 0).1) ∧ (l[0]!.2 < m.wires ∧ m.val ys l[0]!.2 = (k.getD 0 0).2) ∧
      (l[1]!.1 < m.wires ∧ m.val ys l[1]!.1 = (k.getD 1 0).1) := by
  match l, hl, h with
  | [z0, z1], _, h =>
    obtain ⟨x0, k', rfl, a0, a1, x1, k'', rfl, b0, -, -⟩ := h
    exact ⟨by simpa using a0, by simpa using a1 (by simp), by simpa using b0⟩

theorem segFree_two {l : List (ℕ × ℕ)} (h : m.SegFree l) (hl : l.length = 2) :
    m.wait l[0]!.1 = false ∧ m.wait l[0]!.2 = false ∧ m.wait l[1]!.1 = false := by
  match l, hl, h with
  | [z0, z1], _, h =>
    obtain ⟨a0, a1, b0, -, -⟩ := h
    exact ⟨by simpa using a0.2, by simpa using (a1 (by simp)).2, by simpa using b0.2⟩

theorem neg_term_spec (w : program.Wire) :
    program.Wire.Insts.CoreOpsArithNegTerm.neg w ⦃ t => t.1 = w ∧ FpOk t.2 ∧ fpOf t.2 = -1 ⦄ := by
  unfold program.Wire.Insts.CoreOpsArithNegTerm.neg
  step with fp_neg_spec field.Fp.ONE one_fp.1 as ⟨n1, hn1, hn1'⟩
  refine ⟨rfl, hn1, ?_⟩
  rw [hn1']; have := one_fp.2; simp [fpOf, this]

theorem from_term_spec (w : program.Wire) : program.Term.Insts.CoreConvertFromWire.from w ⦃ t => t.1 = w ∧ t.2 = field.Fp.ONE ⦄ := by
  unfold program.Term.Insts.CoreConvertFromWire.from; exact (spec_ok _).2 ⟨rfl, rfl⟩
theorem mul_term_spec (w : program.Wire) (a : field.Fp) :
    program.Wire.Insts.CoreOpsArithMulFpTerm.mul w a ⦃ t => t.1 = w ∧ t.2 = a ⦄ := by
  unfold program.Wire.Insts.CoreOpsArithMulFpTerm.mul; exact (spec_ok _).2 ⟨rfl, rfl⟩

theorem lanesOf_eq_v (b : Bool) (n per : ℕ) (fx fy f : ℕ → Fp) (P : Pairs Fp) (hP : P.length = per)
    (e : ∀ k < n, ∀ j (hj : j < per), fx (per * k + j) = (P[j]'(hP ▸ hj)).1 k ∧ fy (per * k + j) = (P[j]'(hP ▸ hj)).2 k) :
    lanesOf (some b) n per fx fy f = (List.range n).map fun i => ⟨P.map fun x => (x.1 i, x.2 i), f i, some b⟩ := by
  unfold lanesOf
  refine List.map_congr_left fun k hk => ?_
  simp only [List.mem_range] at hk
  congr 1
  refine List.ext_getElem (by simp [hP]) fun j h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  obtain ⟨a1, a2⟩ := e k hk j h1
  rw [a1, a2]

def Ws (m : Prog) (l : List program.Wire) (n : ℕ) (F : Ys → ℕ → Fp) : Prop :=
  l.length = n ∧ ∀ j < n, m.Val l[j]!.val (fun ys => F ys j) ∧ m.wait l[j]!.val = false

theorem Ws.grows {m' : Prog} {l : List program.Wire} {n k : ℕ} {F : Ys → ℕ → Fp} (h : Ws m l n F) (g : m.Grows m' k) :
    Ws m' l n F :=
  ⟨h.1, fun j hj => ⟨(h.2 j hj).1.grows g, ((g.old _ (h.2 j hj).1.1).1).trans (h.2 j hj).2⟩⟩

theorem Ws.snoc {l : List program.Wire} {n : ℕ} {F : Ys → ℕ → Fp} (h : Ws m l n F) {a : program.Wire}
    (hv : m.Val a.val fun ys => F ys n) (hw : m.wait a.val = false) : Ws m (l ++ [a]) (n + 1) F := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  by_cases q : j = n
  · subst q; rw [getElem!_pos _ _ (by simp [h.1]), List.getElem_append_right (by simp [h.1])]; simp [h.1, hv, hw]
  · rw [getElem!_pos _ _ (by simp [h.1]; omega), List.getElem_append_left (by simp [h.1]; omega), ← getElem!_pos]
    exact h.2 j (by omega)

theorem capped_loop_spec (h : Is c m) (f : m.Fine pts) (tests : circuit.Comparisons) {K : Ys → List (List (Fp × Fp))}
    (hK : ∀ ys, m.SegsAt ys (segsOf tests) (K ys)) (w : m.SegsFree (segsOf tests))
    (hl : (segsOf tests).map (·.length) = [2, 2, 2, 2]) (o : Slice field.Fp) (ov : ℕ → Fp) (ho : o.val.length = 2)
    (hov : ∀ i < 2, Fp1 o.val[i]! (ov i)) (cls : params.Params) (cap : ℕ → ℕ)
    (hcap : ∀ i < 2, (cls.caps.val[i]!).val = cap i) (fit : m.Fits 4) :
    key.capped_loop ⟨0#usize, Slice.len o⟩ c tests o cls (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      ⦃ z => ∃ m', Is z.1 m' ∧ Ext c z.1 ∧ Adds pts m m' 4 ∧ m'.wires = m.wires + 4 ∧
        Ws m' z.2.1.val 4 (fun ys => capX (K ys)) ∧ Ws m' z.2.2.1.val 4 (fun ys => capY (K ys)) ∧
        Ws m' z.2.2.2.val 2 (fun ys => capVals (segsAt (K ys)) ov cap) ⦄ := by
  unfold key.capped_loop
  have hL : (segsOf tests).length = 4 := by simpa using congrArg List.length hl
  have hL2 : ∀ n < 4, ((segsOf tests).getD n []).length = 2 := by
    intro n hn
    have := congrArg (·[n]?) hl
    simp only [List.getElem?_map] at this
    rw [List.getD_eq_getElem _ _ (by omega)]
    rw [List.getElem?_eq_getElem (by omega)] at this
    interval_cases n <;> simpa using this
  refine span_loop _ (fun k (s : program.Program × alloc.vec.Vec program.Wire × alloc.vec.Vec program.Wire × alloc.vec.Vec program.Wire) =>
    ∃ mk, Is s.1 mk ∧ Ext c s.1 ∧ Adds pts m mk (2 * k) ∧ mk.wires = m.wires + 2 * k ∧
      Ws mk s.2.1.val (2 * k) (fun ys => capX (K ys)) ∧ Ws mk s.2.2.1.val (2 * k) (fun ys => capY (K ys)) ∧
      Ws mk s.2.2.2.val k (fun ys => capVals (segsAt (K ys)) ov cap)) _ _ _ _ (by simp)
    ⟨m, h, .refl c, f.adds 0, rfl, by simp [Ws], by simp [Ws], by simp [Ws]⟩ ?_ ?_
  · rintro i it it' ⟨p, xs, ys, rest⟩ _ hi e ⟨mk, ik, ek, ak, wk, hx, hy, hr⟩
    have hol : o.len.val = 2 := by simp [ho]
    have hi2 : i.val < 2 := by omega
    unfold key.capped_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step with segments_spec tests i1 (by omega) as ⟨low, hlow⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with segments_spec tests i3 (by omega) as ⟨high, hhigh⟩
    have ll : low.val.length = 2 := by
      have := congrArg List.length hlow; rw [h1] at this; simp only [twos, List.length_map] at this; rw [this]; exact hL2 _ (by omega)
    have lh : high.val.length = 2 := by
      have := congrArg List.length hhigh; rw [h3, h2] at this; simp only [twos, List.length_map] at this; rw [this]; exact hL2 _ (by omega)
    step as ⟨pa, hpa⟩
    step as ⟨pb, hpb⟩
    obtain ⟨lt, eq⟩ := pa
    obtain ⟨last, lb⟩ := pb
    step as ⟨pc, hpc⟩
    step as ⟨pd, hpd⟩
    obtain ⟨lt2, eq2⟩ := pc
    obtain ⟨last2, lb2⟩ := pd
    step as ⟨fo, hfo⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨under, hun⟩
    step as ⟨xs1, hxs1⟩
    have e0 : ((segsOf tests).getD (2 * i.val) [])[0]! = (lt.val, eq.val) ∧ ((segsOf tests).getD (2 * i.val) [])[1]!.1 = last.val := by
      have e := hlow; rw [h1] at e; rw [← e]
      constructor
      · rw [getElem!_pos _ _ (by simp [twos, ll])]; simp [twos, ← hpa]
      · rw [getElem!_pos _ _ (by simp [twos, ll])]; simp [twos, ← hpb]
    have e1 : ((segsOf tests).getD (2 * i.val + 1) [])[0]! = (lt2.val, eq2.val) ∧ ((segsOf tests).getD (2 * i.val + 1) [])[1]!.1 = last2.val := by
      have e := hhigh; rw [h3, h2] at e; rw [← e]
      constructor
      · rw [getElem!_pos _ _ (by simp [twos, lh])]; simp [twos, ← hpc]
      · rw [getElem!_pos _ _ (by simp [twos, lh])]; simp [twos, ← hpd]
    have hm0 := fun ys => segAt_two (segAt_getD (hK ys) (2 * i.val)) (hL2 _ (by omega))
    have hm1 := fun ys => segAt_two (segAt_getD (hK ys) (2 * i.val + 1)) (hL2 _ (by omega))
    have memL : ∀ n < 4, (segsOf tests).getD n [] ∈ segsOf tests := fun n hn => by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have fr0 := segFree_two (w _ (memL _ (by omega))) (hL2 (2 * i.val) (by omega))
    have fr1 := segFree_two (w _ (memL _ (by omega))) (hL2 (2 * i.val + 1) (by omega))
    rw [e0.1] at hm0 fr0; rw [e0.2] at hm0 fr0; rw [e1.1] at hm1 fr1; rw [e1.2] at hm1 fr1
    have G := ak.grows
    step with neg_term_spec eq2 as ⟨t0, ht0, hn1, hn1'⟩
    step as ⟨s0, hs0⟩
    step with Prog.sum_spec ik s0 (by simp [hs0]) (by simp [hs0, hn1]) ⟨by show mk.wires + 1 < 2 ^ 32 - 1; rw [wk]; have := fit.1; omega,
      by simp [hs0, termOf, ht0]; have := (hm1 (fun _ => 0)).2.1.1; have := G.wires.1; omega⟩ as ⟨ws, c1, i1', hws, e1'⟩
    have := big
    have lx1 : xs1.val.length < Usize.max := by rw [hxs1]; simp [hx.1]; omega
    step as ⟨xs2, hxs2⟩
    have ly0 : ys.val.length < Usize.max := by rw [hy.1]; omega
    step as ⟨ys1, hys1⟩
    have ly1 : ys1.val.length < Usize.max := by rw [hys1]; simp [hy.1]; omega
    step as ⟨ys2, hys2⟩
    step with from_term_spec lt as ⟨t1, ht1, ht1'⟩
    step with neg_term_spec lt2 as ⟨t2, ht2, hn2, hn2'⟩
    step with Prog.one_spec i1' as ⟨one, hone⟩
    step with mul_term_spec one under as ⟨t3, ht3, ht3'⟩
    step as ⟨s1, hs1⟩
    set mA := (mk.sum (s0.val.map termOf)).2 with hmA
    have aA : Adds pts mk mA 1 := sum_adds ak.fine _
    have wA : mA.wires = mk.wires + 1 := by simp [hmA, Prog.sum, Prog.node]
    step with Prog.sum_spec i1' s1 (by simp [hs1]) (by
        intro z hz
        simp only [hs1, Array.val_to_slice, Array.make_val] at hz
        rcases List.mem_cons.1 hz with rfl | hz
        · rw [ht1']; exact one_fp.1
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hn2
        rcases List.mem_cons.1 hz with rfl | hz
        · rw [ht3']; exact hun.1
        · cases hz)
      ⟨by show mA.wires + 1 < 2 ^ 32 - 1; rw [wA, wk]; have := fit.1; omega, by
        intro z hz
        simp only [hs1, Array.val_to_slice, Array.make_val, List.map_cons, List.map_nil] at hz
        have := (hm0 (fun _ => 0)).1.1; have := (hm1 (fun _ => 0)).1.1; have := aA.fine.one
        have := G.wires.1; have := aA.grows.wires.1
        rcases List.mem_cons.1 hz with rfl | hz
        · simp only [termOf, ht1]; omega
        rcases List.mem_cons.1 hz with rfl | hz
        · simp only [termOf, ht2]; omega
        rcases List.mem_cons.1 hz with rfl | hz
        · simp only [termOf, ht3, hone]; omega
        · cases hz⟩ as ⟨w2, c2, i2', hw2, e2'⟩
    have := big
    have lr : rest.val.length < Usize.max := by rw [hr.1]; omega
    step as ⟨rest1, hrest1⟩
    set mB := (mA.sum (s1.val.map termOf)).2 with hmB
    have aB : Adds pts mA mB 1 := sum_adds aA.fine _
    have wB : mB.wires = mA.wires + 1 := by simp [hmB, Prog.sum, Prog.node]
    have GB : m.Grows mB (2 * i.val + 1 + 1) := (G.trans aA.grows).trans aB.grows
    have gAB : mA.Grows mB 1 := aB.grows
    refine ⟨_, rfl, mB, i2', ek.trans (e1'.trans e2'), ((ak.trans aA).trans aB).mono (by omega), by omega, ?_, ?_, ?_⟩
    · have ws1 : mA.Val ws.val fun ys => capX (K ys) (2 * i.val + 1) := by
        have sv := sum_val mk (s0.val.map termOf)
        rw [← hws] at sv
        refine sv.congr fun ys => ?_
        have q := (hm1 ys).1
        simp only [hs0, Array.val_to_slice, Array.make_val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          termOf, ht0, hn1', add_zero]
        rw [(G.old _ (hm1 ys).2.1.1).2 ys, (hm1 ys).2.1.2]
        simp [capX, segsAt, show (2 * i.val + 1) % 2 = 1 by omega]
      have wr1 : mA.wait ws.val = false := by
        rw [hws]; refine sum_ready fun z hz => ?_
        simp only [hs0, Array.val_to_slice, Array.make_val, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rw [hz]; simp only [termOf, ht0]; rw [(G.old _ (hm1 (fun _ => 0)).2.1.1).1]; exact fr1.2.1
      have ev : m.Val eq.val fun ys => capX (K ys) (2 * i.val) :=
        ⟨(hm0 (fun _ => 0)).2.1.1, fun ys => by rw [(hm0 ys).2.1.2]; simp [capX, segsAt]⟩
      show Ws mB xs2.val (2 * (i.val + 1)) _
      rw [hxs2, hxs1, show 2 * (i.val + 1) = 2 * i.val + 1 + 1 by ring]
      refine ((hx.grows (aA.grows.trans aB.grows)).snoc (ev.grows GB) ?_).snoc (ws1.grows gAB) ?_
      · rw [(GB.old _ ev.1).1]; exact fr0.2.1
      · rw [(gAB.old _ ws1.1).1]; exact wr1
    · have lv : m.Val last.val fun ys => capY (K ys) (2 * i.val) :=
        ⟨(hm0 (fun _ => 0)).2.2.1, fun ys => by rw [(hm0 ys).2.2.2]; simp [capY, segsAt]⟩
      have lv2 : m.Val last2.val fun ys => capY (K ys) (2 * i.val + 1) :=
        ⟨(hm1 (fun _ => 0)).2.2.1, fun ys => by rw [(hm1 ys).2.2.2]; simp [capY, segsAt]⟩
      show Ws mB ys2.val (2 * (i.val + 1)) _
      rw [hys2, hys1, show 2 * (i.val + 1) = 2 * i.val + 1 + 1 by ring]
      refine ((hy.grows (aA.grows.trans aB.grows)).snoc (lv.grows GB) ?_).snoc (lv2.grows GB) ?_
      · rw [(GB.old _ lv.1).1]; exact fr0.2.2
      · rw [(GB.old _ lv2.1).1]; exact fr1.2.2
    · have GA : m.Grows mA (2 * i.val + 1) := G.trans aA.grows
      have und : fpOf under = if (ov i.val).val < cap i.val then 1 else 0 := by
        have hoi : i.val < o.val.length := by omega
        have hci : i.val < cls.caps.val.length := by simp; omega
        have q := hun.2
        have qo := (hov i.val hi2).val
        rw [getElem!_pos o.val i.val (by omega)] at qo
        have qc := hcap i.val hi2
        rw [getElem!_pos cls.caps.val i.val hci] at qc
        unfold fpOf; rw [q, h6, h4, hfo, h5]
        by_cases lt' : (ov i.val).val < cap i.val
        · have : o.val[i.val] < cls.caps.val[i.val] := by
            show o.val[i.val].val < cls.caps.val[i.val].val; rw [qo, qc]; exact lt'
          simp [this, lt']
        · have : ¬ o.val[i.val] < cls.caps.val[i.val] := by
            show ¬ o.val[i.val].val < cls.caps.val[i.val].val; rw [qo, qc]; exact lt'
          simp [this, lt']
      have hs1' : s1.val = [t1, t2, t3] := by
        simp only [hs1, Array.val_to_slice, Array.make_val]
      have rv : mB.Val w2.val fun ys => capVals (segsAt (K ys)) ov cap i.val := by
        have sv := sum_val mA (s1.val.map termOf)
        rw [← hw2] at sv
        refine sv.congr fun ys => ?_
        rw [hs1']
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termOf, ht1, ht1', ht2, hn2', ht3, ht3', hone, und, add_zero]
        rw [(aA.fine.val_one).2 ys, (GA.old _ (hm0 ys).1.1).2 ys, (GA.old _ (hm1 ys).1.1).2 ys, (hm0 ys).1.2, (hm1 ys).1.2]
        have o1 : fpOf field.Fp.ONE = 1 := one_fp.2
        simp [capVals, segsAt, o1]
        ring
      have rw2 : mB.wait w2.val = false := by
        rw [hw2]; refine sum_ready fun z hz => ?_
        simp only [hs1, Array.val_to_slice, Array.make_val, List.map_cons, List.map_nil] at hz
        rcases List.mem_cons.1 hz with rfl | hz
        · simp only [termOf, ht1]; rw [(GA.old _ (hm0 (fun _ => 0)).1.1).1]; exact fr0.1
        rcases List.mem_cons.1 hz with rfl | hz
        · simp only [termOf, ht2]; rw [(GA.old _ (hm1 (fun _ => 0)).1.1).1]; exact fr1.1
        rcases List.mem_cons.1 hz with rfl | hz
        · simp only [termOf, ht3, hone]; exact (aA.fine.dealt _ le_rfl).1
        · cases hz
      show Ws mB rest1.val (i.val + 1) _
      rw [hrest1]
      exact (hr.grows (aA.grows.trans aB.grows)).snoc rv rw2
  · rintro it it' ⟨p, xs, ys, rest⟩ e hs
    unfold key.capped_loop.body
    simp only [e, bind_tc_ok]
    have h2 : o.len.val = 2 := by simp [ho]
    rw [h2] at hs
    exact (spec_ok _).2 ⟨_, rfl, hs⟩

end Refine.MoulinMajorityFull.Key

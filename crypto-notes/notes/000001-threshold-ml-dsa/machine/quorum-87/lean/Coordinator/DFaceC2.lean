import Coordinator.DFaceC1
import Model.PH.ShutA
/-! The entries of honest holders lie on the true polynomials. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {b : Bat} {i : Place}
attribute [local irreducible] Sig.sumTo

theorem fc_bit {f : Nat} {live ins : Nat → Bool} {x : Nat → Int} {d : BatchDraw} {a : Sec}
    (ha : ∀ n, n < pv → a.p n = (newB f 32 live ins (fun _ => 0) (fun _ => 0) d).p n) {c t : Nat}
    (hr : (d.nonceKit (t / 2)).r (t % 2) < 16291530649) (ht : t < 160) (hl : live (t / 2) = true) (ch : Sig.NP Int) :
    bShare (Hon.lowOf a) (t, Hon.vOf x d (c, t, ch)) = Hon.bitOf x d (c, t, ch) := by
  have cell : ∀ j, j < 122 → (Hon.lowOf a).p (E2E.side t + 1 + j) = Sig.iv ((d.nonceKit (t / 2)).cell (t % 2) j) :=
    fun j hj => by rw [Nat.add_assoc, Hon.val_t ha ht hl (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  have lt : (d.nonceKit (t / 2)).r (t % 2) / 2 ^ 27 < 122 := by omega
  have hv : (((Hon.vOf x d (c, t, ch)).val : Nat) : Int) = (rowL.expo x (d.nonce c) ch + (d.nonceKit (t / 2)).kept (t % 2)) % 16291530649 :=
    PB.Alg.valP_cast _
  have acc : Hon.Accepts x d (c, t, ch) ↔ liveU (sideU (d.nonceKit (t / 2)).u (t % 2)) ∧
      rowL.Admits (Hon.vOf x d (c, t, ch)).val ((d.nonceKit (t / 2)).r (t % 2)) := by rw [hv]; exact Iff.rfl
  unfold bShare Hon.bitOf
  rw [PB.Alg.sumTo_one _ lt fun j hj ne => by
    simp only []
    rw [cell j hj]
    split
    · exact if_neg fun z => ne z.2.symm
    · rfl]
  simp only []
  rw [cell _ lt]
  have ad := PB.Alg.admits_cell (Hon.vOf x d (c, t, ch)).val ((d.nonceKit (t / 2)).r (t % 2))
  by_cases y : rowL.Admits (Hon.vOf x d (c, t, ch)).val ((d.nonceKit (t / 2)).r (t % 2))
  · rw [if_pos (ad.2 y)]
    by_cases l : liveU (sideU (d.nonceKit (t / 2)).u (t % 2))
    · exact (if_pos (show KitDraw.cell _ _ _ from ⟨l, rfl⟩)).trans (if_pos (acc.2 ⟨l, y⟩)).symm
    · exact (if_neg fun z : KitDraw.cell _ _ _ => l z.1).trans (if_neg fun z => l (acc.1 z).1).symm
  · rw [if_neg fun z => y (ad.1 z), if_neg fun z => y (acc.1 z).2]
theorem fc_low {z z' : Sec} (h : ∀ n, n < pv → z.p n = z'.p n) {y : Nat × FP} (hy : y.1 < 160) : bShare z y = bShare z' y := by
  unfold bShare
  exact Sig.sumTo_congr fun j hj => by rw [h _ (show _ < 673664 by unfold E2E.side base; omega)]
theorem fc_head (z key : Sec) (i : Place) (j : Nat) : b.entT o s z key i (2 + j) =
    partAt (s.partySlotAt i) z (phNo s.I) j (bOf ((b.opens o s).map (bShare z)) j) := by
  unfold Bat.entT; rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]; rfl
theorem fc_poly (k : SOk s) {F : Type} [Lean.Grind.Field F] (pt : Place → F) (y : Place → F) : IsPoly (s.f + 1) (interp pt (b.H U s) y) :=
  (interp_isPoly (k.nodup.sublist ((List.take_sublist ..).trans List.filter_sublist)) y).mono (List.length_take_le ..)

variable (B : Base o U s hon P b) (h : (tru o U s hon P b).act i)
include B h
theorem fc_interp {F : Type} [Lean.Grind.Field F] {pt : Place → F} (hd : Distinct pt s.S) {y : Place → F} {v : F}
    (t : Fit pt (U.par b.hd).f ((U.par b.hd).hon (U.par b.hd).S) y v) : interp pt (b.H U s) y 0 = v ∧ interp pt (b.H U s) y (pt i) = y i := by
  obtain ⟨st, ok, -, -, eS, ef, -⟩ := act_facts B h
  have e : b.H U s = ((U.par b.hd).hon (U.par b.hd).S).take ((U.par b.hd).f + 1) := by
    unfold Bat.H Par.hon
    rw [eS, ef, List.filter_congr fun i _ => (by cases (U.par b.hd).C i <;> rfl : decide ((U.par b.hd).C i = false) = !(U.par b.hd).C i)]
  have d : Distinct pt ((U.par b.hd).hon (U.par b.hd).S) := (eS ▸ hd).filter _
  have l := PB.Tr.hon_len ok
  have r := Hon.fit_sub (X := b.H U s) d (e ▸ ⟨(d.take _).nodup, (List.take_sublist ..).subset, by rw [List.length_take]; omega⟩) t
  exact ⟨r.1, r.2 i st.me.2.2.2.2⟩
theorem fc_zero (t : Nat) : b.gT o U s 0 t 0 = (b.seed s).getD t 0 ∧
    b.gT o U s 0 t (ptP i) = (b.entT o s (proc P b i).out (proc P b i).share.sec i 0).getD t 0 := by
  obtain ⟨st, -, -, -, -, -, tr⟩ := fc_par B h
  have p := (fc_shape B).2
  have lt : ∀ e, e < 10 → xb + 8192 * phNo s.I + e < pv := fun e he => by unfold xb pv; omega
  have r := fc_interp B h (fc_ok B).dp ((Hon.fitVec_form o.E tr.out.1 tr.key.2.2.1 (.psi s.I s.M) rfl).1 t)
  have own : (tab 10 fun e => (b.fam i).p (xb + 8192 * phNo s.I + e)) = tab 10 fun e => (proc P b i).out.p (xb + 8192 * phNo s.I + e) :=
    PB.Alg.tab_congr fun e he => (st.out.1 _ (lt e he)).symm
  refine ⟨r.1.trans (congrArg (List.getD · t 0) (PB.Alg.tab_congr fun e he => ?_)), r.2.trans (congrArg (List.getD · t 0) own)⟩
  have ix : (U.par b.hd).inX (xb + 8192 * phNo s.I + e) = true := by
    unfold Par.inX nPh; refine decide_eq_true ⟨by omega, by omega, by omega⟩
  rw [tr.out.2 _ (lt e he)]
  show (if xb + 8192 * phNo s.I + e < 3840 then _ else if xb ≤ xb + 8192 * phNo s.I + e then
    (if (U.par b.hd).inX (xb + 8192 * phNo s.I + e) = true then (b.d.ex (xb + 8192 * phNo s.I + e - xb) : FP) else 0) else _) = _
  rw [if_neg (by unfold xb; omega), if_pos (by omega), if_pos ix, show xb + 8192 * phNo s.I + e - xb = 8192 * phNo s.I + e by omega]
theorem fc_one (t : Nat) : b.gT o U s 1 t 0 = ((b.rows o s).map (Hon.vOf b.x b.d)).getD t 0 ∧
    b.gT o U s 1 t (ptP i) = (b.entT o s (proc P b i).out (proc P b i).share.sec i 1).getD t 0 := by
  obtain ⟨st, -, -, -, -, -, tr⟩ := fc_par B h
  have w := (fc_rows B h).2
  have lw : ∀ {z z' : Sec} (key : Sec), (∀ n, n < pv → z.p n = z'.p n) → z.q = z'.q →
      form o.E z key (.v b.stT s.I (b.rows o s)) = form o.E z' key (.v b.stT s.I (b.rows o s)) := fun key hp hq =>
    PB.form_low o.E key hp hq _ rfl fun z hz => ⟨by have := (w z hz).1; omega, by have := (w z hz).2.1; omega⟩
  have r := fc_interp B h (fc_ok B).dp ((Hon.fitVec_form o.E tr.out.1 tr.key.2.2.1 (.v b.stT s.I (b.rows o s)) rfl).1 t)
  refine ⟨r.1.trans (congrArg (List.getD · t 0) ?_), r.2.trans (congrArg (List.getD · t 0) ?_)⟩
  · rw [lw (z' := Hon.lowOf b.a) _ (fun _ c => (if_pos c).symm) rfl]
    refine List.map_congr_left fun z hz => ?_
    rw [show b.ka.p = (keySec b.x).p from funext tr.key.2.2.2]
    exact Hon.v_value tr.out.2 (w z hz).1 (w z hz).2.1 (w z hz).2.2 z.2.2
  · show _ = (form o.E _ _ (.v b.stT s.I (b.rows o s))).p
    rw [lw _ st.out.1 st.out.2.1, st.out.2.2.1]
theorem fc_two (j : Nat) : b.gT o U s (2 + j) 0 0 = bOf ((b.rows o s).map (Hon.bitOf b.x b.d)) j ∧
    b.gT o U s (2 + j) 0 (ptP i) = bOf ((b.opens o s).map (bShare (proc P b i).out)) j := by
  obtain ⟨st, -, -, -, -, -, tr⟩ := fc_par B h
  obtain ⟨e, w⟩ := fc_rows B h
  have one : ∀ g, Fit ptP (U.par b.hd).f ((U.par b.hd).hon (U.par b.hd).S) (fun i => ((b.opens o s).map (bShare (b.fam i))).getD g 0)
      (((b.rows o s).map (Hon.bitOf b.x b.d)).getD g 0) := fun g => by
    rw [e]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases c : (b.rows o s)[g]? with
    | none => exact Fit.const _ _ _ _
    | some z =>
      have hz := w z (List.mem_of_getElem? c)
      have a := PB.Alg.bShare_fit tr.out.1 (z.2.1, Hon.vOf b.x b.d z)
      rw [fc_low (z' := Hon.lowOf b.a) (fun _ c => (if_pos c).symm) hz.2.1,
        show bShare (Hon.lowOf b.a) (z.2.1, Hon.vOf b.x b.d z) = Hon.bitOf b.x b.d z from fc_bit tr.out.2 (tr.mask _ _) hz.2.1 hz.2.2 z.2.2] at a
      exact a
  have r := fc_interp B h (fc_ok B).dp ((one (2 * j)).sub (one (2 * j + 1)))
  have g : b.gT o U s (2 + j) 0 = interp ptP (b.H U s) fun i => bOf ((b.opens o s).map (bShare (b.fam i))) j := by
    unfold Bat.gT; simp only [fc_head]; rfl
  rw [g]
  refine ⟨r.1, r.2.trans (congrArg (bOf · j) (List.map_congr_left fun y hy => (fc_low st.out.1 ?_).symm))⟩
  rw [e] at hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  exact (w z hz).2.1
theorem fc_z (t : Nat) : (tru o U s hon P b).gz t 0 = (b.zT o s b.a b.ka).getD t 0 ∧
    (tru o U s hon P b).gz t (ptQ i) = (b.zT o s (proc P b i).out (proc P b i).share.sec).getD t 0 := by
  obtain ⟨st, -, -, -, -, -, tr⟩ := fc_par B h
  have r := fc_interp B h (fc_ok B).dq (PB.Tr.z_fit tr.out.1 tr.key.2.2.1 ((nonces s.I).getD (b.chalIx o s / 2) 0) ((b.cs o s).getD (b.chalIx o s) 0) t)
  refine ⟨r.1, r.2.trans ?_⟩
  unfold Bat.zT zShare
  rw [st.out.2.1, st.out.2.2.1]
end Threshold.Moulin.Out

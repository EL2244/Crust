import Refine.MoulinMajorityFull.Proof.ProgramClaimAdd
import Refine.MoulinMajorityFull.Proof.ProgramClaimUse
import Refine.MoulinMajorityFull.Proof.ProgramNodeCalls
open Moulin
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Claim
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull Refine.MoulinMajorityFull.Prog
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

theorem show_spec (h : Is c m) {v : program.Wires} {vv : Wv} (hv : IsW c v vv) (pre : m.PreClaim ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ vv)
    (hq : m.count + vv.len < 2 ^ 32 ∧ m.products + 0 < 2 ^ 32) :
    c.reveal v ⦃ r => Is r.2 (m.shows vv).2 ∧ Places r.1 (m.shows vv).1 ∧ Ext c r.2 ⦄ := by
  unfold Program.reveal
  step with Vec.Wires.dealt_spec c ⟨0#usize, 0#usize⟩ (by simp) (by simp) as ⟨none1, hnone⟩
  have e0 : wv none1 = ⟨0, 0, 1, 0⟩ := hnone.1.symm
  have hl0 : none1.len.val = 0 := by have := congrArg Wv.len e0; simpa [wv] using this
  obtain ⟨ev, hv2⟩ := hv
  subst ev
  have hn : IsW c none1 (wv none1) := ⟨rfl, hnone.2⟩
  have hr : RecOk m c { x := none1, y := none1, v := v, len := v.len, per := 0#u32, less := 0#u32 } := by
    refine ⟨by simp [hl0], rfl, .inr rfl, by simp, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨hn, fun i hi => by omega⟩
    · exact ⟨hn, fun i hi => by omega⟩
    · exact ⟨⟨rfl, hv2⟩, pre.2.2.1⟩
  have pre' : m.PreClaim (wv none1) (wv none1) (wv v) := by rw [e0]; exact pre
  refine spec_mono (claim_spec h _ hr pre' (by simpa [hl0, wv] using hq) none) ?_
  rintro ⟨z1, z2⟩ ⟨hz, hp, cl, n1, n2, rfl, hcl⟩
  have e1 : m.claim (wv none1) (wv none1) (wv v) v.len.val (0#u32).val (decide ((0#u32).val = 1)) none = m.shows (wv v) := by
    rw [e0]; rfl
  rw [e1] at hz hp
  exact ⟨hz, hp, Ext.push List.prefix_rfl List.prefix_rfl _ hcl⟩
theorem waits_node {len : ℕ} {f : Ys → ℕ → Fp} {wt : Bool} {v : Wv} (hm : m.Made v) :
    (m.node len f wt).2.Waits v ↔ m.Waits v := by
  simp only [Prog.Waits, Prog.node]
  constructor <;> rintro ⟨i, hi, e⟩ <;> refine ⟨i, hi, ?_⟩ <;> have := hm i hi <;>
    simpa [show ¬ (m.wires ≤ v.get m.lists i ∧ v.get m.lists i < m.wires + len) by omega] using e
theorem made_node {len : ℕ} {f : Ys → ℕ → Fp} {wt : Bool} {v : Wv} (hm : m.Made v) : (m.node len f wt).2.Made v :=
  fun i hi => by have := hm i hi; simp only [Prog.node]; omega
theorem made_combine {x y v : Wv} {a b : Fp} (hm : m.Made v) : (m.combine x a y b).2.Made v := made_node hm
theorem waits_combine {x y v : Wv} {a b : Fp} (hm : m.Made v) : (m.combine x a y b).2.Waits v ↔ m.Waits v := waits_node hm
theorem combine_fst (x y : Wv) (a b : Fp) : (m.combine x a y b).1 = Wv.run m.wires x.len := rfl
theorem combine_wires (x y : Wv) (a b : Fp) : (m.combine x a y b).2.wires = m.wires + x.len := rfl
theorem fp_one_val : (field.Fp.ONE).val = 1 := by unfold field.Fp.ONE; rfl
theorem fp_one_ok : FpOk field.Fp.ONE := by unfold FpOk; rw [fp_one_val]; decide
theorem fp_one_of : fpOf field.Fp.ONE = 1 := by simp [fpOf, fp_one_val]

theorem show_less_spec (h : Is c m) (a : Array program.Wires 2#usize) {vx vy vm : Wv} (o : Option program.Wires) (ov : Option Wv)
    {masks : program.Wires} (hx : IsW c (a.val.getD 0 masks) vx) (hy : IsW c (a.val.getD 1 masks) vy) (hm : IsW c masks vm)
    (ho : Option.Rel (IsW c) o ov) (pre : m.PreShowLess vx vy vm) (hc : m.PreClaim vx vy vm)
    (hv : ∀ v ∈ ov, v.len = vm.len ∧ m.Made v ∧ ¬ m.Waits v) (hr : m.PreNode vm.len) (mk : Option (Bool × ℕ))
    (hq : m.count + vm.len < 2 ^ 32 ∧ m.products + vx.len < 2 ^ 32) :
    c.reveal_less a o masks ⦃ r => Is r.2 (m.showLess vx vy ov vm mk).2 ∧ Places r.1 (m.showLess vx vy ov vm mk).1 ∧ Ext c r.2 ⦄ := by
  unfold Program.reveal_less
  obtain ⟨p1, p2, p3, p4⟩ := pre
  obtain ⟨cxm, cym, cmm, cxw, cyw, cmw⟩ := hc
  have ha : a.val.length = 2 := a.property
  step as ⟨x, hx0⟩
  step as ⟨y, hy0⟩
  have ex : a.val.getD 0 masks = x := by rw [hx0]; simp [List.getD_eq_getElem?_getD, ha]
  have ey : a.val.getD 1 masks = y := by rw [hy0]; simp [List.getD_eq_getElem?_getD, ha]
  rw [ex] at hx; rw [ey] at hy
  obtain ⟨rfl, hx2⟩ := hx
  obtain ⟨rfl, hy2⟩ := hy
  obtain ⟨rfl, hm2⟩ := hm
  have hif : (if masks.len = 0#u32 then ok (x, 0#u32) else (x.len / masks.len >>= fun per1 => ok (x, per1))) ⦃ z =>
      z.1 = x ∧ z.2.val = if (wv masks).len = 0 then 0 else (wv x).len / (wv masks).len ⦄ := by
    split
    · next h0 =>
      have : masks.len.val = 0 := by rw [h0]; rfl
      simp [wv, this]
    · next h0 =>
      have h0' : masks.len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      step as ⟨q, hq⟩
      simp [wv, h0', hq]
  refine spec_bind hif ?_
  rintro ⟨x1, per⟩ ⟨e1, hpv⟩
  simp only at e1 hpv
  subst x1
  have hxy : x.len = y.len := UScalar.eq_of_val_eq (by have := p1; simp only [wv] at this; exact this)
  have hpm : per.val * masks.len.val = x.len.val := by
    have := p2; simp only [wv] at this hpv ⊢; rw [hpv]; omega
  step*
  step with use_once_spec h ⟨rfl, hm2⟩ cmm p3 p4 as ⟨c1, hc1, u, hc1e⟩
  subst hc1e
  have hxw : IsW c x (wv x) := ⟨rfl, hx2⟩
  have hyw : IsW c y (wv y) := ⟨rfl, hy2⟩
  have hmw : IsW c masks (wv masks) := ⟨rfl, hm2⟩
  have hxl : x.len.val = per.val * masks.len.val := hpm.symm
  have hyl : y.len.val = x.len.val := by rw [hxy]
  cases ho with
  | none =>
    simp only [bind_tc_ok]
    have hr : RecOk (m.spend (wv masks)) { c with used := u } { x, y, v := masks, len := masks.len, per, less := 1#u32 } := by
      refine ⟨hxl, hyl, .inr rfl, by simp, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨hxw, cxm⟩
      · exact ⟨hyw, cym⟩
      · exact ⟨hmw, cmm⟩
    refine spec_mono (claim_spec hc1 _ hr ⟨cxm, cym, cmm, cxw, cyw, cmw⟩ hq mk) ?_
    rintro ⟨z1, z2⟩ ⟨hz, hp, cl, n1, n2, rfl, hcl⟩
    have e : (m.spend (wv masks)).claim (wv x) (wv y) (wv masks) masks.len.val per.val (decide ((1#u32).val = 1)) mk =
        m.showLess (wv x) (wv y) none (wv masks) mk := by
      simp only [Prog.showLess, ← hpv]; rfl
    rw [e] at hz hp
    exact ⟨hz, hp, Ext.push List.prefix_rfl List.prefix_rfl _ hcl⟩
  | @some v2 vv hvv =>
    obtain ⟨hvl, hvm, hvw⟩ := hv vv rfl
    step with fp_neg_spec field.Fp.ONE fp_one_ok as ⟨f, hfok, hfv⟩
    have hpre : (m.spend (wv masks)).PreLanes [(vv, .num (fpOf field.Fp.ONE)), (wv masks, .num (fpOf f))] := by
      refine ⟨by simp, by show m.wires + vv.len < 2 ^ 32 - 1; rw [hvl]; exact hr, fun z hz => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨rfl, hvm, fun e he => by simp [By.reads] at he⟩
      · exact ⟨hvl.symm, cmm, fun e he => by simp [By.reads] at he⟩
    have hvv' : IsW { c with used := u } v2 vv := hvv
    have hmw' : IsW { c with used := u } masks (wv masks) := hmw
    step with Node.combine_spec hc1 hvv' hmw' field.Fp.ONE f fp_one_ok hfok hpre as ⟨r2, hc2, hw2, hext⟩
    obtain ⟨w, c2⟩ := r2
    dsimp only at hc2 hw2 hext ⊢
    have hvw2 : ((m.spend (wv masks)).combine vv (fpOf field.Fp.ONE) (wv masks) (fpOf f)).1 = wv w := hw2.1
    have hwl : w.len.val = masks.len.val := by
      have := congrArg Wv.len hvw2; rw [combine_fst] at this; simp only [Wv.run, wv] at this hvl; omega
    have hxw' : IsW { c with used := u } x (wv x) := hxw
    have hyw' : IsW { c with used := u } y (wv y) := hyw
    have hmade : ((m.spend (wv masks)).combine vv (fpOf field.Fp.ONE) (wv masks) (fpOf f)).2.Made (wv w) := by
      intro i hi
      rw [← hvw2, combine_fst, combine_wires]
      rw [← hvw2, combine_fst] at hi
      simp [Wv.run, Wv.get] at hi ⊢; omega
    have hr : RecOk ((m.spend (wv masks)).combine vv (fpOf field.Fp.ONE) (wv masks) (fpOf f)).2 c2
        { x, y, v := w, len := masks.len, per, less := 0#u32 } := by
      refine ⟨hxl, hyl, .inr hwl, by simp, fun z hz => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨hxw'.ext hext, made_combine cxm⟩
      · exact ⟨hyw'.ext hext, made_combine cym⟩
      · exact ⟨⟨rfl, hw2.2⟩, hmade⟩
    have hpc : ((m.spend (wv masks)).combine vv (fpOf field.Fp.ONE) (wv masks) (fpOf f)).2.PreClaim (wv x) (wv y) (wv w) := by
      refine ⟨made_combine cxm, made_combine cym, hmade, fun e => cxw ((waits_combine cxm).1 e),
        fun e => cyw ((waits_combine cym).1 e), ?_⟩
      rw [← hvw2]
      exact combine_ready hvw cmw _ _
    refine spec_bind (Pₘ := fun p => p = (c2, w, 0#u32)) ((spec_ok _).2 rfl) ?_
    rintro ⟨s2, v1, less⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    subst s2 v1 less
    refine spec_mono (claim_spec hc2 _ hr hpc hq mk) ?_
    rintro ⟨z1, z2⟩ ⟨hz, hp, cl, n1, n2, rfl, hcl⟩
    have e : ((m.spend (wv masks)).combine vv (fpOf field.Fp.ONE) (wv masks) (fpOf f)).2.claim (wv x) (wv y) (wv w)
        masks.len.val per.val (decide ((0#u32).val = 1)) mk = m.showLess (wv x) (wv y) (some vv) (wv masks) mk := by
      rw [← hvw2, hfv, fp_one_of]
      simp only [Prog.showLess, ← hpv]; rfl
    rw [e] at hz hp
    exact ⟨hz, hp, hext.trans (Ext.push List.prefix_rfl List.prefix_rfl _ hcl)⟩
theorem unmasked_spec (h : Is c m) {masks : program.Wires} {vm : Wv} (hm : IsW c masks vm) (s : core.ops.range.Range Usize)
    (pre : m.PreLanes [(vm, .one), (Wv.rep m.one vm.len, .shown s.start.val)]) (hs : s.start.val < 2 ^ 31) :
    c.unmasked masks s ⦃ r => Is r.2 (m.unmasked vm (s.start.val, s.end.val)).2 ∧
      IsW r.2 r.1 (m.unmasked vm (s.start.val, s.end.val)).1 ∧ Ext c r.2 ⦄ := by
  unfold program.Program.unmasked
  step with Vec.one_spec h as ⟨w, hw⟩
  step with Vec.Wires.len_spec hm as ⟨i, hi⟩
  have hil : i.val < 2 ^ 32 := by rw [hi, hm.1]; simp only [wv]; scalar_tac
  step with Vec.Wires.repeat_spec c w i hil as ⟨one, hone⟩
  have hw' : w.val = m.one := hw
  rw [hw', hi] at hone
  simp only [program.By.ONE, program.By.number, program.By.revealed_at, Std.lift, bind_tc_ok]
  have hsl : s.start.val < 2 ^ 32 := by omega
  have hcast : (UScalar.cast UScalarTy.U32 s.start).val = s.start.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hsl)
  have hone1 : (field.Fp.ONE).val = 1 := by unfold field.Fp.ONE; rfl
  have hnone : program.NONE.val = 2 ^ 32 - 1 := by unfold program.NONE; rfl
  refine spec_mono (Node.lanes_spec h _ ?_ [(vm, .one), (Wv.rep m.one vm.len, .shown s.start.val)] ?_ pre ?_) fun r hr => hr
  · simp
  · refine List.Forall₂.cons ⟨hm, ?_⟩ (List.Forall₂.cons ⟨hone, ?_⟩ List.Forall₂.nil)
    · refine ⟨hnone, ?_, ?_⟩
      · show field.Fp.ONE.val < P; rw [hone1]; decide
      · show fpOf field.Fp.ONE = 1; simp [fpOf, hone1]
    · exact ⟨hcast, hs, hone1⟩
  · intro z hz s f e _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> cases e
end Refine.MoulinMajorityFull.Prog.Claim

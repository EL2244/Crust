import Refine.MoulinMajorityFull.Proof.Program
import Refine.MoulinMajorityFull.Proof.ProgramPackedForms
open Refine.MoulinMajorityFull.Prog.Round
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)
namespace Prog
variable {c : program.Program} {m : Prog}
variable {fs : List (ℕ × ℕ)} {nl : ℕ}

theorem show_products_spec (h : Is c m) (a : Array program.Wires 2#usize) {d : program.Wires} {vx vy : Wv}
    (o : Option program.Wires) (ov : Option Wv) (count : Usize) (hx : IsW c (a.val.getD 0 d) vx)
    (hy : IsW c (a.val.getD 1 d) vy) (ho : Option.Rel (IsW c) o ov) (pre : m.PreShowProducts vx vy ov count.val)
    (hq : m.count + count.val < 2 ^ 32 ∧ m.products + vx.len < 2 ^ 32) :
    c.reveal_products a o count ⦃ r => Is r.2 (m.showProducts vx vy ov count.val).2 ∧
      Places r.1 (m.showProducts vx vy ov count.val).1 ∧ Ext c r.2 ∧
      ∀ fs nl, FormsIs c fs nl → FormsIs r.2 (addForm fs count.val (if count.val = 0 then 0 else vx.len / count.val)) nl ⦄ := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := pre
  have usz := Claim.usize_big
  have ha : a.val.length = 2 := a.property
  unfold Program.reveal_products
  step as ⟨x, hx0⟩
  step as ⟨y, hy0⟩
  have ex : a.val.getD 0 d = x := by rw [hx0]; simp [List.getD_eq_getElem?_getD, ha]
  have ey : a.val.getD 1 d = y := by rw [hy0]; simp [List.getD_eq_getElem?_getD, ha]
  rw [ex] at hx; rw [ey] at hy
  have hx32 : x.len.val < 2 ^ 32 := x.len.hBounds
  obtain ⟨rfl, hx2⟩ := hx
  obtain ⟨rfl, hy2⟩ := hy
  have hif : (if count = 0#usize then ok 0#usize else (program.Wires.impl.len x >>= fun i => i / count)) ⦃ per =>
      per.val = if count.val = 0 then 0 else (wv x).len / count.val ⦄ := by
    split
    · next h0 =>
      have h00 : count.val = 0 := by rw [h0]; rfl
      rw [spec_ok, if_pos h00]; rfl
    · next h0 =>
      have h0' : count.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      step with Wires.len_spec (c := c) ⟨rfl, hx2⟩ as ⟨i, hi⟩
      step as ⟨q, hq'⟩
      rw [if_neg h0', hq', hi]
  refine spec_bind hif ?_
  intro per hpv
  have hcnt : count.val < 2 ^ 32 := p5
  have hxl : x.len.val = per.val * count.val := by
    have := p2; simp only [wv] at this hpv ⊢; rw [hpv]; omega
  have hxy : x.len = y.len := UScalar.eq_of_val_eq (by have := p1; simp only [wv] at this; exact this)
  have hper32 : per.val < 2 ^ 32 := by
    rw [hpv]; split
    · omega
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) hx32
  step
  step with Wires.len_spec (c := c) ⟨rfl, hx2⟩ as ⟨i, hi⟩
  have hmul : per.val * count.val ≤ Usize.max := by rw [← hxl]; omega
  step as ⟨i1, hi1⟩
  have hii : i = i1 := UScalar.eq_of_val_eq (by rw [hi, hi1]; simp only [wv]; exact hxl)
  step
  obtain ⟨cxm, cym, cvm, cxw, cyw, cvw⟩ := p4
  have hv1 : (match o with
      | none => program.Wires.dealt { start := 0#usize, «end» := 0#usize }
      | some v2 => ok v2) ⦃ v1 => IsW c v1 (ov.getD noWires) ⦄ := by
    cases ho with
    | none =>
      simp only
      refine spec_mono (Vec.Wires.dealt_spec c ⟨0#usize, 0#usize⟩ (by simp) (by simp)) fun w hw => ?_
      simpa [Wv.run, noWires] using hw
    | some hvv => simpa using hvv
  refine spec_bind hv1 ?_
  intro v1 hv1'
  obtain ⟨ev, hv12⟩ := hv1'
  have hl1 : (ov.getD noWires).len = v1.len.val := by rw [ev]; rfl
  have hvl : v1.len.val = 0 ∨ v1.len.val = count.val := by
    cases ov with
    | none => left; simpa [noWires] using hl1.symm
    | some w => simp only [Option.getD_some] at hl1; rw [← hl1]; exact p3 w rfl
  step with Wires.is_empty_spec (c := c) ⟨ev, hv12⟩ as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => ?_
  · split
    · exact (spec_ok _).2 trivial
    · next hb0 =>
      step with Wires.len_spec (c := c) ⟨ev, hv12⟩ as ⟨i2, hi2⟩
      have : i2 = count := UScalar.eq_of_val_eq (by
        rw [hi2, hl1]; rcases hvl with e | e
        · exfalso; apply hb0; rw [hb, hl1, e]; rfl
        · exact e)
      step
  simp only [Std.lift, bind_tc_ok]
  have ec : (UScalar.cast UScalarTy.U32 count).val = count.val := Vec.cast32 count hcnt
  have ep : (UScalar.cast UScalarTy.U32 per).val = per.val := Vec.cast32 per hper32
  have hr : Claim.RecOk m c ⟨x, y, v1, UScalar.cast UScalarTy.U32 count, UScalar.cast UScalarTy.U32 per, 0#u32⟩ := by
    refine ⟨by simp only [ec, ep]; rw [hxl, Nat.mul_comm], by simp [hxy], ?_, by simp, fun w hw => ?_⟩
    · simp only [ec]; exact hvl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨⟨rfl, hx2⟩, cxm⟩
      · exact ⟨⟨rfl, hy2⟩, cym⟩
      · exact ⟨⟨rfl, hv12⟩, fun i hi => by have := cvm i (by rw [hl1]; exact hi); rwa [ev] at this⟩
  have pre' : m.PreClaim (wv x) (wv y) (wv v1) := by rw [← ev]; exact ⟨cxm, cym, cvm, cxw, cyw, cvw⟩
  refine spec_mono (Claim.claim_spec h _ hr pre' (by simp only [ec]; exact ⟨hq.1, hq.2⟩) none) ?_
  rintro ⟨z1, z2⟩ ⟨hz, hp, cl, n1, n2, rfl, hcl⟩
  have e : m.claim (wv x) (wv y) (wv v1) (UScalar.cast UScalarTy.U32 count).val (UScalar.cast UScalarTy.U32 per).val
      (decide ((0#u32).val = 1)) none = m.showProducts (wv x) (wv y) ov count.val := by
    rw [ec, ep, hpv, ← ev]; rfl
  rw [e] at hz hp
  refine ⟨hz, hp, Ext.push List.prefix_rfl List.prefix_rfl _ hcl, fun fs nl hf => ⟨?_, hf.2⟩⟩
  show cl.val.map _ = _
  rw [hcl, ← hf.1]
  by_cases h0 : count.val = 0
  · simp [ec, addForm, h0]
  · simp [ec, ep, addForm, h0, hpv]

theorem given_spec (h : Is c m) (count : Usize) (pts : Slice field.Fp) (hc : ∀ x ∈ pts.val, FpOk x)
    (pre : m.PreGiven count.val (pts.val.map fpOf)) :
    c.given count pts ⦃ r => Is r.2 (m.given count.val (pts.val.map fpOf)).2 ∧
      IsW r.2 r.1 (m.given count.val (pts.val.map fpOf)).1 ∧ Ext c r.2 ∧ ∀ fs nl, FormsIs c fs nl → FormsIs r.2 fs nl ⦄ := by
  have hwires := h.wires
  have hfol := h.follows
  have hr := h.room.1.1
  obtain ⟨hroom, hlen⟩ := pre
  have hmax : c.wires.val + count.val ≤ Usize.max := by
    have := hroom; unfold Prog.PreNode at this; rw [hwires.1]; scalar_tac
  unfold program.Program.given
  step as ⟨i1, ei1⟩
  simp only [Std.lift, bind_tc_ok]
  have hlt : i1 < UScalar.cast UScalarTy.Usize program.NONE := by
    have := Node.none_usize; have h1 : m.wires + count.val < 2 ^ 32 - 1 := hroom; scalar_tac
  step
  refine spec_bind (?_ : _ ⦃ fun (s : secret.Secret (alloc.vec.Vec field.Fp)) =>
      (m.follows = false → (s : alloc.vec.Vec field.Fp).val = MoulinMajorityFull.pts c ++ pts.val) ∧
      (m.follows = true → s = c.points) ⦄) fun s hs => ?_
  · split
    · next e =>
      have e' : m.follows = false := by
        cases hm' : m.follows
        · rfl
        · rw [hm'] at hfol; rw [e] at hfol; simp at hfol
      have hl := hlen e'
      simp only [List.length_map] at hl
      step
      unfold secret.SecretVec.extend_from_slice
      simp only [secret.SecretVec.room, bind_tc_ok]
      have hl0 := (h.points e').1
      step with Vec.extend_spec field.Fp.Insts.CoreCloneClone Node.fp_clone c.points pts
        (by change (MoulinMajorityFull.pts c).length + _ ≤ _; rw [hl0, hl]; scalar_tac) as ⟨s', es'⟩
      exact ⟨fun _ => es', fun e2 => by rw [e'] at e2; cases e2⟩
    · next e =>
      rw [spec_ok]
      refine ⟨fun e' => ?_, fun _ => rfl⟩
      exfalso; apply e; apply UScalar.eq_of_val_eq; rw [hfol, e']; rfl
  · obtain ⟨hs1, hs2⟩ := hs
    have hw32 : (UScalar.cast UScalarTy.U32 c.wires).val = m.wires := by rw [Vec.cast32 _ (by omega), hwires.1]
    step with Vec.Wires.run_spec { c with points := s, wires := i1 } (UScalar.cast UScalarTy.U32 c.wires) count
      (by have h1 : m.wires + count.val < 2 ^ 32 - 1 := hroom; omega) as ⟨w, hw⟩
    rw [hw32] at hw
    have hW : i1.val = m.wires + count.val := by rw [ei1, hwires.1]
    have his := Node.Is.node h count.val (fun _ j => (pts.val.map fpOf).getD j 0) false s i1 c.nodes c.terms c.inputs c.maps
      c.floor hroom hW List.prefix_rfl List.prefix_rfl List.prefix_rfl
      ⟨by have := h.sizes.2.1; omega, h.sizes.2.2.1, h.sizes.2.2.2.1, h.sizes.2.2.2.2⟩ (.inr ⟨rfl, rfl, rfl⟩) (fun e' => by
        have hl := hlen e'
        simp only [List.length_map] at hl
        have hl0 := (h.points e').1
        rw [hs1 e']
        refine ⟨by simp [hl0, hl], fun x hx => List.getElem?_append_left (by rw [hl0]; omega), fun k hk => ?_⟩
        have hg : (MoulinMajorityFull.pts c ++ pts.val).getD (m.wires + k) 0#u64 = pts.val.getD k 0#u64 := by
          rw [List.getD_append_right _ _ _ _ (by rw [hl0]; omega), hl0, Nat.add_sub_cancel_left]
        rw [hg, List.getD_eq_getElem _ _ (by omega)]
        refine ⟨hc _ (List.getElem_mem _), fun e => absurd e (by simp), fun _ v => ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map])
      (fun e' => by rw [hs2 e']; exact (h.follower e').1)
    refine ⟨his, hw, Ext.same List.prefix_rfl List.prefix_rfl rfl, fun fs nl hf => hf⟩

theorem points_at_spec (h : Is c m) {w : program.Wires} {v : Wv} (hw : IsW c w v) (hm : m.Made v) :
    c.points_at w ⦃ r => (∀ ys, (r : alloc.vec.Vec field.Fp).val.map fpOf = m.pointsAt ys v) ∧
      ∀ x ∈ (r : alloc.vec.Vec field.Fp).val, FpOk x ⦄ := by
  have hv := hw.1
  have hl2 : c.lists.val.map (·.val) = m.lists := h.lists
  unfold program.Program.points_at
  step with Wires.len_spec hw as ⟨n, hn⟩
  simp only [secret_new_eq, bind_tc_ok]
  have hfo := h.follows
  cases hf : m.follows
  · rw [hf] at hfo
    rw [if_pos (UScalar.eq_of_val_eq (by rw [hfo]; rfl))]
    step with Wires.len_spec hw as ⟨n2, hn2⟩
    have hpl := (h.points hf).1
    have hdl : (alloc.vec.Vec.deref c.lists).val = c.lists.val := by simp [alloc.vec.Vec.deref]
    unfold program.Program.points_at_loop
    refine Loop.range_loop _ v.len (fun j (b : secret.Secret (alloc.vec.Vec field.Fp)) =>
        (b : alloc.vec.Vec field.Fp).val = (List.range j).map fun t => (pts c).getD (v.get m.lists t) 0#u64) _ _ _
        (by simp [hn2]) (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro k it it' b hk e hb
      unfold program.Program.points_at_loop.body
      simp only [Loop.next] at e
      try dsimp only
      rw [e]
      simp only [bind_tc_ok, deref_eq]
      have hg := hm k.val hk
      have hk' : k.val < w.len.val := by rw [hv] at hk; simpa [wv] using hk
      have hr : w.listed.val = 0 → w.at.val + w.step.val * k.val < 2 ^ 32 := fun e => by
        have := h.room.1.1
        simp only [hv, Wv.get, wv, e, if_true] at hg
        omega
      have hL : w.listed.val ≠ 0 → w.at.val + k.val < (alloc.vec.Vec.deref c.lists).val.length := fun e => by
        have := (hw.2 e (by omega)).2.1
        rw [hdl]; omega
      step with wire_spec w _ k hk' hr hL as ⟨i1, hi1⟩
      rw [hdl, hl2, ← hv] at hi1
      have hi1p : i1.val < (pts c).length := by rw [hi1, hpl]; exact hg
      have hi1' : i1.val < alloc.vec.Vec.length (c.points : alloc.vec.Vec field.Fp) := hi1p
      step with alloc.vec.Vec.index_usize_spec as ⟨f, hf1⟩
      simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]
      have hlb : (b : alloc.vec.Vec field.Fp).val.length < Usize.max := by
        rw [hb]; simp
        have : v.len < 2 ^ 32 := by rw [hv]; exact w.len.hBounds
        scalar_tac
      step with alloc.vec.Vec.push_spec as ⟨nb, hnb⟩
      refine ⟨nb, rfl, ?_⟩
      rw [hnb, hb, List.range_succ, List.map_append]
      simp only [List.map_cons, List.map_nil, hf1]
      rw [← hi1, List.getD_eq_getElem _ _ hi1p]
      rfl
    · intro it b e hb
      unfold program.Program.points_at_loop.body
      simp only [Loop.next] at e
      try dsimp only
      rw [e]
      simp only [bind_tc_ok]
      refine ⟨b, rfl, fun ys => ?_, fun x hx => ?_⟩
      · rw [hb, Prog.pointsAt, hf, if_neg (by simp), Wv.all, List.map_map, List.map_map]
        refine List.map_congr_left fun t ht => ?_
        have hg := hm t (List.mem_range.1 ht)
        simp only [Function.comp]
        cases e : m.wait (v.get m.lists t)
        · simp only [Bool.false_eq_true, if_false]; exact point_val h hf hg e ys
        · simp only [if_true]
          have := ((h.points hf).2 _ hg).2.2 e
          rw [fpOf, this]; simp
      · rw [hb] at hx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
        exact pts_ok h hf _ (by rw [List.getD_eq_getElem _ _ (by rw [hpl]; exact hm t (List.mem_range.1 ht))]; exact List.getElem_mem _)
  · rw [hf] at hfo
    rw [if_neg (fun e => by rw [e] at hfo; simp at hfo)]
    refine ⟨fun ys => by simp [Prog.pointsAt, hf, alloc.vec.Vec.with_capacity], fun x hx => by simp [alloc.vec.Vec.with_capacity] at hx⟩

end Prog
end Refine.MoulinMajorityFull

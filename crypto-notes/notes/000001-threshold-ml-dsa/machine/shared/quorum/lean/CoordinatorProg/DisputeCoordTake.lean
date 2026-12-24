import CoordinatorProg.DisputeCoordEdit
/-! The answers in a dispute. -/
namespace Threshold.JPf
open E2E hiding Vec Head PartySlot
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {c : Case} {D : DisputeCoord} {pub a : Vec} {l : Nat}

theorem ct_reads (h : CFix c pub) {st : Claim} (e : c.st = some st) : JPf.Reads (slice pub 16451 (word pub 8)) st ∧ 16451 + word pub 8 ≤ pub.size := by
  obtain ⟨a1, -, a3, a4, -⟩ := h.st st e
  rw [a3]
  exact ⟨⟨a1.1, a1.2.1, a4.slice.symm⟩, a4.1⟩
theorem ct_true (T : Tied O o) {key s : Vec} {st : Claim} (hk : key.size = 64 ∧ Bnd key 256) (bs : Bnd s 256) (rs : JPf.Reads s st) (fm : st.Form) :
    h_true.Does O [st.tau.length] [key, s] fun r _ => r = bit (Printed o key.toList st ∧ Agrees o key.toList st) := by
  obtain ⟨-, -, ⟨f3, f4⟩, ⟨f5, f6⟩, -⟩ := rs.facts
  have sk := hk.1
  have z0 : (Lang.zeros 192).size = 192 ∧ Bnd (Lang.zeros 192) 256 := ⟨size_zeros, Bnd.zeros (by decide)⟩
  vc_start
  vc_call (value_spec O T z0 hk bs rs fm)
  obtain ⟨-, bv, v1, v2⟩ := h_j_value
  vc_call (value_spec O T z0 hk bs rs fm)
  obtain ⟨-, bu, u1, -⟩ := h_j_value
  obtain rfl : u = v := Array.toList_inj.1 (u1.trans v1.symm)
  vc_call (printed_spec O T hk bs rs)
  vc_call (same.spec O (slice u 0 st.tau.length) (slice s (s.size - st.tau.length) st.tau.length)
    (by rw [size_slice (by omega), size_slice (by omega)]) bv.slice bs.slice)
  vc_call (same.spec O u u rfl bv bv)
  subst h_same h_same_0 h_j_printed
  vc
  simp only [hear_and, v2, and_true]
theorem ct_head (h0 : 0 < a.size) : a.toList.head? = some (rd a 0) := by
  rw [← getD_toList]; rw [← length_toList'] at h0
  revert h0; cases a.toList <;> simp
theorem ct_aim (h : CFix c pub) : (rd pub 6 ≠ 0 ∧ rd pub 5 ≠ l) ↔ ¬ DisputeCoord.aim c l = l := by
  rw [ne_eq, h.kind, h.par.2.2.2.2.1]
  unfold DisputeCoord.aim
  cases c.st <;> simp
theorem ct_said {cs : Case} (h : CRep cs D pub) (hl : l < 128) (ba : Bnd a 256) (h0 : 0 < a.size) : h_said.Does O [l] [pub, a] fun _ out =>
    CRep cs (if a.toList = [0] then { D with said := upd D.said l 1 }
      else if a.toList.head? = some 1 ∧ a.toList.length = (if DisputeCoord.aim cs l = l then 1 else 33) then
        { D with said := upd D.said l 2, pass := if DisputeCoord.aim cs l = l then D.pass else upd D.pass l a.toList.tail }
      else { D with named := upd D.named l true }) (out 0) := by
  have sz := h.fix.size
  have bp := h.fix.bnd
  have one : a.toList = [0] ↔ a.size = 1 ∧ rd a 0 = 0 :=
    ⟨fun z => ⟨size_of_toList z, rd_of_toList z⟩, fun z => by rw [toList_eq_map z.1]; exact congrArg (fun x => [x]) z.2⟩
  simp only [one, ct_head h0, Option.some.injEq, length_toList']
  vc_start
  vc_step 1
  have ec : (if DisputeCoord.aim cs l = l then 1 else 33) = 1 + c := by
    rw [hc]; split
    · next z => rw [bit_neg fun y => (ct_aim h.fix).1 y z]
    · next z => rw [bit_pos ((ct_aim h.fix).2 z)]
  vc_split
  · vc
    rw [if_pos hc]; exact h.say hl (by decide)
  have s0 := hc
  vc_split
  · vc
    rw [if_neg s0, if_pos ⟨hc.2, hc.1.trans ec.symm⟩]
    have r := h.say hl (v := 2) (by decide)
    split
    · next z =>
      rw [if_pos z] at ec
      rw [show splice (wr pub (900 + l) 2) (8192 + 32 * l) (slice a 1 c) = wr pub (900 + l) 2 from
        vec_ext size_splice fun _ _ => rd_splice_out (by omega)]
      exact r
    · next z =>
      rw [if_neg z] at ec
      rw [show a.toList.tail = (slice a 1 c).toList by
        rw [toList_slice, List.drop_one, List.take_of_length_le (by rw [List.length_tail, length_toList']; omega)]]
      exact r.passed hl (by omega) ba.slice
  · vc
    rw [if_neg s0, if_neg fun z => hc ⟨z.2.trans ec, z.1⟩]; exact h.brand hl
theorem ct_flat (b : Bytes) : ∀ g, (tab g fun v => cut b (64 * v) 64).flatten = b.take (64 * g)
  | 0 => rfl
  | g + 1 => by rw [tab_snoc, List.flatten_append, ct_flat b g, Nat.mul_succ, List.take_add]; simp [cut]
theorem ct_made {op : Ops} (T : Tied O op) (r : CRep c D pub) (hl : l < 128) (ba : Bnd a 256) : h_made.Does O [l] [pub, a] fun _ out =>
    CRep c (match c.st with
      | some st => if a.toList.length = 32 * (c.N - 1) then { D with notes := some a.toList, dg := pubH op (.claim st) }
          else { D with named := upd D.named l true }
      | none => if a.toList.length = 96 * (c.N - 1) then { D with
            notes := some (a.toList.drop (64 * (c.N - 1)))
            dg := pubH op (.rowd c.name (Fin.ofNat 256 c.i) (tab (c.N - 1) fun v => cut a.toList (64 * v) 64)) }
          else { D with named := upd D.named l true }) (out 0) := by
  have sz := r.fix.size
  have bp := r.fix.bnd
  have kd := r.fix.kind
  obtain ⟨n1, -, n3, -⟩ := r.fix.ok
  obtain ⟨-, -, p3, p4, -⟩ := r.fix.par
  have tl : ∀ o n, a.size = o + n → (slice a o n).toList = a.toList.drop o := fun o n z => by
    rw [toList_slice, List.take_of_length_le (by rw [List.length_drop, length_toList']; omega)]
  simp only [length_toList']
  vc_start
  vc_step 2
  obtain rfl : g = c.N - 1 := by omega
  vc_split
  · vc
    cases e : c.st with
    | none => rw [if_pos (kd.2 e)] at ho; dsimp only; rw [if_neg (by omega)]; exact r.brand hl
    | some st => rw [if_neg fun z => by rw [kd.1 z] at e; cases e] at ho; dsimp only; rw [if_neg (by omega)]; exact r.brand hl
  have sa : a.size = o + 32 * (c.N - 1) := Classical.byContradiction hc
  vc_step 2
  vc_split
  · vc
    rw [if_pos hc] at ho
    subst ho
    rw [kd.1 hc]
    dsimp only
    rw [if_pos (by omega), ← tl _ _ sa]
    refine r.noted ?_ bnd_dg sz_pub' ba.slice
    have w : Wf (.pub (.rowd c.name (Fin.ofNat 256 c.i) (tab (c.N - 1) fun v => cut a.toList (64 * v) 64))) := fun b hb => by
      obtain ⟨q, m, rfl⟩ := List.mem_map.1 hb
      have := List.mem_range.1 m
      exact ⟨by rw [cut, List.length_take, List.length_drop, length_toList']; omega, fun _ z => ba.mem (List.mem_of_mem_drop (List.mem_of_mem_take z))⟩
    have nm := slice_y (Rd.has_cons.1 r.fix.name).2
    have s2 : (slice pub 4 1).toList = [(Fin.ofNat 256 c.i : Place).val] := by rw [toList_slice_map (by omega), ← ofNat_lt (by omega), ← p4]; rfl
    rw [xof_dg, pubH, ← Tied.y T w rfl]
    refine congrArg (fun b => stream O .cshake b 64) ?_
    rw [show (wr (wr (Lang.zeros 4) 0 71) 3 2).toList = [71, 0, 0, 2] by decide +kernel, nm, s2, toList_slice_zero, ← ct_flat]
    simp only [input, encPub, List.append_assoc, List.cons_append, List.nil_append, show Moulin.le 2 0 = [0, 0] from rfl]
  · rw [if_neg hc] at ho
    subst ho
    obtain ⟨st, e⟩ := Option.ne_none_iff_exists'.1 fun z => hc (kd.2 z)
    obtain ⟨rs, ws⟩ := ct_reads r.fix e
    vc_call (load64.spec O (slice pub 8 8) (size_slice (by omega)) bp.slice)
    obtain rfl : s = word pub 8 := h_load64.1.trans (le_slice_zero (Nat.le_refl _))
    vc
    rw [e]
    dsimp only
    rw [if_pos (by omega)]
    refine r.noted ?_ bnd_dg (by omega) ba
    rw [xof_dg, pubH, ← Tied.y (c := .pub (.claim st)) T rs.1 rfl]
    rw [show (slice (wr (Lang.zeros 4) 0 71) 0 3).toList = [71, 0, 0] by decide +kernel, ← rs.2.2]
    congr 1
theorem ct_some (T : Tied O o) (z : Store) (sec inp msg e : Vec) (k : Nat) (h : CRep c D pub) (hk : k < 128) (hm : msg.size = 1 ∧ rd msg 0 = k)
    (bm : Bnd msg 256) (bi : Bnd inp 256) :
    h_take.Gives O [pub, sec, inp, msg, e, e] fun l => Out.Did z l [] (RepC (some (c, D.take o c k inp.toList))) := by
  have sz := h.fix.size
  have bp := h.fix.bnd
  obtain ⟨n1, -, n3, -⟩ := h.fix.ok
  have p0 := h.fix.par.1
  obtain ⟨sm, m0⟩ := hm
  have mo := (h.marks k hk).1
  have r := h.shut hk
  have nil : inp.toList = [] ↔ inp.size = 0 := by rw [← length_toList', List.length_eq_zero_iff]
  unfold DisputeCoord.take
  dsimp only
  vc_start
  vc_step 1
  obtain rfl : l = k := by omega
  vc_step 1
  · vc
    rw [if_pos fun y => by rw [y] at mo; exact hc.elim (by omega) fun w => by rw [w] at mo; cases mo]
    exact ce_did h []
  have op : D.opn l = true := by revert mo; cases D.opn l <;> intro mo; exact absurd (.inr mo) hc; rfl
  rw [if_neg (not_not_intro op)]
  vc_step 2
  generalize wr pub (256 + l) 0 = u at r
  have su := r.fix.size
  have bu := r.fix.bnd
  have t1 : rd u 1 = D.step := r.top.1
  have p4 := r.fix.par.2.2.2.1
  vc_step 1
  · vc
    rw [if_pos (nil.2 hc), nil.2 hc]
    exact ce_did r []
  have ne := hc
  rw [if_neg fun y => ne (nil.1 y)]
  vc_step 2
  · vc_call (ct_made O T r hk bi)
    vc
    rw [if_pos (t1 ▸ hc)]
    exact ce_did h_h_made []
  have s1 : ¬ D.step = 1 := t1 ▸ hc
  rw [if_neg s1]
  vc_step 2
  · vc_call (ct_said O r hk bi (by omega))
    vc
    rw [if_pos (t1 ▸ hc)]
    exact ce_did h_h_said []
  have s2 : ¬ D.step = 2 := t1 ▸ hc
  rw [if_neg s2, length_toList']
  vc_step 2
  · vc
    rw [if_pos hc]
    exact ce_did (r.brand hk) []
  rw [if_neg hc]
  have si : inp.size = 64 := Classical.byContradiction hc
  obtain ⟨st, e⟩ := Option.ne_none_iff_exists'.1 (((h.ok.calls l (.inl op)).resolve_left (s1 ·.1)).resolve_left (s2 ·.1)).2.1
  obtain ⟨rs, ws⟩ := ct_reads r.fix e
  obtain ⟨⟨-, -, fm, -⟩, p6, -⟩ := r.fix.st st e
  vc_step 1
  vc_call (load64.spec O (slice u 8 8) (size_slice (by omega)) bu.slice)
  obtain rfl : s = word u 8 := h_load64.1.trans (le_slice_zero (Nat.le_refl _))
  have A := ct_true O T ⟨si, bi⟩ bu.slice rs fm
  rw [← p6] at A
  vc_call A
  vc_step 1
  vc_split
  · vc
    rw [if_pos ⟨st, e, bit_eq_one.1 (h_h_true ▸ hc)⟩, p4]
    exact ce_did ((r.brand (by omega)).shown si bi) [[_]]
  · vc
    rw [if_neg fun ⟨st', e', y⟩ => hc (by cases e.symm.trans e'; rw [h_h_true, bit_pos y])]
    exact ce_did r [[_]]
theorem ct_none (s : Store) (pub sec inp msg e : Vec) (h : RepC none (pub.toList, sec.toList)) (hm : msg.size = 1) (bm : Bnd msg 256) :
    h_take.Gives O [pub, sec, inp, msg, e, e] fun l => Out.Did s l [] (RepC none) := by
  obtain ⟨sz, bp, p0⟩ : pub.size = 2 ^ 20 ∧ Bnd pub 256 ∧ rd pub 0 = 0 := ce_none h
  vc_start
  vc_step 2
  · vc
    exact did_of [] h
  · omega
theorem disputeCoord_take (O : Oracle) (o : Ops) (T : Tied O o) (x : Option (Case × DisputeCoord)) (z : Store) (a : Bytes) (k : Nat) (h : RepC x z) (ba : IsBytes a)
    (hk : k < 128) : Out.Did z (marks O h_take [z.1, z.2, a, [k], [], []]) [] (RepC (x.map fun x => (x.1, x.2.take o x.1 k a))) := by
  have bm : Bnd #[k] 256 := Bnd.toArray (l := [k]) (by decide) fun _ m => by rw [List.mem_singleton.1 m]; omega
  cases x with
  | none => exact Proc.Gives.marks (ins := [z.1, z.2, a, [k], [], []]) rfl (ct_none O z z.1.toArray z.2.toArray a.toArray #[k] #[] h rfl bm)
  | some x =>
    exact Proc.Gives.marks (ins := [z.1, z.2, a, [k], [], []]) rfl
      (ct_some O T z z.2.toArray a.toArray #[k] #[] k h hk ⟨rfl, rfl⟩ bm (Bnd.toArray (by decide) ba))
end Threshold.JPf

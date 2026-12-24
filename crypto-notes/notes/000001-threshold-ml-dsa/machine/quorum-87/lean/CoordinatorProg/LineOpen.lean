import CoordinatorProg.LineOpenA
/-! The entry l_open. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {c : Lot}
variable {pub sec inp msg priv coins : Vec}
open Bat

theorem op_head (h : 68 + rd inp 67 ≤ inp.size) (n : 1 ≤ rd inp 67) : (setOf inp.toList).headD 0 = rd inp 68 ∧ rd inp 68 ∈ setOf inp.toList ∧
    (setOf inp.toList).idxOf (rd inp 68) = 0 := by
  rw [setOf_eq h]
  obtain ⟨m, e⟩ : ∃ m, rd inp 67 = m + 1 := ⟨rd inp 67 - 1, by omega⟩
  rw [e, List.range_succ_eq_map]; simp
theorem open_no (bi : Bnd inp 256) (bM : Bnd msg 256) (no : ¬ ∃ c : Lot, c.Reads inp.toList msg.toList) :
    l_open.Gives O [pub, sec, inp, msg, priv, coins] fun l => l = [.commit (pub.toList, sec.toList), .reply [] []] := by
  have gd : ∀ n, inp.toList.getD n 0 = rd inp n := fun _ => getD_toList
  vc_start
  vc_step 1
  · vc; rfl
  have sm : msg.size = 8813 := by omega
  have z2 : (slice msg 2656 6144).size = 6144 := size_slice (by omega)
  vc
  vc_call (j_okq.spec O (slice msg 2656 6144) 2048 z2 (by decide) bM.slice)
  vc_step 1
  · vc; rfl
  rw [h_j_comok, h_j_set, h_j_okq, h_j_quorum] at hc
  simp only [Sj.band, Sj.bit0, Classical.not_not] at hc
  obtain ⟨⟨c0, s0⟩, tl, ll, hl⟩ := hc
  have t2 := s0.2.1
  rw [length_toList', gd] at t2
  have el : (slice msg 2656 6144).toList = encQ tl := by
    rw [← hl.2, cut, List.drop_zero, List.take_of_length_le (by rw [length_encQ, ll, length_toList', z2])]
  obtain ⟨ρ, eρ⟩ := op_rho (s := slice msg 64 32) bM.slice (size_slice (by omega))
  vc
  vc_call (pkof_spec O (k := ⟨ρ, tl⟩) size_zeros eρ el ll)
  have bk : Bnd pk 256 := Pf.bnd_of_bytes h_j_pkof fun z hz => (keyBytes_bytes ⟨ρ, tl⟩).1 z (List.mem_append_left _ hz)
  vc_step 6
  · vc; rfl
  exfalso
  rw [hok, hok_0, h_same, h_same_0, h_j_quorum] at hc
  simp only [Sj.band, Sj.bit0, Classical.not_not] at hc
  obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := hc
  have b9 := bM (8800 + 9)
  have g : (opCom msg).Fit := by simp only [Com.Fit, Com.least, opCom, List.length_nil]; omega
  obtain ⟨so, sd⟩ := (setIs_iff g inp.toList 0).1 s0
  have s4 := so.2.2.2
  rw [gd] at s4
  obtain ⟨u1, u2, -⟩ := op_head (inp := inp) (by omega) (by omega)
  refine no (op_reads bM sm g (by omega) (k := ⟨ρ, tl⟩) ll (by rw [← c3, h_j_pkof]) el c2 ⟨so, u1 ▸ u2, List.eq_nil_of_length_eq_zero sd, ?_⟩)
  rw [gd, gd, gd, s4]
  simp only [Com.least, opCom, Nat.reduceAdd] at *
  omega
theorem open_yes (sp : pub.size = 2 ^ 19) (zp : ∀ n, rd pub n = 0) (bi : Bnd inp 256) (bM : Bnd msg 256) (h : c.Reads inp.toList msg.toList) :
    l_open.Gives O [pub, sec, inp, msg, priv, coins] fun l => ∃ a : Vec, l = [.commit (a.toList, sec.toList), .reply [] []] ∧ BRep c {} a := by
  have gd : ∀ n, inp.toList.getD n 0 = rd inp n := fun _ => getD_toList
  have bp : Bnd pub 256 := fun n => by rw [zp]; decide
  obtain ⟨sm, mn, mk, md, mh, ⟨q8, q9, q10, q11⟩, b, eh⟩ := op_parts h
  obtain ⟨fn, pv, e1, e2, e3, e4⟩ := op_fine (fun _ m => bi.mem m) h
  obtain ⟨n1, n2, n3, n4, -, -, -, n5, n6⟩ := fn.nums
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fit_nums (c.fit c.d)
  obtain ⟨so, -, b1, b2, b3, b4, b5, b6⟩ := b
  have s0 := (setIs_iff (c.fit c.d) inp.toList 0).2 ⟨so, by rw [b1]; rfl⟩
  have t2 := s0.2.1
  have s4 := so.2.2.2
  have lp : c.R.places.length = (setOf inp.toList).length := by rw [← pv, List.length_map]
  rw [length_toList'] at t2
  unfold Com.least at b5
  simp only [gd] at t2 s4 b2 b3 b4 b5 b6 e3 e4
  obtain ⟨-, u2, u3⟩ := op_head (inp := inp) (by omega) (by omega)
  have r9 : rd msg 8809 = 192 + (c.W c.d).f := q9
  have r10 : rd msg 8810 = (c.W c.d).N := q10
  have qq : max (rd msg (8800 + 8)) (2 * (rd msg (8800 + 9) % 64) + 1) = max (c.W c.d).T (2 * (c.W c.d).f + 1) := by omega
  have z2 : (slice msg 2656 6144).size = 6144 := size_slice (by omega)
  obtain ⟨k1, k2⟩ : (slice msg 64 2592).toList = c.x.key.pk ∧ (slice msg 2656 6144).toList = encQ c.x.key.t :=
    List.append_inj ((toList_slice_add (o := 64) (n := 2592) (m := 6144)).symm.trans mk) (by rw [(keyBytes_bytes _).2.2, length_toList', size_slice (by omega)])
  have k0 : (slice msg 64 32).toList = rhoBytes c.x.key.ρ := by
    rw [← slice_slice (p := 0) (n := 2592) (by omega), toList_slice_zero, k1, (keyBytes_pk _).2]; exact List.take_left' (by simp [rhoBytes, tab])
  have sn : slice inp 0 64 = slice msg 0 64 := Array.toList_inj.1 (by rw [toList_slice_zero, mn, h.2.1])
  have es : (slice inp 68 (rd inp 67)).toList = Moulin.setOf inp.toList := by rw [toList_slice, Moulin.setOf, gd]
  have lt : ∀ x ∈ Moulin.setOf inp.toList, x < 128 := fun x hx => Nat.lt_of_lt_of_le (so.2.1 x hx) f5
  have me : (c.R.S.headD 0).val = rd inp 68 := by
    have := congrArg (·.headD 0) pv
    rw [(op_head (inp := inp) (by omega) (by omega)).1, Par.places] at this
    rw [← this]; cases e : c.R.S with
    | nil => rw [e] at n6; cases n6
    | cons _ _ => rfl
  vc_start
  vc_step 1
  · omega
  vc
  vc_call (j_okq.spec O (slice msg 2656 6144) 2048 z2 (by decide) bM.slice)
  vc_step 1
  · rw [h_j_comok, h_j_set, h_j_okq, h_j_quorum, qq, r10] at hc
    simp only [Sj.band, Sj.bit0] at hc
    exact absurd ⟨⟨by omega, s0⟩, _, h.1, k2 ▸ op_all _⟩ hc
  clear hc h_j_comok h_j_set h_j_okq
  vc
  vc_call (pkof_spec O (k := c.x.key) size_zeros k0 k2 h.1)
  have bk : Bnd pk 256 := Pf.bnd_of_bytes h_j_pkof fun z hz => (keyBytes_bytes c.x.key).1 z (List.mem_append_left _ hz)
  vc_step 6
  · rw [hok, hok_0, h_same, h_same_0, h_j_quorum, qq] at hc
    simp only [Sj.band, Sj.bit0] at hc
    exact absurd ⟨⟨⟨⟨⟨⟨trivial, sn⟩, Array.toList_inj.1 (h_j_pkof.trans k1.symm)⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩ hc
  clear hc hok hok_0 h_same h_same_0
  subst hm hw hkap
  vc_step 1
  vc_call (j_partySlot.spec O _ (slice inp 68 (rd inp 67)) 0 (rd inp 68) size_zeros (Bnd.zeros (by decide)) bi.slice
    ⟨Nat.le_trans size_slice_le (by omega), by omega⟩ (by rw [es, List.range_zero, List.map_nil, List.append_nil]; exact so.1.imp fun h => Nat.ne_of_lt h))
  rw [es, List.range_zero, List.map_nil, List.append_nil] at h_j_partySlot
  obtain ⟨w1, w2, w3, w4, w5⟩ := h_j_partySlot
  rw [if_pos u2, u3] at w5
  vc_step 1
  obtain ⟨v1, v2, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, v3⟩ := h_j_params
  have p3 : Has hd 16 (Moulin.setOf inp.toList) := w3.keep (by rw [v1, w1]) fun k h1 h2 => v3 k (by omega)
  have kap : c.hd.kap = rd inp 65 := by rw [eh, ← gd]; rfl
  have vS : c.hd.S.map (·.val) = Moulin.setOf inp.toList := by rw [eh]; exact toFin_val lt
  have lS : c.hd.S.length = rd inp 67 := by rw [← s4, ← vS, List.length_map]
  have TS := task_spec O c.hd (some c.x.name) (Lang.zeros 6464) hd (slice msg 8800 8) (slice msg 8800 8) (slice inp 0 64) (slice msg 64 8736) 1 rfl v1 v2
    fn.task (by omega) ⟨a5.trans n5.symm, a6.trans kap.symm⟩ (vS ▸ p3) (by rw [eh]; exact md) (by rw [eh]; exact md)
    (size_slice (by omega)) (size_slice (by omega)) (.inr ⟨rfl, _, _, rfl, by rw [sn, mn], fn.ok.2.2.2, mk⟩)
  rw [lS, task_batch fn.ok.2.2.1, show wByte c.hd = rd inp 66 by rw [eh, ← gd]; rfl, fn.ok.2.2.1, show kindByte .batch = 53 from rfl] at TS
  have pr : Params c.R (c.R.S.headD 0) hd := ⟨List.mem_append_left _ n6, v1, v2, ⟨a1.trans ((Pl.kind_iff _).2.2.1.2 fn.ok.2.1).symm, a2.trans me.symm,
    by omega, by omega, by omega, a6.trans kap.symm, by omega, by omega, by rw [a10, w5, idxOf_val, pv, me, u3]⟩, pv ▸ p3⟩
  have zh : ∀ u, 272 ≤ u → rd hd u = 0 := fun u hu => by rw [v3 _ (by omega), w4 _ (by omega), rd_zeros]
  clear qq f7 b5 h_j_quorum h_j_quorum_0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  vc_call TS
  obtain ⟨x1, x2, x3⟩ := h_j_task
  vc_step 1
  vc_call (fun (s : Vec) (x : Nat) => j_put64.spec O s x)
  vc
  exact ⟨_, rfl, op_ledger fn sp zp pr zh h_j_put64 (size_slice (by omega)) (by omega) x3 (size_slice (by omega)) bM.slice mh⟩
omit O in
theorem line_open : ∀ O o, Tied O o → ∀ task file, IsBytes task → IsBytes file → let z : Store := (.replicate (2 ^ 19) 0, [])
    let l := marks O l_open [z.1, z.2, task, file, [], []]
    (∀ c : Lot, c.Reads task file → Out.Did z l [] fun z => Rep o (some (c, {})) z.1) ∧ ((¬ ∃ c : Lot, c.Reads task file) → Out.Did z l [] fun z => Rep o none z.1) := by
  intro O o _ inp file bi bf
  have s : (List.replicate (2 ^ 19) 0 : Bytes).length = 2 ^ 19 ∧ ∀ x ∈ (List.replicate (2 ^ 19) 0 : Bytes), x = 0 :=
    ⟨List.length_replicate, fun _ => List.eq_of_mem_replicate⟩
  generalize (List.replicate (2 ^ 19) 0 : Bytes) = p at s ⊢
  have z : ∀ n, rd p.toArray n = 0 := fun n => Nat.lt_one_iff.1 (Bnd.toArray (by decide) (fun x h => by rw [s.2 x h]; decide) n)
  dsimp only
  refine ⟨fun c h => ?_, fun h => ?_⟩
  · obtain ⟨a, e, h1⟩ := Proc.Gives.marks (ins := [p, [], inp, file, [], []]) rfl
      (open_yes O (pub := p.toArray) (sec := #[]) (priv := #[]) (coins := #[]) s.1 z (Bnd.toArray (by decide) bi) (Bnd.toArray (by decide) bf) h)
    rw [e]; exact bk_did h1
  · rw [Proc.Gives.marks (ins := [p, [], inp, file, [], []]) rfl
      (open_no O (pub := p.toArray) (sec := #[]) (priv := #[]) (coins := #[]) (Bnd.toArray (by decide) bi) (Bnd.toArray (by decide) bf) h)]
    refine bk_did ⟨s.1, fun x m => by rw [s.2 x m]; decide, ?_⟩
    cases p with
    | nil => rfl
    | cons y _ => exact s.2 y List.mem_cons_self
end Threshold.JPf.Ln

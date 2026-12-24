import CoordinatorProg.DisputeCoordRep
/-! The start of a dispute. -/
namespace Threshold.JPf
open E2E hiding Vec Head PartySlot
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Num Threshold.JCode Threshold.Code Classical
variable {inp msg : Vec} {c : Case} {st : Claim}

/-- The length of the ticket, and the claim before it. -/
def coTk (inp : Vec) : Nat := 32 * bit (rd inp 131 = 3)
def coSt (inp : Vec) : Vec := slice inp 0 (inp.size - coTk inp)
theorem co_le : coTk inp ≤ 32 := by have : bit (rd inp 131 = 3) ≤ 1 := bit_le; unfold coTk; omega
theorem co_at {a : Vec} {k : Nat} (h : k < a.size) : a.toList[k]? = some (rd a k) := by
  rw [← getD_toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_toList']; exact h)]; rfl
theorem co_if (h : 229 ≤ inp.size) : (if inp.toList[131]? = some 3 then 32 else 0) = coTk inp := by
  rw [co_at (by omega), coTk]; unfold bit; simp only [Option.some.injEq]; split <;> rfl
theorem co_len (h : ClaimOk st) (m : Small st.ty) : 229 ≤ (encClaim st).length ∧ (encClaim st).length ≤ 300388 := by
  have r : JPf.Reads (encClaim st).toArray st := ⟨h, m, rfl⟩
  have z := r.laid.len
  have c := claim_lens h m
  rw [List.size_toArray] at z
  omega
theorem co_facts (h : 229 ≤ inp.size) (r : JPf.Reads (coSt inp) st) : rd inp 65 = st.i.val ∧ rd inp 66 = st.j.val ∧
    (encClaim st).length = inp.size - coTk inp ∧ inp.toList = encClaim st ++ inp.toList.drop (inp.size - coTk inp) := by
  have l := co_le (inp := inp)
  obtain ⟨a, b, -⟩ := r.facts
  rw [coSt, rd_slice_lt (by omega), Nat.zero_add] at a b
  refine ⟨a, b, by rw [r.2.2, length_toList', coSt, size_slice (by omega)], ?_⟩
  rw [r.2.2, coSt, toList_slice_zero, List.take_append_drop]
theorem co_head (h : c.Reads inp.toList msg.toList) : msg.size = 8813 ∧ (slice msg 0 64).toList = bytesOf c.name ∧ rd msg 8809 = 192 + c.f ∧
    rd msg 8810 = c.N ∧ c.N ≤ 128 ∧ c.i < c.N := by
  obtain ⟨a, b, d, e, f, g, -⟩ := h
  rw [length_toList'] at a
  rw [co_at (by omega)] at d e
  exact ⟨a, toList_slice_zero.trans b, Option.some.inj d, Option.some.inj e, f, g⟩
theorem co_row (h : c.Reads inp.toList msg.toList) (e : c.st = none) : inp.size = 1 ∧ rd inp 0 = c.i ∧ c.tk = [] := by
  have k := h.2.2.2.2.2.2
  rw [e] at k
  exact ⟨size_of_toList k.1, rd_of_toList k.1, k.2⟩
theorem co_claim (h : c.Reads inp.toList msg.toList) (e : c.st = some st) : 229 ≤ inp.size ∧ JPf.Reads (coSt inp) st ∧ st.Form ∧
    st.name = c.name ∧ st.i.val = c.i ∧ st.j.val < c.N ∧ st.j.val ≠ c.i ∧ inp.toList = encClaim st ++ c.tk ∧ c.tk.length = coTk inp := by
  have k := h.2.2.2.2.2.2
  rw [e] at k
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := k
  have l := co_len k1 k2
  have s := size_of_toList k8
  rw [List.length_append] at s
  rw [co_if (by omega)] at k9
  refine ⟨by omega, ⟨k1, k2, ?_⟩, k3, k4, k5, k6, fun z => k7 (Fin.ext (z.trans k5.symm)), k8, k9⟩
  rw [coSt, toList_slice_zero, k8, List.take_left' (by omega)]
theorem hclaim_spec (O : Oracle) {name : Vec} {nm : Y} (bi : Bnd inp 256) (hn : name.toList = bytesOf nm) :
    h_claim.Does O [] [inp, name] fun r _ => r ≤ 192 ∧
      (r ≠ 0 → 229 ≤ inp.size ∧ ∃ st, JPf.Reads (coSt inp) st ∧ st.name = nm ∧ st.Form ∧ rd inp 65 ≠ rd inp 66) ∧
      ∀ st, 229 ≤ inp.size → JPf.Reads (coSt inp) st → st.name = nm → st.Form → rd inp 65 ≠ rd inp 66 → r = st.tau.length := by
  have sn := y_size hn
  have l : bit (rd inp 131 = 3) ≤ 1 := bit_le
  vc_start
  vc_step 1
  vc_split
  · vc_call (claim_spec O (s := slice inp 0 (inp.size - 32 * bit (rd inp 131 = 3))) bi.slice hn)
    obtain ⟨k1, k2⟩ := h_j_claim
    have k3 : m ≤ 192 ∧ (m ≠ 0 → ∃ st, JPf.Reads (coSt inp) st ∧ st.name = nm ∧ st.Form) := by
      by_cases z : m = 0
      · exact ⟨by omega, fun y => absurd z y⟩
      obtain ⟨st, r⟩ := k1 z
      have e := k2 st r
      have := r.facts.2.2.2.1.2
      split at e
      · next y => exact ⟨by omega, fun _ => ⟨st, r, y⟩⟩
      · exact absurd e z
    have s9 := hc
    vc_split
    · vc
      subst_vars
      exact ⟨by omega, fun z => absurd rfl z, fun _ _ _ _ _ z => absurd hc z⟩
    · vc
      exact ⟨k3.1, fun z => ⟨s9, (k3.2 z).imp fun _ y => ⟨y.1, y.2.1, y.2.2, hc⟩⟩, fun st _ r a b _ => by rw [k2 st r, if_pos ⟨a, b⟩]⟩
  · vc
    subst_vars
    exact ⟨by omega, fun z => absurd rfl z, fun _ z => absurd z hc⟩
theorem crep_start {a : Vec} (f : CFix c a) (h1 : rd a 1 = 0) (z : ∀ n, 16 ≤ n → n < 16384 → rd a n = 0) (t : Has a (16451 + word a 8) c.tk) :
    CRep c {} a := by
  have s := f.size
  have k : ∀ x n, 16 ≤ x → x + n ≤ 16384 → Has a x (Out.zeros n) := fun x n u v => has_iff.2 ⟨by simp only [Out.zeros, List.length_replicate]; omega,
    fun k hk => by
      simp only [Out.zeros, List.length_replicate] at hk
      rw [z _ (by omega) (by omega), Out.zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hk]; rfl⟩
  exact ⟨f, ⟨fun l h => by simp at h, ⟨fun h => by simp at h, nofun⟩, fun _ _ => rfl, by decide, List.length_replicate, fun _ => List.length_replicate⟩,
    ⟨h1, z _ (by omega) (by omega), z _ (by omega) (by omega)⟩,
    fun l hl => ⟨z _ (by omega) (by omega), z _ (by omega) (by omega), z _ (by omega) (by omega), z _ (by omega) (by omega), z _ (by omega) (by omega)⟩,
    k 128 64 (by omega) (by omega), k 192 64 (by omega) (by omega), nofun, fun l hl => k _ 32 (by omega) (by omega), fun _ => t⟩
theorem co_base {pub b : Vec} {f n i j : Nat} {nm : Y} (sp : pub.size = 1048576) (zp : ∀ n, rd pub n = 0) (hb : b.toList = bytesOf nm)
    (bb : Bnd b 256) (l : f < 256 ∧ n < 256 ∧ i < 256 ∧ j < 256) {a : Vec}
    (e : a = splice (wr (wr (wr (wr (wr (wr pub 0 1) 2 f) 3 n) 4 i) 5 j) 16384 13) 16385 b) : a.size = 1048576 ∧ Bnd a 256 ∧
    (rd a 0 = 1 ∧ rd a 1 = 0 ∧ rd a 2 = f ∧ rd a 3 = n ∧ rd a 4 = i ∧ rd a 5 = j) ∧ (∀ u, 6 ≤ u → u < 16384 → rd a u = 0) ∧
    Has a 16384 (13 :: bytesOf nm) := by
  have bp : Bnd pub 256 := fun n => by rw [zp]; decide
  have s := y_size hb
  have r : ∀ u, u ≤ 16384 → rd a u = if u = 16384 then 13 else if u = 5 then j else if u = 4 then i else if u = 3 then n else if u = 2 then f
      else if u = 0 then 1 else 0 := fun u hu => by
    rw [e, rd_splice_out (by omega)]
    simp only [rd_wr, size_wr, sp, zp, Nat.reduceLT, and_true]
  have sa : a.size = 1048576 := by rw [e]; simp only [size_splice, size_wr, sp]
  refine ⟨sa, e ▸ ((((((bp.wr (by omega)).wr l.1).wr l.2.1).wr l.2.2.1).wr l.2.2.2).wr (by omega)).splice bb,
    ⟨r 0 (by omega), r 1 (by omega), r 2 (by omega), r 3 (by omega), r 4 (by omega), r 5 (by omega)⟩, fun u h1 h2 => ?_,
    Has.append (x := [13]) |>.2 ⟨has_iff.2 ⟨by simp only [List.length_singleton]; omega, fun k hk => ?_⟩, ?_⟩⟩
  · rw [r u (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · obtain rfl : k = 0 := by simpa using hk
    exact r 16384 (by omega)
  · show Has a 16385 (bytesOf nm)
    rw [← hb, e]; exact Has.splice (by simp only [size_wr]; omega)
theorem open_core (O : Oracle) {pub sec priv coins : Vec} (sp : pub.size = 1048576) (zp : ∀ n, rd pub n = 0) (bI : Bnd inp 256) (bM : Bnd msg 256) :
    h_open.Gives O [pub, sec, inp, msg, priv, coins] fun l => ∃ a : Vec, l = [.commit (a.toList, sec.toList), .reply [] []] ∧
      (∀ c : Case, c.Reads inp.toList msg.toList → CRep c {} a) ∧ ((¬ ∃ c : Case, c.Reads inp.toList msg.toList) → a = pub) := by
  have bp : Bnd pub 256 := fun n => by rw [zp]; decide
  vc_start
  vc_step 1
  · vc
    exact ⟨pub, rfl, fun c h => absurd (co_head h).1 hc, fun _ => rfl⟩
  have sm : msg.size = 8813 := by omega
  obtain ⟨nm, hN⟩ := hear_some (s := msg) (x := 0) (by omega) bM
  replace hN := slice_y hN
  vc_step 1
  vc_call (hclaim_spec O bI hN)
  obtain ⟨m1, m2, m3⟩ := h_h_claim
  have key : ∀ c : Case, c.Reads inp.toList msg.toList → c.name = nm ∧ (m = 0 ↔ c.st = none) ∧ rd inp (if m = 0 then 0 else 65) = c.i ∧
      rd inp (if m = 0 then 0 else 66) = DisputeCoord.aim c c.i ∧ DisputeCoord.aim c c.i < c.N ∧ ∀ st, c.st = some st → m = st.tau.length := fun c h => by
    have en : c.name = nm := E2E.PF.bytesOf_inj ((co_head h).2.1.symm.trans hN)
    cases e : c.st with
    | none =>
      have r := co_row h e
      have z : m = 0 := Classical.byContradiction fun y => by have := (m2 y).1; omega
      simp only [DisputeCoord.aim, e, z, if_true, Option.map_none, Option.getD_none]
      exact ⟨en, trivial, r.2.1, r.2.1, (co_head h).2.2.2.2.2, nofun⟩
    | some st =>
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := co_claim h e
      obtain ⟨b1, b2, -⟩ := co_facts a1 a2
      have z := m3 st a1 a2 (a4.trans en) a3 (by omega)
      have := a2.facts.2.2.2.1.1
      have y : m ≠ 0 := by omega
      simp only [DisputeCoord.aim, e, if_neg y, Option.map_some, Option.getD_some]
      exact ⟨en, iff_of_false y nofun, b1.trans a5, b2, a6, fun _ q => Option.some.inj q ▸ z⟩
  vc_step 1
  · vc
    exact ⟨pub, rfl, fun c h => absurd (co_row h ((key c h).2.1.1 hc.1)).1 hc.2, fun _ => rfl⟩
  have one : m = 0 → inp.size = 1 := by omega
  have lt : (if m = 0 then 0 else 65) < inp.size ∧ (if m = 0 then 0 else 66) < inp.size := by
    by_cases z : m = 0
    · rw [if_pos z, if_pos z]; omega
    · have := (m2 z).1; rw [if_neg z, if_neg z]; omega
  vc_step 4
  vc_step 1
  · vc
    exact ⟨pub, rfl, fun c h => by have := co_head h; have := key c h; omega, fun _ => rfl⟩
  have ok := hc
  have b3 := bM 8809
  vc
  generalize ha : splice _ 16385 _ = a
  obtain ⟨a1, a2, ⟨p0, p1, p2, p3, p4, p5⟩, a4, a5⟩ := co_base sp zp hN bM.slice ⟨by omega, by omega, by omega, by omega⟩ ha.symm
  clear ha
  have hd : ∀ x tk, (⟨nm, rd msg 8809 - 192, n, i, x, tk⟩ : Case).Reads inp.toList msg.toList ↔ _ := fun x tk => by
    unfold Case.Reads
    rw [and_iff_right (length_toList'.trans sm), and_iff_right (toList_slice_zero.symm.trans hN),
      and_iff_right ((co_at (by omega)).trans (congrArg some (by dsimp only; omega))), and_iff_right (by rw [co_at (by omega), hn]),
      and_iff_right (by dsimp only; omega), and_iff_right (by dsimp only; omega)]
  vc_split
  · have w := co_le (inp := inp)
    have m0 := hc
    obtain ⟨s9, st, r, r1, r2, r3⟩ := m2 hc
    have l := co_len r.1 r.2.1
    obtain ⟨e1, e2, e, e4⟩ := co_facts s9 r
    rw [if_neg m0] at hi hj
    have ex : ∃ c : Case, c.Reads inp.toList msg.toList := ⟨_, (hd (some st) _).2 ⟨r.1, r.2.1, r2, r1, by dsimp only; omega, by dsimp only; omega,
      fun z => r3 (by rw [e1, e2, z]), e4, by rw [co_if s9, List.length_drop, length_toList']; omega⟩⟩
    unfold coTk at w e
    vc
    obtain ⟨w1, w2, w3⟩ := h_j_st8
    generalize hb : splice (splice (wr (wr a 6 m) 7 c) 8 pub'_0) 16451 inp = b
    have sb : b.size = 1048576 := by rw [← hb]; simp only [size_splice, size_wr, a1]
    have rb : ∀ u, u < 6 ∨ (16 ≤ u ∧ u < 16451) → rd b u = rd a u := fun u hu => by
      rw [← hb, rd_splice_out (by omega), rd_splice_out (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]
    have r6 : rd b 6 = m ∧ rd b 7 = c := by
      rw [← hb, rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega), rd_wr_ne (by omega),
        rd_wr_same (by omega), rd_wr_same (by rw [size_wr]; omega)]
      exact ⟨rfl, rfl⟩
    have wb : word b 8 = inp.size - c := by
      rw [← w3, word]
      exact le_same fun u hu => by
        rw [getD_toList, getD_toList, ← hb, rd_splice_out (by omega), rd_splice_add (by omega) (by simp only [size_wr]; omega), Nat.zero_add]
    have ib : Has b 16451 inp.toList := hb ▸ Has.splice (by simp only [size_splice, size_wr]; omega)
    have bb : Bnd b 256 := hb ▸ (((a2.wr (by omega)).wr (by omega)).splice w2).splice bI
    refine ⟨b, rfl, fun x h => ?_, fun z => absurd ex z⟩
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key x h
    obtain ⟨-, -, g1, g2, g3, g4⟩ := co_head h
    obtain ⟨su, q⟩ := Option.ne_none_iff_exists'.1 fun z => m0 (k2.2 z)
    obtain ⟨-, c2, c3, -, -, -, c7, c8, c9⟩ := co_claim h q
    have ln := (co_facts s9 c2).2.2.1
    unfold coTk at c9 ln
    rw [if_neg m0] at k3 k4
    rw [c8, Has.append] at ib
    have z : ∀ u, 16 ≤ u → u < 16384 → rd b u = 0 := fun u h1 h2 => (rb u (by omega)).trans (a4 u (by omega) h2)
    have t0 := rb 0 (by omega); have t1 := rb 1 (by omega); have t2 := rb 2 (by omega); have t3 := rb 3 (by omega)
    have t4 := rb 4 (by omega); have t5 := rb 5 (by omega)
    refine crep_start ⟨sb, bb, ⟨g3, by omega, g4, k5⟩, ⟨by omega, by omega, by omega, by omega, by omega, by omega, z _ (by omega) (by omega),
      z _ (by omega) (by omega)⟩, k1 ▸ a5.keep (sb.trans a1.symm) fun u h1 h2 => rb u (by rw [List.length_cons, hear_y] at h2; omega),
      fun y => (nomatch q.symm.trans y), fun s' y => ?_⟩ (by omega) z (by rw [wb, hc, ← ln]; exact ib.2)
    obtain rfl : su = s' := Option.some.inj (q.symm.trans y)
    exact ⟨⟨c2.1, c2.2.1, c3, c7⟩, r6.1.trans (k6 _ q), by omega, ib.1, by omega⟩
  · vc
    have m0 : m = 0 := by omega
    rw [if_pos m0] at hi hj
    refine ⟨a, rfl, fun c h => ?_, fun z => absurd ⟨_, (hd none []).2 ⟨toList_of_rd (one m0) fun u hu => ?_, rfl⟩⟩ z⟩
    · obtain ⟨k1, k2, k3, k4, k5, -⟩ := key c h
      obtain ⟨-, -, g1, g2, g3, g4⟩ := co_head h
      have e := k2.1 m0
      have t := (co_row h e).2.2
      have w : word a 8 = 0 := by
        rw [word, le_eight, le_four, le_four]
        simp only [a4 8, a4 9, a4 10, a4 11, a4 12, a4 13, a4 14, a4 15, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceLT, Nat.zero_mul]
      rw [if_pos m0] at k3 k4
      refine crep_start ⟨a1, a2, ⟨g3, by omega, g4, k5⟩, ⟨p0, by omega, by omega, by omega, by omega, t ▸ a4 7 (by omega) (by omega),
        a4 _ (by omega) (by omega), a4 _ (by omega) (by omega)⟩, k1 ▸ a5, fun _ => ⟨a4 6 (by omega) (by omega), w, t⟩, fun st q => nomatch e.symm.trans q⟩
        p1 (fun u h1 h2 => a4 u (by omega) h2) (by rw [t]; exact has_iff.2 ⟨by rw [w, a1]; decide, nofun⟩)
    · obtain rfl : u = 0 := by omega
      exact hi.symm
theorem disputeCoord_open (O : Oracle) (inp file : Bytes) (bi : IsBytes inp) (bf : IsBytes file) :
    let z : Store := (.replicate (2 ^ 20) 0, []); let l := marks O h_open [z.1, z.2, inp, file, [], []]
    (∀ c : Case, c.Reads inp file → Out.Did z l [] (RepC (some (c, {})))) ∧ ((¬ ∃ c : Case, c.Reads inp file) → Out.Did z l [] (RepC none)) := by
  have s : (List.replicate (2 ^ 20) 0 : Bytes).length = 2 ^ 20 ∧ ∀ x ∈ (List.replicate (2 ^ 20) 0 : Bytes), x = 0 :=
    ⟨List.length_replicate, fun _ => List.eq_of_mem_replicate⟩
  generalize (List.replicate (2 ^ 20) 0 : Bytes) = p at s ⊢
  have z : ∀ n, rd p.toArray n = 0 := fun n => Nat.lt_one_iff.1 (Bnd.toArray (by decide) (fun x h => by rw [s.2 x h]; decide) n)
  obtain ⟨a, e, h1, h2⟩ := Proc.Gives.marks (ins := [p, [], inp, file, [], []]) rfl
    (open_core O (pub := p.toArray) (sec := #[]) (priv := #[]) (coins := #[]) s.1 z (Bnd.toArray (by decide) bi) (Bnd.toArray (by decide) bf))
  dsimp only
  rw [e]
  refine ⟨fun c h => did_of [] (h1 c h), fun h => did_of [] ?_⟩
  rw [h2 h]
  refine ⟨s.1, fun x m => by rw [s.2 x m]; decide, ?_⟩
  cases p with
  | nil => rfl
  | cons y _ => exact s.2 y List.mem_cons_self
end Threshold.JPf

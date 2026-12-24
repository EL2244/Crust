import CoordinatorProg.LineKit
/-! The task and the stored share in bytes. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable {o : Ops} {c : Lot} {i : Place}
variable {inp msg : Vec}
open Bat

theorem op_all (a : Vec) : Has a 0 a.toList := ⟨by simp, by rw [cut, List.drop_zero, List.take_length]⟩
set_option maxRecDepth 100000 in
theorem op_parts (h : c.Reads inp.toList msg.toList) : msg.size = 8813 ∧ (slice msg 0 64).toList = bytesOf c.x.name ∧
    (slice msg 64 8736).toList = keyBytes c.x.key ∧ (slice msg 8800 8).toList = Moulin.le 8 c.d.val ∧
    (slice msg 64 8748).toList = keyBytes c.x.key ++ head c.W c.d ∧ (rd msg (8800 + 8) = (c.W c.d).T ∧ rd msg (8800 + 9) = 192 + (c.W c.d).f ∧
    rd msg (8800 + 10) = (c.W c.d).N ∧ rd msg (8800 + 11) = (c.W c.d).b) ∧
    BatchIs (c.W c.d) ((setOf inp.toList).headD 0) inp.toList ∧ c.hd = batchHead c.d c.x inp.toList := by
  obtain ⟨h1, -, ⟨b, e⟩, t⟩ := h
  have kl := (keyBytes_bytes c.x.key).2.1 h1
  have em : msg.toList = bytesOf c.x.name ++ ((keyBytes c.x.key ++ head c.W c.d) ++ [b]) := by rw [e, keyBytes]; simp only [List.append_assoc]
  have all := op_all msg
  rw [em, Has.append, Has.append, bk_y] at all
  obtain ⟨m0, m1, -⟩ := all
  have m2 := m1
  rw [Has.append, head_eq, Has.append, kl, length_le] at m2
  obtain ⟨m2, m3, m4⟩ := m2
  have a0 := m0.slice; have a1 := m1.slice; have a2 := m2.slice; have a3 := m3.slice
  rw [bk_y] at a0
  rw [List.length_append, kl, length_head] at a1
  rw [kl] at a2
  rw [length_le] at a3
  rw [taskOf_batch] at t
  split at t
  · next z =>
    refine ⟨?_, a0, a2, a3, a1, ⟨m4.get (k := 0) (by simp), m4.get (k := 1) (by simp), m4.get (k := 2) (by simp), m4.get (k := 3) (by simp)⟩, z,
      (congrArg (·.1) (Option.some.inj t)).symm⟩
    rw [← length_toList', em]; simp only [List.length_append, bk_y, kl, length_head]; rfl
  · cases t
theorem op_fine {l f : Bytes} (bl : IsBytes l) (h : c.Reads l f) : Fine c ∧ c.R.places.map (·.val) = setOf l ∧ c.R.f = (c.W c.d).f ∧
    c.R.f' = (c.W c.d).f ∧ c.R.S.length = l.getD 66 0 ∧ c.R.N.length = l.getD 67 0 - c.R.S.length := by
  obtain ⟨-, -, -, -, -, -, b, e⟩ := op_parts (inp := l.toArray) (msg := f.toArray) h
  have lt := b.1.2.1 _ b.2.1
  have n := (fit_nums (c.fit c.d)).2.2.2.2.1
  let i : Fin 128 := ⟨(setOf l).headD 0, Nat.lt_of_lt_of_le lt n⟩
  let y : File := { c.x with share := zeroKey, pk := fun _ => List.replicate 64 0 }
  obtain ⟨ad, q⟩ := batch_opening c.fit (d := c.d) (i := i) (y := y) (P := { mock c (oldId i) with p := (c.d.val, i), name := some y.name, share := y.share })
    bl lt ⟨h.1, ⟨List.length_replicate, List.length_replicate⟩, fun _ _ _ => ⟨List.length_replicate, fun x m => by rw [List.eq_of_mem_replicate m]; decide⟩⟩
    b rfl e rfl rfl fun _ => rfl
  have k : c.hd.kind = .batch := by rw [e]; rfl
  exact ⟨⟨⟨ad.ok, ⟨k, (ad.ok.K_ok k).2⟩, k, by rw [e]; rfl⟩, ad.task, ad.sorted⟩, q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1⟩
theorem op_rho {s : Vec} (b : Bnd s 256) (n : s.size = 32) : ∃ ρ : Rho, s.toList = rhoBytes ρ := by
  have bb : ∀ z ∈ s.toList, z < 256 := fun _ hz => b.mem hz
  have a1 := Sb.num_lt bb
  have a2 := Sb.le_num bb
  rw [length_toList', n] at a1 a2
  exact ⟨⟨_, Nat.lt_of_lt_of_eq a1 (by decide)⟩, a2.symm⟩
/-- The committee in the head of the stored share. -/
def opCom (msg : Vec) : Moulin.Com := ⟨rd msg (8800 + 8), rd msg (8800 + 9) % 64, rd msg (8800 + 10), rd msg (8800 + 11), []⟩
theorem op_reads (bm : Bnd msg 256) (sm : msg.size = 8813) (g : (opCom msg).Fit) (hf : 192 ≤ rd msg (8800 + 9)) {k : Key} (kl : k.t.length = 2048)
    (k1 : (slice msg 64 2592).toList = k.pk) (k2 : (slice msg 2656 6144).toList = encQ k.t) (nm : slice inp 0 64 = slice msg 0 64)
    (b : BatchIs (opCom msg) ((setOf inp.toList).headD 0) inp.toList) : ∃ c : Lot, c.Reads inp.toList msg.toList := by
  obtain ⟨y, hy⟩ := hear_some (s := msg) (x := 0) (by omega) bm
  have ey := hy.slice
  rw [bk_y] at ey
  have bb : ∀ z ∈ (slice msg 8800 8).toList, z < 256 := fun _ hz => bm.slice.mem hz
  have a1 := Sb.num_lt bb
  have a2 := Sb.le_num bb
  rw [length_toList', size_slice (by omega)] at a1 a2
  obtain ⟨d, ed⟩ : ∃ d : Num, d.val = num (slice msg 8800 8).toList := by
    generalize num _ = v at a1; exact ⟨⟨v, Nat.lt_of_lt_of_eq a1 (by decide)⟩, rfl⟩
  let x : File := ⟨y, k, .nil, fun _ => []⟩
  refine ⟨⟨fun _ => opCom msg, fun _ => g, d, x, batchHead d x inp.toList⟩, kl, by rw [← toList_slice_zero, nm, ey], ⟨rd msg 8812, ?_⟩, ?_⟩
  · have := bm (8800 + 9)
    have e : (slice msg 8808 5).toList = [(opCom msg).T, 192 + (opCom msg).f, (opCom msg).N, (opCom msg).b, rd msg 8812] := by
      rw [toList_slice_map (by omega), show 192 + (opCom msg).f = rd msg (8800 + 9) by show 192 + _ % 64 = _; omega]; rfl
    dsimp only [x]
    rw [head_eq, ed, a2, ← ey, ← k1, ← k2, List.append_assoc, List.append_assoc (slice msg 8800 8).toList]
    simp only [List.cons_append, List.nil_append]
    rw [← e, ← toList_slice_add (o := 0) (n := 64), ← toList_slice_add (o := 0) (n := 2656), ← toList_slice_add (o := 8800) (n := 8),
      ← toList_slice_add (o := 0) (n := 8800), slice_all sm]
  · rw [taskOf_batch]; exact if_pos b
theorem op_zero {a : Vec} {x : Nat} (s : x + 64 ≤ a.size) (z : ∀ u, x ≤ u → u < x + 64 → rd a u = 0) : Has a x (bytesOf fun _ : Fin 64 => (0 : Fin 256)) :=
  has_iff.2 ⟨by rw [bk_y]; exact s, fun k hk => by
    rw [bk_y] at hk
    rw [z _ (by omega) (by omega)]; rw [bytesOf, List.getD_eq_getElem?_getD, List.getElem?_map]; cases (List.finRange 64)[k]? <;> rfl⟩
theorem op_ledger {pub hd w tk kt : Vec} {l : Nat} (fn : Fine c) (sp : pub.size = 2 ^ 19) (zp : ∀ n, rd pub n = 0) (pr : Params c.R (c.R.S.headD 0) hd)
    (zh : ∀ u, 272 ≤ u → rd hd u = 0) (hw : w.toList = Moulin.le 8 l) (sl : tk.size = l) (hl : l ≤ 6464) (x3 : tk.toList = encTask c.hd (some c.x.name))
    (sk : kt.size = 8748) (bk : Bnd kt 256) (mh : kt.toList = keyBytes c.x.key ++ head c.W c.d) :
    BRep c {} (wr (splice (splice (splice (splice pub 64 hd) 1024 w) 1032 tk) 7552 kt) 0 1) := by
  have bp : Bnd pub 256 := fun n => by rw [zp]; decide
  have n1 := fn.nums.1
  have v1 := pr.size
  have ll : (encTask c.hd (some c.x.name)).length = l := by rw [← x3, length_toList', sl]
  have sw : w.size = 8 := (size_of_toList hw).trans (length_le _ _)
  have bA := (bp.splice (o := 64) pr.bnd).splice (o := 1024) (Pf.bnd_of_bytes hw (le_bytes 8 _))
  have wA : word (splice (splice pub 64 hd) 1024 w) 1024 = l := word_put8 hw (by omega) (by rw [size_splice]; omega)
  generalize hA : splice (splice pub 64 hd) 1024 w = A at bA wA ⊢
  have sA : A.size = 2 ^ 19 := by rw [← hA]; simp only [size_splice, sp]
  have bZ := ((bA.splice (o := 1032) (Pf.bnd_of_bytes x3 (encTask_bytes fn.task _))).splice (o := 7552) bk).wr (i := 0) (v := 1) (by decide)
  generalize hZ : wr (splice (splice A 1032 tk) 7552 kt) 0 1 = Z at bZ ⊢
  have sZ : Z.size = 2 ^ 19 := by rw [← hZ]; simp only [size_splice, size_wr, sA]
  have kA : ∀ u, (1 ≤ u ∧ u < 1032) ∨ 16300 ≤ u → rd Z u = rd A u := fun u hu => by
    rw [← hZ, rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_out (by omega)]
  have z0 : ∀ u, u = 1 ∨ 16300 ≤ u → rd Z u = 0 := fun u hu => by rw [kA u (by omega), ← hA, rd_splice_out (by omega), rd_splice_out (by omega), zp]
  have kh : ∀ u, u < 608 → rd Z (64 + u) = rd hd u := fun u hu => by rw [kA _ (by omega), ← hA, rd_splice_out (by omega), rd_splice_add (by omega) (by omega)]
  have z1 : ∀ u, 336 ≤ u → u < 672 → rd Z u = 0 := fun u a b => by rw [show u = 64 + (u - 64) by omega, kh _ (by omega), zh _ (by omega)]
  have wl : word Z 1024 = l := (bk_word fun u hu => kA _ (by omega)).trans wA
  refine ⟨fn, ⟨sZ, bZ⟩, ⟨by rw [← hZ]; exact rd_wr_same (by simp only [size_splice]; omega), by decide, by decide, z0 1 (by omega)⟩,
    ⟨by rw [slice_eq (by omega) v1 kh]; exact pr, ?_, op_zero (by omega) fun u a b => z1 u (by omega) (by omega)⟩,
    ⟨?_, wl.trans ll.symm, by omega⟩, ?_, fun k hk => op_zero (by omega) fun u a b => z0 u (by omega), fun k hk => op_zero (by omega) fun u a b => z0 u (by omega),
    Wd.zeros (s := 4) (fun u a b => z0 u (by omega)) (by omega), nofun⟩
  · rw [word, le_eight, le_four, le_four]
    simp only [z1, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceLT, Nat.zero_mul]
  · rw [← x3, ← hZ]
    exact (Has.splice (a := A) (by omega)).keep (by simp only [size_wr, size_splice]) fun u a b => by
      rw [length_toList'] at b; rw [rd_wr_ne (by omega), rd_splice_out (by omega)]
  · rw [← mh, ← hZ]
    exact (Has.splice (by rw [size_splice]; omega)).keep size_wr fun u a b => rd_wr_ne (by omega)
end Threshold.JPf.Ln

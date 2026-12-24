import CoordinatorProg.LineY
/-! The entry l_same. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {op : Ops} {c : Lot} {B : Ledger} {Y : Rerun}

theorem same_hash {a b : Vec} {t : Bytes} (h : a.toList = stream O .shake256 t 64) : a = b ↔ Gives O (hash .shake256 t 64) b.toList :=
  ⟨fun e => e ▸ h ▸ hash_gives O _ t 64, fun g => Array.toList_inj.1 (h.trans ((hash_gives O _ t 64).unique g))⟩
attribute [local irreducible] Rerun.text in
theorem same_some (T : Tied O op) (z : Store) (pub sec inp msg priv e : Vec) (r : YRep op c B Y pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256)
    (sh : priv.size = 64) (bh : Bnd priv 256) : l_same.Gives O [pub, sec, inp, msg, priv, e] fun l => Out.Did z l
      [bit (∃ t, Y.sealedBy op c B inp.toList msg.toList = some t ∧ ¬ Gives O (hash .shake256 t 64) priv.toList)] (Run op (some (c, B, Y))) := by
  obtain ⟨z1, z2, bp, bs⟩ := r.size
  obtain ⟨r0, r1⟩ := r.round
  obtain ⟨t1, t2, t3⟩ := r.text
  have mx := y_mx r.fine
  have e1 := r.hdr.out
  have e2 := r.hdr.eng
  have l48 : 64 ≤ (Y.text op c B).length := by unfold Rerun.text; exact y_len _ _
  have eme : rd pub 66 = Y.i.val := by have := r.hdr.par.2.1; rwa [rd_slice_lt (by omega)] at this
  have eth := r.ths (Y.tr.length + 2) (by omega)
  rw [y_word (by omega), size_pxOf z1] at e1
  rw [y_word (x := 288) (by omega), size_sxOf z2] at e2
  rw [has_sxOf z2] at t1
  dsimp only [Nat.reduceAdd] at e1 e2
  have nil : Y.tr = [] ↔ Y.tr.length = 0 := List.length_eq_zero_iff.symm
  unfold Rerun.sealedBy
  dsimp only
  generalize Y.text op c B = tx at *
  vc_start
  have nm : msg.toList = [] ↔ msg.size = 0 := by rw [← length_toList', List.length_eq_zero_iff]
  vc_step 2
  · vc
    rw [if_pos (nm.2 (by omega)), bit_neg (by simp)]
    exact y_did r
  rw [if_neg fun y => hc (.inl (.inr (nm.1 y)))]
  vc_step 1
  vc_call (y_load O (by omega) bp)
  obtain rfl : l = tx.length := by omega
  vc_call (y_load O (by omega) bp)
  vc_step 1
  vc_call (y_load O (by omega) bp)
  vc_step 1
  obtain rfl : x = 75048 + word pub 352 := by omega
  obtain rfl : o = 104704 + word pub 336 := by omega
  vc_step 1
  · vc
    have d : (slice sec (75048 + word pub 352 + 64) (tx.length - 64)).toList = tx.drop 64 := by
      rw [← t1.2, cut, toList_slice, List.drop_take, List.drop_drop]; simp only [List.length_take, List.length_drop, length_toList']; congr 1; omega
    rw [d] at xof_h
    rw [if_pos (nil.2 (by omega)), y_one, h_same, y_not]
    simp only [Option.some.injEq, exists_eq_left', ← same_hash O xof_h]
    exact y_did r
  rw [if_neg fun y => hc (by have := nil.1 y; omega)]
  have ls : (strip op inp.toList (B.ths (Y.tr.length + 2)) Y.i false tx).length = tx.length := y_strip ..
  vc_step 2
  · vc
    rw [if_neg fun y => by have := congrArg List.length y.2; rw [List.length_take, ls, length_toList' (a := msg)] at this; have := y.1; rw [length_toList'] at this; omega]
    rw [bit_neg (by simp)]
    exact y_did r
  vc_step 4
  have si : inp.size = 64 := by omega
  have sm : msg.size = 64 := by omega
  have st : (slice sec (75048 + word pub 352) tx.length).size = tx.length := size_slice (by omega)
  have S := j_cover.spec O T (B.ths (Y.tr.length + 2)) Y.i (some false) tx (slice sec (75048 + word pub 352) tx.length) inp (slice pub (1024 + 64 * n) 64) 0
    ⟨si, bi⟩ (Keyed.y64 (by rw [show n = Y.tr.length + 2 by omega]; exact eth)) ⟨Has.of_slice (n := tx.length) (by rw [slice_all st, t1.slice]) (by omega), by omega⟩ bs.slice (by omega)
  rw [← show _ = Y.i.val from hme.trans eme, show wtByte (some false) = 0 from rfl] at S
  vc_call S
  obtain ⟨c1, c2, c3, -⟩ := h_j_cover
  have c4 : pub'.toList = strip op inp.toList (B.ths (Y.tr.length + 2)) Y.i false tx := Fm.has_all c3 (by rw [c1, st]; exact ls.symm)
  rw [← c4]
  vc
  have k := r.keep (p := splice (splice pub (104704 + word pub 336) (slice sec (75048 + word pub 352) tx.length)) (104704 + word pub 336) pub')
    (by rw [size_splice, size_splice]) ((bp.splice bs.slice).splice c2) fun k hk => by rw [rd_splice_out (by omega), rd_splice_out (by omega)]
  rw [y_one, h_same, h_same_0, y_not, Fm.bit_and, bit_congr (q := ∃ t, (if inp.toList.length = 64 ∧ pub'.toList.take 64 = msg.toList then some pub'.toList else none) = some t ∧
    ¬ Gives O (hash .shake256 t 64) priv.toList) (by
      rw [same_hash O xof_h, ← Array.toList_inj, toList_slice_zero, length_toList', si]
      by_cases q : pub'.toList.take 64 = msg.toList <;> simp [q])]
  exact y_did k
theorem line_same : ∀ O o, Tied O o → ∀ x (z : Store) s hd h, Run o x z → IsBytes s → IsBytes hd → Octs 64 h → Out.Did z (marks O l_same [z.1, z.2, s, hd, h, []])
    [bit (∃ y t, x = some y ∧ y.2.2.sealedBy o y.1 y.2.1 s hd = some t ∧ ¬ Gives O (hash .shake256 t 64) h)] (Run o x) := by
  intro O o T x z s hd h r bs bd bh
  refine y_marks rfl ?_
  cases x with
  | none =>
    have := y_zero r
    rw [bit_neg (by simp)]
    vc_start
    vc_step 2
    · vc; exact y_did r
    · omega
  | some x =>
    simp only [Option.some.injEq, exists_and_left, exists_eq_left']
    exact same_some O T z z.1.toArray z.2.toArray s.toArray hd.toArray h.toArray #[] r (Bnd.toArray (by decide) bs) (Bnd.toArray (by decide) bd) bh.1
      (Bnd.toArray (by decide) bh.2)
end Threshold.JPf.Ln

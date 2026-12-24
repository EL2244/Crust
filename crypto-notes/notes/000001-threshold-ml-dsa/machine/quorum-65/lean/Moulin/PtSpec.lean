import Moulin.PtFew
import Moulin.PtBytes
import Model.PG.CSim
import Moulin.Parted
/-! Where the parts stand in a third message. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {o : Ops} {U : Setup} {P : SP}

attribute [local irreducible] partOf keyO encRespProg partProg zShare keyOf evalH in
theorem third (H : Bytes → Y) (G : PartySlot) (z key : Sec) (I : List Nat) (L : List (Nat × FP)) (cs : List (Sig.NP Int)) {m a j lk : Nat}
    (len : ∀ j, (partOf G z I L j).length = m) (h2 : 2 ≤ m) (ha : a = lenP m) (hn : 0 < (nonces I).length) (hc : cs.length ≤ 2 * (nonces I).length)
    (hj : j = 1 ∨ j = 2) {out : Bytes}
    (e : out = encP (partOf G z I L 0) ++ ((shuts G I L cs).map fun y => sent lk y (evalH H (shut z key I y))).flatten)
    (ln : (j + 1) * (a + 192) + 3840 * ((List.range 6).filter lk.testBit).length ≤ out.length + 64) : j < (nonces I).length ∧ ∃ v u, (partOf G z I L j).take 1 = [v] ∧
      ∀ y y' : Y, let k := H (partPt j (keyO z (phNo I) (j - 1) 0) 0); let k' := H (partPt j (keyO z (phNo I) (j - 1) 0) 1)
        let t := List.zipWith (· ^^^ ·) (out.drop (j * (a + 64) - 64)) (flatY [y, y'])
        (t.take 64 = .replicate 64 0 → (bytesOf y).take 64 = (bytesOf k).take 64) ∧ (y = k → y' = k' → (t.drop 64).take 9 = encP [v, u]) := by
  have l0 : (encP (partOf G z I L 0)).length = a := by rw [length_encP, len, ha]
  rw [shuts, List.map_append, List.flatten_append] at e
  generalize hA : (tab ((nonces I).length - 1) fun j => Shut.part G L (j + 1)).map (fun y => sent lk y (evalH H (shut z key I y))) = A at e
  generalize hB : (cs.zipIdx.map fun x => Shut.encResp x.2 x.1).map (fun y => sent lk y (evalH H (shut z key I y))) = B at e
  have a0 : A.length = (nonces I).length - 1 := by rw [← hA, List.length_map, tab, List.length_map, List.length_range]
  have a1 : ∀ i, i < (nonces I).length - 1 → A[i]? = some (evalH H (partProg (i + 1) (keyO z (phNo I) i 0) (partOf G z I L (i + 1)))) :=
    fun i h => by rw [← hA, tab, List.getElem?_map, List.getElem?_map, List.getElem?_range h]; rfl
  have a2 : ∀ b ∈ A, b.length = a + 64 := fun b q => by
    obtain ⟨i, h⟩ := List.getElem?_of_mem q
    have lt := (List.getElem?_eq_some_iff.1 h).1
    rw [a1 i (a0 ▸ lt)] at h
    rw [← Option.some.inj h, (part_form ..).1, len, ha]
  have b1 := encResps_le lk.testBit (fun x : Sig.NP Int × Nat => sent lk (.encResp x.2 x.1) (evalH H (shut z key I (.encResp x.2 x.1)))) (fun x => by
    rw [sent, shut]
    split
    · exact encResp_le _ _ _ (by rw [zShare, tab, List.length_map, List.length_range])
    · exact List.length_take_le ..) cs 0
  rw [List.map_map, Function.comp_def] at hB
  rw [hB, ← List.range_eq_range'] at b1
  have a3 := flat_le A fun b q => Nat.le_of_eq (a2 b q)
  have lt : j < (nonces I).length := Nat.lt_of_not_le fun c => by
    rw [e, List.length_append, List.length_append, l0] at ln
    have := ((List.range_sublist.2 (show cs.length ≤ 6 by omega)).filter lk.testBit).length_le
    have : A.length = 0 ∨ A.length = 1 := by omega
    rcases this with q | q <;> rw [q] at a3 a0 <;> rcases hj with rfl | rfl <;> omega
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨r, d⟩ := flat_drop B.flatten A i a2 (a1 i (by omega))
  have o : (i + 1) * (a + 64) - 64 = a + (a + 64) * i := by rw [Nat.succ_mul, Nat.mul_comm]; omega
  rw [e, o, ← List.drop_drop, List.drop_left' l0, d, Nat.add_sub_cancel]
  have q := len (i + 1)
  generalize partOf G z I L (i + 1) = w at q ⊢
  match w, q with
  | v :: u :: l, _ => exact ⟨lt, v, u, rfl, fun y y' => part_opens H _ _ v u l r y y'⟩
  | [], q | [_], q => simp only [List.length_cons, List.length_nil] at q; omega
theorem part_len (hI : SInv U P) (kb : P.hd.kind = .batch) {cs} (c : P.cs = some cs) (z : Sec) (I L j) :
    (partOf ((U.par P.hd).partySlot P.i) z I L j).length = 1 + 10 * (3 * (U.par P.hd).S.length - 3 * (U.par P.hd).f - 2) ∧
      2 ≤ 1 + 10 * (3 * (U.par P.hd).S.length - 3 * (U.par P.hd).f - 2) := by
  have m : P.i ∈ (U.par P.hd).S := not_not.1 fun n => (hI.post cs c).1.2 ⟨⟨kb, (hI.ok.K_ok kb).2⟩, n⟩
  have ln := length_filter_ne (hI.ok.S_sorted.imp fun z => Fin.ne_of_lt z) m
  have := hI.ok.S_len; have := hI.ok.f_pos
  have e : ((U.par P.hd).partySlot P.i).peers = mates U P.hd P.i := List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl
  rw [partOf, PG.partAt_len, e, mates, show ((U.par P.hd).partySlot P.i).f = (U.par P.hd).f from rfl]
  omega
attribute [local irreducible] Plan.read valsRead mates phasePlan partOf evalH picksOf Counted Spec.tagsFor shuts valV keyO Par.opens in
theorem part_says (hI : SInv U P) (hF : FewPicks P) {inp : Bytes} {p j a : Nat} (h2 : inp.take 2 = [p, 2]) (hj : j = 1 ∨ j = 2) {r : Res}
    (e : call o U P .phase inp [] = r) (ha : P.hd.kind = .batch → a = lenP (1 + 10 * (3 * (U.par P.hd).S.length - 3 * (U.par P.hd).f - 2)))
    (ln : (j + 1) * (a + 192) + 3840 * wholes inp ≤ (outOf r.1).length + 64) (h : Nat) : ¬ Stuck P ∧ P.hd.kind = .batch ∧ P.rid.isSome ∧ r.1.ent.p ≠ [] ∧
      ∃ c ψ cs v u, (cmds U (face P) (0, 0) h .phase inp []).head?.bind asReply = some c ∧ r.2.1.phases[c.2.1]? = some ψ ∧ phNo ψ.I = p ∧ ψ.r = 3 ∧
        r.2.1.cs = some cs ∧ j < (nonces ψ.I).length ∧
        (partOf ((U.par P.hd).partySlot P.i) r.2.1.out ψ.I ((U.par P.hd).opens cs ψ.I c.2.2.1.x.com.ents) j).take 1 = [v] ∧
        ∀ y y' : Y, let k := o.H (partPt j (keyO r.2.1.out p (j - 1) 0) 0); let k' := o.H (partPt j (keyO r.2.1.out p (j - 1) 0) 1)
          let t := List.zipWith (· ^^^ ·) ((outOf r.1).drop (j * (a + 64) - 64)) (flatY [y, y'])
          (t.take 64 = .replicate 64 0 → (bytesOf y).take 64 = (bytesOf k).take 64) ∧ (y = k → y' = k' → (t.drop 64).take 9 = encP [v, u]) := by
  have no : Spec.still P ≠ r := fun z => by
    rw [← z, show outOf (Spec.still P).1 = [] from rfl, List.length_nil] at ln
    rcases hj with rfl | rfl <;> omega
  have hS : ¬ Stuck P := fun z => no ((stuck_call hI z ..).symm.trans e)
  have d := (alive hS).1
  obtain ⟨z, rfl⟩ : ∃ z, inp = p :: 2 :: z := ⟨inp.drop 2, by rw [← List.take_append_drop 2 inp, h2]; rfl⟩
  unfold call at e
  unfold cmds
  dsimp only [List.headD_cons] at e ⊢
  rw [if_neg (by rw [d]; nofun)] at e
  rw [phaseAt_face]
  cases f : phaseAt P p with
  | none => rw [f] at e; revert e; cases P.rid <;> cases P.cs <;> cases P.hd.kh <;> exact fun e => absurd e no
  | some x =>
    obtain ⟨rid, cs, k, r1, c, kh, g, -⟩ := in_phase (h := h) hI d f
    have kb : P.hd.kind = .batch := not_not.1 fun n => by rw [(hI.idle fun ⟨_, _, y, _⟩ => n y).2] at g; cases g
    have ep : phNo x.1.I = p := by
      unfold phaseAt at f
      have y := List.find?_some f
      exact (of_decide_eq_true y).1
    have mx := List.mem_of_getElem? g
    simp only [r1, c, kh, f] at e
    simp only [Option.map_some]
    rw [cmds_face]
    change steps o U P rid cs k x.1 x.2 2 z = r at e
    change _ ∧ _ ∧ _ ∧ _ ∧ ∃ c ψ cs v u, (stepCmds U P h x.1 x.2 2 z).head?.bind asReply = some c ∧ _
    unfold steps at e
    unfold stepCmds
    dsimp only at e ⊢
    rw [if_neg (by omega), if_neg (by omega)] at e ⊢
    by_cases c4 : 2 ≠ x.1.r ∨ 2 = 2 ∧ 4 ^ (nonces x.1.I).length ≤ z.headD 255
    · rw [if_pos c4] at e; exact absurd e no
    rw [if_neg c4] at e ⊢
    have ea : x.1.r = 2 := (not_not.1 fun n => c4 (.inl n)).symm
    have ez : (p :: 2 :: z).getD 2 0 = z.headD 255 := by
      cases z with
      | cons _ _ => rfl
      | nil =>
        have n : (nonces x.1.I).length ≤ 3 := by have := (hI.spent _ mx).1.2.2.1; rw [nonces, List.length_map, List.length_dropLast]; omega
        exact absurd (.inr ⟨rfl, Nat.le_trans (Nat.pow_le_pow_right (by decide) n) (by decide)⟩) c4
    rw [wholes, ez] at ln
    cases y : (phasePlan U P x.1).read (z.drop (2 - 1)) with
    | none => rw [y] at e; exact absurd e no
    | some v =>
      rw [y] at e
      unfold Spec.online at e
      dsimp only at e
      rw [if_neg (by omega), if_pos ea] at e
      split at e
      · exact absurd e no
      subst e
      subst ep
      obtain ⟨s1, a1, u, s2, s3⟩ := third o.H _ P.out P.share.sec x.1.I ((U.par P.hd).opens cs x.1.I v.1.x.com.ents) x.1.picks
        (fun j => (part_len hI kb c ..).1) (part_len hI kb c P.out [] [] 0).2 (ha kb) (nonces_pos (hI.spent _ mx).1) (hF d _ mx) hj
        (out_ent (form_row ..).1 [] _) ln
      exact ⟨hS, kb, by rw [r1]; rfl, row_ne o.E _ P.share.sec _ _ _, _, _, cs, a1, u, rfl, List.getElem?_set_self (st_lt_of_get g), rfl, rfl, c, s1, s2, s3⟩
end Threshold.Moulin

import Honest.FRowA
import Honest.BRead
/-! The coordinator cuts and opens the strings of message 3. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {hd : E2E.Head} {k : Key} {x : Nat → Int} {d : BatchDraw} {a : Sec} {rs : RS} {wh : List Fq}
  {P : Place → SP} {q : Req} {L : List (Sig.NP Int)}

theorem rb_pack : ∀ l : List FP, packP l = encP l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by rw [packP, encP, rb_pack l]; rfl
theorem rb_vals {n : Nat} {z : List FP} (h : z.length = n) : valsRead n (encP z) = some z := by
  have ex : ∃ y : List FP, y.length = n ∧ encP y = encP z := ⟨z, h, rfl⟩
  unfold valsRead
  rw [dif_pos ex, encP_inj' ((choose_spec ex).1.trans h.symm) (choose_spec ex).2]
/-- A part under its stream: the length, and the opening. -/
theorem rb_part (H : Bytes → Y) (j : Nat) (κ v : List FP) : (evalH H (partProg j κ v)).length = 64 + lenP v.length ∧
    (xorB (evalH H (partProg j κ v)) ((tab ((64 + lenP v.length + 63) / 64) fun c => H (partPt j κ c)).flatMap bytesOf)).drop 64 = encP v := by
  have l : (List.replicate 64 0 ++ packP v).length = 64 + lenP v.length := by
    rw [List.length_append, List.length_replicate, rb_pack, length_encP]
  have e : evalH H (partProg j κ v) = xorB (List.replicate 64 0 ++ packP v)
      ((tab ((64 + lenP v.length + 63) / 64) fun c => H (partPt j κ c)).flatMap bytesOf) := by
    unfold partProg
    dsimp only
    rw [Skel.Prog.map, lb_bind H (lb_all H _).1, (lb_all H _).2, l, tab, tab, List.map_map]; rfl
  have c := xor_cancel (a := List.replicate 64 0 ++ packP v)
    (s := (tab ((64 + lenP v.length + 63) / 64) fun c => H (partPt j κ c)).flatMap bytesOf) (by rw [l, lb_rows, PB.Alg.tab_len]; omega)
  rw [e, c.1, c.2, l, rb_pack]
  exact ⟨rfl, List.drop_left' (List.length_replicate ..)⟩
theorem rb_encResp (H : Bytes → Y) (g : Nat) (κ : List FP) {z : List Fq} (hz : z.length = 1280) : (evalH H (encRespProg g κ z)).length = 3904 := by
  have e : evalH H (encRespProg g κ z) = xorB (encRespText z) ((tab 61 fun c => H (encRespPt g κ c)).flatMap bytesOf) := by
    rw [encRespProg, Skel.Prog.map, lb_bind H (lb_all H _).1, (lb_all H _).2, tab, tab, List.map_map]; rfl
  have t := (encResp_read (z := z) (n := 0) (by omega)).2.2
  rw [e, (xor_cancel (by rw [t, lb_rows, PB.Alg.tab_len]; omega)).2, t, hz]
theorem rb_cut (F : Nat → Bytes) (pre : Bytes) {g n : Nat} (hg : g < n) :
    cut (pre ++ (tab n F).flatten) (pre.length + ((List.range g).map fun u => (F u).length).sum) (F g).length = F g := by
  obtain ⟨u, rfl⟩ : ∃ u, n = g + (u + 1) := ⟨n - g - 1, by omega⟩
  have l : (((List.range g).map F).flatten).length = ((List.range g).map fun u => (F u).length).sum := by
    rw [List.length_flatten, List.map_map]; rfl
  unfold cut tab
  rw [List.range_add, List.range_succ_eq_map, List.map_append, List.flatten_append, ← List.append_assoc, ← l, ← List.length_append, List.drop_left]
  simp
theorem rb_out (R : Par) (Q : SP) : outOf (ans3 o R x d rs q L Q) = encP (partOf (R.partySlot Q.i) Q.out q.I (opens R x d rs q L) 0) ++
    (tab ((nonces q.I).length - 1) fun j => shutOf o q Q (.part (R.partySlot Q.i) (opens R x d rs q L) (j + 1))).flatten ++
    (tab L.length fun g => sent (q.lk Q.i) (.encResp g (L.getD g 0)) (shutOf o q Q (.encResp g (L.getD g 0)))).flatten := by
  have z : (ids.flatMap fun _ : Place => body Vec.nil ++ body Vec.nil) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  have w : ∀ v : List FP, encM (({ ent := ⟨v, []⟩ } : Msg), []) = encP v := fun v => by
    show body .nil ++ body ⟨v, []⟩ ++ body .nil ++ body .nil ++ ids.flatMap (fun _ : Place => body Vec.nil ++ body Vec.nil) ++ [] = _
    rw [z]
    show [] ++ (encP v ++ []) ++ [] ++ [] ++ [] ++ [] = _
    simp
  have e : L.zipIdx = (List.range L.length).map fun n => (L.getD n 0, n) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp at h1; simp [h1]
  show encM _ ++ List.flatten _ = _
  rw [w, shuts, List.map_append, List.flatten_append, e, List.append_assoc]
  simp only [tab, List.map_map]
  rfl
theorem rb_lens (h : Ready o U hd k x d a rs wh P) {i : Place} (hi : i ∈ (U.par hd).S) (Z : List (Nat × FP)) :
    (∀ j, (partOf ((U.par hd).partySlot i) (P i).out q.I Z j).length = partLen (U.par hd)) ∧
    ∀ j, (shutOf o q (P i) (.part ((U.par hd).partySlot i) Z j)).length = 64 + lenP (partLen (U.par hd)) := by
  have l : ∀ j, (partOf ((U.par hd).partySlot i) (P i).out q.I Z j).length = partLen (U.par hd) := fun j => part_len h.ok.1.1 hi _ _ _ _
  exact ⟨l, fun j => by rw [← l j]; exact (rb_part _ _ _ _).1⟩
theorem part_read (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) (hL : L.length = 2 * (nonces q.I).length) {i : Place} (hi : i ∈ (U.par hd).S) {j : Nat} (hj : j < (nonces q.I).length) {κ : List FP}
    (hκ : j ≠ 0 → κ = keyO (P i).out (phNo q.I) (j - 1) 0) : partIn o (U.par hd) (outOf (ans3 o (U.par hd) x d rs q L (P i))) j κ =
      partOf ((U.par hd).partySlot i) (P i).out q.I (opens (U.par hd) x d rs q L) j := by
  obtain ⟨l1, l2⟩ := rb_lens (q := q) h hi (opens (U.par hd) x d rs q L)
  have l0 := length_encP (partOf ((U.par hd).partySlot i) (P i).out q.I (opens (U.par hd) x d rs q L) 0)
  rw [l1] at l0
  unfold partIn
  dsimp only
  rw [rb_out, (h.partySlot i hi).2.1]
  generalize opens (U.par hd) x d rs q L = Z at l0 l1 l2 ⊢
  cases j with
  | zero => rw [if_pos rfl, List.append_assoc, List.take_left' l0, rb_vals (l1 0)]; rfl
  | succ j =>
    have c := cut_flatten (l := tab ((nonces q.I).length - 1) fun j => shutOf o q (P i) (.part ((U.par hd).partySlot i) Z (j + 1)))
      (n := 64 + lenP (partLen (U.par hd))) (fun b hb => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 hb; exact l2 _)
      (encP (partOf ((U.par hd).partySlot i) (P i).out q.I Z 0))
      (tab L.length fun g => sent (q.lk i) (.encResp g (L.getD g 0)) (shutOf o q (P i) (.encResp g (L.getD g 0)))).flatten (k := j)
      (by rw [PB.Alg.tab_len]; omega)
    rw [l0, PB.Alg.tab_getD, if_pos (by omega)] at c
    have p := (rb_part o.H (j + 1) κ (partOf ((U.par hd).partySlot i) (P i).out q.I Z (j + 1))).2
    rw [l1] at p
    have s : shutOf o q (P i) (.part ((U.par hd).partySlot i) Z (j + 1)) =
        evalH o.H (partProg (j + 1) κ (partOf ((U.par hd).partySlot i) (P i).out q.I Z (j + 1))) := by rw [hκ (by omega)]; rfl
    rw [if_neg (by omega), Nat.add_sub_cancel, c, s, p, rb_vals (l1 _)]; rfl
theorem encResp_cut (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) (hL : L.length = 2 * (nonces q.I).length) {i : Place} (hi : i ∈ (U.par hd).S) {g : Nat} (hg : g < L.length) (hb : (q.lk i).testBit g = true) :
    let n := lenP (partLen (U.par hd))
    cut (outOf (ans3 o (U.par hd) x d rs q L (P i))) (n + (64 + n) * ((nonces q.I).length - 1) +
      ((List.range g).map fun u => if (q.lk i).testBit u then 3904 else 64).sum) 3904 = shutOf o q (P i) (.encResp g (L.getD g 0)) := by
  intro n
  obtain ⟨l1, l2⟩ := rb_lens (q := q) h hi (opens (U.par hd) x d rs q L)
  have l3 : ∀ u, (shutOf o q (P i) (.encResp u (L.getD u 0))).length = 3904 := fun u => rb_encResp _ _ _ (PB.Alg.tab_len _ _)
  have l4 : ∀ u, (sent (q.lk i) (.encResp u (L.getD u 0)) (shutOf o q (P i) (.encResp u (L.getD u 0)))).length =
      if (q.lk i).testBit u then 3904 else 64 := fun u => by
    show List.length (if (q.lk i).testBit u then _ else _) = _
    split
    · exact l3 u
    · rw [List.length_take, l3]; rfl
  rw [rb_out, (h.partySlot i hi).2.1]
  generalize opens (U.par hd) x d rs q L = Z at l1 l2 ⊢
  have c := rb_cut (fun g => sent (q.lk i) (.encResp g (L.getD g 0)) (shutOf o q (P i) (.encResp g (L.getD g 0))))
    (encP (partOf ((U.par hd).partySlot i) (P i).out q.I Z 0) ++
      (tab ((nonces q.I).length - 1) fun j => shutOf o q (P i) (.part ((U.par hd).partySlot i) Z (j + 1))).flatten) hg
  have l5 : (tab ((nonces q.I).length - 1) fun j => shutOf o q (P i) (.part ((U.par hd).partySlot i) Z (j + 1))).flatten.length =
      (64 + n) * ((nonces q.I).length - 1) := by
    rw [tab, ← List.flatMap_def, length_flat fun u _ => l2 (u + 1), List.length_range]
  rw [List.length_append, l5, length_encP, l1] at c
  simp only [l4, hb, if_true] at c
  refine c.trans ?_
  show (if (q.lk i).testBit g then _ else _) = _
  rw [if_pos hb]
end
end Threshold.Moulin.Hon

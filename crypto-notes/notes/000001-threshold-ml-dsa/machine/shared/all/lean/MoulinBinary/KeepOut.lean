import MoulinBinary.KeepIn
import Small.GlueOut
/-! The end of an entry that keeps its store. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

variable {c : Call} {N : Next} {m0 : Array Nat} {m : State} {Q : State → Prop} {pub np sec ns : Nat}
theorem keep_a (hN : Covers c N) (hL : Lay c m0.size) (hT : Two c.T) {w w' : Nat} (g : Geo c (w + w') pub np sec ns m)
    (hw : (w + w') % 16 = 0) (sp : m.reg c.T.sp = c.low)
    (h : ∀ m', Popped c 1 m m' → Blank m' c.P.work (w + w') →
      (∀ x, ¬(c.P.work ≤ x ∧ x < c.P.work + (w + w')) → rd m'.mem x = rd m.mem x) → Q m') :
    Tri c N m0 (outA c.T w w' c.low c.P.work) m Q := by
  have t := hT.tame
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, -⟩ := t.sp
  have i : inside c.rights.write c.P.work (w + w') = true := inside_self (r := (_, _)) (by simp [g.write])
  have b := hL.write i
  have z := hL.size
  have lo := g.low
  refine .append (Tri.pops hN hL hT [6] sp ⟨by simp, by simp [s4.symm]⟩ ⟨lo.1, by
    rcases t.pace with e | e <;> simp only [e, List.length_cons, List.length_nil] at * <;> omega⟩ fun m1 a1 _ b1 k1 j1 => ?_)
  have k6 : m1.reg 6 = c.P.work := by simpa [g.words.1] using j1 0 6 rfl
  refine .cons (out_lea hN (v := c.P.work + w) ⟨s5.symm, by decide⟩ (by rw [out_at_at0, k6]; omega) fun m2 a2 _ e2 => ?_)
  refine .cons (out_lea hN (v := c.P.work + (w + w')) ⟨s5.symm, by decide⟩ (by rw [out_at_at0, e2, if_pos rfl]; omega) fun m3 a3 _ e3 => ?_)
  refine Tri.append (ps := wipes [32, 0]) (Tri.wipes hN _ (by simp; omega) fun m4 a4 e4 => ?_)
  refine Tri.wipe hN hL ⟨by decide, by decide, by omega, by omega⟩ ⟨by decide, by decide, by decide, by decide, s4.symm⟩
    ⟨by simp [e4, e3, e2, k6], by simp [e4, e3], by simp [e4]⟩ (by rwa [Nat.add_sub_cancel_left]) fun m5 b5 _ z5 =>
    h m5 ⟨?_, fun r x y => ?_, fun x y y' => ?_⟩ z5 fun x y => by rw [b5.mem x y, a4, a3, a2, a1]
  · rw [b5.reg _ (by simp [s4]), e4, if_neg (by simp; omega), e3, if_neg s5, e2, if_neg s5, k1]; simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at x
    rw [b5.reg _ (by simp [x]), e4, if_neg (by simp [x]), e3, if_neg (by simp [x]), e2, if_neg (by simp [x]), b1.reg r (by simp [x, y])]
  · rw [b5.mem x (off_stack hL i y y'), a4, a3, a2, a1]

variable {s0 : State} {ins : List Bytes} {w w' : Nat} {i : Info} {L : Ops}
theorem keep_geo (hR : c.Ready s0 ins) (h : KeepEntryInfo c s0.mem w w' i L) (hs : Saved c m) :
    Geo c (w + w') (c.P.arr.getD 0 0) (c.lens.getD 0 0) (c.P.arr.getD 1 0) (c.lens.getD 1 0) m := by
  have t := h.two.tame
  have wr : c.rights.write = [(c.P.work, w + w'), (c.P.arr.getD 0 0, c.lens.getD 0 0), (c.P.arr.getD 1 0, c.lens.getD 1 0)] := by
    have a := h.args.1
    have b := flat_le (fun (x : Arr × Nat × Nat) => match x with | (p, a, n) => if p.size.isSome then [a] else [a, n])
      (fun ⟨p, a, n⟩ => by dsimp only; split <;> simp) (c.head.params.zip (c.P.arr.zip c.lens))
    simp only [Call.args, List.length_cons, List.length_zip] at a b
    show (c.P.work, c.work) :: (c.P.arr.zip c.lens).take 2 = _
    rw [h.work.1]
    match c.P.arr, c.lens, a, b with
    | _ :: _ :: _, _ :: _ :: _, _, _ => rfl
    | [], _, a, b | [_], _, a, b | _ :: _ :: _, [], a, b | _ :: _ :: _, [_], a, b =>
      simp only [List.length_cons, List.length_nil] at b; omega
  have ap := hR.ranges.1
  rw [wr] at ap
  simp only [List.pairwise_cons, List.forall_mem_cons] at ap
  have s1 := h.stack.1
  have s2 := hR.stack.1
  rw [length_stored] at s1
  have low : c.rights.stack.1 ≤ c.low ∧ c.low + pace c.T * ((saved c.T).length + 5) = c.top := by
    show c.top - c.I.stack ≤ _ ∧ _
    unfold Call.low; rw [length_stored]; omega
  have val : ∀ j < 6, rd c.P.regs (arg c.T j) = (c.args.take 6).getD j 0 := fun j hj => by
    have l : j < c.T.args.length := Nat.lt_of_lt_of_le hj t.args
    have e := congrArg (·[j]?) hR.regs.2.2.1
    simp only [List.getElem?_map, List.getElem?_eq_getElem l, Option.map_some, List.getElem?_take, l, if_true] at e
    have e' : arg c.T j = c.T.args[j] := by simp [arg, List.getD_eq_getElem?_getD, l]
    rw [e', ← hR.regs.2.2.2 _ (.inr (List.mem_cons_of_mem _ (List.getElem_mem l))), List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj, ← e]
    rfl
  rw [h.args.2.2] at val
  have word : ∀ j r, [arg c.T 2, arg c.T 3, arg c.T 4, arg c.T 5, arg c.T 1][j]? = some r →
      load m.mem (c.low + (4 - j) * pace c.T) 8 = rd c.P.regs r := fun j r e => by
    have l : j < 5 := (List.getElem?_eq_some_iff.1 e).1
    rw [← hs.1 ((saved c.T).length + j) r (by rw [stored, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, e])]
    congr 1
    rcases t.pace with e | e <;> simp only [e] at * <;> omega
  exact ⟨wr, ⟨ap.2.1.1, ap.2.1.2.1, ap.2.2.1.1⟩, low, by simpa using (word 4 _ rfl).trans (val 1 (by decide)),
    by simpa using (word 3 _ rfl).trans (val 5 (by decide)), (word 2 _ rfl).trans (val 4 (by decide)),
    (word 1 _ rfl).trans (val 3 (by decide)), (word 0 _ rfl).trans (val 2 (by decide))⟩

/-- From the return of the body to the return of the entry. -/
theorem keep_out (hR : c.Ready s0 ins) (hN : Covers c N) (h : KeepEntryInfo c s0.mem w w' i L) (m : State) (g : Good c s0.mem m)
    (ip : m.ip = c.P.code + c.after L) (sp : m.reg c.T.sp = c.low) (hs : Saved c m)
    (ho : ∀ r, r ∉ c.T.free ++ c.T.own → r ≠ c.T.sp → r ≠ c.T.fp → m.reg r = rd c.P.regs r) :
    ∃ n m', n ≤ 2 ^ 80 ∧ Steps N n m ((keepEnd c.T c.P (c.args.length - c.T.args.length) w w' c.I.stack c.entry L).map .leak) m' ∧
      m'.ip = c.P.back ∧ c.last m' = [.leak (sweptAt c.T c.P (w + w') c.I.stack ++
        bytes m.mem (c.P.arr.getD 0 0) (c.lens.getD 0 0) ++ bytes m.mem (c.P.arr.getD 1 0) (c.lens.getD 1 0))] := by
  have hL := hR.lay
  have t := h.two.tame
  have G := keep_geo hR h hs
  generalize c.P.arr.getD 0 0 = pub, c.lens.getD 0 0 = np, c.P.arr.getD 1 0 = sec, c.lens.getD 1 0 = ns at G ⊢
  have is := h.is_
  unfold isKeep at is
  split at is
  case h_2 => cases is
  rename_i q _ _ n l e1
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at is
  obtain ⟨-, ⟨p3, L3⟩, e2⟩ := is
  have mid : entryMid c.T (c.args.length - c.T.args.length) c.entry L = (q, n, l) := by
    unfold entryMid; rw [show (entry c.T _ 0 0 0).1 = (keeper c.T _ w w' (burnt c.T c.I.stack)).1 from rfl, e1]
  have ch : Chain c s0.mem (q + n) l := (eats_chain e1 h.chain).2
  rw [Call.after, mid] at ip
  let pre := outA c.T w w' c.low c.P.work ++ (pops c.T [7, 6] (c.low + 1 * pace c.T) ++
    (pops c.T [7, 6] (c.low + 3 * pace c.T) ++ outD c.T (burnt c.T c.I.stack) c.low))
  have top : c.low + pace c.T * (stored c.T).length = c.top := by rw [length_stored]; exact G.low.2
  have eq : keepOut c.T w w' (burnt c.T c.I.stack) c.low c.P.work = pre ++ [back c.T c.top] := by
    simp only [pre, keepOut, outA, outD, top, Nat.one_mul, List.append_assoc, List.cons_append, List.nil_append]
  have fst : (keeper c.T (c.args.length - c.T.args.length) w w' (burnt c.T c.I.stack)).2 = pre.map (·.1) ++ [(back c.T c.top).1] := by
    rw [← List.map_singleton (f := Prod.fst), ← List.map_append, ← eq]
    simp only [keeper, keepOut, List.map_append, List.map_cons, List.map_nil, pops_fst, back_fst]
  rw [fst] at e2
  obtain ⟨p2, L2, e3, e4⟩ := eats_append e2
  have st := h.stack
  have s2 := hR.stack.1
  have bt : pace c.T * burnt c.T c.I.stack = c.I.stack ∧ 0 < burnt c.T c.I.stack ∧ burnt c.T c.I.stack < 2 ^ 32 := by
    unfold burnt; rcases t.pace with e | e <;> rw [e] <;> omega
  have s1 : c.rights.stack.1 = c.top - c.I.stack := rfl
  obtain ⟨k, m1, c1, c2, c3, c4, c5, -, f, rg, z0, z1, z2, up⟩ := (show Tri c N s0.mem pre m fun m' => m'.flag = some (0, 0) ∧
      (∀ r, m'.reg r = if r = c.T.sp then c.top else if r ∈ saved c.T then rd c.P.regs r else if r ∈ c.T.free then 0 else m.reg r) ∧
      Blank m' (c.top - c.I.stack) c.I.stack ∧ Blank m' c.P.work (w + w') ∧
      (∀ p n, (p, n) ∈ [(pub, np), (sec, ns)] → bytes m'.mem p n = bytes m.mem p n) ∧
      ∀ x, c.top ≤ x → x < c.top + c.over → rd m'.mem x = rd m.mem x from
    .append (keep_a hN hL h.two G h.work.2.1 sp fun m1 a d e => .append (out_pop hN hL h.two G (by decide) a fun m2 a2 b2 _ _ _ =>
      .append (out_pop hN hL h.two G (by decide) b2 fun m3 a3 b3 _ _ _ => out_d hN hL h.two G b3 hs ⟨bt.2.1, bt.2.2, by omega⟩
        fun m4 x y z u => by
        have off : ∀ {p n x}, (p, n) ∈ c.rights.write → p ≤ x → x < p + n → rd m4.mem x = rd m1.mem x := fun k y y' => by
          rw [u _ fun j => off_stack hL (inside_self k) j.1 (by omega) ⟨y, y'⟩, a3, a2]
        rw [bt.1] at z
        refine ⟨x, y, z, fun x y y' => by rw [off (by simp [G.write]) y y', d x y y'], fun p n k => bytes_congr fun x y y' => ?_,
          fun x y y' => by rw [u x (by omega), b3.mem x (by omega) y']⟩
        have k' : (p, n) ∈ c.rights.write.drop 1 := by rw [G.write]; exact k
        rw [off (mem_drop_write k') y y', e x fun j => hL.wk j.1 (h.work.1 ▸ j.2) (inside_sub (inside_self k') y (by omega))])))) _ _ _ _ e3 ch ip g
  obtain ⟨m2, d1, d2, d3, -, d5, d6, d7⟩ := back_step (ra := c.P.back) hN hL h.two c5 (by rw [rg, if_pos rfl]) ⟨by omega, Nat.le_refl _⟩ (by
    cases p : c.T.pushes
    · have := hR.back
      simp only [p, Bool.false_eq_true, if_false] at this ⊢
      rw [rg, if_neg t.sp.2.2.2.2.2.2.2.symm, if_pos (t.saved.2.2.2 p), ← hR.regs.2.2.2 30 (.inr List.mem_cons_self), this]
    · have : c.over = 8 := by simp [Call.over, p]
      rw [if_pos rfl, ← hs.2 p]
      exact load_same fun x y y' => by rw [up x y (by omega)]) (by rw [e4]; rfl) c4 c3
  have rg2 : ∀ r, m2.reg r = if r = c.T.sp then rd c.P.regs r + over c.T else if r ∈ c.T.free ∧ r ∉ saved c.T then 0 else rd c.P.regs r := fun r => by
    rw [d7]
    split
    · rename_i y; rw [y]; rfl
    · rename_i y
      rw [rg, if_neg y]
      by_cases p : r ∈ saved c.T
      · rw [if_pos p, if_neg fun k => k.2 p]
      · by_cases q : r ∈ c.T.free
        · rw [if_neg p, if_pos q, if_pos ⟨q, p⟩]
        · rw [if_neg p, if_neg q, if_neg fun k => q k.1]
          exact ho r (fun k => (List.mem_append.1 k).elim q fun k => p (by simp [saved, k])) y fun k => p (by simp [saved, k])
  refine ⟨k + 1, m2, ?_, (c2.trans d1).cast rfl ?_, d2,
    Eq.trans (if_pos ⟨by rw [d6, f]; rfl, by rw [d7, if_pos rfl], fun r _ => ?_⟩) ?_⟩
  · have := costs_le pre
    have l : pre.length ≤ 200 := by
      have a := t.saved.2.2.1
      have b := t.free.2.1
      have := List.length_filter_le (fun r => !(saved c.T).contains r) c.T.free
      rw [← List.length_map (·.1)]
      simp only [pre, outA, outD, wipes, List.map_append, pops_fst, List.length_append, List.length_map, List.length_cons,
        List.length_nil, List.length_reverse]
      omega
    omega
  · rw [← List.map_append, ← shows_append e3, ← eq]; simp only [keepEnd, mid]; rfl
  · rw [d6, f, regs_list d3.regs.1, show m2.reg = _ from funext rg2, G.write, d5]
    simp only [sweptAt, List.flatMap_cons, List.flatMap_nil, bytes_zero z0, bytes_zero z1, z2 pub np (by simp), z2 sec ns (by simp),
      List.append_nil, List.append_assoc, Option.elim, List.cons_append, List.nil_append]
  · rw [rg2]
    by_cases y : r = c.T.sp
    · exact .inl (y ▸ List.mem_cons_self)
    · by_cases q : r ∈ c.T.free
      · exact .inl (List.mem_cons_of_mem _ q)
      · exact .inr (by rw [if_neg y, if_neg fun k => q k.1])

end Small

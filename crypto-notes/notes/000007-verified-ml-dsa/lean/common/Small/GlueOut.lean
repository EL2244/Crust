import Small.GlueOutB
/-! The end of the entry. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir

variable {c : Call} {N : Next} {m0 : Array Nat} {m : State}
theorem eat_chain {p : Pat} {pc pc' : Nat} {L L' : Ops} (e : p.eat pc L = some (pc', L')) (h : Chain c m0 pc L) : Chain c m0 pc' L' := by
  unfold Pat.eat at e
  split at e
  · split at e <;> cases e; exact h.2
  · split at e <;> cases e; exact h.2
  · split at e <;> cases e; exact h.2.2.2.2.2.2
  · split at e <;> cases e; exact h.2.2.2
  · split at e <;> cases e; exact h.2.2.2.2
  · cases e
theorem eats_chain {ps : List Pat} {pc pc' : Nat} {L L' : Ops} (e : eats ps pc L = some (pc', L')) (h : Chain c m0 pc L) :
    Chain c m0 pc' L' := by
  induction ps generalizing pc L with
  | nil => cases e; exact h
  | cons p ps ih =>
    rw [eats] at e
    split at e
    · rename_i k; rw [force_eq] at e; exact ih e (eat_chain k h)
    · cases e
theorem pops_fst (T : Target) (rs : List Nat) (sp : Nat) : (pops T rs sp).map (·.1) = rs.map fun r => .op (.pop T.sp (pace T) r) := by
  induction rs generalizing sp with
  | nil => rfl
  | cons r rs ih => simp only [pops, List.map_cons, ih]
theorem back_fst (T : Target) (sp : Nat) : (back T sp).1 = .op (.ret (if T.pushes then some T.sp else none)) := by
  unfold back; split <;> rfl
theorem costs_le (ps : List (Pat × List Nat)) : costs ps ≤ 2 ^ 67 * ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have : p.1.cost ≤ 2 ^ 67 := by cases p.1 <;> simp only [Pat.cost] <;> omega
    simp only [costs, List.map_cons, List.sum_cons, List.length_cons] at *
    omega
theorem bytes_zero {a n : Nat} (h : Blank m a n) : bytes m.mem a n = .replicate n 0 :=
  List.eq_replicate_iff.2 ⟨length_bytes', fun b hb => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
    rw [h _ (by omega) (by have := List.mem_range.1 hk; omega)]⟩

variable {s0 : State} {ins : List Bytes} {w w' : Nat} {i : Info} {L : Ops}
theorem geo_of (hR : c.Ready s0 ins) (h : Gated c s0.mem w w' i L) (hs : Saved c m) : Geo c (w + w') m := by
  have t := h.two.tame
  have s1 := h.stack.1
  have s2 := hR.stack.1
  rw [length_stored] at s1
  have low : c.rights.stack.1 ≤ c.low ∧ c.low + pace c.T * ((saved c.T).length + 1) = c.top := by
    show c.top - c.I.stack ≤ _ ∧ _
    unfold Call.low; rw [length_stored]; omega
  have val : ∀ j < 2, rd c.P.regs (arg c.T j) = (c.args.take 2).getD j 0 := fun j hj => by
    have l : j < c.T.args.length := Nat.lt_of_lt_of_le hj t.args
    have e := congrArg (·[j]?) hR.regs.2.2.1
    simp only [List.getElem?_map, List.getElem?_eq_getElem l, Option.map_some, List.getElem?_take, l, if_true] at e
    have e' : arg c.T j = c.T.args[j] := by simp [arg, List.getD_eq_getElem?_getD, l]
    rw [e', ← hR.regs.2.2.2 _ (.inr (List.mem_cons_of_mem _ (List.getElem_mem l))), List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj, ← e]
    rfl
  rw [h.args.2.2] at val
  refine ⟨by rw [← h.work.1]; rfl, low, Eq.trans ?_ (val 1 (by decide))⟩
  rw [← hs.1 (saved c.T).length _ (by rw [stored, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)]
  congr 1
  omega

/-- From the return of the body to the return of the entry. -/
theorem entry_out (hR : c.Ready s0 ins) (hN : Covers c N) (h : Gated c s0.mem w w' i L) (m : State) (g : Good c s0.mem m)
    (ip : m.ip = c.P.code + c.after L) (sp : m.reg c.T.sp = c.low) (hs : Saved c m)
    (ho : ∀ r, r ∉ c.T.free ++ c.T.own → r ≠ c.T.sp → r ≠ c.T.fp → m.reg r = rd c.P.regs r) :
    ∃ n m' l x, n ≤ 2 ^ 80 ∧ Steps N n m (l.map .leak) m' ∧ m'.ip = c.P.back ∧ c.last m' = [.leak x] ∧
      l ++ [x] = entryEnd c.T c.P (c.args.length - c.T.args.length) w w' c.I.stack c.entry L := by
  have hL := hR.lay
  have t := h.two.tame
  have G := geo_of hR h hs
  have is := h.is_
  unfold isEntry at is
  split at is
  case h_2 => cases is
  rename_i q _ _ n l e1
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at is
  obtain ⟨-, ⟨p3, L3⟩, e2⟩ := is
  have mid : entryMid c.T (c.args.length - c.T.args.length) c.entry L = (q, n, l) := by
    unfold entryMid; rw [show (entry c.T _ 0 0 0).1 = (entry c.T _ w w' (burnt c.T c.I.stack)).1 from rfl, e1]
  have ch : Chain c s0.mem (q + n) l := (eats_chain e1 h.chain).2
  rw [Call.after, mid] at ip
  let pre := outA c.T w w' c.low c.P.work ++ outD c.T (burnt c.T c.I.stack) c.low
  have top : c.low + pace c.T * (stored c.T).length = c.top := by rw [length_stored]; exact G.low.2
  have eq : entryOut c.T w w' (burnt c.T c.I.stack) c.low c.P.work = pre ++ [back c.T c.top] := by
    simp only [pre, entryOut, outA, outD, top, List.append_assoc, List.cons_append, List.nil_append]
  have fst : (entry c.T (c.args.length - c.T.args.length) w w' (burnt c.T c.I.stack)).2 = pre.map (·.1) ++ [(back c.T c.top).1] := by
    rw [← List.map_singleton (f := Prod.fst), ← List.map_append, ← eq]
    simp only [entry, entryOut, List.map_append, List.map_cons, List.map_nil, pops_fst, back_fst]
  rw [fst] at e2
  obtain ⟨p2, L2, e3, e4⟩ := eats_append e2
  have st := h.stack
  have s2 := hR.stack.1
  have bt : pace c.T * burnt c.T c.I.stack = c.I.stack ∧ 0 < burnt c.T c.I.stack ∧ burnt c.T c.I.stack < 2 ^ 32 := by
    unfold burnt; rcases t.pace with e | e <;> rw [e] <;> omega
  have s1 : c.rights.stack.1 = c.top - c.I.stack := rfl
  obtain ⟨k, m1, c1, c2, c3, c4, c5, f, rg, z0, z1, up⟩ := (show Tri c N s0.mem pre m fun m' => m'.flag = some (0, 0) ∧
      (∀ r, m'.reg r = if r = c.T.sp then c.top else if r ∈ saved c.T then rd c.P.regs r else if r ∈ c.T.free then 0 else m.reg r) ∧
      Blank m' (c.top - c.I.stack) c.I.stack ∧ Blank m' c.P.work (w + w') ∧
      ∀ x, c.top ≤ x → x < c.top + c.over → rd m'.mem x = rd m.mem x from
    .append (out_a hN hL h.two G h.work.2.1 sp fun m1 a d => out_d hN hL h.two G a hs ⟨bt.2.1, bt.2.2, by omega⟩ fun m2 x y z u => by
      rw [bt.1] at z
      exact ⟨x, y, z, fun x y y' => by
          rw [u _ fun j => off_stack hL (inside_self (r := (c.P.work, w + w')) (by simp [G.write])) j.1 (by omega) ⟨y, y'⟩, d x y y'],
        fun x y y' => by rw [u x (by omega), a.mem x (by omega) y']⟩)) _ _ _ _ e3 ch ip g
  obtain ⟨m2, d1, d2, d3, d5, d6, d7⟩ := back_step (ra := c.P.back) hN hL h.two c5 (by rw [rg, if_pos rfl]) ⟨by omega, Nat.le_refl _⟩ (by
    cases p : c.T.pushes
    · have := hR.back
      simp only [p, Bool.false_eq_true, if_false] at this ⊢
      rw [rg, if_neg t.sp.2.2.2.2.symm, if_pos (t.saved.2.2.2 p), ← hR.regs.2.2.2 30 (.inr List.mem_cons_self), this]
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
  refine ⟨k + 1, m2, shows c.P.code pre (q + n) l ++ shows c.P.code [back c.T c.top] p2 L2, _, ?_, (c2.trans d1).cast rfl (List.map_append ..).symm,
    d2, if_pos ⟨by rw [d6, f]; rfl, by rw [d7, if_pos rfl], fun r _ => ?_⟩, ?_⟩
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
  · rw [← shows_append e3, ← eq, d6, f, toList_reg d3.regs.1, show m2.reg = _ from funext rg2, G.write, d5]
    simp only [entryEnd, mid, List.flatMap_cons, List.flatMap_nil, bytes_zero z0, bytes_zero z1,
      List.append_nil, List.append_assoc, Option.elim, List.cons_append, List.nil_append] <;> rfl
  · rw [rg2]
    by_cases y : r = c.T.sp
    · exact .inl (y ▸ List.mem_cons_self)
    · by_cases q : r ∈ c.T.free
      · exact .inl (List.mem_cons_of_mem _ q)
      · exact .inr (by rw [if_neg y, if_neg fun k => q k.1])

end Small

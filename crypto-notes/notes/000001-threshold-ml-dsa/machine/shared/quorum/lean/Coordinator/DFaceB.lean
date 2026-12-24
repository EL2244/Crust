import Coordinator.DFaceB2
/-! Message 3, check and free at honest holders. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
open Hon
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {b : Bat} {i : Place}

attribute [local irreducible] evalH zShare encRespProg partProg shut Bat.chalIx Bat.cs
theorem fb_slot {y : Place → List FP} (hy : ∀ u, (y u).length = 11) : ∀ (l : List Place) (n : Nat) (u : Place), l[n]? = some u →
    slot11 (l.flatMap y) n = y u
  | a :: l, 0, u, e => by cases e; rw [slot11, List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.take_left' (hy _)]
  | a :: l, n + 1, u, e => by
    rw [← fb_slot hy l n u e, slot11, slot11, List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (hy a)]
theorem fb_flat {y : Place → List FP} (hy : ∀ u, (y u).length = 11) : ∀ l : List Place, (l.flatMap y).length = 11 * l.length
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.length_append, hy, fb_flat hy l, List.length_cons]; omega
theorem fb_peers (hs : SOk s) (hi : i ∈ s.S) : (s.peers i).length = s.S.length - 1 := by
  have : (s.peers i).length + 1 = s.S.length := length_filter_ne hs.nodup hi
  omega

section
variable (B : Base o U s hon P b) (h : (tru o U s hon P b).act i)
include B h
theorem fb_check {j : Nat} (hj : j < s.n) {y : Place → List FP} (hy : ∀ u, (y u).length = 11) : let V := tru o U s hon P b
    ∃ a, serveS o U s (some (V.st i 3)) i (8 :: phNo s.I :: 3 :: j :: encP ((s.peers i).flatMap y)) = (a, some (V.st i 3)) ∧
    a.length = 32 * (s.S.length - 1) ∧ ∀ u ∈ s.peers i, cut a (32 * s.slot i u) 32 = if V.ok i j u (y u) then zeros 32 else V.tk i j u (y u) := by
  intro V
  obtain ⟨st, -, -, kh, -, -, -, mt, pa, cs, c1, -⟩ := act_facts B h
  obtain ⟨_, _, _, _, -, -, rd⟩ := B.sheet
  let G := fun u => if V.ok i j u (y u) then zeros 32 else V.tk i j u (y u)
  have lG : ∀ x ∈ (s.peers i).map G, x.length = 32 := fun x hx => by
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
    simp only [G]; split
    · exact List.length_replicate
    · exact length_take _ _
  refine ⟨((s.peers i).map G).flatten, ?_, ?_, fun u hu => ?_⟩
  · have e := p2_call_phase (o := o) (U := U) (Q := V.st i 3) (r := 3) (j :: encP ((s.peers i).flatMap y)) h.2.2.2.1.1 st.me.2.2.1 c1
      (show (proc P b i).hd.kh = some s.k by rw [st.me.1]; exact kh) (pa (b.phaseT o U s (proc P b i) 3) rfl rfl _ _)
    have mt' : mates U (V.st i 3).hd (V.st i 3).i = s.peers i := mt
    unfold steps at e
    dsimp only at e
    rw [if_neg (by decide), if_pos rfl, mt', List.tail_cons, p2_vals (fb_flat hy _)] at e
    dsimp only at e
    unfold Spec.check at e
    rw [if_neg (fun z => z ⟨rfl, hj⟩), mt'] at e
    show (outOf (call o U (V.st i 3) .phase _ []).1, some (call o U (V.st i 3) .phase _ []).2.1) = _
    rw [List.tail_cons, e]
    refine Prod.ext ?_ rfl
    show List.flatten [_] = _
    rw [List.flatten_singleton, List.flatMap_def]
    refine congrArg List.flatten ?_
    conv => rhs; rw [← List.zipIdx_map_fst 0 (s.peers i), List.map_map]
    refine List.map_congr_left fun x hx => ?_
    rw [fb_slot hy _ _ _ (List.mem_zipIdx_iff_getElem?.1 hx), show (V.st i 3).i = i from st.me.2.1]
    rfl
  · rw [← List.flatMap_def, length_flat fun u m => lG _ (List.mem_map_of_mem m), fb_peers (sok_of rd) h.1]
  · have e := cut_flatten lG [] [] (k := s.slot i u) (by rw [List.length_map]; exact List.idxOf_lt_length_of_mem hu)
    rw [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_map, Sheet.slot, ra_idx hu] at e
    exact e
theorem fb_free (c : (tru o U s hon P b).chalIx < 6) (bit : Bool) : let V := tru o U s hon P b
    ∃ x, serveS o U s (some (V.st i 3)) i (11 :: phNo s.I :: V.chalIx :: bit.toNat :: encP (V.key i (V.chalIx / 2))) = (if bit then V.encResp i else [], x) ∧
    Alive U s (V.st i 0) x ∧ Back s (V.st i 0) V.chalIx x := by
  intro V
  obtain ⟨st, -, -, -, -, -, -, -, pa, -⟩ := act_facts B h
  obtain ⟨_, _, _, _, -, -, rd⟩ := B.sheet
  obtain ⟨g1, g2, -⟩ := fb_chalIx B h c
  let φ := b.phaseT o U s (proc P b i) 3
  have e := p2_call_free (o := o) (U := U) (Q := V.st i 3) (g := V.chalIx) (z := V.key i (V.chalIx / 2)) bit h.2.2.2.1.1 (pa φ rfl rfl _ _)
    (PB.Alg.tab_len _ _)
  unfold free at e
  dsimp only at e
  rw [if_neg (show ¬ 2 * (nonces φ.I).length ≤ V.chalIx from Nat.not_le.2 g1), if_neg (show ¬ φ.r ≠ 3 from fun z => z rfl),
    if_pos (show V.key i (V.chalIx / 2) = keyOf (V.st i 3).out (phNo φ.I) V.chalIx from g2)] at e
  have u1 : (V.st i 3).phases.flatMap (·.I) = (proc P b i).phases.flatMap (·.I) ++ s.I := by
    show ((proc P b i).phases ++ [φ]).flatMap _ = _; rw [List.flatMap_append, List.flatMap_singleton]; rfl
  refine ⟨some (call o U (V.st i 3) .free (phNo s.I :: V.chalIx :: bit.toNat :: encP (V.key i (V.chalIx / 2))) []).2.1, Prod.ext ?_ rfl, ?_, ?_⟩
  · show outOf (call o U (V.st i 3) .free (phNo s.I :: V.chalIx :: bit.toNat :: encP (V.key i (V.chalIx / 2))) []).1 = _
    have z : (ids.flatMap fun _ : Place => body Vec.nil ++ body Vec.nil) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
    have w : encM (({} : Msg), []) = [] := by
      show body .nil ++ body .nil ++ body .nil ++ body .nil ++ ids.flatMap (fun _ : Place => body Vec.nil ++ body Vec.nil) ++ [] = _
      rw [z]; rfl
    rw [e]
    show encM (({} : Msg), []) ++ List.flatten (if bit = true then [V.encResp i] else []) = if bit = true then V.encResp i else []
    rw [w]; cases bit <;> simp
  · rw [e]
    refine ⟨_, rfl, h.2.2.2.1, fun ψ m => ?_, fun u a c => List.mem_append_left _ (List.mem_filter.2 ⟨a, decide_eq_true c⟩)⟩
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact (List.mem_append.1 m).elim (fun z => (st.inv.spent ψ z).1) fun z => List.mem_singleton.1 z ▸ rd.req.2.2.1
    · exact rd.req.2.2.1
  · rw [e]
    rintro _ ⟨⟩ u a n1 n2
    show u ∈ returns _ _ _ _
    by_cases m : u ∈ (V.st i 3).unused
    · exact List.mem_append_left _ m
    · exact List.mem_append_right _ (List.mem_filter.2 ⟨a, decide_eq_true ⟨by rw [u1]; exact fun z => (List.mem_append.1 z).elim n2 n1, m⟩⟩)
theorem fb_ent (j : Nat) : ((tru o U s hon P b).ent i (2 + j)).length = s.part := by
  show (b.entT o s _ _ i (2 + j)).length = _
  rw [Bat.entT, if_neg (by omega), if_neg (by omega), fb_plen B h]
omit B h in
theorem fb_key {j : Nat} (e : (tru o U s hon P b).b j = 0) : (tru o U s hon P b).key i j = keyO (proc P b i).out (phNo s.I) j 0 := by
  show keyO _ _ _ ((tru o U s hon P b).b j) = _
  rw [e]
end
theorem fb_zl (n : Nat) : (zeros n).length = n := List.length_replicate
theorem faceB (B : Base o U s hon P b) : FaceB o U s (tru o U s hon P b) where
  m3 i h lk := by
    obtain ⟨a1, a2, -⟩ := fb_m3 B h lk
    refine ⟨a1, fun e => ?_, by rw [a2, p2_vals (fb_ent B h 0)]⟩
    rw [e, List.length_nil, Sheet.encRespAt, Sheet.partAt, lenP, Sheet.part] at a1
    omega
  part i h lk j hj e := by
    dsimp only
    rw [(fb_m3 B h lk).2.2.1 j hj, fb_key e, fb_twice, List.take_left' (fb_zl 64), List.drop_left' (fb_zl 64), show 3 + j = 2 + (j + 1) by omega]
    exact ⟨rfl, p2_vals (fb_ent B h _)⟩
  head i h c lk := by rw [fb_encResp_eq]; exact (fb_m3 B h lk).2.2.2 _ (fb_chalIx B h c).1
  encResp i h c := by
    obtain ⟨-, -, l, e⟩ := fb_chalIx B h c
    rw [e, (fb_opens _ _ _).2, fb_twice, List.take_left' (fb_zl 64), List.drop_left' (fb_zl 64), fb_len, List.length_append, fb_zl, length_encQ, l]
    exact ⟨rfl, rfl, fb_readQ l⟩
  ten _ _ := PB.Alg.tab_len _ _
  check _ h _ hj _ hy := fb_check B h hj hy
  free _ h c bit := fb_free B h c bit
  soft _ _ _ _ h e := fb_soft B h e
theorem fb_big (x : Big) {n : Nat} (h : 64 ≤ n) : (x.take n).take 64 = x.take 64 := by
  rw [Big.take, Big.take, tab, tab, ← List.map_take, List.take_range, Nat.min_eq_left h]
theorem calm_of (B : Base o U s hon P b) {D : PhaseCoord} (c : Calm o U s hon P D) : CalmV o s (tru o U s hon P b) D := fun i h => by
  obtain ⟨c1, c2, c3⟩ := c i h.1 _ h.2.1 h.2.2.1 h.2.2.2.1
  obtain ⟨_, _, _, _, -, -, rd⟩ := B.sheet
  have hs := sok_of rd
  refine ⟨fun x t e m k => c1 x e ?_, fun x m lk => ⟨fun j hj e z => ?_, fun g z => ?_⟩, fun j hj u hu _ _ => c3 j (by have := hs.n; omega) u hu⟩
  · unfold unlock at k
    dsimp only at k
    split at k
    · exact absurd rfl k
    next z =>
    replace z := congrArg (List.take 64) (Classical.not_not.1 z)
    rw [m, Option.getD_some, List.take_take] at z
    simp only [tru] at z
    rw [List.drop_left' (by rw [← fb_peers hs h.1]; exact length_flat fun u _ => length_take _ 64)] at z
    generalize encP _ ++ tagsT o U s b _ i 0 = v at z
    have l : 64 ≤ (zeros 64 ++ v).length := by rw [List.length_append, fb_zl]; omega
    rw [(xor_cancel (by rw [length_take])).2, show min 64 64 = 64 from rfl, fb_take, fb_take, fb_big _ l, fb_big _ l,
      List.take_append_of_le_length (Nat.le_of_eq (fb_zl 64).symm)] at z
    exact ((fb_zero 64 _ _ (length_take _ _) (length_take _ _)).1 z).symm
  · rw [(fb_m3 B h lk).2.2.1 j hj] at z
    rw [fb_key e]
    exact (c2 x m).1 j (by have := hs.n; omega) ((fb_opens _ _ _).1.1 z).symm
  · obtain ⟨g1, g2, -, g3⟩ := fb_chalIx B h g
    rw [((faceB B).head i h g lk).1, g3, (fb_opens _ _ _).2, g2] at z
    rw [g2]
    exact (c2 x m).2 _ g ((fb_opens _ _ _).1.1 z).symm
end Threshold.Moulin.Out

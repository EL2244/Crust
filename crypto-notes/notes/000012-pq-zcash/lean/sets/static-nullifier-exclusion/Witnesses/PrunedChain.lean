import Witnesses.ShardA
import Witnesses.ShardB
import Witnesses.ShardC
import Witnesses.PrunedFacts
import LedgerRules.NativeAcceptance
/-! A chain of the pruned validator at the small scale (c = 5, depth 48), checked by the kernel on BLAKE3. 128 transactions file
256 nullifiers in one shard, an update item of the full-depth circuit inserts 16, the window is cut, and a last transaction
clears one nullifier by a Cleared leaf and one by a raw path. None of the bad events of qrefine occurs. -/
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace Link.Witness
open TowerField Leaf ClearedLeafRows
theorem getD_eq {α} (l : List α) (d : α) {i} (h : i < l.length) : l.getD i d = l[i] := by simp [List.getD, h]
theorem nf_table : ∀ i < 258, (dummy 48 (table.getD i (0, Z)).1).nf (par 48) = key i := fun i hi => by
  have c : Chunk (i / 8) := by
    have : i / 8 < 33 := by omega
    generalize i / 8 = j at this
    interval_cases j
    exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32]
  have l : table.length = 258 := by decide +kernel
  have e : table.getD i (0, Z) = table[i] := getD_eq _ _ _
  rw [e, key, N, getD_eq _ _ (by simpa [l]), List.getElem_map]
  refine c _ (List.mem_iff_getElem.2 ⟨i % 8, by simp [l]; omega, ?_⟩)
  simp only [List.getElem_take, List.getElem_drop, Nat.div_add_mod]; rfl
def rootOf (F : List Dg) : Dg := tree C 48 ((F.map leafOf).getD · (ev C.G emptyQ)) 0
/-- a chain with no bad event has contexts ctx, filed list F and state x of shard s0 -/
def At (ctx : List (Dg × Nat)) (F : List Dg) (x : Shd) : Prop :=
  ∃ s q l B, QReach C 5 s q l B ∧ ¬ B ∧ q s0 = x ∧ s.ctx = ctx ∧ s.filed = F ∧ s.leaves = F.map leafOf ∧ s.fees = 0
theorem at_close {F} (hF : F.length ≤ 256) : ∀ n ctx x, ctx.length + n < 1000 → At ctx F x →
    At (ctx ++ List.replicate n (rootOf F, 0)) F (closeN n ctx.length x)
  | 0, _, _, _, a => by simpa [closeN] using a
  | n+1, _, _, h, ⟨s, q, l, B, r, nb, ex, ec, e1, e2, e3⟩ => by
    subst ex ec
    have k := QReach.close [] 0 s.leaves 0 0 r ⟨by omega, by simp, by simp, Nat.le_refl _, by simp, by rw [e3]; simp [C, env],
      by rw [e2, List.length_map]; exact hF.trans (by decide), fun _ m => .inl (List.mem_append_left _ m), fun _ m => by simpa [CLed.mints, mintQ] using m⟩
    have := at_close hF n (s.ctx ++ [(rootOf F, 0)]) _ (by simp; omega)
      ⟨_, _, _, _, k, nb, rfl, by simp only [capply, e2]; rfl, e1, by simpa [capply, CLed.mints, mintQ] using e2, rfl⟩
    rwa [List.length_append, List.append_assoc] at this
/-- the nullifier does not read the path, the output value, the scope or the signature -/
theorem nf_with (P) (A : Cell.Act) (path v' sc sw act msg) : Cell.Act.nf P { A with path, v', sc, sw, act, msg } = A.nf P := rfl
theorem sp_ok {i h rt} (hi : i ≤ 128) (hh : h < 1000) : (sp i h rt).Ok :=
  ⟨hh, le_rfl, (nf_with _ (dummy 48 _) ..).trans (nf_table _ (by omega)), nf_table _ (by omega), nofun⟩
theorem take_two {i} (hi : i ≤ 128) : N.take (2 * (i + 1)) = N.take (2 * i) ++ [key (2 * i), key (2 * i + 1)] := by
  have := N_good.1
  rw [key, key, getD_eq _ _ (by omega), getD_eq _ _ (by omega), show 2 * (i + 1) = 2 * i + 1 + 1 by omega,
    List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega), List.append_assoc]; rfl
theorem at_tx {ctx x i h rt} (e : CE) (hi : i ≤ 128) (a : At ctx (N.take (2 * i)) x) (c2 : h % 8 = 0 ∧ ctx.length ≤ h + 64 ∧ h + 11 ≤ ctx.length ∧ h < 1000)
    (hc : ctx.getD h (Z, 0) = (rt, 0)) (hw : ∀ y ∈ x.win.map (·.1), y ∈ N.take (2 * i))
    (ok : QCells C 5 (fun _ => x) (sp i h rt).tx (rt, 0) (fun _ => e) 0 [(sp i h rt).cell])
    (esc : ¬ QEsc C 5 (N.take (2 * i)) (sp i h rt).tx (rt, 0) (fun _ => e) 0 [(sp i h rt).cell]) :
    At ctx (N.take (2 * (i + 1))) { x with win := x.win ++ [(key (2 * i), ctx.length), (key (2 * i + 1), ctx.length)] } := by
  obtain ⟨s, q, l, B, r, nb, rfl, rfl, e1, e2, e3⟩ := a
  have nd := N_good.2.1.sublist (List.take_sublist (2 * (i + 1)) N)
  have g := fun y (m : y ∈ N.take (2 * (i + 1))) => N_good.2.2 y (List.mem_of_mem_take m)
  rw [take_two hi] at nd g ⊢
  have g0 := g (key (2 * i)) (by simp)
  have g1 := g (key (2 * i + 1)) (by simp)
  have c : s.c (sp i h rt).tx.h = (rt, 0) := hc
  have k := QReach.tx (sp i h rt).tx (fun _ => e) r
    ⟨nofun, c2.1, c2.2.1, c2.2.2.1, by rw [c]; exact ⟨of_decide_eq_true rfl, by show h < _; omega, of_decide_eq_true rfl, of_decide_eq_true rfl⟩, by
      rw [c]; obtain ⟨a, b, u, v, w⟩ := ok
      exact ⟨a, b, by rw [show shd 5 (sp i h rt).cell.nf0 = s0 from g0.2]; exact u, by rw [show shd 5 (sp i h rt).cell.nf1 = s0 from g1.2]; exact v, w⟩⟩
    ⟨(List.nodup_append.1 nd).2.1, fun y m => have gy := g y (List.mem_append_right _ m)
      ⟨gy.1, fun z => (List.nodup_append.1 nd).2.2 y (hw y (gy.2 ▸ z)) y m rfl⟩⟩
  refine ⟨_, _, _, _, k, not_or.2 ⟨nb, by rw [c, e1]; exact esc⟩, ?_, rfl, by simp only [capply, e1]; rfl, ?_, by simp only [capply, e3]; rfl⟩
  · have : logOf 5 s0 (sp i h rt).tx.nfs = [key (2 * i), key (2 * i + 1)] :=
      List.filter_eq_self.2 (List.forall_mem_cons.2 ⟨decide_eq_true g0.2, List.forall_mem_singleton.2 (decide_eq_true g1.2)⟩)
    simp only [this]; rfl
  · simp only [capply, c, e2, List.map_append]; rfl

/-! Blocks 0 to 10 are empty, and block 11 holds the 128 transactions, under the empty root. -/
theorem no_coll_empty (y) : ¬ CollL C.G 5 y [] u00 := by
  rintro ⟨j, hj, a, ha, b, hb, cl⟩
  obtain rfl : j = 0 := Nat.le_zero.1 hj
  exact empty_clean _ (dlt y 5) a ha b hb cl
theorem filled : ∀ i ≤ 128, At (List.replicate 11 (rootOf [], 0)) (N.take (2 * i)) (early i)
  | 0, _ => at_close (by simp) 11 [] _ (by simp) ⟨_, _, _, _, .init, zl_ne, rfl, rfl, rfl, rfl, rfl⟩
  | i+1, hi => by
    have := at_tx (h := 0) (rt := rootOf []) (ceZ C) (by omega) (filled i (by omega)) (by simp) rfl (by simp [early, Function.comp_def])
      (cells_q (fun _ => .tail _ (.head _)) _ _ ((sp_ok (by omega) (by omega)).cells 0 rfl))
      (by rintro (⟨_, ⟨⟩, -⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | z | z | ⟨⟨⟩⟩) <;> exact no_coll_empty _ z)
    rw [early, take_two (by omega), List.map_append, ← take_two (by omega)]; exact this

/-! After 192 more blocks, an item inserts the first 16 keys. -/
theorem good : ∀ i < 16, Good i := fun i h => by
  interval_cases i; exacts [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]
theorem item_ok : ItemOK C 5 203 aged item ∧ ¬ ItemEsc C 5 (logOf 5 s0 (N.take 256)) aged item := by
  obtain ⟨e1, e2, e3⟩ := item_facts
  have e4 : Hkd C.G aged.key 16 = Hkd C.G key 16 := congrArg _ e3
  refine ⟨⟨.inl rfl, e2, by decide +kernel, by decide +kernel, by decide, by rw [e1]; exact congrArg (HU C.G _ _ · 16 5) e4,
    fun i h => ⟨(good i h).1, fun _ => .inr (good i h).2.1⟩⟩, ?_⟩
  rw [show logOf 5 s0 (N.take 256) = N.take 256 from List.filter_eq_self.2 fun y m => decide_eq_true (N_good.2.2 y (List.mem_of_mem_take m)).2]
  rintro (z | z | ⟨i, h, z | ⟨j, hj, a, ha, n, hn, z⟩⟩)
  · exact z.1 (by rw [e1]; exact congrArg (uM _ _ · 16 5) e4)
  · exact z.1 e3
  · have h : i < 16 := h
    rw [show aged.F + i = i from Nat.zero_add i, List.take_take, Nat.min_eq_left (by omega)] at z
    exact (good i h).2.2.1 z
  · rcases (good i h).2.2.2 j hj with u | u
    · exact unused_clean _ (dlt _ j) a (by rw [← show (ws i).p j = ZZZ from if_neg u]; exact ha) n hn z
    · exact u a ha n hn z

/-! After 67 more blocks the window starts at index 16, and every held root is that of the 16 keys. -/
def R1 : Dg := rootOf (N.take 256)
def ctx : List (Dg × Nat) := List.replicate 11 (rootOf [], 0) ++ List.replicate 192 (R1, 0) ++ List.replicate 67 (R1, 0)
theorem inserted : At (List.replicate 11 (rootOf [], 0) ++ List.replicate 192 (R1, 0)) (N.take 256) { aged with F := 16, root := rs 16 } := by
  obtain ⟨s, q, l, B, r, nb, e0, e⟩ := at_close (by simp) 192 _ _ (by simp) (filled 128 le_rfl)
  rw [List.length_replicate, aged_eq] at e0
  have t : s.ctx.length = 203 := by simp [e.1]
  have k := QReach.item item r (by rw [t, show q item.s = aged from e0]; exact item_ok.1)
  exact ⟨_, _, _, _, k, not_or.2 ⟨nb, by rw [e.2.1, show q item.s = aged from e0]; exact item_ok.2⟩,
    by simp only [if_pos (show s0 = item.s from rfl), e0]; rfl, e⟩
theorem pruned : At ctx (N.take 256) late := by
  have := at_close (by simp) 67 _ _ (by simp) inserted
  rw [List.length_append, List.length_replicate, List.length_replicate] at this
  exact late_eq ▸ this

theorem R1_eq : R1 = R1' := by
  refine (tree_pad C (d := 8) (fun i h => by rw [List.getD, List.getElem?_eq_none (by simp; omega)]; rfl) 40).trans ?_
  refine congrArg (pad C · 8 40) ((tree_split C (d := 4) 4 0).trans (tree_congr C 4 0 0 fun i h => ?_))
  rw [Nat.zero_add]; have h : i < 16 := h
  interval_cases i; exacts [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]
/-- The chain ends with 258 nullifiers filed, 16 of them under the root and out of the window. -/
theorem pruned_chain : ∃ s q l B, QReach C 5 s q l B ∧ ¬ B ∧ s.filed.length = 258 ∧ (q s0).base = 16 ∧ (q s0).win.length = 242 := by
  have st : last.tx.stmt C (R1', 0) 0 last.cell = last.x := Spec.stmt_eq (s := last) 0 rfl
  have y : last.cell.Y = Cell.Hstmt C.G last.x.l := (Spec.cell_Y (s := last)).trans (congrFun (Hstmt_par C 1 1) _)
  have ok : ClrOK C 5 (Cell.Hstmt C.G last.x.l) last.cell evid last.cell clr :=
    ⟨(sp_ok le_rfl (by omega)).acc 0, by decide, .inr ⟨by rw [y]; rfl, fun _ => paths.1, fun z => absurd rfl z⟩⟩
  have esc : ¬ ClrEsc C 5 (Cell.Hstmt C.G last.x.l) last.cell evid last.cell clr := by
    rintro (z | z | z)
    · exact digests.1 z.2
    · exact digests.2 z
    · exact z.1 (by rw [y]; rfl)
  have lg : ∀ y ∈ N, (logOf 5 (shd 5 y) (N.take (2 * 128))).take 16 = N.take 16 := fun y m => by
    rw [(N_good.2.2 y m).2, show logOf 5 s0 (N.take (2 * 128)) = N.take 256 from
      List.filter_eq_self.2 fun y m => decide_eq_true (N_good.2.2 y (List.mem_of_mem_take m)).2, List.take_take]; rfl
  obtain ⟨s, q, l, B, r, nb, e0, -, e, -⟩ := at_tx (i := 128) (h := 208) (rt := R1') evid le_rfl pruned (by simp [ctx]) (by rw [← R1_eq]; simp [ctx])
    (fun y m => by simp only [late, List.map_map, Function.comp_def, List.map_id'] at m; exact List.mem_of_mem_drop m)
    (by show QCells C 5 _ last.tx _ _ 0 [last.cell]
        unfold QCells; rw [st]
        exact ⟨⟨⟨.head _, .head _⟩, ok⟩, fun _ h => (nomatch h), ⟨List.mem_map.2 ⟨208, by simp, rfl⟩, ok, rfl⟩, ⟨List.mem_map.2 ⟨208, by simp, rfl⟩, paths.2.1⟩, trivial⟩)
    (by show ¬ QEsc C 5 _ last.tx _ _ 0 [last.cell]
        unfold QEsc; rw [st]
        rintro (⟨_, ⟨⟩, z⟩ | z | ⟨⟨⟩⟩ | z | z | ⟨⟨⟩⟩)
        · exact esc z
        · exact esc z
        · exact paths.2.2.1 (lg (key 256) (by decide +kernel) ▸ z)
        · exact paths.2.2.2.1 (lg (key 257) (by decide +kernel) ▸ z))
  have := N_good.1
  exact ⟨s, q, l, B, r, nb, by simp [e, this], by rw [e0]; rfl, by simp [e0, late, this]⟩
end Link.Witness
#print axioms Link.Witness.pruned_chain

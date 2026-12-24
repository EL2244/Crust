import Refine.MoulinUnaided.Proof.Program.BatchSets
/-! # src/batch/program.rs: the eight rounds -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Bat
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable {V : View} {R : Run} {p p' : program.Program} {c n nb : ℕ} {x : batch.program.BatchProgram}

/-- The state before round n, which counts from 4. -/
structure Core (V : View) (R : Run) (nb n : ℕ) (x : batch.program.BatchProgram) (p : program.Program) (rdy : Prop) : Prop where
  fixed : Fixed V nb p x
  squares : V.Squares
  sets : AllCarried V x.sets.val (before V n)
  blocks : Blocks V R nb p x.blocks.val (min (n - 4) 2) rdy
  noise : Noises V R nb p x.noise.val (decide (4 < n)) (if n ≤ 5 then fun _ => [] else cmpsOf) (min (n - 5) 5) (min (n - 5) 2)
    rdy rdy (if n ≤ 10 then [] else plan V)
  chosen : x.chosen.val.length = 4 * nb ∧ (n = 12 → Chosen V nb x.chosen.val)
  copied : 5 ≤ n → ∃ pre, pre ++ copyLabs V.k <+: before V 5 ∧ x.copied.first.val = next V pre
theorem Blocks.relax {l st rdy} (b : Blocks V R nb p l st rdy) : Blocks V R nb p l st False :=
  All.imp b fun _ _ _ x => { x with product := fun h => ⟨(x.product h).1, False.elim⟩, nonces := fun h => ⟨(x.nonces h).1, False.elim⟩ }
theorem Noises.relax {l pa cs r lv rw rc ls} (b : Noises V R nb p l pa cs r lv rw rc ls) : Noises V R nb p l pa cs r lv False False ls :=
  All.imp b fun _ _ _ x => { x with
    pairs := ⟨x.pairs.1, fun u h => ⟨(x.pairs.2 u h).1, False.elim⟩⟩
    sets := ⟨x.sets.1, fun c y h f => ⟨(x.sets.2 c y h f).1, False.elim⟩⟩
    cmps := x.cmps.imp fun _ _ z => ⟨z.1, fun j h => ⟨⟨(z.2 j h).1.1, False.elim⟩, fun e => ⟨((z.2 j h).2 e).1, False.elim⟩⟩⟩ }
theorem Core.ready {rdy} (I : Core V R nb n x p rdy) (w : p.waiting.val = []) : Core V R nb n x p True :=
  { I with blocks := All.imp I.blocks fun _ _ _ x => x.ready w, noise := All.imp I.noise fun _ _ _ x => x.ready w }
theorem pre_of {a l t : List Lab} (e : a = l) (h : a <+: t) : l <+: t := e ▸ h
theorem noRows_copies (k) : NoRows (copyLabs k) := .of fun _ e _ e' => by
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 e
  cases e'; exact ⟨fun _ _ => nofun, fun _ _ _ => nofun⟩
theorem noRows_signs (b : Fin 8) : NoRows (ties n fun g => .sg b (.ofNat _ g)) := .ties fun _ => ⟨fun _ _ => nofun, fun _ _ _ => nofun⟩
theorem noRows_goods : NoRows (each n fun a => [.good (.try (tn a) 0), .good (.try (tn a) 1)]) :=
  .each fun _ => .of fun _ e _ e' => by subst e'; simp at e

variable [Ext]
theorem Core.mono {rdy} (I : Core V R nb n x p rdy) (l : Later R p p') : Core V R nb n x p' rdy :=
  { I with fixed := I.fixed.mono l, blocks := I.blocks.mono l, noise := I.noise.mono l }
/-- What a round gives. -/
def Done (V : View) (R : Run) (nb n c : ℕ) (x : batch.program.BatchProgram) (p : program.Program)
    (y : batch.program.BatchProgram × program.Program) : Prop :=
  Later R p y.2 ∧ St V R y.2 (before V (n + 1)) (before V n).length (c + 2 ^ 26) ∧ y.1.round = x.round ∧
    Core V R nb (n + 1) y.1 y.2 False
variable (T : Told V R) (hV : V.k = .batch nb) (hc : c + 2 ^ 26 < 2 ^ 31)
include hV in
theorem next_round (hn : 4 ≤ n) : before V (n + 1) = before V n ++ batchRound nb V n := by
  rw [before_succ hn, round]; simp only [hV]
include T hV hc
theorem round_1_spec {rdy} (s : St V R p (before V 4) (before V 4).length c) (I : Core V R nb 4 x p rdy) :
    x.round_1 p ⦃ Done V R nb 4 c x p ⦄ := by
  obtain ⟨h8, -, ten⟩ := eight T hV
  have E := next_round hV (n := 4) le_rfl
  simp only [batchRound, ← hV, ← List.append_assoc] at E
  rw [List.append_assoc _ (keyTies 3), ← copyLabs] at E
  have P8 := pre_of E (before_mono (m := 10) (by norm_num) (by norm_num))
  have P7 := pre_left P8; have P6 := pre_left P7; have P5 := pre_left P6; have P4 := pre_left P5; have P3 := pre_left P4
  have na : (alloc.vec.Vec.len x.noise).val = 4 * nb := by simpa using I.noise.1
  simp only [batch.program.BatchProgram.round_1, batch.program.BatchProgram.attempts, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (link_keys_spec T s (show AllCarried V x.sets.val _ from I.sets) ((pre_left P3).trans ten) (by omega)) ?_
  rintro ⟨q1, s1⟩ ⟨g1, a1⟩
  dsimp only at g1 a1
  refine spec_bind (loading_first T g1.st (I.fixed.loading.mono g1.later) (by simpa using a1) (P3.trans ten) (by omega)) ?_
  rintro ⟨q2, s2⟩ ⟨g2, a2⟩
  dsimp only at g2 a2
  have l2 := g1.later.trans g2.later
  refine spec_bind (loading_m T.valid g2.st.good g2.st.oneAt (I.fixed.loading.mono l2) (by simpa using a2) (g2.st.room (by omega))) ?_
  rintro ⟨m, q3⟩ ⟨g3, hm⟩
  dsimp only at g3 hm
  have g3 := g2.st.quiet g3.quiet
  obtain ⟨hm, rm⟩ := hm.means T g3.st0
  have l3 := l2.trans g3.later
  unfold moulin_core.dist.COORDINATES
  refine spec_bind (m_slice g3.st0.good.toFormed hm (s := 0#usize) (e := 2816#usize) (by simp) (by simp)) fun w hw => ?_
  refine spec_bind (copies_carried T g3.st0 (I.fixed.mono l3).set (hw.1.ext fun i _ => by rw [show (0#usize).val + i = i by simp]) (hw.2 rm) (P4.trans ten) (by omega)) ?_
  rintro ⟨_, q4⟩ ⟨g4, o, eo, rfl⟩
  dsimp only at g4
  have l4 := l3.trans g4.later
  refine spec_bind (multiply_loop T g4.st hV (by omega) (by simpa using I.blocks.1) (I.blocks.mono l4) (P5.trans ten)) ?_
  rintro ⟨v2, q5⟩ ⟨g5, b5⟩
  dsimp only at g5 b5
  have l45 := g4.later.trans g5.later
  refine spec_bind (gram_loop T g5.st hV (by omega) na
    (by simpa using (a2.frame (noRows_copies _)).frame (.each fun _ => noRows_twins _)) (hm.mono l45) (rm.mono hm.valid l45)
    (P6.trans ten)) ?_
  rintro ⟨v3, q6⟩ ⟨g6, a6⟩
  dsimp only at g6 a6
  refine spec_bind (cover_loop T g6.st hV (by omega) na a6 (P7.trans ten)) ?_
  rintro ⟨v4, q7⟩ ⟨g7, a7⟩
  dsimp only at g7 a7
  have l57 := g6.later.trans g7.later
  have l7 := (l4.trans g5.later).trans l57
  refine spec_bind (pairs_loop T g7.st hV (by omega) na (I.noise.mono l7) P8) ?_
  rintro ⟨v5, q8⟩ ⟨g8, n8⟩
  dsimp only at g8 n8
  have l8 := l7.trans g8.later
  exact spec.ret ⟨l8, E ▸ g8.st.weaken (by omega), rfl, (I.fixed.mono l8).set, I.squares,
    E ▸ a7.frame (.each fun _ => .each fun _ => noRows_pairs _), b5.mono (l57.trans g8.later), n8.relax, ⟨I.chosen.1, nofun⟩,
    fun _ => ⟨_, pre_left (pre_left (pre_left (pre_left (pre_of E List.prefix_rfl)))), eo⟩⟩
theorem round_2_spec (s : St V R p (before V 5) (before V 5).length c) (I : Core V R nb 5 x p True) :
    x.round_2 p ⦃ Done V R nb 5 c x p ⦄ := by
  obtain ⟨h8, -, ten⟩ := eight T hV
  have E := next_round hV (n := 5) (by norm_num)
  simp only [batchRound, ← List.append_assoc] at E
  have P4 := pre_of E (before_mono (m := 10) (by norm_num) (by norm_num))
  have P3 := pre_left P4; have P2 := pre_left P3; have P1 := pre_left P2
  simp only [batch.program.BatchProgram.round_2, batch.program.BatchProgram.attempts, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (loading_second T s I.fixed.loading (show AllCarried V x.sets.val _ from I.sets) (P1.trans ten) (fun r _ => ?_) (by omega)) ?_
  · rw [List.take_length]
    refine ⟨fun i hi => (mem_before T.valid).2 ⟨hi, ?_⟩, fun u l hi => (mem_before T.valid).2 ⟨hi, ?_⟩⟩
    · simp [Lab.round, Mask.round, RowId.at, hV]
    · have := hi.2.1
      simp only [Lab.round, Mask.round] at this ⊢
      split_ifs at this ⊢ <;> omega
  rintro ⟨q1, s1⟩ ⟨g1, a1⟩
  dsimp only at g1 a1
  refine spec_bind (mix_loop T g1.st hV (by omega) I.squares (by simpa using I.blocks.1) (I.blocks.mono g1.later) (P2.trans ten)) ?_
  rintro ⟨v1, q2⟩ ⟨g2, b2⟩
  dsimp only at g2 b2
  have l2 := g1.later.trans g2.later
  refine spec_bind (start_loop T g2.st hV (by omega) (by simpa using I.noise.1) (I.noise.mono l2) P2) ?_
  rintro ⟨v2, q3⟩ ⟨g3, n3⟩
  dsimp only at g3 n3
  refine spec_bind (compare_spec T g3.st0 hV (by omega) (r := 0) (by norm_num) rfl n3 P3) ?_
  rintro ⟨_, q4⟩ ⟨v3, rfl, g4, n4⟩
  dsimp only at g4 n4
  refine spec_mono (first_loop T g4.st hV (by omega) (by simpa using n4.1) n4 P4) ?_
  rintro ⟨_, q5⟩ ⟨v4, rfl, g5, n5⟩
  dsimp only at v4 g5 n5
  have l35 := (g3.later.trans g4.later).trans g5.later
  have l5 := l2.trans l35
  exact ⟨l5, E ▸ g5.st.weaken (by omega), rfl, (I.fixed.mono l5).set, I.squares,
    E ▸ by simpa using ((a1.frame (.each fun _ => noRows_signs _)).frame
      (.each fun _ => noRows_round _ _)).frame (.each fun _ => noRows_joins _ _),
    b2.mono l35, n5.relax, ⟨I.chosen.1, nofun⟩, fun _ => I.copied le_rfl⟩
theorem round_3_spec (s : St V R p (before V 6) (before V 6).length c) (I : Core V R nb 6 x p True) :
    x.round_3 p ⦃ Done V R nb 6 c x p ⦄ := by
  obtain ⟨h8, -, ten⟩ := eight T hV
  have E := next_round hV (n := 6) (by norm_num)
  simp only [batchRound, ← List.append_assoc] at E
  have P3 := pre_of E (before_mono (m := 10) (by norm_num) (by norm_num))
  have P2 := pre_left P3; have P1 := pre_left P2
  simp only [batch.program.BatchProgram.round_3, batch.program.BatchProgram.attempts, bind_tc_ok]
  refine spec_bind (nonce_loop T s hV (by omega) (by simpa using I.noise.1) I.sets I.blocks (P1.trans ten)) ?_
  rintro ⟨_, q1⟩ ⟨v1, rfl, g1, a1⟩
  dsimp only at g1 a1
  refine spec_bind (compare_spec T g1.st hV (by omega) (r := 1) (by norm_num) rfl (I.noise.mono g1.later) P2) ?_
  rintro ⟨_, q2⟩ ⟨v2, rfl, g2, n2⟩
  dsimp only at g2 n2
  refine spec_mono (second_loop T g2.st hV (by omega) (by simpa using n2.1) n2 P3) ?_
  rintro ⟨_, q3⟩ ⟨v3, rfl, g3, n3⟩
  dsimp only at v3 g3 n3
  have l3 := (g1.later.trans g2.later).trans g3.later
  exact ⟨l3, E ▸ g3.st.weaken (by omega), rfl, (I.fixed.mono l3).set, I.squares,
    E ▸ (a1.frame (.each fun _ => noRows_round _ _)).frame (.each fun _ => noRows_joins _ _),
    (I.blocks.mono l3).relax, n3.relax, ⟨I.chosen.1, nofun⟩, fun _ => I.copied (by norm_num)⟩
theorem round_4_spec (s : St V R p (before V 7) (before V 7).length c) (I : Core V R nb 7 x p True) :
    x.round_4 p ⦃ Done V R nb 7 c x p ⦄ := by
  obtain ⟨h8, -, ten⟩ := eight T hV
  have E := next_round hV (n := 7) (by norm_num)
  have E' := next_round hV (n := 6) (by norm_num)
  simp only [batchRound, ← List.append_assoc] at E E'
  have P2 := pre_of E (before_mono (m := 10) (by norm_num) (by norm_num))
  have P1 := pre_left P2
  obtain ⟨pre, hy, hz⟩ := I.copied (by norm_num)
  simp only [batch.program.BatchProgram.round_4, batch.program.BatchProgram.attempts, bind_tc_ok]
  refine spec_bind (cross_loop T s hV (by omega) (by simpa using I.noise.1) I.sets I.fixed rfl (pre := before V 6)
    (pre_left (pre_left (pre_of E' List.prefix_rfl))) (hy.trans (before_mono (by norm_num) (by norm_num))) hz (P1.trans ten)) ?_
  rintro ⟨_, q1⟩ ⟨v1, rfl, g1, a1⟩
  dsimp only at g1 a1
  refine spec_mono (compare_spec T g1.st hV (by omega) (r := 2) (by norm_num) rfl (I.noise.mono g1.later) P2) ?_
  rintro ⟨_, q2⟩ ⟨v2, rfl, g2, n2⟩
  dsimp only at v2 g2 n2
  have l2 := g1.later.trans g2.later
  exact ⟨l2, E ▸ g2.st.weaken (by omega), rfl, (I.fixed.mono l2).set, I.squares, E ▸ a1.frame (.each fun _ => noRows_round _ _),
    (I.blocks.mono l2).relax, n2.relax, ⟨I.chosen.1, nofun⟩, fun _ => I.copied (by norm_num)⟩
theorem round_5_spec (s : St V R p (before V 8) (before V 8).length c) (I : Core V R nb 8 x p True) :
    x.compare p ⦃ Done V R nb 8 c x p ⦄ := by
  have E : before V 9 = before V 8 ++ each (4 * nb) fun a => roundTies (cmpsOf a) 3 := next_round hV (n := 8) (by norm_num)
  refine spec_mono (compare_spec T s hV (by omega) (r := 3) (by norm_num) rfl I.noise
    (E ▸ before_mono (by norm_num) (by norm_num))) ?_
  rintro ⟨_, q⟩ ⟨v, rfl, g, n⟩
  dsimp only at v g n
  exact ⟨g.later, E ▸ g.st.weaken (by omega), rfl, (I.fixed.mono g.later).set, I.squares,
    E ▸ I.sets.frame (.each fun _ => noRows_round _ _), (I.blocks.mono g.later).relax, n.relax, ⟨I.chosen.1, nofun⟩,
    fun _ => I.copied (by norm_num)⟩
theorem round_6_spec (s : St V R p (before V 9) (before V 9).length c) (I : Core V R nb 9 x p True) :
    x.compare p ⦃ Done V R nb 9 c x p ⦄ := by
  have E : before V 10 = before V 9 ++ each (4 * nb) fun a => roundTies (cmpsOf a) 4 := next_round hV (n := 9) (by norm_num)
  refine spec_mono (compare_spec T s hV (by omega) (r := 4) (by norm_num) rfl I.noise (E ▸ List.prefix_rfl)) ?_
  rintro ⟨_, q⟩ ⟨v, rfl, g, n⟩
  dsimp only at v g n
  exact ⟨g.later, E ▸ g.st.weaken (by omega), rfl, (I.fixed.mono g.later).set, I.squares,
    E ▸ I.sets.frame (.each fun _ => noRows_round _ _), (I.blocks.mono g.later).relax, n.relax, ⟨I.chosen.1, nofun⟩,
    fun _ => I.copied (by norm_num)⟩
theorem ranges_spec (s : St V R p (before V 10) (before V 10).length c) (I : Core V R nb 10 x p True) :
    x.round_7 p ⦃ Done V R nb 10 c x p ⦄ := by
  have E : before V 11 = before V 10 ++ each (4 * nb) fun a => [.good (.try (tn a) 0), .good (.try (tn a) 1)] :=
    next_round hV (n := 10) (by norm_num)
  refine spec_mono (round_7_spec T s hV (by omega) I.noise
    (E ▸ (by rw [plan, hV]; exact before_mono (by norm_num) (show 11 ≤ 12 by norm_num)))) ?_
  rintro ⟨_, q⟩ ⟨v, rfl, g, n⟩
  dsimp only at v g n
  exact ⟨g.later, E ▸ g.st.weaken (by omega), rfl, (I.fixed.mono g.later).set, I.squares, E ▸ I.sets.frame noRows_goods,
    (I.blocks.mono g.later).relax, n.relax, ⟨I.chosen.1, nofun⟩, fun _ => I.copied (by norm_num)⟩
theorem round_8_spec (s : St V R p (before V 11) (before V 11).length c) (I : Core V R nb 11 x p True) :
    x.round_8 p ⦃ y => if V.Goods then y.1 = .Ok () ∧ Done V R nb 11 c x p y.2 else y.1 = .Err .OpenedValue ⦄ := by
  obtain ⟨h8, -, ten⟩ := eight T hV
  have E := next_round hV (n := 11) (by norm_num)
  simp only [batchRound, ← List.append_assoc] at E
  have P2 := pre_of (t := plan V) E (by rw [plan, hV]; exact List.prefix_rfl)
  have P1 := pre_left P2
  have heard (a) (ha : a < 4 * nb) (j) : Lab.good (.try (tn a) j) ∈ before V 11 :=
    (mem_before T.valid).2 ⟨(hV ▸ Ord.tn_block h8 ha : V.k.Block (tn a).1), by simp [Lab.round]⟩
  have na : (alloc.vec.Vec.len x.noise).val = 4 * nb := by simpa using I.noise.1
  simp only [batch.program.BatchProgram.round_8, batch.program.BatchProgram.attempts, bind_tc_ok, formed_spec]
  refine spec_bind (choose_loop T s hV (by omega) na I.noise I.chosen.1 (pre_left P1) (by rw [List.take_length]; exact heard)) ?_
  rintro ⟨_, sound⟩ ⟨v, rfl, ch, sd⟩
  dsimp only at sd
  by_cases good : V.Goods
  · obtain rfl := sd.2 good
    simp only [if_pos good, Std.uncurry_apply_pair, if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (sum_loop' T s hV (by omega) (x := { x with chosen := v }) na I.sets ch I.noise heard P1) ?_
    rintro ⟨_, q1⟩ ⟨v1, rfl, g1, a1⟩
    dsimp only at g1 a1
    refine spec_bind (cell_loop T g1.st hV (by omega) (x := { x with chosen := v, sets := v1 }) na a1 ch (I.noise.mono g1.later)
      (fun a ha j => List.mem_append_left _ (heard a ha j)) P2) ?_
    rintro ⟨_, q2⟩ ⟨v2, rfl, g2, a2⟩
    dsimp only at v2 g2 a2
    have l2 := g1.later.trans g2.later
    exact spec.ret ⟨rfl, l2, E ▸ g2.st.weaken (by omega), rfl, (I.fixed.mono l2).set, I.squares, E ▸ a2, (I.blocks.mono l2).relax,
      (I.noise.mono l2).relax, ⟨ch.1, fun _ => ch⟩, fun _ => I.copied (by norm_num)⟩
  · obtain rfl : sound = false := by simpa [good] using sd
    simp [if_neg good, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
end Refine.MoulinUnaided.Prog.Bat

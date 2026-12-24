import Aggregate.More.Proof.Systems
import Aggregate.Outer.Proof.Reader.SoundCore
open Aggregate.Iop.Fields Aggregate.Iop.Mod.Compiled Aggregate.Iop.WordReading Aggregate.Reader

/-! # An accepted run of the outer verifier is accepted in the game, at the systems of the other forms -/

namespace Aggregate.More
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Reader
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game wordBuild pin_mem game_some rounds_check5
open Aggregate.Iop.Mod.Compiled (kindOf pinOf)
open Aggregate.Iop.Fields (K E2 E4)

variable {D : Log}

theorem all_small : ∀ x ∈ mine, x.1.cols ≤ 64 ∧ 2 ≤ x.2.levels.length ∧ x.2.levels.length ≤ 3 ∧
    (∀ l ∈ x.2.levels, 1 ≤ l.k ∧ l.k ≤ 10) ∧
    ∀ j ∈ List.range 3, depthAt x.2 j ≤ 32 ∧ commitAt (frontRounds x.1.ly) x.2.levels j < 241 ∧
      (0 < j → 0 < commitAt (frontRounds x.1.ly) x.2.levels j) := by
  decide +kernel

theorem all_rounds : ∀ x ∈ mine,
    1 + (69 + 6 * x.1.ly.fv + x.1.ly.lf + x.1.ly.m) + levelRounds x.2.mu x.2.levels ≤ 241 := by
  decide +kernel

/-- The reading of Core5 on words fits its cells at each system, in 241 rounds at most. -/
theorem code_all (x : Pin × Kind) (hx : x ∈ mine) :
    AllFit 1280 102 (checkSteps e2 5 x.2 (frontSteps e2 e4 x.1.ly)) ∧
      rounds (checkSteps e2 5 x.2 (frontSteps e2 e4 x.1.ly)) ≤ 241 := by
  obtain ⟨h1, h2, h3, h4⟩ := all_fit x hx
  obtain ⟨-, hl⟩ := fit_levels e2 _ _ h1
  refine ⟨allFit_append.2 ⟨allFit_append.2 ⟨allFit_cons.2 ⟨(show 20 ≤ 102 by omega),
    allFit_one (show 20 ≤ 1280 by omega)⟩, fit_front e2 e4 _ h2 h3 h4⟩, hl⟩, ?_⟩
  rw [WordReading.rounds_check]
  exact all_rounds x hx

/-- An accepted run of Core5, behind the call for the id, is accepted in the game on the same values. -/
theorem core5_sound (cs : List (Pin × Kind)) (hcs : ∀ x ∈ cs, x ∈ mine) (Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4)
    (len : Cls → ℕ) {b : Cls} {kd : Kind} (hk : kindOf cs b = some kd) {com : Words Nw} {u : Val}
    (hu : D (.keys com) = some u) {st proof : List Word} (hl : st.length = len b) (h1 : st.head? = some 1)
    (hN : len b + 13 ≤ Nw) {T : Tx} {ch : Chain Srt}
    (h : (Reader.outerCheck b ((pinOf cs b).sys kd.gm (Ms b) (st.map fun w => Fields.word w.val)) kd
      (pinOf cs b).cols (List.ofFn (cv u)) st proof).Ends D (some T)) (hp : T.link.past = some ch) :
    ch.cls = b ∧ stmtOf Nw (len b) ch.start.msg = st.map (fun w => Fields.word w.val) ∧
      (game cs (wordGame Nw e2 e4 Ms len) (wordBuild cs Nw e2 e4 Ms len)).Accepted D
        ⟨ch, cut [], com, T.rows, T.nodes⟩ := by
  unfold Reader.outerCheck at h
  dsimp only at h
  split at h
  swap
  · cases h
  obtain ⟨r, h', e⟩ := Calls.ends_bind.1 h
  clear h
  obtain ⟨⟨_, T⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 (show r.map Prod.snd = some T from e)
  have hm := pin_mem hcs hk
  obtain ⟨p1, p2, p3, p4, p5⟩ := all_small _ hm
  obtain ⟨q1, q5⟩ := code_all _ hm
  obtain ⟨x, root, y, a0, a1, a2, a3, a4, a5⟩ := after_sound h' rfl (fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩)
    (p1.trans (by unfold Nw; omega)) (fit_levels e2 _ _ (all_fit _ hm).1).1 q1 p4 ⟨p2, p3.trans (by omega)⟩
  simp only at p2 p3 p4 p5 q5 a0 a5
  have hh : hist D T.link = told D ch := by rw [hist, hp]; rfl
  obtain ⟨i1, i2, i3⟩ := a3.2.1 (fun _ e => by cases e) ch hp
  obtain rfl : ch.cls = b := i2.trans a3.1
  have hlen : (told D ch).length = rounds (checkSteps e2 5 kd (frontSteps e2 e4 (pinOf cs ch.cls).ly)) := by
    rw [← hh, a3.2.2]; exact Nat.zero_add _
  have hfr : rounds (frontSteps e2 e4 (pinOf cs ch.cls).ly) = frontRounds (pinOf cs ch.cls).ly := by
    rw [rounds_front, frontRounds]; omega
  rw [hh] at a0 a1 a2 a5
  have hl16 : (told D ch).length ≤ 2 ^ 16 := hlen ▸ q5.trans (by norm_num)
  obtain ⟨s0, st, rfl⟩ : ∃ a l, st = a :: l := by
    cases st
    · cases h1
    · exact ⟨_, _, rfl⟩
  obtain rfl : s0 = 1 := Option.some.inj h1
  simp only [List.length_cons, List.tail_cons] at hl a0
  have m0 : ch.start.msg = cut (List.ofFn (cv u) ++ 0 :: st ++ x :: List.ofFn root) := by
    obtain ⟨y', e⟩ := told_head (D := D) ch
    exact congrArg Prod.fst (Option.some.inj (e.symm.trans a0))
  have hst : stmtOf Nw (len ch.cls) ch.start.msg = (1 :: st).map fun w => Fields.word w.val := by
    rw [stmtOf, List.map_cons, ← hl, m0]
    refine List.cons_eq_cons.2 ⟨word_one.symm, ?_⟩
    · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.length_map] at h2
      simp only [List.getElem_map, List.getElem_range]
      rw [cut_at _ (by omega), List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp; omega)]
      simp [-List.ofFn_succ, show 9 + i - 8 = i + 1 by omega, h2]
  refine ⟨rfl, hst, ?_⟩
  set G := game cs (wordGame Nw e2 e4 Ms len) (wordBuild cs Nw e2 e4 Ms len) with hG
  have hV : G.V ch.cls = ((checkOf cs (wordBuild cs Nw e2 e4 Ms len) ch.cls).reading 5 Fields.cm kd).V (cut []) :=
    game_some cs _ _ hk
  obtain ⟨l1, l2⟩ := linked_of G rfl ch i1 hl16
  have hcell := fun r a => cell_of ch r a i1 hl16
  -- Each tree's root lies in the message of its round.
  have hroot : ∀ j < kd.levels.length, ∃ rt, Planted D T (treeOf j) (depthAt kd j) (wordsAt (pinOf cs ch.cls).cols kd j) rt ∧
      ∀ (hh : Fin 256) (i : Index) (d : Dig), Placed T.nodes (treeOf j) (depthAt kd j) rt hh.val i d →
        ∃ c', ((⟨ch, cut [], com, T.rows, T.nodes⟩ : Run Srt).Hashes c' ∨ c' ∈ ch.cells) ∧
          G.field c' (.pos ⟨treeOf j, hh, i⟩) = some (.inl d) := fun j hj => by
    obtain ⟨rt, b1, b2, b3⟩ := a5 j hj
    obtain ⟨c1, c2, c3⟩ := p5 j (List.mem_range.2 (by omega))
    refine ⟨rt, b1, ?_⟩
    rintro hh i d (⟨e1, rfl, rfl⟩ | ⟨p, a, b, e1, e2, e3, e4, rfl⟩)
    · obtain ⟨a, f1, f2⟩ : ∃ a ∈ (told D ch)[commitAt (frontRounds (pinOf cs ch.cls).ly) kd.levels j]?,
          ∀ k : Fin 4, a.1.at ((if j = 0 then 9 + len ch.cls else 0) + k) = d k := by
        rcases Nat.eq_zero_or_pos j with rfl | hj'
        · refine ⟨_, a0, fun k => ?_⟩
          have := k.2
          rw [if_pos rfl, cut_at _ (by omega), List.getD_append_right _ _ _ _ (by simp; omega), b2 rfl]
          rw [List.length_append, List.length_ofFn, List.length_cons,
            show 9 + len ch.cls + k - (8 + (st.length + 1)) = k + 1 by omega]
          simp [-List.ofFn_succ]
        · simp only [if_neg hj'.ne', Nat.zero_add, ← hfr]
          exact b3 hj'
      obtain ⟨k, f3⟩ := hcell _ a f1
      refine ⟨_, .inr f3, ?_⟩
      have hlv := levelOf_treeOf (show kd.levels.length ≤ 241 by omega) hj
      rw [Game.field, if_pos]
      · refine congrArg (fun z => some (Sum.inl z)) (funext fun k => ?_)
        rw [hV, ← f2 k]
        show a.1.at ((if _ then _ else _) + _) = _
        congr 2
        refine if_congr ⟨fun e => ?_, fun e => by subst e; rfl⟩ rfl rfl
        by_contra hj'
        have := congrArg Fin.val e
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact (c3 (by omega)).ne' this
      · rw [hV]
        refine ⟨?_, Fin.ext ?_, rfl⟩
        · show (levelOf _ _).map _ = _
          rw [hlv]
          simp [checkOf]
        · show hh.val = ((levelOf _ _).elim 0 _ : Fin 256).val
          rw [hlv, e1]
          exact (Nat.mod_eq_of_lt (by omega)).symm
    · exact ⟨.node p a b, .inl e1, by rw [Game.field, if_pos ⟨e2, e3, e4⟩]⟩
  have hsome : ∀ tree, ¬ Bare T tree → ∃ j < kd.levels.length, tree = treeOf j := fun tree hb => by
    by_contra hn
    exact hb (a4 tree fun j hj e => hn ⟨j, hj, e⟩)
  refine ⟨⟨l1, ?_, ?_⟩, _, i3, ?_⟩
  · show ch.num.val + 1 = _
    rw [l2, hlen, rounds_check5 hcs _ _ hk, WordReading.rounds_check, ← WordReading.rounds_levels e2 5, frontRounds]
    have : ∀ (ls : List Lv) (n : ℕ), levelRounds n ls = runsFrom n ls := by
      intro ls
      induction ls with
      | nil => exact fun _ => rfl
      | cons l ls ih =>
        intro n
        cases ls
        · rw [levelRounds, runsFrom]; omega
        · rw [levelRounds, runsFrom, ih]; omega
    rw [WordReading.rounds_levels, this]
    omega
  · rintro (⟨tree, i, row⟩ | ⟨p, a, b⟩ | l | _) hc
    · obtain ⟨j, hj, rfl⟩ := hsome tree fun hb => by cases (hb.1 i).symm.trans hc
      obtain ⟨rt, b1, b2⟩ := hroot j hj
      obtain ⟨c1, v, c2, c3⟩ := b1.1 i row hc
      obtain ⟨c', c4, c5⟩ := b2 0 i _ c3
      refine ⟨?_, v, c', c2, c4, c5⟩
      show row.1.length = (G.V ch.cls).rowLen _ _
      rw [hV, c1]
      show _ = (levelOf _ _).elim 0 _
      rw [levelOf_treeOf (show kd.levels.length ≤ 241 by omega) hj]
      rfl
    · obtain ⟨j, hj, e⟩ := hsome p.tree fun hb => by cases (hb.2 p rfl).symm.trans hc
      obtain ⟨rt, b1, b2⟩ := hroot j hj
      obtain ⟨c1, v, c2, c3⟩ := b1.2 p a b e hc
      obtain ⟨c', c4, c5⟩ := b2 p.height p.index _ c3
      exact ⟨c1, v, c', c2, c4, by rw [← e] at c5; exact c5⟩
    · obtain rfl : l = com := hc
      obtain ⟨k, f3⟩ := hcell 0 _ a0
      refine ⟨trivial, u, _, hu, .inr f3, ?_⟩
      rw [Cell.label, Game.field, if_pos (by rfl), hV]
      refine congrArg (fun z => some (Sum.inr z)) (funext fun j => ?_)
      have := j.2
      show (cut _).at j = cv u j
      rw [cut_at _ (by unfold Nw; omega), List.append_assoc, List.getD_append _ _ _ _ (by simp)]
      simp [-List.ofFn_succ]
    · exact hc.elim
  · show (G.V ch.cls).checks com (_ ++ [(ch.msg, _)]) (cut []) T.rows
    rw [past_told G rfl ch _ i1 i3, hV]
    obtain ⟨y', e⟩ := told_head (D := D) ch
    have hq : (wordBuild cs Nw e2 e4 Ms len).q ch.cls com ch.start.msg = codeQ e2 e4 5 1280 102
        ((pinOf cs ch.cls).sys kd.gm (Ms ch.cls) ((1 :: st).map fun w => Fields.word w.val)) Reader.cm kd := by
      rw [← hst]
      show (kindOf cs ch.cls).elim _ _ = _
      rw [hk]
      rfl
    have hw : ((checkOf cs (wordBuild cs Nw e2 e4 Ms len) ch.cls).reading 5 Fields.cm kd).hashed (cut []) T.rows =
        wsOf (pinOf cs ch.cls).cols T := by
      funext i x j
      show (if i = 0 then _ else _ : ℕ → E2) j = if i = 0 then _ else _
      split <;> rfl
    refine ⟨(ch.start.msg, y'), by rw [Option.mem_def, List.head?_eq_getElem?, e], ?_⟩
    rw [hw]
    show FlatQ.Accepts _ ((wordBuild cs Nw e2 e4 Ms len).q ch.cls com ch.start.msg) _ _ ∧
      ∀ p ∈ FlatQ.places _ _ _ ((wordBuild cs Nw e2 e4 Ms len).q ch.cls com ch.start.msg), _
    rw [hq]
    exact ⟨a1, a2⟩
end Aggregate.More

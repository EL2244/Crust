import Aggregate.Outer.Proof.PinnedReading.Top
import Aggregate.Outer.Proof.Reader.SoundLevels
open Aggregate.Iop.CompileOuter Aggregate.Iop.Fields Aggregate.Iop.Keccak Aggregate.Iop.WordReading

namespace Aggregate.Reader
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Fields (K E2 E4)

variable {D : Log}

theorem told_ne : ∀ ch : Chain Srt, 1 ≤ (told D ch).length
  | .first _ _ => le_rfl
  | .next _ _ _ _ => by simp [told]

theorem told_head : ∀ ch : Chain Srt, ∃ y, (told D ch)[0]? = some (ch.start.msg, y)
  | .first _ _ => ⟨_, rfl⟩
  | .next ch _ _ _ => by
    obtain ⟨y, h⟩ := told_head ch
    exact ⟨y, by rw [told, List.getElem?_append_left (told_ne ch), h]; rfl⟩

theorem linked_of (G : Game Srt) (hG : G.cv = cv) : ∀ ch : Chain Srt, Chained D ch → (told D ch).length ≤ 2 ^ 16 →
    G.Linked D ch ∧ ch.num.val + 1 = (told D ch).length
  | .first _ _, _, _ => ⟨trivial, rfl⟩
  | .next ch i k m, ⟨h1, h2, h3⟩, h => by
    simp only [told, List.length_append, List.length_singleton] at h ⊢
    obtain ⟨a1, a2⟩ := linked_of G hG ch h1 (by omega)
    have e : i.val = ch.num.val + 1 := by
      rw [h2, Fin.val_add]
      exact Nat.mod_eq_of_lt (by show ch.num.val + 1 < 2 ^ 16; omega)
    exact ⟨⟨a1, e, hG ▸ h3⟩, by rw [← a2, ← e]; rfl⟩

theorem past_told (G : Game Srt) (hG : G.stream = stream) : ∀ (ch : Chain Srt) (u : Val), Chained D ch →
    D ch.last = some u → ((G.past D ch).map fun a => (a.1.msg, a.2)) ++ [(ch.msg, G.stream u)] = told D ch
  | .first _ _, u, _, h => by rw [told, h, hG]; rfl
  | .next ch i k m, u, ⟨h1, _, v, h3, _⟩, h => by
    rw [told, h, ← past_told G hG ch v h1 h3, Game.past, h3, hG, List.map_append]
    rfl

theorem cell_of : ∀ (ch : Chain Srt) (r : ℕ) (a : Words Nw × Str), Chained D ch → (told D ch).length ≤ 2 ^ 16 →
    (told D ch)[r]? = some a → ∃ k, Cell.round ch.cls (Fin.ofNat _ r) k a.1 ∈ ch.cells
  | .first c m, r, a, _, _, h => by
    rcases r with _ | r
    · obtain rfl := Option.some.inj h
      exact ⟨_, List.mem_singleton_self _⟩
    · simp [told] at h
  | .next ch i k m, r, a, h1, hl, h => by
    have e := (linked_of (wordGame Nw e2 e4 0 0) rfl _ h1 hl).2
    simp only [told, List.length_append, List.length_singleton] at hl e
    rw [told] at h
    by_cases hr : r < (told D ch).length
    · rw [List.getElem?_append_left hr] at h
      obtain ⟨k', hk⟩ := cell_of ch r a h1.1 (by omega) h
      exact ⟨k', List.mem_cons_of_mem _ hk⟩
    · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at h
      split at h
      · obtain rfl := Option.some.inj h
        have : i = Fin.ofNat _ r := Fin.ext (by
          have : (Chain.next ch i k m : Chain Srt).num.val = i.val := rfl
          rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        exact ⟨k, this ▸ List.mem_cons_self⟩
      · cases h

theorem single_right : ∀ {a b : List Step}, Single (a ++ b) → Single b
  | [], _, h => h
  | .draw _ :: a, _, h => single_right (a := a) h
  | .msg _ :: _, _, h => single_right (single_tail h).1

theorem levels_loud (before : ℕ) : ∀ ls : List Lv, ls ≠ [] → ¬ NoSend (levelSteps e2 5 before ls)
  | [lv], _ => by rw [levelSteps]; cases lv.k - 1 <;> exact id
  | lv :: _ :: _, _ => by rw [levelSteps]; cases lv.k - 1 <;> exact id

theorem after_sound {S : Sys K E2 E4} {kd : Kind} {cols : ℕ} {t T : Tx}
    (h : Yields D (afterStatement S kd cols) t () T) (hp : t.link.past = none) (hb : ∀ tree, Bare t tree)
    (hc : cols ≤ Nw) (hs : Shallow kd.mu kd.levels)
    (hf : AllFit 1280 102 (checkSteps e2 5 kd (frontSteps e2 e4 S.ly))) (hk : ∀ l ∈ kd.levels, 1 ≤ l.k ∧ l.k ≤ 10)
    (hn : 2 ≤ kd.levels.length ∧ kd.levels.length ≤ 241) :
    ∃ (x : Word) (root : Dig) (y : Str), (hist D T.link)[0]? = some (cut (t.link.msg ++ x :: List.ofFn root), y) ∧
      (codeQ e2 e4 5 1280 102 S cm kd).Accepts (wsOf cols T) (parsed (hist D T.link)) (items (cut [])) ∧
      (codeQ e2 e4 5 1280 102 S cm kd).places (wsOf cols T) (parsed (hist D T.link)) (items (cut [])) ⊆ placesOf T ∧
      Grows D t.link T.link (WordReading.rounds (checkSteps e2 5 kd (frontSteps e2 e4 S.ly))) ∧
      (∀ tree, (∀ j < kd.levels.length, tree ≠ treeOf j) → Bare T tree) ∧
      ∀ j < kd.levels.length, ∃ rt, Planted D T (treeOf j) (depthAt kd j) (wordsAt cols kd j) rt ∧
        (j = 0 → rt = root) ∧ (0 < j → ∃ a ∈ (hist D T.link)[commitAt (WordReading.rounds (frontSteps e2 e4 S.ly)) kd.levels j]?,
          ∀ k : Fin 4, a.1.at k = rt k) := by
  rw [afterStatement] at h
  simp only [yields_bind] at h
  obtain ⟨x, t1, h1, root, t2, h2, pt, t3, h3, _, t3', h3', hv, t4, h4, o, t5, h5, h6⟩ := h
  obtain ⟨_, t6, h6, h7⟩ := yields_bind.1 h6
  obtain ⟨k3, rfl⟩ := yields_need.1 h3'
  obtain ⟨-, rfl⟩ := yields_need.1 h7
  obtain ⟨w1, l1, -, e1, r1, n1⟩ := yields_recv h1
  obtain ⟨w2, l2, v2, e2', r2, n2⟩ := yields_recv h2
  have hsg := single_check e2 e4 S.ly 5 kd
  rw [codeQ, openQ]
  rw [checkSteps] at hf hsg ⊢
  simp only [List.append_assoc, allFit_append, allFit_cons] at hf hsg ⊢
  obtain ⟨⟨-, f4, -⟩, f5, f6⟩ := hf
  obtain ⟨a3, g3, m3, r3, n3, v3⟩ := draws_sound (A := Fin 5 → E2 × E2)
    (L := T.link) (ws := wsOf cols T) (P := placesOf T) h3
  obtain ⟨a4, -, g4, r4, n4, -⟩ := recv_sound (L := T.link) (ws := wsOf cols T) (P := placesOf T) h4 m3 f4
  obtain ⟨a5, g5, m5, r5, n5⟩ := walk_sound (L := T.link) (ws := wsOf cols T) (P := placesOf T)
    (k := fun o => levelsQ cm (fun p => ∑ y ∈ range (2 ^ kd.mu), eqv kd.mu p y * o.2 y) 0 kd.mu kd.levels
      (⟨o.1, [], [], [], [], pt, hv, pt, 0⟩ : St E2 5)) (rest := levelSteps e2 5 kd.mu kd.levels)
    (follows_front e2 e4 S) f5 (single_right hsg) (.inl trivial) h5
  have s5 : ∀ tree, Same t t5 tree :=
    Same.of_eq (by rw [r5, r4, r3, r2, r1]) (by rw [n5, n4, n3, n2, n1])
  obtain ⟨a6, g6, m6, s6, p6⟩ := levels_sound hc h6
    (m5.resolve_left (levels_loud _ _ (by intro e; simp [e] at hn))) hs f6 hk (by omega) (fun _ => hn.1)
    (fun j _ => (hb _).same (s5 _))
  have h0 : hist D t2.link = [] := by rw [e2', e1, hist, hp]; rfl
  have g2 : Grows D t.link t2.link 0 := by rw [e2', e1]; exact grows_msg _ _
  obtain ⟨y, v3⟩ := v3 rfl
  obtain ⟨x1, rfl⟩ : ∃ x, w1 = [x] := List.length_eq_one_iff.1 l1
  have ew : w2 = List.ofFn root := by
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, w2 = [a, b, c, d] := by
      rcases w2 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, _, rfl⟩ | cases l2
    rw [v2]; rfl
  have o3 := a4 (k := fun hv => .after (S.front (step3 S.ly)) fun o =>
    levelsQ cm (fun p => ∑ y ∈ range (2 ^ kd.mu), eqv kd.mu p y * o.2 y) 0 kd.mu kd.levels
      (⟨o.1, [], [], [], [], pt, hv, pt, 0⟩ : St E2 5)) (a5 a6)
  have o2 : Ok D T.link (wsOf cols T) (placesOf T) (readQ 1280 102 (outerCheckQ 5 cm kd (S.front (step3 S.ly)))
      ([.draw (Decode.points e2 5), .msg (Decode.points e2 5)] ++
        (frontSteps e2 e4 S.ly ++ levelSteps e2 5 kd.mu kd.levels))) t2.link := by
    rw [outerCheckQ]
    refine a3 ?_
    rw [check, if_pos k3, ret, Iop.after]
    exact o3
  obtain ⟨new, b1, -, b3, b4⟩ := o2
  rw [h0, List.nil_append] at b1
  rw [← b1, m6] at b3 b4
  have g05 := ((g2.trans g3).trans g4).trans g5
  refine ⟨x1, root, y, ?_, b3, b4, ?_, fun tree e => (hb tree).same ((s5 tree).trans (s6 tree (by simpa using e))),
    fun j hj => ?_⟩
  · obtain ⟨new, c1, -⟩ := o3
    rw [c1, v3, h0, e2', e1, ew]
    simp
  · have := g05.trans g6
    rw [rounds_append, rounds_append, WordReading.rounds_levels]
    simpa [WordReading.rounds, Nat.add_assoc] using this
  · obtain ⟨rt, p1, p2, p3⟩ := p6 j _ (List.getElem?_eq_getElem hj)
    refine ⟨rt, ?_, p2, fun hj' => ?_⟩
    · simpa [depthAt, wordsAt, List.getElem?_eq_getElem hj] using p1
    · have e : (hist D t5.link).length + CompileOuter.inner kd.levels j - 2 =
          commitAt (WordReading.rounds (frontSteps e2 e4 S.ly)) kd.levels j := by
        rw [g05.2.2, hist, hp, commitAt, if_neg (by omega), CompileOuter.inner]
        simp only [Option.elim, List.length_nil]
        omega
      exact e ▸ p3 hj'

theorem word_one : Fields.word 1 = 1 := by
  rw [Fields.word, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [if_neg (by simpa [Nat.testBit_one_eq_true_iff_self_eq_zero] using hk)]
  · simp

theorem pins_small : ∀ pc ∈ pins.zip Levels.classes, pc.1.cols ≤ 64 ∧ 2 ≤ pc.2.2.levels.length ∧
    pc.2.2.levels.length ≤ 3 ∧ (∀ l ∈ pc.2.2.levels, 1 ≤ l.k ∧ l.k ≤ 10) ∧
    ∀ j ∈ List.range 3, depthAt pc.2.2 j ≤ 32 ∧ commitAt (frontRounds pc.1.ly) pc.2.2.levels j < 241 ∧
      (0 < j → 0 < commitAt (frontRounds pc.1.ly) pc.2.2.levels j) := by
  decide +kernel

theorem outerCheck_sound (Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4) (len : Cls → ℕ) {b : Cls} {kd : Kind}
    (hk : CompileOuter.kindOf b = some kd) {com : Words Nw} {u : Val} (hu : D (.keys com) = some u) {st proof : List Word}
    (hl : st.length = len b) (h1 : st.head? = some 1) (hN : len b + 13 ≤ Nw) {T : Tx} {ch : Chain Srt}
    (h : (outerCheck b ((pinOf b).sys kd.gm (Ms b) (st.map fun w => Fields.word w.val)) kd (pinOf b).cols
      (List.ofFn (cv u)) st proof).Ends D (some T)) (hp : T.link.past = some ch) :
    ch.cls = b ∧ stmtOf Nw (len b) ch.start.msg = st.map (fun w => Fields.word w.val) ∧
      (game (wordGame Nw e2 e4 Ms len) (wordBuild Nw e2 e4 Ms len).check Fields.cm).Accepted D
        ⟨ch, cut [], com, T.rows, T.nodes⟩ := by
  rw [outerCheck] at h
  split at h
  swap
  · cases h
  obtain ⟨r, h', e⟩ := Calls.ends_bind.1 h
  clear h
  obtain ⟨⟨_, T⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 (show r.map Prod.snd = some T from e)
  have hm := pin_mem hk
  obtain ⟨p1, p2, p3, p4, p5⟩ := pins_small _ hm
  obtain ⟨q1, -, -, -, q5⟩ := (code_pins K E2 E4 e2 e4 cm).1 _ hm
    ((pinOf b).sys kd.gm (Ms b) (st.map fun w => Fields.word w.val)) rfl
  obtain ⟨x, root, y, a0, a1, a2, a3, a4, a5⟩ := after_sound h' rfl (fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩)
    (p1.trans (by unfold Nw; omega)) (fit_levels e2 _ _ (pins_fit _ hm).1).1 q1 p4 ⟨p2, p3.trans (by omega)⟩
  simp only at p2 p3 p4 p5 q5 a0 a5
  have hh : hist D T.link = told D ch := by rw [hist, hp]; rfl
  obtain ⟨i1, i2, i3⟩ := a3.2.1 (fun _ e => by cases e) ch hp
  obtain rfl : ch.cls = b := i2.trans a3.1
  have hlen : (told D ch).length = WordReading.rounds (checkSteps e2 5 kd (frontSteps e2 e4 (pinOf ch.cls).ly)) := by
    rw [← hh, a3.2.2]; exact Nat.zero_add _
  have hfr : WordReading.rounds (frontSteps e2 e4 (pinOf ch.cls).ly) = frontRounds (pinOf ch.cls).ly := by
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
  set G := game (wordGame Nw e2 e4 Ms len) (wordBuild Nw e2 e4 Ms len).check Fields.cm with hG
  have hV : G.V ch.cls = (((wordBuild Nw e2 e4 Ms len).check ch.cls).reading 5 Fields.cm kd).V (cut []) :=
    game_some _ _ _ hk
  obtain ⟨l1, l2⟩ := linked_of G rfl ch i1 hl16
  have hcell := fun r a => cell_of ch r a i1 hl16
  have hroot : ∀ j < kd.levels.length, ∃ rt, Planted D T (treeOf j) (depthAt kd j) (wordsAt (pinOf ch.cls).cols kd j) rt ∧
      ∀ (hh : Fin 256) (i : Index) (d : Dig), Placed T.nodes (treeOf j) (depthAt kd j) rt hh.val i d →
        ∃ c', ((⟨ch, cut [], com, T.rows, T.nodes⟩ : Run Srt).Hashes c' ∨ c' ∈ ch.cells) ∧
          G.field c' (.pos ⟨treeOf j, hh, i⟩) = some (.inl d) := fun j hj => by
    obtain ⟨rt, b1, b2, b3⟩ := a5 j hj
    obtain ⟨c1, c2, c3⟩ := p5 j (List.mem_range.2 (by omega))
    refine ⟨rt, b1, ?_⟩
    rintro hh i d (⟨e1, rfl, rfl⟩ | ⟨p, a, b, e1, e2, e3, e4, rfl⟩)
    · obtain ⟨a, f1, f2⟩ : ∃ a ∈ (told D ch)[commitAt (frontRounds (pinOf ch.cls).ly) kd.levels j]?,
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
          simp [Build.check]
        · show hh.val = ((levelOf _ _).elim 0 _ : Fin 256).val
          rw [hlv, e1]
          exact (Nat.mod_eq_of_lt (by omega)).symm
    · exact ⟨.node p a b, .inl e1, by rw [Game.field, if_pos ⟨e2, e3, e4⟩]⟩
  have hsome : ∀ tree, ¬ Bare T tree → ∃ j < kd.levels.length, tree = treeOf j := fun tree hb => by
    by_contra hn
    exact hb (a4 tree fun j hj e => hn ⟨j, hj, e⟩)
  refine ⟨⟨l1, ?_, ?_⟩, _, i3, ?_⟩
  · show ch.num.val + 1 = _
    rw [l2, hlen, rounds_check5 _ _ hk, WordReading.rounds_check, ← WordReading.rounds_levels e2 5, frontRounds]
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
    have hq : (wordBuild Nw e2 e4 Ms len).q ch.cls com ch.start.msg = codeQ e2 e4 5 1280 102
        ((pinOf ch.cls).sys kd.gm (Ms ch.cls) ((1 :: st).map fun w => Fields.word w.val)) cm kd := by
      rw [← hst]
      show (CompileOuter.kindOf ch.cls).elim _ _ = _
      rw [hk]
      rfl
    have hw : (((wordBuild Nw e2 e4 Ms len).check ch.cls).reading 5 Fields.cm kd).hashed (cut []) T.rows =
        wsOf (pinOf ch.cls).cols T := by
      funext i x j
      show (if i = 0 then _ else _ : ℕ → E2) j = if i = 0 then _ else _
      split <;> rfl
    refine ⟨(ch.start.msg, y'), by rw [Option.mem_def, List.head?_eq_getElem?, e], ?_⟩
    rw [hw]
    show FlatQ.Accepts _ ((wordBuild Nw e2 e4 Ms len).q ch.cls com ch.start.msg) _ _ ∧
      ∀ p ∈ FlatQ.places _ _ _ ((wordBuild Nw e2 e4 Ms len).q ch.cls com ch.start.msg), _
    rw [hq]
    exact ⟨a1, a2⟩

end Aggregate.Reader

import Aggregate.Flat.Proof.Shape
import Aggregate.Outer.Proof.Reader.SoundCore
open Aggregate.Iop.CompileOuter Aggregate.Iop.Fields Aggregate.Iop.WordReading

/-! # An accepted run of the flat check is accepted in the game -/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Reader
open Aggregate.Iop.Fields (K E2 E4)
open Common (Bytes)

variable {D : Log}

/-- The run after the known words. -/
theorem after_sound {fr : Prot (E2 × (ℕ → E2))} {ss : List Step} {gs : List ℕ} {kd : Kind} {cols bits : ℕ} {t T : Tx}
    (h : Yields D (afterKnown fr ss gs kd cols bits) t () T) (hp : t.link.past = none) (hb : ∀ tree, Bare t tree)
    (hc : cols ≤ Nw) (hs : Shallow kd.mu kd.levels) (hF : Follows fr ss)
    (hsg : Single (checkSteps e2 5 kd ss))
    (hf : AllFit 1280 102 (checkSteps e2 5 kd ss)) (hk : ∀ l ∈ kd.levels, 1 ≤ l.k ∧ l.k ≤ 10)
    (hn : 2 ≤ kd.levels.length ∧ kd.levels.length ≤ 241) :
    ∃ (x : Word) (root : Dig) (y : Str), (hist D T.link)[0]? = some (cut (t.link.msg ++ x :: List.ofFn root), y) ∧
      (openQ e2 5 1280 102 Reader.cm kd fr ss).Accepts (wsOf cols T) (parsed (hist D T.link)) (items (cut [])) ∧
      (openQ e2 5 1280 102 Reader.cm kd fr ss).places (wsOf cols T) (parsed (hist D T.link)) (items (cut [])) ⊆
        placesOf T ∧
      Grows D t.link T.link (rounds (checkSteps e2 5 kd ss)) ∧
      (∀ tree, (∀ j < kd.levels.length, tree ≠ treeOf j) → Bare T tree) ∧
      ∀ j < kd.levels.length, ∃ rt, Planted D T (treeOf j) (depthAt kd j) (wordsAt cols kd j) rt ∧
        (j = 0 → rt = root) ∧ (0 < j → ∃ a ∈ (hist D T.link)[commitAt (rounds ss) kd.levels j]?,
          ∀ k : Fin 4, a.1.at k = rt k) := by
  rw [afterKnown] at h
  simp only [yields_bind] at h
  obtain ⟨x, t1, h1, root, t2, h2, pt, t3, h3, _, t3', h3', hv, t4, h4, o, t5, h5, h6⟩ := h
  obtain ⟨_, t6, h6, h7⟩ := yields_bind.1 h6
  obtain ⟨k3, rfl⟩ := yields_need.1 h3'
  obtain ⟨-, rfl⟩ := yields_need.1 h7
  obtain ⟨w1, l1, -, e1, r1, n1⟩ := yields_recv h1
  obtain ⟨w2, l2, v2, e2', r2, n2⟩ := yields_recv h2
  rw [openQ]
  rw [checkSteps] at hf hsg ⊢
  simp only [List.append_assoc, allFit_append, allFit_cons] at hf hsg ⊢
  obtain ⟨⟨-, f4, -⟩, f5, f6⟩ := hf
  obtain ⟨a3, g3, m3, r3, n3, v3⟩ := draws_sound (A := Fin 5 → E2 × E2)
    (L := T.link) (ws := wsOf cols T) (P := placesOf T) h3
  obtain ⟨a4, -, g4, r4, n4, -⟩ := recv_sound (L := T.link) (ws := wsOf cols T) (P := placesOf T) h4 m3 f4
  have loud : NoSend (ss ++ levelSteps e2 5 kd.mu kd.levels) := by
    cases e : ss ++ levelSteps e2 5 kd.mu kd.levels with
    | nil => trivial
    | cons s l => rw [e] at hsg; exact (single_tail (ss := s :: l) hsg).2
  obtain ⟨a5, g5, m5, r5, n5⟩ := walk_sound (L := T.link) (ws := wsOf cols T) (P := placesOf T)
    (k := fun o => levelsQ Reader.cm (fun p => ∑ y ∈ range (2 ^ kd.mu), eqv kd.mu p y * o.2 y) 0 kd.mu kd.levels
      (⟨o.1, [], [], [], [], pt, hv, pt, 0⟩ : St E2 5)) (rest := levelSteps e2 5 kd.mu kd.levels)
    hF f5 (single_right hsg) (.inl loud) h5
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
  have o3 := a4 (k := fun hv => .after fr fun o =>
    levelsQ Reader.cm (fun p => ∑ y ∈ range (2 ^ kd.mu), eqv kd.mu p y * o.2 y) 0 kd.mu kd.levels
      (⟨o.1, [], [], [], [], pt, hv, pt, 0⟩ : St E2 5)) (a5 a6)
  have o2 : Ok D T.link (wsOf cols T) (placesOf T) (readQ 1280 102 (outerCheckQ 5 Reader.cm kd fr)
      ([.draw (Decode.points e2 5), .msg (Decode.points e2 5)] ++ (ss ++ levelSteps e2 5 kd.mu kd.levels))) t2.link := by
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
    simpa [rounds, Nat.add_assoc] using this
  · obtain ⟨rt, p1, p2, p3⟩ := p6 j _ (List.getElem?_eq_getElem hj)
    refine ⟨rt, ?_, p2, fun hj' => ?_⟩
    · simpa [depthAt, wordsAt, List.getElem?_eq_getElem hj] using p1
    · have e : (hist D t5.link).length + CompileOuter.inner kd.levels j - 2 = commitAt (rounds ss) kd.levels j := by
        rw [g05.2.2, hist, hp, commitAt, if_neg (by omega), CompileOuter.inner]
        simp only [Option.elim, List.length_nil]
        omega
      exact e ▸ p3 hj'

variable {Z : Suite} {R c : ℕ}
theorem mem_of_lookup {l : List (ℕ × ℕ × ℕ × List Lv)} {b : ℕ} {y} (h : l.lookup b = some y) : (b, y) ∈ l := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
  rw [e]; simp

/-- The verifier of a system in the game. -/
theorem game_V {b : Cls} {y} (h : Z.systems.lookup b.val = some y) : Z.game.V b =
    { ((Z.reading b y).reading 5 Fields.cm (kind y)).V (cut []) with
      rowLen := fun m t => if t = 1 then (Z.slots b m + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6)
        else (((Z.reading b y).reading 5 Fields.cm (kind y)).V (cut [])).rowLen m t } := by
  simp only [Suite.game, h, Option.elim_some]

theorem rounds_V (hZ : Z.Numbers R c) {b : Cls} {y} (h : Z.systems.lookup b.val = some y) :
    (Z.game.V b).rounds = rounds (checkSteps e2 5 (kind y) (Z.steps y)) := by
  have hn := (hZ.2 _ (mem_of_lookup h)).2.1.2.1
  rw [game_V h]
  show (linesCheck _ 5 (kind y) (List.replicate _ _)).length = _
  rw [length_linesCheck _ 5 (by intro e; simp [kind] at e; simp [e] at hn), List.length_replicate, checkSteps,
    rounds_append, rounds_append, WordReading.rounds_levels]
  have : ∀ (ls : List Lv) (n : ℕ), levelRounds n ls = runsFrom n ls := by
    intro ls
    induction ls with
    | nil => exact fun _ => rfl
    | cons l ls ih =>
      intro n
      cases ls
      · rw [levelRounds, runsFrom]; omega
      · rw [levelRounds, runsFrom, ih]; omega
  rw [this]
  show rounds (Z.steps y) + _ + 1 = 1 + _ + _
  omega

/-- An accepted run, behind the call on the keys, is accepted in the game on the same values. -/
theorem run_sound (hZ : Z.Numbers R c) {b : Cls} {y} (hy : Z.systems.lookup b.val = some y) {fr} {s : ℕ} {l : Words Nw}
    {u : Val} (hu : D (.keys l) = some u) {rest block proof : List Word} (hN : rest.length + 13 ≤ Nw)
    (c64 : (s + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6) ≤ 64)
    (hP : ∀ tail, let m := cut (List.ofFn (cv u) ++ rest ++ tail); Z.front b y l m = fr ∧ Z.slots b m = s)
    (hF : Follows fr (Z.steps y)) {bits : ℕ} {T : Tx}
    (h : Yields D (afterKnown fr (Z.steps y) (Z.grinds y) (kind y) ((s + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6)) bits)
      ⟨⟨b, none, 0, 0, List.ofFn (cv u) ++ rest⟩, block, 0, proof, fun _ _ => none, fun _ => none⟩ () T) :
    ∃ ch ∈ T.link.past, ch.cls = b ∧ (∃ tail, ch.start.msg = cut (List.ofFn (cv u) ++ rest ++ tail)) ∧
      Z.game.Accepted D ⟨ch, cut [], l, T.rows, T.nodes⟩ := by
  have hR := hZ.1
  obtain ⟨⟨q0, q1, q5, -⟩, ⟨p1, p2, p3, p4, -, p5⟩, -⟩ := hZ.2 _ (mem_of_lookup hy)
  set cols := (s + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6) with hcols
  obtain ⟨x, root, y', a0, a1, a2, a3, a4, a5⟩ := after_sound h rfl (fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩)
    (c64.trans (by unfold Nw; omega)) (fit_levels e2 _ _ p1).1 hF (single_of _ q0) (fit_of _ q1) p4
    ⟨p2, p3.trans (by omega)⟩
  simp only at p2 p3 p4 p5 q5 a0 a5
  obtain ⟨ch, hp⟩ : ∃ ch, T.link.past = some ch := by
    cases e : T.link.past with
    | none => rw [hist, e] at a0; cases a0
    | some ch => exact ⟨ch, rfl⟩
  have hh : hist D T.link = told D ch := by rw [hist, hp]; rfl
  obtain ⟨i1, i2, i3⟩ := a3.2.1 (fun _ e => by cases e) ch hp
  obtain rfl : ch.cls = b := i2.trans a3.1
  have hlen : (told D ch).length = rounds (checkSteps e2 5 (kind y) (Z.steps y)) := by
    rw [← hh, a3.2.2]; exact Nat.zero_add _
  rw [hh] at a0 a1 a2 a5
  have hl16 : (told D ch).length ≤ 2 ^ 16 := hlen ▸ q5.trans (by omega)
  have m0 : ch.start.msg = cut (List.ofFn (cv u) ++ rest ++ x :: List.ofFn root) := by
    obtain ⟨y', e⟩ := told_head (D := D) ch
    exact congrArg Prod.fst (Option.some.inj (e.symm.trans a0))
  obtain ⟨hP', hs⟩ : Z.front ch.cls y l ch.start.msg = fr ∧ Z.slots ch.cls ch.start.msg = s := m0 ▸ hP _
  refine ⟨ch, hp, rfl, ⟨_, m0⟩, ?_⟩
  have hV := game_V hy
  obtain ⟨l1, l2⟩ := linked_of Z.game rfl ch i1 hl16
  have hcell := fun r a => cell_of ch r a i1 hl16
  have kl : (kind y).levels = y.2.2 := rfl
  have hroot : ∀ j < y.2.2.length, ∃ rt, Planted D T (treeOf j) (depthAt (kind y) j) (wordsAt cols (kind y) j) rt ∧
      ∀ (hh : Fin 256) (i : Index) (d : Dig), Placed T.nodes (treeOf j) (depthAt (kind y) j) rt hh.val i d →
        ∃ c', ((⟨ch, cut [], l, T.rows, T.nodes⟩ : Run Srt).Hashes c' ∨ c' ∈ ch.cells) ∧
          Z.game.field c' (.pos ⟨treeOf j, hh, i⟩) = some (.inl d) := fun j hj => by
    obtain ⟨rt, b1, b2, b3⟩ := a5 j hj
    obtain ⟨c1, c2, c3⟩ := p5 j (List.mem_range.2 (by omega))
    refine ⟨rt, b1, ?_⟩
    rintro hh i d (⟨e1, rfl, rfl⟩ | ⟨p, a, b, e1, e2, e3, e4, rfl⟩)
    · obtain ⟨a, f1, f2⟩ : ∃ a ∈ (told D ch)[commitAt (rounds (Z.steps y)) y.2.2 j]?,
          ∀ k : Fin 4, a.1.at ((if j = 0 then a.1.1.length - 4 else 0) + k) = d k := by
        rcases Nat.eq_zero_or_pos j with rfl | hj'
        · refine ⟨_, a0, fun k => ?_⟩
          have := k.2
          have len : (List.ofFn (cv u) ++ rest ++ x :: List.ofFn root).length = 8 + rest.length + 5 := by simp; omega
          rw [if_pos rfl, cut_whole (by rw [len]; omega), len, cut_at _ (by omega),
            List.getD_append_right _ _ _ _ (by simp; omega), b2 rfl, List.length_append, List.length_ofFn,
            show 8 + rest.length + 5 - 4 + k - (8 + rest.length) = k + 1 by omega]
          simp [-List.ofFn_succ]
        · simp only [if_neg hj'.ne', Nat.zero_add]
          exact b3 hj'
      obtain ⟨k, f3⟩ := hcell _ a f1
      refine ⟨_, .inr f3, ?_⟩
      have hlv := levelOf_treeOf (show y.2.2.length ≤ 241 by omega) hj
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
        · show (levelOf y.2.2.length _).map _ = _
          rw [hlv]
          simp [Suite.reading, kl]
        · show hh.val = ((levelOf y.2.2.length _).elim 0 _ : Fin 256).val
          rw [hlv, e1]
          exact (Nat.mod_eq_of_lt (by omega)).symm
    · exact ⟨.node p a b, .inl e1, by rw [Game.field, if_pos ⟨e2, e3, e4⟩]⟩
  have hsome : ∀ tree, ¬ Bare T tree → ∃ j < y.2.2.length, tree = treeOf j := fun tree hb => by
    by_contra hn
    exact hb (a4 tree fun j hj e => hn ⟨j, hj, e⟩)
  refine ⟨⟨l1, ?_, ?_⟩, _, i3, ?_⟩
  · show ch.num.val + 1 = _
    rw [l2, hlen, rounds_V hZ hy]
  · rintro (⟨tree, i, row⟩ | ⟨p, a, b⟩ | l' | _) hc
    · obtain ⟨j, hj, rfl⟩ := hsome tree fun hb => by cases (hb.1 i).symm.trans hc
      obtain ⟨rt, b1, b2⟩ := hroot j hj
      obtain ⟨c1, v, c2, c3⟩ := b1.1 i row hc
      obtain ⟨c', c4, c5⟩ := b2 0 i _ c3
      refine ⟨?_, v, c', c2, c4, c5⟩
      show row.1.length = (Z.game.V ch.cls).rowLen _ _
      rw [hV, c1]
      show _ = if treeOf j = 1 then _ else (levelOf y.2.2.length _).elim 0 _
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · rw [if_pos (by rfl), hs]; rfl
      · have ne : treeOf j ≠ 1 := by
          obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
          all_goals decide
        rw [if_neg ne, levelOf_treeOf (show y.2.2.length ≤ 241 by omega) hj]
        simp only [Option.elim_some, wordsAt, if_neg hj'.ne']
    · obtain ⟨j, hj, e⟩ := hsome p.tree fun hb => by cases (hb.2 p rfl).symm.trans hc
      obtain ⟨rt, b1, b2⟩ := hroot j hj
      obtain ⟨c1, v, c2, c3⟩ := b1.2 p a b e hc
      obtain ⟨c', c4, c5⟩ := b2 p.height p.index _ c3
      exact ⟨c1, v, c', c2, c4, by rw [← e] at c5; exact c5⟩
    · obtain rfl : l' = l := hc
      obtain ⟨k, f3⟩ := hcell 0 _ a0
      refine ⟨trivial, u, _, hu, .inr f3, ?_⟩
      rw [Cell.label, Game.field, if_pos (by rfl), hV]
      refine congrArg (fun z => some (Sum.inr z)) (funext fun j => ?_)
      have := j.2
      show (cut _).at j = cv u j
      rw [cut_at _ (by unfold Nw; omega), List.append_assoc, List.getD_append _ _ _ _ (by simp)]
      simp [-List.ofFn_succ]
    · exact hc.elim
  · show (Z.game.V ch.cls).checks l (_ ++ [(ch.msg, _)]) (cut []) T.rows
    rw [past_told Z.game rfl ch _ i1 i3, hV]
    obtain ⟨y', e⟩ := told_head (D := D) ch
    have hq : (Z.reading ch.cls y).q l ch.start.msg = openQ e2 5 1280 102 Reader.cm (kind y) fr (Z.steps y) := by
      rw [← hP']; rfl
    have hw : ((Z.reading ch.cls y).reading 5 Fields.cm (kind y)).hashed (cut []) T.rows = wsOf cols T := by
      funext i x j
      show (if i = 0 then _ else _ : ℕ → E2) j = if i = 0 then _ else _
      split
      · subst i
        have short : ((T.rows (treeOf 0) (leaf x)).getD (cut [])).1.length ≤ cols := by
          cases e : T.rows (treeOf 0) (leaf x) with
          | none => exact Nat.zero_le _
          | some row =>
            obtain ⟨rt, b1, -⟩ := hroot 0 (by omega)
            exact (b1.1 _ row e).1.le
        show algebraMap K E2 (if j < 64 then Fields.word (((T.rows (treeOf 0) (leaf x)).getD (cut [])).1.getD j 0) else 0) = _
        by_cases hj : j < cols
        · rw [if_pos hj, if_pos (by omega)]
        · rw [if_neg hj, List.getD_eq_default _ _ (by omega)]
          simp [Fields.word]
      · rfl
    refine ⟨(ch.start.msg, y'), by rw [Option.mem_def, List.head?_eq_getElem?, e], ?_⟩
    rw [hw]
    show FlatQ.Accepts _ ((Z.reading ch.cls y).q l ch.start.msg) _ _ ∧ ∀ p ∈ FlatQ.places _ _ _ ((Z.reading ch.cls y).q l ch.start.msg), _
    rw [hq]
    exact ⟨a1, a2⟩

end Aggregate.Flat

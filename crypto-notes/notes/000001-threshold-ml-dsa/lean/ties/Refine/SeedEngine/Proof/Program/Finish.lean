import Refine.SeedEngine.Proof.Program.Finish.Settle
import Refine.SeedEngine.Proof.Program.Finish.Weigh
import Refine.SeedEngine.Proof.Program.Finish.Link
import Refine.SeedEngine.Proof.Program.Finish.Check
import Refine.SeedEngine.Proof.Program.Even
/-! # finish computes the stages -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

theorem words_len {l : List ℕ} (h : l.length < 2 ^ 32) : (vec (l.map word)).len = word l.length := by
  rw [len_eq, vec_val (by simpa using h), List.length_map]
theorem linesIn_le (P : Plan) (r : Ring) : (linesIn P r).length ≤ P.lines.val.length := (List.length_filter_le ..).trans (by simp)
theorem size_eq (c : Program) (a b : Ring) (k l : ℕ) (hab : (linesIn c.plan a).length + (linesIn c.plan b).length < 2 ^ 32) :
    program.size (lists c.plan a b k l) = ok (word ((linesIn c.plan a).length + (linesIn c.plan b).length)) := by
  unfold program.size lists
  simp only [uncurry_apply_pair, words_len (show (linesIn c.plan a).length < 2 ^ 32 by omega),
    words_len (show (linesIn c.plan b).length < 2 ^ 32 by omega)]
  rw [add_eq] <;> rw [word_val (by omega), word_val (by omega)]
  exact hab
theorem size_none : program.size (vec [], vec [], vec [], false) = ok 0#usize := by
  unfold program.size
  simp only [uncurry_apply_pair, len_eq, vec_nil, List.length_nil]
  rw [add_eq] <;> rw [word_val (by omega)]
  · exact congrArg ok (word_eq (x := 0#usize) rfl).symm
  · omega
theorem add_nil (a : Usize) : a + 0#usize = ok a := eq_ok (by step as ⟨x, hx⟩; exact UScalar.eq_of_val_eq (by simpa using hx))
theorem short_of (h : Sound c n) (hn : n < 2 ^ 31) : Short c := fun L hL => by
  have := List.single_le_sum (l := c.plan.lines.val.map fun L => (L.count.val + 1) * (L.form.products.val.length + 1)) (by simp) _
    (List.mem_map_of_mem hL)
  have h2 := h.sums.2.2.1
  have h3 : L.form.products.val.length + 1 ≤ (L.count.val + 1) * (L.form.products.val.length + 1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem retag (h : Sound c n) {s : Usize} (hs : s.val < c.plan.terms.slots.val) (x y b) :
    Sound { c with slot := s, plan.own_wires := x, plan.weighed := y, refused := b } n :=
  ⟨h.small, h.terms, h.modes, hs, h.lengths, h.sums, h.nodes, h.publics, h.steps, h.lines, h.ties, h.numbers, h.factors, h.regions, h.stars, h.wide, h.picks, h.kind⟩
theorem weighed_le (h : Sound c n) : weighedOf c ≤ n + 1 := by
  refine max_le (max_le (by omega) (most_le fun x hx => ?_)) (most_le fun x hx => ?_)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact (h.steps s (List.mem_of_mem_filter hs)).1.trans (Nat.le_succ _)
  · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
    exact (h.readyOf_le (h.lines L hL).2.2.2.2.1).trans (Nat.le_succ _)
theorem bits_ok (h : Sound c n) : 1 ≤ (bitsOf c).val ∧ (bitsOf c).val ≤ 41 := by
  unfold bitsOf
  cases e : c.wide with
  | none => simp only [Option.getD_none]; split <;> simp
  | some b => exact h.wide b e

theorem cutRounds_steps (x : Program) : ∃ v, ∀ r, Spread.cutRounds { x with refused := r } = { x with refused := r, plan.steps := v } := by
  unfold Spread.cutRounds
  cases e : x.hides
  · exact ⟨x.plan.steps, fun r => by simp only [e, Bool.false_eq_true, if_false]⟩
  · simp only [e, if_true]
    generalize List.range' 1 x.plan.weighed.val = l
    suffices ∀ y : Program, ∃ v, ∀ r, l.foldl Spread.cutRound { y with refused := r } = { y with refused := r, plan.steps := v } by
      have := this x; rwa [show x = { x with hides := true } by rw [← e]] at this
    induction l with
    | nil => exact fun y => ⟨y.plan.steps, fun _ => rfl⟩
    | cons a l ih =>
      intro y
      obtain ⟨u, eu⟩ : ∃ u, ∀ r, Spread.cutRound { y with refused := r } a = { y with refused := r, plan.steps := u } := by
        unfold Spread.cutRound
        dsimp only
        split
        exacts [⟨_, fun _ => rfl⟩, ⟨y.plan.steps, fun _ => rfl⟩]
      obtain ⟨v, ev⟩ := ih { y with plan.steps := u }
      exact ⟨v, fun r => by rw [List.foldl_cons, eu]; exact ev r⟩
theorem finish_of (W : Words64) (hs : Sound c n) (hn : n < 2 ^ 31) (fine : Fine c)
    (cut : c.refused = false → ∀ x w, let d := settle (Spread.checked (weigh (linked (opening c)))); w.val = d.plan.weighed.val →
      parts.Program.cut_rounds { d with refused := x } w = ok (Spread.cutRounds { d with refused := x })) :
    Program.finish c = ok ((Spread.finish c).elim (.Err .Order) .Ok) := by
  have s0 := hs.need (c.plan.ties.val = [] ↔ c.plan.numbers.val = [])
  have hr := hs.modes.2.2.1
  unfold Program.finish
  have ms : _ = ok (decide (ServeOnce c.plan)) := (masks_eq s0 hn :)
  have un (p) (k : Program → Result (core.result.Result Plan Abort)) :
      (do let x ← Program.unmixed (need c p); let y ← Program.fit_loose x; k y) = k (need (need c p) (Unmixed c.plan)) := by
    rw [unmixed_eq (hs.need p), bind_tc_ok, fitLoose_eq ((hs.need p).need _), bind_tc_ok, need_need (need c p)]
    exact congrArg k (need_congr _ (by simp only [need_plan, Unmixed, Early]; tauto))
  simp only [first_eq hs, bind_tc_ok, ms, need_eq, need_plan, hr, need_need]
  rw [un]
  simp only [bind_tc_ok, need_need, fitSlots_eq]
  have fs (p : Prop) : Spread.fitSlots (need c p) = need (Spread.fitSlots c) p := by
    unfold Spread.fitSlots; rw [need_need, need_need]; exact need_congr _ and_comm
  rw [fs]
  by_cases good : (Spread.fitSlots c).refused = false ∧ (c.plan.ties.val = [] ↔ c.plan.numbers.val = []) ∧ ServeOnce c.plan ∧ Unmixed c.plan
  swap
  · rw [if_pos (by rw [Code.need_refused]; by_contra x; exact good (by simpa [and_assoc] using x)), Spread.finish,
      if_neg fun x => good ⟨x.1, x.2.1, x.2.2.2⟩]; rfl
  have fc : Spread.fitSlots c = c := need_true _ ((Build.need_refused ..).1 good.1).2
  rw [Spread.finish, Spread.closed]
  rw [fc] at good ⊢
  replace cut := cut good.1
  rw [need_true c (by simpa [and_assoc] using good.2), if_neg (by simp [good.1])]
  have ho : ({ c with plan := { c.plan with own_wires := c.plan.nodes.len }, slot := 0#usize } : Program) = opening c := by rw [len_eq]; rfl
  have i0 : Sound (opening c) n := retag hs (s := 0#usize) hs.terms.2.2.2.2.1 ..
  have e4 : (if decide (c.plan.ties.val = []) = true then ok (opening c) else Program.add_link (opening c)) = ok (linked (opening c)) := by
    unfold linked
    by_cases e : c.plan.ties.val = []
    · rw [if_pos (by simpa using e), if_neg (show ¬ (opening c).plan.ties.val ≠ [] from not_not.2 e)]
    · rw [if_neg (by simpa using e), if_pos (show (opening c).plan.ties.val ≠ [] from e), addLink_eq W i0 hn.le]
  have l0 : Late (opening c) ∧ Short (opening c) ∧ Outer (opening c) :=
    (⟨(fine.of good.1).1, short_of hs hn, (fine.of good.1).2⟩ : Late c ∧ Short c ∧ Outer c)
  obtain ⟨i1, s1, l1, l2, hi⟩ : let d := linked (opening c); Sound d (n + 2 ^ 20) ∧ d.slot = 0#usize ∧ Late d ∧ Short d ∧ Outer d := by
    unfold linked
    split
    · obtain ⟨a, b, x, y, z⟩ := link_keep i0 hn.le
      exact ⟨a, b, x l0.1, y l0.2.1, z l0.2.2⟩
    · exact ⟨i0.mono (by omega) (by omega), rfl, l0⟩
  simp only [empty_eq, bind_tc_ok, ho, e4]
  generalize linked (opening c) = d at *
  have w1 := weighed_le i1
  have wv : (weigh d).plan.weighed.val = weighedOf d := word_val (by omega)
  have i2 : Sound (weigh d) (n + 2 ^ 20 + 1) := Sound.mono (retag i1 i1.slot ..) (by omega) (by omega)
  obtain ⟨s, e5⟩ := lines_eq W i1 l2 _ ((le_max_left ..).trans_lt (show weighedOf d < 2 ^ 32 by omega))
  rw [show max _ _ = weighedOf d from rfl] at e5
  have hb : bitsOf (weigh d) = bitsOf d := rfl
  have ob := bits_ok i1
  have e6 (x : Program) (hx : x = { need { d with slot := s } (∀ L ∈ d.plan.lines.val, InShape d L) with
      plan := { d.plan with weighed := word (weighedOf d) }, slot := 0#usize }) : Program.fit_ring x (bitsOf d) = ok (weigh d) := by
    subst hx
    have : (∀ L ∈ d.plan.lines.val, ∀ k, L.ring = .Z k → k.val ≤ (bitsOf d).val) ↔
        ∀ L ∈ d.plan.lines.val, ∀ k, L.ring = .Z k → ∀ b ∈ d.wide, k.val ≤ b.val := by
      unfold bitsOf
      cases d.wide with
      | some b => simp
      | none =>
        refine iff_of_true (fun L hL k e => ?_) (by simp)
        have := (i1.lines L hL).1
        simp only [Option.getD_none]
        split
        · simp [e, RingOk, PlainRing, WideRing] at this; simpa using this.2
        · rename_i x; exact not_lt.1 fun y => x ⟨L, hL, k, e, y⟩
    rw [fitRing_eq]
    refine congrArg ok (ext'' rfl s1.symm rfl rfl rfl rfl ?_)
    simp only [weigh, Build.need_refused, this, ← and_assoc]
    simp only [need, InShape, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, forall_and, imp_and, and_assoc]
  have lv : Spread.levelsOf (weigh d) ≤ 66 := max_le (max_le (max_le (spread_length ..) (spread_length ..))
    (max_le (spread_length ..) (spread_length ..))) (spread_length ..)
  have r3 : CheckRing (.L (bitsOf d)) := .inr (.inr (.inl ⟨_, rfl, ob⟩))
  have r4 : CheckRing .Six := .inr (.inr (.inr (.inl rfl)))
  have r5 : CheckRing .Large6 := .inr (.inr (.inr (.inr rfl)))
  obtain ⟨c3, i3, k3⟩ := addCheck_eq W .Bit 256 (.inl rfl) i2 i2 (.refl _) (by omega) (by omega) lv
  obtain ⟨c4, i4, k4⟩ := addCheck_eq W .Residue 11 (.inr (.inl rfl)) i2 i3 k3 (by omega) (by omega) lv
  obtain ⟨c5, i5, k5⟩ := addCheck_eq W (.Z (bitsOf d)) 256 r3 i2 i4 k4 (by omega) (by omega) lv
  obtain ⟨c7, i7, k7⟩ := addCheck_eq W .P 6 r4 i2 i5 k5 (by omega) (by omega) lv
  obtain ⟨c6, i6, k6⟩ := addCheck_eq W .Large 1 r5 i2 i7 k7 (by omega) (by omega) lv
  rw [if_neg (by simp [Binary])] at c3 c4 c7 c6
  rw [if_pos ⟨_, rfl⟩] at c5
  unfold Spread.checked at cut ⊢
  rw [hb] at cut ⊢
  generalize Spread.check .Bit .K 256 (Spread.levelsOf (weigh d)) (weigh d) = d3 at *
  generalize Spread.check .Residue .F 11 (Spread.levelsOf (weigh d)) d3 = d4 at *
  generalize Spread.check (.Z (bitsOf d)) (.L (bitsOf d)) 256 (Spread.levelsOf (weigh d)) d4 = d5 at *
  generalize Spread.check .P .Six 6 (Spread.levelsOf (weigh d)) d5 = d7 at *
  generalize Spread.check .Large .Large6 1 (Spread.levelsOf (weigh d)) d7 = d6 at *
  have st : (settle d6).refused = false ↔ d6.refused = false ∧ (d6.plan.terms.slots.val = 1 ∧ roundsOf d6 < 65535 ∨ roundsOf d6 < 256) ∧
      d6.plan.folds.val ≠ [] :=
    Build.need_refused ..
  obtain ⟨V, eV⟩ := cutRounds_steps (settle d6)
  have eS : Spread.cutRounds (settle d6) = { settle d6 with plan.steps := V } := eV _
  generalize hC : ((settle d6).plan.covered → (∀ G ∈ (settle d6).plan.regions.val, G.family = .All) ∧
    ∀ x ∈ (settle d6).plan.nodes.val, Spread.Taken x) = Cv
  have eC (r) : Spread.fitCovering { settle d6 with refused := r, plan.steps := V } = need { settle d6 with refused := r, plan.steps := V } Cv := by
    rw [← hC]; rfl
  have fin : (Spread.fitCovering (Spread.cutRounds (settle d6))).refused = false ↔ (settle d6).refused = false ∧ Cv := by
    rw [eS, eC]; exact Build.need_refused ..
  have wlt : word (weighedOf d) < 65535#usize ↔ weighedOf d < 65535 := by
    rw [UScalar.lt_equiv, word_val (by omega)]; simp
  simp only [steps_eq i1, bind_tc_ok, e5, uncurry_eq, fitRounds_eq, need_eq, need_need, need_plan, wlt, decide_eq_true_eq]
  by_cases few : (∀ s ∈ d.plan.steps.val, s.round.val < 65535) ∧ weighedOf d < 65535
  swap
  · rw [if_pos (by rw [Code.need_refused]; exact .inr few), if_neg fun x => few ?_]
    · rfl
    have r : roundsOf d6 < 65535 := (st.1 (fin.1 x.2.2.1).1).2.1.elim (·.2) (by omega)
    refine ⟨fun s hs => lt_of_le_of_lt ((le_most (List.mem_map_of_mem (f := fun s : Step => s.round.val) (k6.steps.subset hs))).trans (le_max_right ..)) r, ?_⟩
    exact lt_of_le_of_lt (by rw [roundsOf, k6.weighed, wv]; exact le_max_left ..) r
  rw [need_true _ few]
  split
  · rename_i early
    rw [if_neg fun x => ?_]
    · rfl
    have := (Build.need_refused ..).1 (k6.refused (st.1 (fin.1 x.2.2.1).1).1)
    have e : (need { d with slot := s } (∀ L ∈ d.plan.lines.val, InShape d L)).refused = false :=
      (Build.need_refused ..).2 ⟨this.1, fun L hL => (this.2 L hL).1⟩
    exact absurd early (Bool.eq_false_iff.1 e)
  rw [if_neg (by simp [i1.kind.1])]
  simp only [need_plan, wide_eq d, Build.need_wide, bind_tc_ok]
  refine Forms.bind_eq (a := bitsOf d) (by unfold bitsOf; cases d.wide <;> rfl) (Forms.bind_eq (e6 _ rfl) ?_)
  by_cases early : (weigh d).refused = true
  · rw [if_pos early, if_neg fun x => by simpa [early] using k6.refused (st.1 (fin.1 x.2.2.1).1).1]; rfl
  rw [if_neg early]
  have z0 : (0#usize).val < 2 ^ 32 := by simp
  have vl : (word (Spread.levelsOf (weigh d))).val = Spread.levelsOf (weigh d) := word_val (by omega)
  have b1 : _ = ok (lists _ _ _ 256 0) := linesOf_eq W i2 (small := .Bit) (pack := 256#usize) (.inl rfl) (by simp) (by simp) 0#usize z0
  have b2 : _ = ok (lists _ _ _ 11 0) := linesOf_eq W i2 (small := .Residue) (pack := 11#usize) (.inr (.inl rfl)) (by simp) (by simp) 0#usize z0
  have b3 : _ = ok (lists _ _ _ 256 0) := linesOf_eq W i2 (small := .Z (bitsOf d)) (pack := 256#usize) r3 (by simp) (by simp) 0#usize z0
  have b4 : _ = ok (lists _ _ _ 6 0) := linesOf_eq W i2 (small := .P) (pack := 6#usize) r4 (by simp) (by simp) 0#usize z0
  have b5 (x y) := linesOf_none i2 (small := .Short) (whole := .P26) (by simp [RingOk, PlainRing, WideRing, Binary])
    (by simp [RingOk, PlainRing, WideRing, Binary]) (by simp) x y
  have b6 : _ = ok (lists _ _ _ 1 0) := linesOf_eq W i2 (small := .Large) (pack := 1#usize) r5 (by simp) (by simp) 0#usize z0
  have b7 : _ = ok (lists _ _ _ 256 _) := linesOf_eq W i2 (small := .Z (bitsOf d)) (pack := 256#usize) r3 (by simp) (by simp)
    (word (Spread.levelsOf (weigh d))) (by omega)
  rw [vl] at b7
  have m1 (a b k l) : (lists (weigh d).plan a b k l).2.2.1.len = word (Spread.blocks (weigh d).plan a b k l).length :=
    words_len ((spread_length ..).trans_lt (by norm_num))
  have m2 (a b k l) : (word (Spread.blocks (weigh d).plan a b k l).length).val = (Spread.blocks (weigh d).plan a b k l).length :=
    word_val ((spread_length ..).trans_lt (by norm_num))
  have m3 (a b k l a' b' k' l') : (word (max (Spread.blocks (weigh d).plan a b k l).length (Spread.blocks (weigh d).plan a' b' k' l').length)).val = _ :=
    word_val ((max_le (spread_length ..) (spread_length ..)).trans_lt (by norm_num))
  have m0 : (vec ([] : List Usize)).len = 0#usize := nil_len
  have lc := lines_count i2 hi (bitsOf d)
  have ll := i2.lines_le
  have w6 : d6.plan.weighed.val = weighedOf d := by rw [k6.weighed, wv]
  obtain ⟨v5, e7, h7⟩ := spec_imp_exists (fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneUsize) (alloc.vec.Vec.new Usize)
    (vecClone_eq _ (fun _ => rfl) _) (word (weighedOf d)))
  have r6 := rounds_eq i6 (k6.late l1) v5 (by omega) (by rw [h7, w6, word_val (by omega), new_eq])
  have rn : roundsOf d6 < 2 ^ 32 := (max_le (by omega) (most_le fun y hy => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    exact (i6.steps s hs).1)).trans_lt (i6.small.trans (by norm_num))
  have rl : (vec (rows d6.plan d6.plan.steps.val.length (roundsOf d6))).len = word (roundsOf d6) := by
    rw [len_eq, vec_val (by simp [rows]; omega)]; simp [rows]
  have a1 (x y : ℕ) (h : x + y < 2 ^ 32) : word x + word y = ok (word (x + y)) := by
    rw [add_eq] <;> rw [word_val (by omega), word_val (by omega)]
    exact h
  have lw : max (max (max (Spread.blocks (weigh d).plan .Bit .K 256 0).length (Spread.blocks (weigh d).plan .Residue .F 11 0).length)
    (max (Spread.blocks (weigh d).plan (.Z (bitsOf d)) (.L (bitsOf d)) 256 0).length (Spread.blocks (weigh d).plan .P .Six 6 0).length))
    (Spread.blocks (weigh d).plan .Large .Large6 1 0).length = Spread.levelsOf (weigh d) := rfl
  have m4 : (word (max (max (Spread.blocks (weigh d).plan .Bit .K 256 0).length (Spread.blocks (weigh d).plan .Residue .F 11 0).length)
      (max (Spread.blocks (weigh d).plan (.Z (bitsOf d)) (.L (bitsOf d)) 256 0).length (Spread.blocks (weigh d).plan .P .Six 6 0).length))).val = _ :=
    word_val ((le_max_left ..).trans_lt (lw ▸ lv.trans_lt (by norm_num)))
  have m5 : (word 0).val = 0 := word_val (by norm_num)
  simp only [bind_tc_ok, uncurry_eq, b1, b2, b3, b4, b5, b6, m0, m1, m2, m3, m4, larger_eq, show (0#usize : Usize).val = 0 from rfl,
    Nat.zero_max, lw, vl, b7, size_none, add_nil]
  simp (disch := omega) only [size_eq, a1, bind_tc_ok, lc, add_nil]
  rw [need_true (weigh d) (by simp [len_eq])]
  simp only [c3, c4, c5, c7, c6, bind_tc_ok, addCheck_none i7 (ring := .P26) (by simp),
    placeRegions_eq W i6, e7, r6]
  have cu := cut d6.refused (word (weighedOf d)) (by rw [word_val (by omega)]; exact w6.symm)
  refine Forms.bind_eq cu ?_
  simp only [fin]
  rw [eV, fitCovering_eq, bind_tc_ok, eC, eS, eC]
  have rl' : (settle d6).plan.rounds.len = word (roundsOf d6) := rl
  have lt : word (roundsOf d6) < 256#usize ↔ roundsOf d6 < 256 := by
    rw [UScalar.lt_equiv, word_val (by omega)]; simp
  have lt' : word (roundsOf d6) < 65535#usize ↔ roundsOf d6 < 65535 := by
    rw [UScalar.lt_equiv, word_val (by omega)]; simp
  have one : d6.plan.terms.slots = 1#usize ↔ d6.plan.terms.slots.val = 1 := by rw [UScalar.eq_equiv]; simp
  have t1 : (settle d6).plan.terms = d6.plan.terms := rfl
  have t2 : (settle d6).plan.folds = d6.plan.folds := rfl
  simp only [need_eq, bind_tc_ok, need_plan, rl', t1, t2, empty_eq, Code.need_refused, st, good, true_and, and_true]
  have b' : (d6.plan.terms.slots.val = 1 ∧ roundsOf d6 < 65535 ∨ roundsOf d6 < 256) ↔
    (d6.plan.terms.slots.val = 1 ∨ roundsOf d6 < 256) ∧ roundsOf d6 < 65535 := by omega
  simp only [b']
  by_cases a : d6.refused = false <;> by_cases b : d6.plan.terms.slots.val = 1 ∨ roundsOf d6 < 256 <;> by_cases f : d6.plan.folds.val = [] <;>
    by_cases g : Cv <;> by_cases u : roundsOf d6 < 65535 <;> simp [a, b, f, g, u, lt, lt', one]

/-- On one slot or with no folds, each check runs as in Build. -/
theorem check_flat (h : Sound c n) (hf : c.plan.terms.slots.val = 1 ∨ c.plan.parties.folds = false) {small whole : Ring}
    (hk : small = .Large → whole ≠ .K) (pack levels : ℕ) : Spread.check small whole pack levels c = check small whole pack levels c := by
  unfold Spread.check check
  simp only [(Rows.blocks_flat hf hk pack _).1, (Rows.blocks_flat hf hk pack 0).2]
  refine if_neg fun ⟨a, i, hi, x⟩ => hf.elim (fun o => x ?_) fun o => a (by simp [blocksIn, o])
  have m : line c.plan i ∈ c.plan.lines.val := mem_at (List.mem_range.1 ((List.mem_append.1 hi).elim
    (fun y => (List.mem_filter.1 y).1) fun y => (List.mem_filter.1 y).1))
  unfold Spread.slotAt
  cases e : (line c.plan i).slot with
  | none => rfl
  | some s => have := (h.lines _ m).2.2.2.2.2 s e; show s.val = 0; omega
theorem checked_flat (W : Words64) (h : Sound c n) (hn : n ≤ 2 ^ 31 + 2 ^ 21) (hw : c.plan.weighed.val ≤ n)
    (hf : c.plan.terms.slots.val = 1 ∨ c.plan.parties.folds = false) : Spread.checked c = checked c := by
  have ob := bits_ok h
  have lv : Spread.levelsOf c ≤ 66 := max_le (max_le (max_le (spread_length ..) (spread_length ..))
    (max_le (spread_length ..) (spread_length ..))) (spread_length ..)
  have el : Spread.levelsOf c = levelsOf c := by
    unfold Spread.levelsOf levelsOf
    rw [(Rows.blocks_flat hf (by simp) ..).1, (Rows.blocks_flat hf (by simp) ..).1, (Rows.blocks_flat hf (by simp) ..).1,
      (Rows.blocks_flat hf (by simp) ..).1, (Rows.blocks_flat hf (by simp) ..).1]
  obtain ⟨-, i3, k3⟩ := addCheck_eq W .Bit 256 (.inl rfl) h h (.refl _) (by omega) (by omega) lv
  obtain ⟨-, i4, k4⟩ := addCheck_eq W .Residue 11 (.inr (.inl rfl)) h i3 k3 (by omega) (by omega) lv
  obtain ⟨-, i5, k5⟩ := addCheck_eq W (.Z (bitsOf c)) 256 (.inr (.inr (.inl ⟨_, rfl, ob⟩))) h i4 k4 (by omega) (by omega) lv
  obtain ⟨-, i7, k7⟩ := addCheck_eq W .P 6 (.inr (.inr (.inr (.inl rfl)))) h i5 k5 (by omega) (by omega) lv
  have f {d} (k : Rows.Kept c d) : d.plan.terms.slots.val = 1 ∨ d.plan.parties.folds = false := by rw [k.terms, k.parties]; exact hf
  unfold Spread.checked checked
  rw [check_flat i7 (f k7) (by simp), check_flat i5 (f k5) (by simp), check_flat i4 (f k4) (by simp), check_flat i3 (f k3) (by simp),
    check_flat h hf (by simp), el]
theorem finish_eq (W : Words64) (h : Built c n) : Program.finish c = ok ((finish c).elim (.Err .Order) .Ok) := by
  have hn := h.lt
  have ev := even_of h
  have hf := ev.flat trivial
  have i0 : Sound (opening c) n := retag h.sound (s := 0#usize) h.sound.terms.2.2.2.2.1 ..
  have i1 : Sound (linked (opening c)) (n + 2 ^ 20) := by
    unfold linked
    split
    exacts [(link_keep i0 hn.le).1, i0.mono (by omega) (by omega)]
  have w1 := weighed_le i1
  have e : Spread.checked (weigh (linked (opening c))) = checked (weigh (linked (opening c))) :=
    checked_flat W (n := n + 2 ^ 20 + 1) (Sound.mono (retag i1 i1.slot ..) (by omega) (by omega)) (by omega)
      (le_of_eq_of_le (word_val (by omega)) w1) (ev.weighed.flat trivial)
  have ec := ev.closed
  have e1 (x : Program) (hx : x.hides = false) : Spread.cutRounds x = x := if_neg (by simp [hx])
  rw [finish_of W h.sound hn (fine_of h) fun _ x w => by
    rw [e]; intro d _; rw [cutRounds_none (c := { d with refused := x }) ec.hides, e1 { d with refused := x } ec.hides]]
  have e2 : Spread.closed c = closed c := by
    unfold Spread.closed
    rw [e, show settle _ = closed c from rfl, e1 _ ec.hides]; exact need_true _ fun x => nomatch ec.covered.symm.trans x
  have e3 : Spread.fitSlots c = c := need_true _ ⟨fun x => by rcases hf with a | a <;> simp [a] at x, by simp [ev.hides]⟩
  unfold Spread.finish finish
  rw [e2, e3]

end Refine.SeedEngine.Batch.Build.Code

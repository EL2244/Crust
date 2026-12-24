import Refine.SeedEngine.Proof.Program.Closed.Check.Counts
/-! # The rules on lines and counts in each check ring -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c : Program} {n : ℕ}

theorem linesIn_eq {P : Plan} {a : Ring} (ha : ¬ Binary a) :
    linesIn P a = (List.range P.lines.val.length).filter fun i => (line P i).ring = a := by simp [linesIn, ha]
theorem linesIn_z (P : Plan) (b : Usize) : linesIn P (.Z b) = (List.range P.lines.val.length).filter fun i => ∃ k, (line P i).ring = .Z k :=
  List.filter_congr fun i _ => decide_eq_decide.2 ⟨fun h => h.elim (⟨_, ·⟩) (·.1), fun h => .inr ⟨h, _, rfl⟩⟩
theorem line_mem {P : Plan} {i : ℕ} (hi : i < P.lines.val.length) : line P i ∈ P.lines.val := by rw [← Proof.line_eq hi]; exact List.getElem_mem _
theorem starLanes_le (P : Plan) (L : Line) : (L.form.star.elim 0 fun a => (node P a.2.val).count.val) ≤ starCount P L.form := by
  unfold starCount starWires
  cases L.form.star <;> simp
/-- The rows and the lanes of stars of some lines. -/
theorem rows_le (h : Sound c n) {a b : Ring} (hab : a ≠ b) (hb : ¬ Binary b) : ((linesIn c.plan a ++ linesIn c.plan b).map fun i =>
    (line c.plan i).count.val * ((line c.plan i).form.products.val.length + 1) + Check.starLanes c.plan i).sum ≤ n :=
  (lines_sum c.plan hab hb fun L => L.count.val * (L.form.products.val.length + 1) + L.form.star.elim 0 fun a => (node c.plan a.2.val).count.val).trans
    ((List.sum_le_sum fun L _ => Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_succ _)) (starLanes_le _ L)).trans h.stars)
theorem entries_le (h : Sound c n) (small whole : Ring) {pack : ℕ} (hp : 0 < pack ∧ pack ≤ 256) {b : ℕ} (hb : 0 < b) :
    pack * upto (productsIn c.plan small pack) b + upto (productsIn c.plan whole 1 + starsIn c.plan small + 1) b ≤ 2 ^ 64 := by
  have := Nat.mul_le_mul hp.2 ((upto_le _ hb).trans (productsIn_le h small hp.1))
  have := upto_le (productsIn c.plan whole 1 + starsIn c.plan small + 1) hb
  have := productsIn_le h whole Nat.one_pos
  have := starsIn_le h small
  have := h.small
  omega

theorem lineOk_of {R : Type} {C : Check.Checks R} (h : Sound c n) (r : Rest c) {i : ℕ} (hi : i < c.plan.lines.val.length)
    (hw : (line c.plan i).ring = C.whole → C.whole = .K ∨ C.whole = .F) (hk : (line c.plan i).ring = .K → C.whole = .K) :
    Check.LineOk C c.plan i := by
  have m := line_mem hi
  obtain ⟨-, a1, a2, -, -, a4⟩ := h.lines _ m
  have b := (r.lines _ m).2
  refine ⟨by simp [a1], by simp [a2], ?_⟩
  unfold Check.RowOk
  split <;> rename_i e <;> rw [e] at b
  · exact ⟨a4 _ e, fun x => b.1 (x.elim (fun y => (hw y).imp y.trans fun z => .inl (y.trans z)) fun y => .inr (.inr y)), b.2.1,
      fun a ha => (b.2.2.1 a ha).1, fun u hu => (b.2.2.2 u hu).1⟩
  · obtain ⟨b1, b2, b3, b4, b5, b7, a, ha, b6⟩ := b
    exact ⟨b1.trans (hk b1).symm, b2, b3, b7, b4, b5, a, ha, b1 ▸ b6⟩
/-- The rules on lines and counts in K, in F, over P and over the large prime. -/
theorem foldsOk_of {R : Type} {C : Check.Checks R} (h : Sound c n) (r : Rest c) (hi : ∀ L ∈ c.plan.lines.val, ¬ Inner L.ring)
    (hw : C.small = .Bit ∧ C.whole = .K ∨ C.small = .Residue ∧ C.whole = .F ∨ C.small = .P ∧ C.whole = .Six ∨
      C.small = .Large ∧ C.whole = .Large6) (hp : 0 < C.pack ∧ C.pack ≤ 256)
    (f : Folds) (h1 : nats f.small.val = linesIn c.plan C.small) (h2 : nats f.whole.val = linesIn c.plan C.whole)
    (h3 : nats f.blocks.val = blocksIn c.plan C.small C.whole C.pack 0) (h4 : f.split = true ↔ Splits c.plan C.small C.whole C.pack) :
    (∀ i ∈ Check.order f, Check.LineOk C c.plan i) ∧ ((Check.order f).map fun i =>
      (line c.plan i).count.val * ((line c.plan i).form.products.val.length + 1) + Check.starLanes c.plan i + Check.joined c.plan i).sum < cap ∧
      Check.Counts C c.plan f := by
  have nd (i : ℕ) : (line c.plan i).dot = none := by
    by_cases hi : i < c.plan.lines.val.length
    · exact (h.lines _ (line_mem hi)).2.1
    · rw [line, getElem!_neg c.plan.lines.val i hi]; rfl
  have nj (i : ℕ) : Check.joined c.plan i = 0 := by rw [Check.joined, nd]; rfl
  have eo : Check.order f = linesIn c.plan C.small ++ linesIn c.plan C.whole := by rw [Check.order, h1, h2]
  have hd : C.small ≠ C.whole ∧ ¬ Binary C.small ∧ ¬ Binary C.whole ∧ C.small ≠ .K := by
    rcases hw with x | x | x | x <;> simp [x.1, x.2, Binary]
  have := h.small
  refine ⟨fun i m => ?_, by simp only [nj, Nat.add_zero]; rw [eo, Proof.cap_eq]; exact (rows_le h hd.1 hd.2.2.1).trans_lt (by omega), ?_⟩
  · rw [eo, List.mem_append, mem_linesIn hd.2.1, mem_linesIn hd.2.2.1, ← and_or_left] at m
    refine lineOk_of h r m.1 (fun e => ?_) fun e => (m.2.resolve_left fun x => hd.2.2.2 (x.symm.trans e)).symm.trans e
    rcases hw with x | x | x | x
    exacts [.inl x.2, .inr x.2, absurd (.inr (.inl (e.trans x.2))) (hi _ (line_mem m.1)), absurd (.inr (.inr (e.trans x.2))) (hi _ (line_mem m.1))]
  · have e0 : Check.smallProducts C c.plan f = productsIn c.plan C.small C.pack := by
      rw [Check.smallProducts, h1, productsIn]
      refine congrArg _ (List.map_congr_left fun i hi => ?_)
      rw [Check.takes, nd, Option.elim_none, if_pos ((mem_linesIn hd.2.1).1 hi).2]; rfl
    have e1 : Check.groups C c.plan f = if C.small = .Large then 0 else productsIn c.plan C.small C.pack := by rw [Check.groups, e0]
    have e2 : Check.singles C c.plan f = productsIn c.plan C.whole 1 + starsIn c.plan C.small +
        if C.small = .Large then productsIn c.plan C.small C.pack else 0 := by
      rw [Check.singles, e0, h2, h1, productsIn, List.sum_eq_zero (l := List.map (Check.joined _) _) (by simp [nj]), Nat.add_zero]
      refine congrArg₂ _ (congrArg₂ _ (congrArg _ (List.map_congr_left fun i hi => ?_)) rfl) rfl
      rw [Check.takes, nd, Option.elim_none, if_neg (((mem_linesIn hd.2.2.1).1 hi).2 ▸ hd.1.symm), upto_one]
    unfold Check.Counts
    simp only [e1, e2]
    refine ⟨h4.trans (and_congr_right fun _ => and_congr_right fun k => ?_), ?_⟩
    · rw [if_neg fun l => by rcases hw with x | x | x | x <;> simp [x.1, x.2] at l k]; rfl
    simp only [blocksIn] at h3
    obtain ⟨g1, g2⟩ := counts_le h C.small C.whole hp.1
    generalize (if C.small = .Large then 0 else productsIn c.plan C.small C.pack) = g at *
    generalize (productsIn c.plan C.whole 1 + starsIn c.plan C.small + if C.small = .Large then productsIn c.plan C.small C.pack else 0) = w at *
    generalize hb : (if g = 0 ∧ w < 8 then w + 1 else 8) = b at h3 ⊢
    have b0 : 0 < b := by rw [← hb]; split <;> omega
    have k := rest_le' h hp.2 ((upto_le g b0).trans g1) ((upto_le (w + 1) b0).trans (by omega))
    split <;> rename_i x
    · rw [if_pos x] at h3
      rw [if_neg (by simp [h.modes.2.2.1])]
      by_cases y : Splits c.plan C.small C.whole C.pack
      · rw [if_pos y] at h3
        exact ⟨_, by
          rw [if_pos (h4.2 y)]
          exact ⟨h3, cuts_later ((Nat.add_le_add (Nat.mul_le_mul_left _ (upto_le _ (by norm_num))) (upto_le _ (by norm_num))).trans k)⟩⟩
      · rw [if_neg y] at h3
        exact ⟨_, by rw [if_neg (mt h4.1 y)]; exact ⟨h3, cuts_later k⟩⟩
    · rw [if_neg x] at h3
      simpa [nats] using h3
/-- The same in the ring over 2^n. A line with a slot s needs further blinds up to s. -/
theorem wideOk_of (h : Sound c n) (g : Core c) (r : Rest c) (hi : ∀ L ∈ c.plan.lines.val, ¬ Inner L.ring) {b : Usize}
    (hb : ∀ L ∈ c.plan.lines.val, ∀ k, L.ring = .Z k → k.val ≤ b.val) (f : Folds) {levels : ℕ} (h1 : nats f.small.val = linesIn c.plan (.Z b))
    (h2 : nats f.whole.val = linesIn c.plan (.L b)) (h3 : nats f.blocks.val = blocksIn c.plan (.Z b) (.L b) 256 levels)
    (h5 : f.further.val.length + 1 = c.plan.terms.slots.val) :
    f.whole.val = [] ∧ (∀ i ∈ nats f.small.val, Check.Wide.LineOk b.val c.plan f i) ∧
      (∀ i ∈ Check.order f, Check.LineOk (Check.Wide.checkL b.val) c.plan i) ∧
      ((nats f.small.val).map fun i => (line c.plan i).count.val * ((line c.plan i).form.products.val.length + 1) +
        (line c.plan i).form.star.elim 0 fun a => (node c.plan a.2.val).count.val).sum < cap ∧
      (let w := ((nats f.small.val).map (Check.starLanes c.plan)).sum
      if c.plan.parties.folds = true ∧ 0 < Check.Wide.groups c.plan f + w then ∃ l, nats f.blocks.val = 8 :: l ∧
        Check.Fewer (256 * Check.upto (Check.Wide.groups c.plan f) 8 + Check.upto (w + 1) 8) l else f.blocks.val = []) := by
  have none : linesIn c.plan (.L b) = [] := List.eq_nil_iff_forall_not_mem.2 fun i m =>
    let x := (mem_linesIn (by simp [Binary])).1 m; hi _ (line_mem x.1) (.inl ⟨b, x.2⟩)
  have ew : f.whole.val = [] := by simpa [nats, none] using h2
  have hs := h.small
  have mem : ∀ i ∈ nats f.small.val, i < c.plan.lines.val.length ∧ ∃ k, (line c.plan i).ring = .Z k := fun i m => by
    simpa [h1, linesIn_z] using m
  have one : ∀ i ∈ nats f.small.val, Check.Wide.LineOk b.val c.plan f i := fun i m => by
    obtain ⟨lt, k, e⟩ := mem i m
    have L := line_mem lt
    obtain ⟨a0, -, -, a3, -, a4⟩ := h.lines _ L
    have x := (r.lines _ L).2
    cases s : (line c.plan i).slot <;> rw [s] at x
    · rw [x.1] at e; cases e
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ a3
    have y := x.2.1.2.2 w hw
    refine ⟨lt, ⟨k, e, ?_, hb _ L k e⟩, y.2.2 ▸ (g.nodes w y.1).2.1, by have := a4 _ s; rw [s]; show _ ≤ _; simp; omega, x.2.1.2.2,
      fun a ha => (x.2.2.1 a ha).1, fun u hu => (x.2.2.2 u hu).1, fun a ha => ?_⟩
    · rw [e] at a0
      rcases a0 with a | ⟨j, a | a, d⟩ | a | a | a | a <;> first | (cases a; exact d.1) | (simp [PlainRing] at a; done)
    · obtain ⟨p, s1, ⟨-, ⟨G, d⟩, s2⟩ | s2⟩ := x.2.1.1 a ha
      · have := (g.nodes _ s1.1).2.1
        have t := (g.nodes _ s2.1).2.2.1
        have q : p * (line c.plan i).count.val = 256 * (p * G) := by rw [d]; ring
        exact ⟨G, p, ⟨by have := s1.2.2; omega, by rw [← q, ← s2.2.2]; exact t⟩, d, q ▸ s2, s1⟩
      · simp [e] at s2
  refine ⟨ew, one, fun i m => ?_, ?_, ?_⟩
  · rw [Check.order, ew] at m
    obtain ⟨lt, k, e⟩ := mem i (by simpa [nats] using m)
    exact lineOk_of h r lt (fun x => by rw [e] at x; cases x) fun x => by rw [e] at x; cases x
  · have := rows_le h (a := .Z b) (b := .L b) nofun (by simp [Binary])
    rw [none, List.append_nil, ← h1] at this
    exact this.trans_lt (by rw [Proof.cap_eq]; omega)
  · have e1 : Check.Wide.groups c.plan f = productsIn c.plan (.Z b) 256 := by rw [Check.Wide.groups, h1]; rfl
    have e2 : ((nats f.small.val).map (Check.starLanes c.plan)).sum = starsIn c.plan (.Z b) := by rw [h1]; rfl
    have e3 : productsIn c.plan (.L b) 1 = 0 := by rw [productsIn, none]; rfl
    have dv : 256 ∣ starsIn c.plan (.Z b) := by
      rw [← e2]
      refine List.dvd_sum fun x hx => ?_
      obtain ⟨i, m, rfl⟩ := List.mem_map.1 hx
      unfold Check.starLanes
      cases s : (line c.plan i).form.star with
      | none => exact dvd_zero _
      | some a => obtain ⟨G, p, -, -, -, y⟩ := (one i m).2.2.2.2.2.2.2 a s; exact ⟨p, y.2.2⟩
    have k := entries_le h (.Z b) (.L b) (pack := 256) (by norm_num) (b := 8) (by norm_num)
    simp only [blocksIn, if_neg (show ¬ Splits c.plan (.Z b) (.L b) 256 from fun a => nomatch a.2.1), e3, Nat.zero_add, reduceCtorEq,
      if_false, Nat.add_zero] at h3 k
    simp only [e1, e2]
    split <;> rename_i x
    · rw [if_pos x, if_neg (by omega)] at h3
      exact ⟨_, h3, cuts_fewer k⟩
    · rw [if_neg x] at h3
      simpa [nats] using h3

end Refine.SeedEngine.Batch.Build


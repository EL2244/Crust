import Refine.SeedEngine.Proof.Program.Closed.Atoms
/-! # Loops of parts, and the facts on wires and dealers that later parts keep -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c c' : Program} {n : ℕ}

theorem mapM_cons_run {α β : Type} (f : α → Makes β) (x : α) (l : List α) (c : Program) :
    (x :: l).mapM f c = ((f x c).1 :: (l.mapM f (f x c).2).1, (l.mapM f (f x c).2).2) := by
  rw [List.mapM_cons]; rfl

/-- A loop whose turns are parts that cost at most k. R holds of each result, and Q unless the program is refused. -/
theorem loop_atoms {α β : Type} (f : α → Makes β) (k top : ℕ) (R : α → β → Prop) (Q : α → β → Program → Prop) (c0 : Program) (n0 : ℕ)
    (mono : ∀ x y d d', Core d → Grown d d' → Q x y d → Q x y d') (l : List α)
    (turn : ∀ x ∈ l, ∀ d m, n0 ≤ m → m + k ≤ top → Inv d m → Grown c0 d → NoBlind d →
      Atom d (f x d).2 (m + k) ∧ NoBlind (f x d).2 ∧ R x (f x d).1 ∧ ((f x d).2.refused = false → Q x (f x d).1 (f x d).2)) :
    ∀ c n, n0 ≤ n → n + k * l.length ≤ top → Inv c n → Grown c0 c → NoBlind c →
      Atom c (l.mapM f c).2 (n + k * l.length) ∧ NoBlind (l.mapM f c).2 ∧ List.Forall₂ R l (l.mapM f c).1 ∧
        ((l.mapM f c).2.refused = false → List.Forall₂ (fun x y => Q x y (l.mapM f c).2) l (l.mapM f c).1) := by
  induction l with
  | nil => exact fun c n _ _ h _ nb => ⟨.refl h, nb, .nil, fun _ => .nil⟩
  | cons x l ih =>
    intro c n h0 h1 h g nb
    rw [List.length_cons, Nat.mul_succ] at h1
    obtain ⟨a, nb1, r1, q1⟩ := turn x (by simp) c n h0 (by omega) h g nb
    obtain ⟨b, nb2, r2, q2⟩ := ih (fun y hy => turn y (by simp [hy])) _ (n + k) (by omega) (by omega) a.inv (g.trans a.grown) nb1
    rw [mapM_cons_run, List.length_cons, Nat.mul_succ, show n + (k * l.length + k) = n + k + k * l.length by omega]
    exact ⟨a.trans b, nb2, .cons r1 r2, fun ok => .cons (mono _ _ _ _ (a.inv.2 (b.ok ok)).1 b.grown (q1 (b.ok ok))) (q2 ok)⟩

theorem Grown.step (e : Grown c c') {p : ℕ} (hp : p < c.plan.steps.val.length) :
    p < c'.plan.steps.val.length ∧ step c'.plan p = step c.plan p := e.ext.step hp
theorem Grown.isWire (e : Grown c c') {w ring k} (h : IsWire c.plan w ring k) : IsWire c'.plan w ring k :=
  ⟨h.1.trans_le e.nodes.length_le, by rw [e.node h.1]; exact h.2.1, by rw [e.node h.1]; exact h.2.2⟩
theorem Grown.isPlace (e : Grown c c') {p kind ring k} (h : IsPlace c.plan p kind ring k) : IsPlace c'.plan p kind ring k := by
  obtain ⟨a, b⟩ := e.step h.1
  exact ⟨a, by rw [b]; exact h.2.1, by rw [b]; exact h.2.2.1, by rw [b]; exact h.2.2.2⟩
theorem Grown.isGiven (e : Grown c c') {w k} (h : IsGiven c.plan w k) : IsGiven c'.plan w k :=
  ⟨e.isWire h.1, by rw [e.node h.1.1]; exact h.2⟩
theorem Grown.knows (e : Grown c c') {w j} (hw : w < c.plan.nodes.val.length) (h : Knows c.plan w j) : Knows c'.plan w j := by
  unfold Knows at *; rwa [e.node hw]
theorem round_le {p : ℕ} (hp : p < c.plan.steps.val.length) (hk : ∀ v, (step c.plan p).kind ≠ .Loose v) :
    (step c.plan p).round.val ≤ weighedOf c := by
  refine le_trans (le_most ?_) ((Nat.le_max_right _ _).trans (Nat.le_max_left _ _))
  refine List.mem_map.2 ⟨_, List.mem_filter.2 ⟨?_, by simpa using hk⟩, rfl⟩
  rw [← Proof.step_eq hp]; exact List.getElem_mem _
theorem Placed.step {p : ℕ} {s : Step} (h : Placed c c' p s) : p < c'.plan.steps.val.length ∧ step c'.plan p = s := by
  obtain ⟨rfl, e⟩ := h
  exact ⟨by simp [e], by simp [Batch.step, e]⟩
theorem one_word_bit {j : ℕ} (hj : j < 32) : (one (word j)).val.testBit j = true := by
  have : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hj
  rw [one, word_val (by omega), Nat.mod_eq_of_lt hj, set_val this, Nat.testBit_two_pow_self]

/-- A wire in slot 0 that party j knows. -/
structure Wired (c : Program) (w : ℕ) (ring : Ring) (k r j : ℕ) : Prop where
  wire : IsWire c.plan w ring k
  stays : Stays c w r
  knows : Knows c.plan w j
  slot : (node c.plan w).slot.val = 0
theorem Wired.mono (g : Core c) (e : Grown c c') {w ring k r j} (h : Wired c w ring k r j) : Wired c' w ring k r j :=
  ⟨e.isWire h.wire, h.stays.mono g e, e.knows h.wire.1 h.knows, by rw [e.node h.wire.1]; exact h.slot⟩
theorem Wired.of {w : Wire} {ring : Ring} {k r : Usize} {j : ℕ} {s sealed op} (g : Core c') (nb : NoBlind c') (hj : j < 32) (hs : s.val = 0)
    (h : Made c c' w ⟨ring, k, r, one (word j), false, s, sealed, op⟩) : Wired c' w.val ring k.val r.val j :=
  ⟨⟨h.has.1, by rw [h.node], by rw [h.node]⟩, .of g nb h.has (by rw [h.node]), by rw [Knows, h.node]; exact one_word_bit hj, by rw [h.node]; exact hs⟩
theorem slotOf_at_zero (hs : c.slot.val = 0) (ring : Ring) : (slotOf c ring).val = 0 := by
  unfold slotOf; split
  · rfl
  · exact hs

/-- The wires and the note of the sums of dealer j. -/
structure Summed (c : Program) (r j : ℕ) (s : Sums) : Prop where
  nu : Wired c s.nu.val .Residue 9 0 j ∧ From c.plan s.nu.val .Source
  bits : Wired c s.nu_bits.val .Bit 207 1 j ∧ Wired c s.quotients.val .Bit 387 (r + 2) j
  note : IsPlace c.plan s.gaps.val (.Note (word j)) .Residue 9 ∧ (step c.plan s.gaps.val).round.val = r + 2
theorem Summed.mono (g : Core c) (e : Grown c c') {r j s} (h : Summed c r j s) : Summed c' r j s :=
  ⟨⟨h.nu.1.mono g e, h.nu.2.mono g e h.nu.1.wire.1⟩, ⟨h.bits.1.mono g e, h.bits.2.mono g e⟩,
    e.isPlace h.note.1, by rw [(e.step h.note.1.1).2]; exact h.note.2⟩

/-- All rules on one dealer. -/
structure Dealt (c : Program) (r : ℕ) (d : Dealer) : Prop where
  ok : DealerOk c.plan d
  flow : (∀ w ∈ nuWires d, Stays c w 0 ∧ From c.plan w .Source) ∧ (∀ w ∈ numberWires c.plan d, Stays c w r) ∧
    (∀ w ∈ leafWires c.plan d, Stays c w (r + 2)) ∧
    (∀ w ∈ nuWires d ++ listMask c.plan d :: listWire c.plan d :: leafWires c.plan d, Knows c.plan w d.owner.val) ∧
    (listMask c.plan d < c.plan.nodes.val.length ∧ listWire c.plan d < c.plan.nodes.val.length) ∧
    (∀ u ∈ d.sums.val, (step c.plan u.gaps.val).round.val = r + 2) ∧ (step c.plan d.list.val).round.val = r + 4
theorem Dealt.mono (g : Core c) (e : Grown c c') {r d} (h : Dealt c r d) : Dealt c' r d := by
  have e1 : numbersAt c'.plan = numbersAt c.plan := by funext l; rw [numbersAt, e.same.2.1]; rfl
  have e2 : numberWires c'.plan d = numberWires c.plan d := by rw [numberWires, e1]; rfl
  have e3 : leafWires c'.plan d = leafWires c.plan d := by rw [leafWires, e2]; rfl
  obtain ⟨f1, f3, f4, f5, f6, f7, f8⟩ := h.flow
  have e4 : leafWords c'.plan d = leafWords c.plan d := by
    rw [leafWords, e3, leafWords]
    exact congrArg _ (List.map_congr_left fun w hw => by rw [e.node (f4 w hw).1.1])
  have e5 := (e.step h.ok.list.1).2
  have e6 : listMask c'.plan d = listMask c.plan d := by rw [listMask, e5]; rfl
  have e7 : listWire c'.plan d = listWire c.plan d := by rw [listWire, e5]; rfl
  obtain ⟨r1, r2, r3, r4⟩ := h.ok.rows
  refine ⟨⟨by rw [e1, e.same.2.1]; exact h.ok.numbers, by rw [e1]; exact h.ok.moduli, fun u hu => ?_, by rw [e4]; exact h.ok.depth,
    e.isPlace h.ok.list, e.isGiven r1, e.isGiven r2, e.isGiven r3, by rw [e.ext.fixed.1]; exact e.isGiven r4⟩,
    fun w hw => ⟨(f1 w hw).1.mono g e, (f1 w hw).2.mono g e (f1 w hw).1.1.1⟩, ?_, ?_, ?_, ?_,
    fun u hu => by rw [(e.step (h.ok.sums u hu).2.1.1).2]; exact f7 u hu, by rwa [e5]⟩
  · obtain ⟨s3, s4, b1, b2, b3, b4⟩ := h.ok.sums u hu
    exact ⟨e.isWire s3, e.isPlace s4, e.isWire b1, e.isWire b2, by rwa [e.node b1.1], by rwa [e.node b2.1]⟩
  · rw [e2]; exact fun w hw => (f3 w hw).mono g e
  · rw [e3]; exact fun w hw => (f4 w hw).mono g e
  · rw [e3, e6, e7]
    intro w hw
    refine e.knows ?_ (f5 w hw)
    simp only [List.mem_append, List.mem_cons] at hw
    rcases hw with hw | rfl | rfl | hw
    exacts [(f1 w hw).1.1.1, f6.1, f6.2, (f4 w hw).1.1]
  · rw [e6, e7]; exact ⟨f6.1.trans_le e.nodes.length_le, f6.2.trans_le e.nodes.length_le⟩

/-! ## Sums over lists -/
theorem map_range {α β : Type} [Inhabited α] (L : List α) (f : α → β) : (List.range L.length).map (fun i => f L[i]!) = L.map f := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have : i < L.length := by simpa using h2
  simp [this]
theorem sum_filter_le {α : Type} [Inhabited α] (L : List α) (f : α → ℕ) (p : ℕ → Bool) :
    (((List.range L.length).filter p).map fun i => f L[i]!).sum ≤ (L.map f).sum := by
  rw [← map_range L f]
  exact (List.filter_sublist.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
theorem sum_fibers {α : Type} (L : List α) (g : α → ℕ) (J : List ℕ) (hJ : J.Nodup) :
    (J.map fun j => (L.filter fun x => g x = j).length).sum ≤ L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have e : (J.map fun j => ((x :: L).filter fun x => g x = j).length) =
        J.map fun j => (L.filter fun x => g x = j).length + if j = g x then 1 else 0 :=
      List.map_congr_left fun j _ => by
        by_cases h : g x = j
        · simp [h]
        · simp [h, Ne.symm h]
    have c1 : (J.map fun j => if j = g x then 1 else 0).sum ≤ 1 := by
      rw [show (J.map fun j => if j = g x then 1 else 0).sum = J.count (g x) by
        clear e ih hJ
        induction J with
        | nil => rfl
        | cons a J ih => rw [List.map_cons, List.sum_cons, ih, List.count_cons]; by_cases h : a = g x <;> simp [h, Nat.add_comm]]
      exact List.nodup_iff_count_le_one.1 hJ _
    rw [e, List.sum_map_add, List.length_cons]
    omega

end Refine.SeedEngine.Batch.Build

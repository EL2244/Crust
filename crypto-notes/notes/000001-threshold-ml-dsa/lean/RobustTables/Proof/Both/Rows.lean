import RobustTables.Proof.Both.RowsHand

/-! # The account of a run: the rows say what was sent -/
noncomputable section
namespace RobustTables.Rowing
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint Firm.Course
open RobustTools (Quad Claim Checks Coeffs Wording Tallying word wordPoint only holding basis entry)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f}
  {w : (J.R.words C).Table} {t : (J.R.tallying C).Table} {G : J.R.Ground} {b : Name} {j : p.Party} {ε : ℝ} {u : J.R.Sight}

/-! ## What a party sends -/
theorem sent_packed {x} (hj : j ∈ (u.frame b (.inl x)).P) : Wording.real w (u.sending C U.1 G b j) (.inl x) = u.terms U.1 G b j (.inl x) +
    word J.R.slots₁ (u.frame b (.inl x)).P (u.frame b (.inl x)).σ (mixed (holding p.f C) (w u.label (.inl x)) (G.known.words u.label (.inl x))) j := by
  have how : (u.frame b (.inl x)).how = .inl (J.R.zone b) := rfl
  rw [word_mixed]
  simp only [Wording.real, Sight.sending, if_pos hj, how, Sum.elim_inl, one_mul, add_assoc]
  congr!
theorem sent_loose {x} (hj : j ∈ (u.frame b (.inr x)).P) : Wording.real w (u.sending C U.1 G b j) (.inr x) = u.terms U.1 G b j (.inr x) +
    J.R.pts.weight (J.R.slotsΛ.a default) (X.crew b) j *
      word J.R.slotsΛ (u.frame b (.inr x)).P (u.frame b (.inr x)).σ (mixed (holding p.f C) (w u.label (.inr x)) (G.known.words u.label (.inr x))) j := by
  have how : (u.frame b (.inr x)).how = .inr default := by cases x <;> rfl
  have crew : (u.frame b (.inr x)).P = X.crew b := by
    cases x <;> simp only [Sight.frame] at hj ⊢ <;> split_ifs at hj ⊢ <;> first | rfl | exact absurd hj (notMem_empty _)
  rw [word_mixed, ← crew]
  simp only [Wording.real, Sight.sending, if_pos hj, how, Sum.elim_inr, mul_add, add_assoc]
  congr!
theorem entered_eq : Tallying.real t (.enter u.last j ⟨X.crew b, univ, u.name⟩ (u.entering C G b j U)) () =
    entry J.R.slotsΛ default (X.crew b) (fun i => update (G.offer.blinds i) U (t.2 u.name () i)) (u.tested U.1 G b j)
      (mixed (holding p.f C) (t.1 u.last ()) (G.known.tally u.last)) j := by
  rw [(RobustTools.Proof.entryForm_of RobustTools.Proof.wordForm _ _ _ _ _ J.R.slotsΛ p.f 0 default C (X.crew b) U (holding p.f C) _ (u.tested U.1 G b) 0 _).1,
    (only_mixed ..).1, (only_mixed ..).2]
  simp only [Tallying.real, Sight.entering, mem_univ, if_true, update_self]
  congr 3
  · funext i V; by_cases h : V = U <;> simp [h]
  · congr!
theorem lifted_injective (ok : J.Ok C) (x : J.R.Pos) : Injective fun y => J.ι (lifted x y) := by
  rcases x with x | x
  · exact fun y z e => ok.ledger.words.2.2.1 ((ok.rings.1 y).symm.trans (e.trans (ok.rings.1 z)))
  · exact ok.rings.2.2

/-! ## The rows on a true hand -/
variable {v : J.Held} (h : Reads U w t G b j v) (ok : J.Ok C)
include h ok
theorem eval_packed (hX : X.Ok ε) (m : J.R.Msg) {x} (hj : j ∈ (u.frame b (.inl x)).P) : (onElement b j u m (.inl x)).eval v =
    J.ι (J.R.emb (Wording.real w (u.sending C U.1 G b j) (.inl x))) - J.ι (J.R.emb (m (.inl x))) := by
  let here := (X.attempts b).filter fun a => decide (J.R.group a = x.1)
  let I (a : Name) := J.Y.in₁ (basis J.R.slots₁ (J.R.zone b) (J.R.slotOf a) (X.R.pts₁.x j))
  have terms : J.ι (J.R.emb (u.terms U.1 G b j (.inl x))) = (here.map fun a => I a * J.ι (J.R.emb (G.form U.1 j a x.2))).sum := by
    rw [← List.sum_toFinset _ ((nodup_attempts hX).filter _), List.toFinset_filter]
    simp only [Sight.terms, map_sum, map_mul, decide_eq_true_eq, I, ok.rings.1]
  have each : (here.map fun a => ∑ i, I a * raised x.2 (nonce₁ v a) i * v (.inr (.key₁ (J.R.slotOf a) i)) +
      ∑ i, I a * raised x.2 (nonce₂ v a) i * v (.inr (.key₂ (J.R.slotOf a) i))).sum =
      (here.map fun a => I a * J.ι (J.R.emb (G.form U.1 j a x.2))).sum + (here.map fun a => I a * v (.inr (.cover a x.2))).sum := by
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    have ha := (List.mem_filter.1 ha).1
    simp only [h.first a ha, h.second a ha, h.cover a ha, h.key₁, h.key₂, raised_map J.ι, raised_map J.R.emb, Ground.form, map_sub, map_add, map_sum, map_mul,
      mul_assoc, ← mul_sum]
    ring
  rw [sent_packed hj, map_add, map_add, terms, ← h.packed]
  simp only [onElement, Quad.eval, List.map_flatMap, sum_flatMap, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, comp_apply, lifted]
  rw [each]; ring
theorem eval_level (m : J.R.Msg) {i} (hj : j ∈ (u.frame b (.inr (.inl i))).P) : (onElement b j u m (.inr (.inl i))).eval v =
    J.ι (Wording.real w (u.sending C U.1 G b j) (.inr (.inl i))) - J.ι (m (.inr (.inl i))) := by
  have fold := map_fold J.ι ok.course.ring.2.1 ((blocks_le (b := b) ok.course (u.said.length - 1)).trans (by omega : 8 ≤ 15))
  rw [sent_loose hj, map_add, map_mul, ← h.loose]
  simp only [onElement, Quad.eval, List.map_flatMap, sum_flatMap, List.map_map, comp_def, sum_range', sum_map_toList, lifted, h.folded ok u (blocks_le ok.course),
    image, h.mask, Sight.terms, weightAt, Triple.part, SeedEngine.inner, map_sub, map_sum, map_mul, ← fold, mul_sum, mul_assoc]
  ring
theorem eval_open (m : J.R.Msg) {s} (hj : j ∈ (u.frame b (.inr (.inr s))).P) : (onElement b j u m (.inr (.inr s))).eval v =
    J.ι (Wording.real w (u.sending C U.1 G b j) (.inr (.inr s))) - J.ι (m (.inr (.inr s))) := by
  rw [sent_loose hj, map_add, map_mul, ← h.loose]
  simp only [onElement, Quad.eval, List.map_nil, List.sum_nil, zero_add, lifted, h.folded ok u (blocks_le ok.course), image, Sight.terms, weightAt, map_mul]
/-- The row of an element is zero just if the element is the one that the code gives. -/
theorem element_iff (hX : X.Ok ε) (m : J.R.Msg) {x} (hj : j ∈ (u.frame b x).P) :
    (onElement b j u m x).eval v = 0 ↔ m x = Wording.real w (u.sending C U.1 G b j) x := by
  refine .trans ?_ ((sub_eq_zero.trans (lifted_injective ok x).eq_iff).trans eq_comm)
  rcases x with x | i | s
  exacts [(eval_packed h ok hX m hj).congr_left, (eval_level h ok m hj).congr_left, (eval_open h ok m hj).congr_left]
/-- The row of the entry, with true inputs. -/
theorem entry_iff (e : J.R.Λ) (z : ℕ → J.Y.Λ) (hz : ∀ i (hi : i < (onEntry b j u e).1.length), z i = (onEntry b j u e).1[i].eval v) :
    (onEntry b j u e).2.eval (v, z) = 0 ↔ e = Tallying.real t (.enter u.last j ⟨X.crew b, univ, u.name⟩ (u.entering C G b j U)) () := by
  rw [entered_eq]
  refine (Eq.congr_left ?_).trans ((sub_eq_zero.trans ok.rings.2.2.eq_iff).trans eq_comm)
  have le := blocks_le (b := b) ok.course
  unfold onEntry at hz ⊢
  unfold Sight.tested
  cases hl : J.R.blocks b with
  | some l =>
    rw [hl, Option.getD_some] at le
    simp only [Quad.eval, List.map_flatMap, sum_flatMap, List.map_map, comp_def, sum_map_toList, h.folded ok u le, image_tested, h.blind, h.entry, weightAt, entry,
      map_add, map_sum, map_mul, mul_sum, mul_assoc]
    ring
  | none =>
    simp only [hl, List.length_map, List.getElem_map] at hz
    simp only [Quad.eval, List.map_map, comp_def]
    rw [sum_zipIdx _ (fun s i => weightAt b j s * v (.inr (.blind b u.name none s)) * z i)
      (fun s => weightAt b j s * v (.inr (.blind b u.name none s)) * J.ι (SeedEngine.inner 2816 ((u.start U.1 G b j).X s) ((u.start U.1 G b j).Y s) -
        (u.start U.1 G b j).Z s)) fun i hi => ?_]
    · simp only [sum_map_toList, h.blind, h.entry, weightAt, entry, Fintype.sum_option, mul_zero, sum_const_zero, add_zero, map_add, map_sum, map_mul, mul_assoc]
      ring
    · rw [hz i hi]
      simp only [Quad.eval, List.map_map, comp_def, sum_range', h.start ok u, image, SeedEngine.inner, map_sub, map_sum, map_mul, sub_eq_add_neg, map_add, map_neg]
variable (U w t G b j) in
omit h ok in
/-- Each element and the entry of the record are those that the code gives. -/
def Faithful (r : J.Record) : Prop := (∀ y ∈ r.said, ∀ x, j ∈ (y.1.frame b x).P → y.2 x = Wording.real w (y.1.sending C U.1 G b j) x) ∧
  ∀ e ∈ r.entry, e = Tallying.real t (.enter r.now.last j ⟨X.crew b, univ, r.now.name⟩ (r.now.entering C G b j U)) ()
/-- The account holds on the hand and the wires z of inputs just if these hold the inner forms and the record is faithful. -/
theorem holds_run (hX : X.Ok ε) (r : J.Record) (z : ℕ → J.Y.Λ) : (onRun b j r .word).Holds (v, z) ↔
    (∀ i (hi : i < (onRun b j r .word).inner.length), z i = (onRun b j r .word).inner[i].eval v) ∧ Faithful U w t G b j r := by
  rw [holds_iff]
  refine and_congr_right fun inputs => ?_
  obtain ⟨now, said, e⟩ := r
  simp only [onRun, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, eval_fst, List.mem_filter, mem_toList, mem_univ, true_and,
    decide_eq_true_eq, Faithful] at inputs ⊢
  refine and_congr (forall₂_congr fun y _ => forall₂_congr fun x hx => element_iff h ok hX _ hx) ?_
  cases e with
  | none => simp
  | some e =>
    simp only [Option.map_some, Option.toList_some, List.forall_mem_singleton, Option.mem_def, Option.some.injEq, forall_eq']
    exact entry_iff h ok e z inputs
omit h ok in
/-- The account of a run has rows in the ring of words alone. -/
theorem sound_word (r : J.Record) (k : (J.accounting C).Hand) (e : (J.accounting C).Part) : Checks.Sound (G := (J.accounting C).toChecks) (onRun b j r) k e ↔
    (onRun b j r .word).Holds ((onRun b j r .word).wires (k .word) (e .word)) :=
  ⟨fun e => e .word, fun e c => by cases c; exacts [nofun, nofun, nofun, e]⟩
end RobustTables.Rowing

namespace RobustTables
open Rowing Finset Firm Firm.Joint
open RobustTools (Claim Checks)
/-- **The rows of the account of a run say what was sent.** -/
theorem runRows : RunRows := by
  intro p X J _ _ C U ε W G b j r h fine ok _ ⟨under, known, offers, named⟩ hand K S
  have reads := hand .word ▸ reads_hand (U := U) (j := j) fine.ok ok under known offers named
  refine (sound_word r h _).trans ((holds_run reads ok fine.ok r _).trans (and_iff_right fun i hi => ?_))
  simp only [S, Checks.part, Checks.Used, List.length_nil, if_true, if_pos hi, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, add_sub_cancel]
end RobustTables

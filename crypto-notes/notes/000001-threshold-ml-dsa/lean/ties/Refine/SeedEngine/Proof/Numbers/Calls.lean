import Refine.SeedEngine.Proof.Numbers.ShortSums
import Refine.SeedEngine.Proof.Draw.All
import Refine.SeedEngine.Proof.Plan.Sizes
/-! # The calls on numbers and on strings of eight bytes, in the terms of the claim -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {aes : Cipher} {k : keys.Keys} {P : Plan} {u : Use} {rid : Bytes} {streams : List (Array U8 64#usize)} {T : ℕ → Prop} {r : ℕ}

/-- The bits of the check ring over 2^n, if the check folds. -/
def foldBits (P : Plan) : ℕ := if P.parties.folds then checkBits P else 0
theorem held_eq (P : Plan) (n : ℕ) : held P n = max n (foldBits P) := by unfold held foldBits; split <;> simp
theorem held_wide (h : Drawable P) (n : Usize) : Plan.held P n ⦃ x => x.val = max n.val (foldBits P) ⦄ :=
  held_eq P _ ▸ held_of P n fun k hk => let ⟨f, hf, e⟩ := List.mem_map.1 hk; h.bits.2 f hf k e

theorem mem_readers {c w : ℕ} : w ∈ readers P T c ↔ T c ∧ w ∈ wiresOf P c := by
  simp only [readers, mem_wiresOf, From, List.mem_filter, List.mem_range, decide_eq_true_eq, and_comm (b := _ = c), and_left_comm]
theorem readers_eq {c : ℕ} (h : T c) : readers P T c = wiresOf P c :=
  List.filter_congr fun w _ => Bool.eq_iff_iff.2 (by simp only [From, h, true_and, decide_eq_true_eq, and_comm (b := _ = c)])
theorem z41 : ∃ n : Usize, zRing 41 = .Z n ∧ n.val = 41 := ⟨_, rfl, by
  rcases System.Platform.numBits_eq with e | e <;> simp [UScalar.val, e]⟩
theorem units_eq (n : Node) : units n = pieces n := by unfold units pieces; split <;> simp_all
theorem mem_copies {c : ℕ} (h : c ∈ copiesOf P r) : c < P.regions.val.length ∧ (region P r).unit ≠ .Prime ∧
    (c = r ∨ ∃ r' ∈ (region P c).copy, r'.val = r) := by
  unfold copiesOf at h
  split at h
  · simp at h
  · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Option.map_eq_some_iff] at h
    exact ⟨h.1, ‹_›, h.2.2⟩
/-- A copy differs from its original in the slot alone, and holds numbers. -/
theorem copy_eq (h : Drawable P) (hw : WideRegion P r) {c} (hc : c < P.regions.val.length) {r'} (e : r' ∈ (region P c).copy) (er : r'.val = r) :
    r < c ∧ ((∃ n, Numbered n (region P r).unit) ∨ (region P r).unit = .Small) ∧ (region P c).unit = (region P r).unit ∧
      (region P c).len = (region P r).len ∧ (region P c).start = (region P r).start ∧ (region P c).family = (region P r).family := by
  subst er
  have eu := h.copies _ (region_mem hc) _ e
  have wc : WideRegion P c := by
    rcases h.units c hc with d | d | d | d | d
    iterate 3 exact absurd (by simp [PlainUnit, eu, d]) (wide_not_plain hw)
    · exact d
    · simp [d.2.2] at e
  obtain ⟨a, -, b, d⟩ := wc.2.2.1 _ e
  exact ⟨a, eu ▸ b, eu.symm, (congrArg (·.len) d).symm, (congrArg (·.start) d).symm, (congrArg (·.family) d).symm⟩
/-- What the rules say of a wire that reads region c. -/
theorem reader_facts (h : Drawable P) {c w : ℕ} (hw : w ∈ wiresOf P c) {b a} (e : placeOf P b w = some a) :
    a.val + units (node P w) ≤ (region P c).len.val ∧ ∃ r', r'.val = c ∧ if b then (node P w).op = .Second r' a ∧ (region P c).copy = none ∧
      SecondUnit (node P w).ring (region P c).unit else (node P w).op = .Drawn r' a ∧
      RingOk (node P w).ring ∧ FitsUnit (node P w).ring (region P c).unit := by
  obtain ⟨lt, r', a', o, rfl⟩ := mem_wiresOf.1 hw
  have := h.nodes w lt
  rcases o with o | o <;> cases b <;> simp only [placeOf, o, reduceCtorEq, Option.some.injEq] at e <;> subst e <;> simp only [PieceOk, o] at this
  · exact ⟨units_eq _ ▸ this.1.2.2.2, r', rfl, by simpa [o] using this.2⟩
  · exact ⟨units_eq _ ▸ this.1.2.2.2, r', rfl, by simpa [o] using this.2⟩
theorem in_order (h : Drawable P) {c b} (hb : b = true → (region P c).unit ≠ .Small) : InOrder P T c b := fun w m w' m' a e a' e' lt => by
  obtain ⟨-, r1, rfl, f⟩ := reader_facts h (mem_readers.1 m).2 e
  obtain ⟨-, r2, e2, f'⟩ := reader_facts h (mem_readers.1 m').2 e'
  obtain rfl : r2 = r1 := UScalar.eq_of_val_eq e2
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at f f'
  · rw [units_eq]
    exact h.order _ _ _ _ _ lt (readers_lt m') f.1 f'.1
  · rw [units_eq]
    exact h.second _ _ _ _ _ lt (readers_lt m') f.1 f'.1 (hb rfl)
theorem within (h : Drawable P) (c : ℕ) : Within P T c (region P c).len.val := fun _ m =>
  have p := h.piece (mem_readers.1 m).2
  ⟨p.2.1, p.2.2.1, fun _ _ e => (reader_facts h (mem_readers.1 m).2 e).1⟩
theorem shaped (h : Drawable P) (hr : r < P.regions.val.length) (hw : WideRegion P r) (h0 : (region P r).copy = none) (hT : T r) :
    Shaped P T r (foldBits P) := by
  have bits : foldBits P ≤ 41 := by have := h.bits.1; unfold foldBits; split <;> omega
  refine ⟨h.terms, ⟨hr, h.lengths.2.1⟩, hw.1.imp_left fun ⟨n, s, e, d⟩ => ⟨s, e, by split_ifs at d <;> omega⟩,
    ⟨hw.2.1, (h.regions _ (region_mem hr)).2.2⟩, ⟨by omega, held_wide h⟩, within h r, ⟨in_order h nofun, fun c => in_order h (by simp [c])⟩,
    fun c hc => ?_, fun w m => ⟨fun c e => ?_, fun c e => ?_, fun c => ?_⟩, fun c => ?_⟩
  · obtain ⟨lt, np, same⟩ := mem_copies hc
    have eq : (region P c).unit = (region P r).unit ∧ (region P c).len = (region P r).len := by
      rcases same with rfl | ⟨r', e, er⟩
      · exact ⟨rfl, rfl⟩
      · have := copy_eq h hw lt e er
        exact ⟨this.2.2.1, this.2.2.2.1⟩
    refine ⟨(h.regions _ (region_mem lt)).1, eq.2 ▸ within h c, in_order h fun d => by simp_all, fun w m => ⟨fun ne => ?_, fun e => ?_⟩⟩
    · obtain ⟨r', e, er⟩ := same.resolve_left ne
      have nd : (region P r).unit ≠ .Down := fun d => by simpa [d, Numbered] using (copy_eq h hw lt e er).2.1
      rw [decide_eq_false nd]
      refine (placed m false).resolve_right fun s => ?_
      obtain ⟨a, s⟩ := Option.isSome_iff_exists.1 s
      obtain ⟨-, _, -, f⟩ := reader_facts h (mem_readers.1 m).2 s
      simp only [Bool.not_false, if_true] at f
      simp [f.2.1] at e
    · obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 e
      obtain ⟨-, _, -, f⟩ := reader_facts h (mem_readers.1 m).2 e
      rw [eq.1] at f
      by_cases d : (region P r).unit = .Down
      · simp only [d, decide_true, if_true, SecondUnit, reduceCtorEq, false_and, true_and, false_or, or_false] at f
        obtain ⟨n, e, v⟩ := z41
        exact ⟨n, .inl (f.2.2.trans e), by omega, by omega, by rw [d, v]; decide⟩
      · simp only [d, decide_false, Bool.false_eq_true, if_false] at f
        obtain ⟨-, ok, fit⟩ := f
        have wide := hw.1
        cases g : (node P w).ring <;> simp only [g, FitsUnit, RingOk, PlainRing, WideRing, ShortRing, reduceCtorEq, if_true, if_false, false_or, or_false,
          or_true, false_and, exists_false] at ok fit <;> try (simp [fit, Numbered] at wide np d; done)
        case P => exact (fit.elim np d).elim
        case Z n =>
          obtain ⟨n', e, n1, n2⟩ := ok
          obtain rfl : n = n' := by simpa using e
          refine ⟨n, .inl rfl, n1, by omega, ?_⟩
          rcases fit with ⟨s, e, d⟩ | ⟨e, d | d⟩ <;> simp only [e, d, unitSize] <;> first | omega | (split_ifs <;> omega)
        case L n =>
          obtain ⟨n', e, n1, n2⟩ := ok
          obtain rfl : n = n' := by simpa using e
          obtain ⟨s, e, d⟩ := fit
          exact ⟨n, .inr rfl, n1, by omega, by simp only [e, d, unitSize]; split_ifs <;> omega⟩
  · obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 e
    obtain ⟨-, _, -, -, ok, fit⟩ := reader_facts h (mem_readers.1 m).2 e
    cases g : (node P w).ring <;> rcases c with c | c <;> simp_all [FitsUnit, Numbered]
  · obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 e
    obtain ⟨-, _, -, -, -, fit⟩ := reader_facts h (mem_readers.1 m).2 e
    simpa [SecondUnit, c] using fit
  · by_contra e
    obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨-, _, -, -, -, fit⟩ := reader_facts h (mem_readers.1 m).2 e
    rcases c with ⟨s, c⟩ | c <;> simp [SecondUnit, c] at fit
  · obtain ⟨-, two, last⟩ := hw.2.2.2 c h0
    have e : (readers P T r).filter (fun w => (placeOf P true w).isSome) = seconds P r := by
      rw [readers_eq hT, wiresOf, List.filter_filter, seconds]
      refine List.filter_congr fun w _ => ?_
      cases o : (node P w).op <;> simp [placeOf, From, o]
    obtain ⟨w, l, e1, rw1, l1⟩ := List.map_eq_cons_iff.1 two
    obtain ⟨w', l', rfl, rw2, l2⟩ := List.map_eq_cons_iff.1 l1
    obtain rfl := List.map_eq_nil_iff.1 l2
    refine ⟨w, w', e.trans e1, rw1, rw2, fun a ha => ?_⟩
    have m : w' ∈ readers P T r := (List.mem_filter.1 (show w' ∈ List.filter _ _ by rw [e, e1]; simp)).1
    obtain ⟨-, r', rfl, o, -⟩ := reader_facts h (mem_readers.1 m).2 ha
    rw [units_eq]
    exact last w' r' a o rfl (readers_lt m)

end Refine.SeedEngine.Batch.Proof.Num

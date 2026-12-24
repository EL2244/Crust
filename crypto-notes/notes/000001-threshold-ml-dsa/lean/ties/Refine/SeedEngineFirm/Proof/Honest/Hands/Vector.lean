import Refine.SeedEngineFirm.Proof.Honest.Hands.Shorts
/-! # The rows of a vector, and the words of a tally -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Hold
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Prove (Rows Grid Star Book Six)
open Account Refine.SeedEngineFirm.Proof Refine.SeedEngineFirm.Proof.Sheet
open Run (Online Staged Carries Kind)
variable {R : Type} [CommRing R] {A : ℕ} {B : Plan} {x : ℕ → Mem} {word : ℕ → ℕ → ℕ → Vec} {j : ℕ} {views : Slice (Array U8 64#usize)}
  {msg : ℕ → ℕ → Bytes} {check : Option ℕ} {lines : List ℕ} {last r i a : ℕ} {tests : List Test}

section
variable (T : Cast A B x word) (S : ∀ l ∈ members A, ∃ p st, Staged (scene B x j views msg word check l) p st lines last) (ha : a ∈ members A)
  (h1 : 1 ≤ r) (h2 : r ≤ last) (hi : i ∈ (bare B j views check).taken lines r)
include T S ha h1 h2 hi
theorem load_word {n} (e : (loads B r)[i]!.word = some n) : Lie B.terms (unitRing (classOf (loads B r)[i]!.ring)) (loads B r)[i]!.count A (word · r n) ∧
    ∀ l, (word l r n).Has (unitRing (classOf (loads B r)[i]!.ring)) (loads B r)[i]!.count := by
  obtain ⟨_, _, s⟩ := S a ha
  have lt : i < (loads B r).length := List.mem_range.1 (List.mem_filter.1 hi).1
  have le := h2.trans s.check.2.2.1
  rw [getElem!_pos _ i lt] at e ⊢
  obtain ⟨k1, k2⟩ := Run.ask_at T.plan.facts.1 h1 i lt e
  have := T.words r le n (by rw [asks, List.length_append]; omega)
  rwa [k2, askRing, Plans.classNo_ask, askFor, Build.word_val (T.plan.count h1 le (List.getElem_mem lt))] at this
theorem lin_fam {ring} (hr : (loads B r)[i]!.ring = ring) (W : Lanes (deg B) ring R) {z : ℕ → R}
    (each : ∀ w < B.nodes.val.length, (node B w).ring = ring → Each (At B A z) fun l : In A => W.val ((x l).points w))
    (lie : ∀ c y, Lie B.terms ring c A y → SeedEngineFirm.OnCurve z B.terms.f.val c A fun l => W.val (y l)) :
    let ld := (loads B r)[i]!
    Fam W (At B A z) ld.count fun l => (ld.word.elim (.zero ld.ring ld.count) fun n => if IsWholeRing ld.ring then
      weighedWord B.terms ld.ring ((ld.places B).map fun a => (step B a.1).count.val).sum ld.senders j (word l r n) else narrowed ld.ring
        (if ld.Plain then (word l r n).scale ((bare B j views check).factor ld 0) else word l r n)).add ((scene B x j views msg word check l).linear ld) := by
  obtain ⟨_, _, s⟩ := S a ha
  have m := Fit.at_mem (List.mem_range.1 (List.mem_filter.1 hi).1)
  have L := lin_curve z B.terms.f.val A
  refine Fam.add ?_ L (linear_fam T.plan L (T.plan.kind h1 (h2.trans s.check.2.2.1) m) hr W (fun e he w hw c k => .of (each w k.1 k.2.1) fun l => ?_) ..)
  · cases e : (loads B r)[i]!.word with
    | none => simpa only [Option.elim_none, hr] using Fam.zero L
    | some n =>
      obtain ⟨k1, k2⟩ := load_word T S ha h1 h2 hi e
      have lane : unitRing (classOf ring) = ring ∧ ¬ IsWholeRing ring ∧ narrowed ring = id := by
        rcases W.lane with rfl | rfl | rfl <;> exact ⟨rfl, by simp [IsWholeRing], rfl⟩
      rw [hr, lane.1] at k1 k2
      have y : Fam W (At B A z) _ fun l : In A => word l r n := .of (each_on (lie _ _ k1) fun l _ => (W.has (k2 l)).2) fun l => k2 l
      simp only [hr, Option.elim_some, if_neg lane.2.1, lane.2.2, id]
      split
      exacts [y.scale L _, y]
  · obtain ⟨_, _, s⟩ := S l l.2
    refine k.2.1 ▸ k.2.2 ▸ T.has k.1 l.2 (s.there w (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, List.mem_range'_1.2 (by omega),
      List.mem_flatMap.2 ⟨i, hi, List.mem_flatMap.2 ⟨e, he, ?_⟩⟩⟩))) (by rcases W.lane with e | e | e <;> simp [k.2.1, e])
    simpa only [List.append_assoc] using List.mem_append_right _ hw
theorem vector_keeps : Keeps (Inv A B tests) fun l : In A => (scene B x j views msg word check l).vector r i := fun w w' k e => by
  have car (l) (hl : l ∈ members A) (h) : ∃ st, Carries (scene B x j views msg word check l) st (loads B r)[i]! :=
    let ⟨_, st, s⟩ := S l hl; ⟨st, s.carries h1 h2 hi h⟩
  obtain ⟨_, _, s⟩ := S a ha
  have kind := T.plan.kind h1 (h2.trans s.check.2.2.1) (Fit.at_mem (List.mem_range.1 (List.mem_filter.1 hi).1))
  simp only [Scene.vector, Scene.other, pure_bind, (scene_eq ..).1, (scene_eq ..).2.2.1] at e
  have ring : LaneRing (loads B r)[i]!.ring ∨ (∃ n, (loads B r)[i]!.ring = .Z n) ∨ Commits (loads B r)[i]!.ring ∧ ∃ q, (loads B r)[i]!.places B = [q] ∧
      (step B q.1).ring = (loads B r)[i]!.ring ∧ (loads B r)[i]!.word.isSome := by
    rcases kind with ⟨_, _, b, -⟩ | ⟨q, b, -, o, -⟩ | ⟨q, b, -, -, o, -⟩
    · exact b.ring.imp_right fun ⟨n, e, _⟩ => .inl ⟨n, e⟩
    · have := (T.plan.place b.place.1).ring
      have bits := T.plan.facts.2.2.2.1
      rw [← b.ring] at this
      have go (c : Commits (loads B r)[i]!.ring) : Commits (loads B r)[i]!.ring ∧ ∃ q, (loads B r)[i]!.places B = [q] ∧
        (step B q.1).ring = (loads B r)[i]!.ring ∧ (loads B r)[i]!.word.isSome := ⟨c, _, b.places, b.ring.symm, o⟩
      rcases this with (e | e | e | e) | (e | e) | ⟨n, p, ⟨e, -⟩ | ⟨e, _⟩⟩
      exacts [.inl (.inl e), .inl (.inr (.inl e)), .inr (.inr (go (.inl e))), .inr (.inr (go (.inr (.inl e)))), .inl (.inr (.inr e)),
        .inr (.inr (go (.inr (.inr (.inl e))))), .inr (.inl ⟨n, e⟩), .inr (.inr (go (.inr (.inr (.inr ⟨n, e, p, by omega⟩)))))]
    · exact .inl (.inr (.inl o))
  rcases ring with (hr | hr | hr) | ⟨n, hr⟩ | ⟨hr, q, e1, e2, e3⟩
  · have y := (lin_fam T S ha h1 h2 hi hr (bits _) (fun w hw k => T.ks hw (.inl k)) fun _ _ => id).each.1
    simp only [hr] at e y
    rw [← funext fun l => (Prod.mk.inj (Option.some.inj (e l))).2]
    obtain ⟨st, c⟩ := car a ha (.inl (.inl hr))
    exact k.k (bit_rows T c hr y k.book.rows.1) fun l => ⟨longer_fold (fun _ _ => longer_append ..) .., closed_fold (fun _ _ => longer_append ..)
      (fun _ _ h => closed_append h _) _ (k.good l).1.rows.1 (k.good l).1.closed.1⟩
  · have y := (lin_fam T S ha h1 h2 hi hr (residues _) (fun w hw k => T.qs hw k) fun _ _ => id).each.1
    simp only [hr] at e y
    rw [← funext fun l => (Prod.mk.inj (Option.some.inj (e l))).2]
    exact k.f (rows_on k.book.rows.2.1 (y.map fun _ => curve_map (AdjoinRoot.of _))) fun l =>
      ⟨longer_rows .., closed_rows (k.good l).1.rows.2.1 (k.good l).1.closed.2.1 _⟩
  · have y := (lin_fam T S ha h1 h2 hi hr (shorts _) (fun w hw k => T.ss hw k) fun _ _ => id).each
    simp only [hr] at e y
    obtain ⟨st, c⟩ := car a ha (.inl (.inr (.inr hr)))
    exact short_rows T c hr y.1 y.2 w w' k e
  · obtain ⟨st, c⟩ := car a ha (.inr ⟨n, hr⟩)
    obtain ⟨s, pk⟩ := c.wide n hr
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (Run.packed_ne (Fit.at_mem (List.mem_range.1 (List.mem_filter.1 hi).1)) pk)
    obtain ⟨lt, rq⟩ := kind.places.2 q (by rwa [Load.places, pk])
    have n17 := ((T.plan.place lt).wide n (rq.trans hr)).2
    obtain ⟨m, em⟩ : ∃ m, (loads B r)[i]!.word = some m := by
      rcases kind with ⟨_, _, -, o⟩ | ⟨_, b, -⟩ | ⟨_, b, -⟩
      exacts [Option.isSome_iff_exists.1 o, absurd ⟨s, pk⟩ b.unpacked, absurd ⟨s, pk⟩ b.unpacked]
    obtain ⟨k1, k2⟩ := load_word T S ha h1 h2 hi em
    rw [hr] at k1 k2
    have y := each_down T.plan.laid.terms (n := 17) (k := 32) (by omega) (by omega) (each_on k1 fun l _ => (k2 l).2)
    have plain : ¬ (loads B r)[i]!.Plain := fun ⟨_, c⟩ => by rw [pk] at c; cases c
    obtain rfl : n = 17#usize := UScalar.eq_of_val_eq n17
    simp only [hr, em, Option.elim_some, if_neg plain, if_neg (show ¬ IsWholeRing (.Z 17#usize) by simp [IsWholeRing]), narrowed] at e
    rw [← funext fun l => (Prod.mk.inj (Option.some.inj (e l))).2]
    refine ⟨⟨k.book.rows, k.book.stars.append (.cons (star_in T c hr rfl ?_) .nil), k.book.grids, k.book.spent⟩, k.same, fun l => ?_, k.rest, k.ends⟩
    · exact (funext fun l : In A => Vec.ls_two ((word l r m).ls 17)).symm ▸ y
    · obtain ⟨g, inner⟩ := k.good l
      obtain ⟨st, c⟩ := car l l.2 (.inr ⟨_, hr⟩)
      exact ⟨⟨g.rows, g.closed, List.forall_mem_append.2 ⟨g.stars, List.forall_mem_singleton.2 (star_good T c l.2 hr _)⟩, g.grids, g.spent⟩, inner⟩
  · have wr : IsWholeRing (loads B r)[i]!.ring := by rcases hr with e | e | e | ⟨n, e, -⟩ <;> rw [e] <;> simp [IsWholeRing]
    obtain ⟨n, en⟩ := Option.isSome_iff_exists.1 e3
    obtain ⟨k1, k2⟩ := load_word T S ha h1 h2 hi en
    have y := whole_weighed T.plan.laid.terms hr k1 k2 ([q].map fun a => (step B a.1).count.val).sum (loads B r)[i]!.senders j
    simp only [en, Option.elim_some, if_pos wr, e1, List.headD_cons] at e
    have e (l : In A) : (if q.1 ∈ (bare B j views check).whole then modify fun w => { w with rest := Function.update w.rest q.1 (weighedWord B.terms
        (loads B r)[i]!.ring ([q].map fun a => (step B a.1).count.val).sum (loads B r)[i]!.senders j (word l r n)) } else throw .Order : Rowing Unit) (w l) =
        some (.ok (), w' l) := by
      have := e l
      rcases hr with e | e | e | ⟨n, e, -⟩ <;> simp only [e] at this ⊢ <;> exact this
    split at e
    swap; · cases e ⟨a, ha⟩
    rw [← funext fun l => (Prod.mk.inj (Option.some.inj (e l))).2]
    refine ⟨k.book, k.same, k.good, fun p => ?_, k.ends⟩
    by_cases c : p = q.1
    · simpa only [c, Function.update_self, e2] using y
    · simpa only [Function.update_of_ne c] using k.rest p
end
theorem commit_at (h : Online B) {n} (hn : n < (tallies B).length) : commitIn B (tallies B)[n]!.commit.val = some n := by
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 ((Plans.commitIn_some B).2 ⟨_, Fit.at_mem hn, rfl⟩)
  obtain ⟨lt, ec⟩ := Plans.commitIn_lt B e
  have apart : (tallies B).Pairwise fun a b => a.commit.val + 1 < b.commit.val ∨ b.commit.val + 1 < a.commit.val := by
    obtain ⟨P, b, F, -, -, rfl⟩ := h
    cases b <;> exact F.tallies.1
  rw [getElem!_pos _ c lt, getElem!_pos _ n hn] at ec
  rcases lt_trichotomy c n with k | rfl | k
  · have := List.pairwise_iff_getElem.1 apart c n lt hn k; omega
  · exact e
  · have := List.pairwise_iff_getElem.1 apart n c hn lt k; omega
theorem ends_keeps (T : Cast A B x word) (hc : ∀ n ∈ check, n < (tallies B).length) (r : ℕ) :
    Keeps (Inv A B (bare B j views check).tests) fun l : In A => (scene B x j views msg word check l).ends r := fun w w' k e => by
  simp only [Scene.ends, pure_bind, (scene_eq ..).2.2.2.1, (scene_eq ..).2.2.2.2.1] at e
  split at e <;> rw [← funext fun l => (Prod.mk.inj (Option.some.inj (e l))).2]
  swap; · exact k
  rename_i c
  obtain ⟨n, rfl⟩ := Option.isSome_iff_exists.1 c.1
  have lt := hc n rfl
  obtain ⟨-, le, -, rings, -⟩ := T.plan.facts.2.2.2.2.2.2 _ (Fit.at_mem lt)
  have bits := T.plan.facts.2.2.2.1
  have com : committed B r = ringsOf B n := by rw [committed, c.2, show (bare B j views (some n)).commit = (tallies B)[n]!.commit.val from rfl, commit_at T.plan lt]; rfl
  refine ⟨k.book, k.same, k.good, k.rest, fun i => ?_⟩
  change Whole A B (tallies B)[n]!.tests.val[i]!.ring fun l => (List.mapIdx _ (ringsOf B n))[i]!
  by_cases hi : i < (ringsOf B n).length
  swap; · simp only [getElem!_neg (List.mapIdx _ (ringsOf B n)) i (by simpa using hi)]; exact whole_none _
  have ask : (asks B r)[(worded B r).length + i]! = askFor (ringsOf B n)[i] (wordCount (deg B) (ringsOf B n)[i] 1) (0, 1) := by
    rw [asks, com, getElem!_pos _ _ (by simp [hi]), List.getElem_append_right (by omega), List.getElem_map]
    simp only [Nat.add_sub_cancel_left]
  obtain ⟨k1, k2⟩ := T.words r (c.2 ▸ le.le) ((worded B r).length + i) (by simp [asks, com, hi])
  rw [ask, askRing, Plans.classNo_ask] at k1 k2
  simp only [getElem!_pos (List.mapIdx _ (ringsOf B n)) i (by simpa using hi), List.getElem_mapIdx]
  rw [show (tallies B)[n]!.tests.val[i]!.ring = (ringsOf B n)[i] by
    rw [getElem!_pos (tallies B)[n]!.tests.val i (by simpa [ringsOf] using hi)]; exact (List.getElem_map _).symm]
  refine whole_weighed T.plan.laid.terms ?_ k1 k2 ..
  have := rings.subset (List.getElem_mem hi)
  have chk := (T.plan.laid.tallies.2 _ (Fit.at_mem lt)).2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with e | e | e | e
  exacts [.inl e, .inr (.inl e), .inr (.inr (.inl e)), by
    obtain ⟨t, m, et⟩ := List.mem_map.1 (List.getElem_mem hi)
    rcases et.trans e ▸ chk t m with c | c | ⟨b, c, p, -⟩ | c | c | c <;> cases c
    exact .inr (.inr (.inr ⟨_, e, p, by rw [Build.word_val (by omega)]; omega⟩))]

end Refine.SeedEngineFirm.Honest.Hold

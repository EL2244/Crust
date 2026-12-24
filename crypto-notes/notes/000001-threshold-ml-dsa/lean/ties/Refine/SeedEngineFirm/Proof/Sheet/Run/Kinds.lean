import Refine.SeedEngineFirm.Proof.Sheet.Run.Base
import Refine.SeedEngineFirm.Proof.Plans.OnFirm
import Refine.SeedEngineFirm.Proof.Plans.Listed
import Refine.SeedEngineFirm.Proof.Plans.Reads
/-! # The vectors of a run and their words -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.course (Course Left Round)
open Vectors
variable {B : Plan} {r : ℕ} {l : Load}

/-- The rules on the places of a run. -/
structure PlaceOk (B : Plan) (q : ℕ) : Prop where
  rules : StepOk B q
  admitted : Admitted B q
  ring : FirmRing (firmBits B) (step B q).ring
  wide : ∀ n, (step B q).ring = .Z n → (step B q).packed.isSome ∧ n.val = 17
  formed : IsWholeRing (step B q).ring ∨ (step B q).form.isSome
  bare : IsBare B q → (step B q).ring = .Residue ∧ (step B q).parts.val = [] ∧ (step B q).dot = none
theorem mem_steps {q} (h : q < B.steps.val.length) : step B q ∈ B.steps.val := by rw [step, getElem!_pos B.steps.val q h]; exact List.getElem_mem h
theorem Online.place (h : Online B) {q} (hq : q < B.steps.val.length) : PlaceOk B q := by
  have L := h.laid
  obtain ⟨P, b, F, R, run, rfl⟩ := h
  have O : OnlineOk P := by simpa [run] using F.mode
  replace hq : q < P.steps.val.length := by cases b <;> exact hq
  have m := mem_steps hq
  cases b <;> exact ⟨L.steps q hq, (O.places q hq).1, (F.places _ m).1, fun n c => ⟨((O.places q hq).2 n c).1, ((O.places q hq).2 n c).2.1⟩, (R _ m).1,
    fun c => ⟨(O.bare q c).2.2.1, (O.bare q c).2.2.2.2.2.1, (O.bare q c).2.2.2.2.1⟩⟩
theorem Online.facts (h : Online B) : B.run = true ∧ B.firm.isSome ∧ rounds B < 256 ∧ firmBits B ≤ 22 ∧ LinesOk B ∧
    (∀ L ∈ B.lines.val, (readBy L).length ≤ 40) ∧ ∀ c ∈ tallies B, 1 ≤ c.commit.val ∧ c.commit.val < rounds B ∧ c.wires.2.val ≤ B.nodes.val.length ∧
      (c.tests.val.map (·.ring)).Sublist [.K, .F, .P26, .L (Build.word (firmBits B))] ∧ ∀ t ∈ c.tests.val, t.levels.val.length ≤ 64 ∧ t.lasts.val.length ≤ 32 := by
  obtain ⟨P, b, F, R, run, rfl⟩ := h
  have O : OnlineOk P := by simpa [run] using F.mode
  have M := firmMirrored_holds P F
  obtain ⟨-, -, -, -, e5, e6, e7, -⟩ := bent_same P b
  have et : tallies (bent P b) = tallies P := by cases b <;> rfl
  have eb : firmBits (bent P b) = firmBits P := by cases b <;> rfl
  have er : rounds (bent P b) = rounds P := by cases b <;> rfl
  refine ⟨e6 ▸ run, by cases b <;> exact F.kind.1, er ▸ F.kind.2.2.2.2.2, eb ▸ F.rings.1, ⟨by cases b <;> exact F.size.2.2.2.checks, fun L k => ?_⟩,
    fun L k => ?_, fun c k => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := F.size.2.2.2.lines L (e5 ▸ k)
    exact ⟨a1, fun w hw => (a2 w hw).trans_eq Mirror.bent_len.symm, fun u hu => (Mirror.bent_shownLow M (a3 u hu)).1⟩
  · rw [e5] at k
    have p := (O.lines L k).2.1
    have : L.parts.val.length ≤ 32 := by
      cases c : L.parts.val with
      | nil => simp
      | cons a _ => exact c ▸ ((F.lines L k).1.2.2.1 a (by simp [c])).2.2.le
    cases c1 : L.dot <;> cases c2 : L.form.linear <;> cases c3 : L.wire <;> simp [readBy, p, c1, c2, c3] <;> omega
  · have T := F.tallies.2 c (et ▸ k)
    refine ⟨T.rounds.1, er ▸ T.rounds.2, T.ranges.2.2.1.trans_eq Mirror.bent_len.symm, eb ▸ T.rings.2, fun t ht => ?_⟩
    have some : ∀ {R T : Type} [CommRing R] {C : Field R T}, Slots.TestOk C P t → t.levels.val.length ≤ 64 ∧ t.lasts.val.length ≤ 32 := fun k => by
      refine ⟨k.levels.1 ▸ k.counts.1, ?_⟩
      have s : t.lasts.val.map (·.slot.val) ⊆ List.range P.terms.slots.val := fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact List.mem_range.2 (k.lasts.2.2.2 a ha).1
      have := (List.subperm_of_subset (k.lasts.1.imp ne_of_lt) s).length_le
      have v := k.plan.1
      unfold Valid at v
      simp at this; omega
    rcases (T.tests t ht).rules with k | k | k | ⟨-, k⟩ <;> exact some k
theorem Online.asks (W : Words64) (h : Online B) (hr : r ≤ rounds B) : AsksOk B.terms (preparers B) (asks B r) := by
  obtain ⟨P, b, F, -, -, rfl⟩ := h
  cases b <;> exact (onFirm_holds W P F).2.2 r hr

/-- A bundle, a place that is summed, or a bare place. -/
inductive Kind (B : Plan) (l : Load) : Prop
  | bundle (s most) : IsBundle B l s most → l.word.isSome → Kind B l
  | plain (q) : IsSingle B l q → l.carry = .plain q → l.word.isSome → l.senders = preparers B → l.count = wordCount (deg B) l.ring (step B q).count.val →
      l.bytes = (if l.ring = .Bit then (l.count * deg B + 7) / 8 else ringBytes l.ring (step B q).count.val) → Kind B l
  | bare (q) : IsSingle B l q → l.carry = .bare q → l.word = none → l.ring = .Residue → l.count = (step B q).count.val →
      l.bytes = ringBytes .Residue l.count → Kind B l
theorem size_eq (h : Online B) {q} (hq : q < B.steps.val.length) : Batch.size (step B q) = ringBytes (step B q).ring (step B q).count.val := by
  rcases (h.place hq).admitted.1 with k | k <;> simp [Batch.size, k]
theorem Online.kind (h : Online B) (h1 : 1 ≤ r) (h2 : r ≤ rounds B) (hl : l ∈ loads B r) : Kind B l := by
  have run := h.facts.1
  rcases load_cases (spaced h.laid) h1 h2 hl with ⟨s, most, k⟩ | ⟨q, k⟩
  · refine .bundle s most k ?_
    rcases mem_fold _ _ hl with c | ⟨q, -, w, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 c; simp [run]
    · have := k.carry; unfold single at this; dsimp only at this; split_ifs at this
  obtain ⟨lt, -, w, e⟩ := k.place
  have P := h.place lt
  have nk : ¬ ∃ j, (step B q).kind = .Input j ∨ (step B q).kind = .Note j := by rcases P.admitted.1 with c | c <;> simp [c]
  have er := k.ring
  by_cases c : IsBare B q
  · have ring := (P.bare c).1
    simp only [single, if_neg nk, if_pos c, size_eq h lt, ring] at e
    exact .bare q k (by rw [e]) (by rw [e]) (er.trans ring) (by rw [e]; rfl) (by rw [e]; rfl)
  · simp only [single, if_neg nk, if_neg c, run, if_true, size_eq h lt] at e
    have := P.admitted.2.2.2
    rw [if_neg c] at this
    exact .plain q k (by rw [e]) (by rw [e]; rfl) (by rw [k.senders, this.1]; rfl) (by rw [e]) (by rw [e])
theorem single_word {q w n} (h : (single B q w).word = some n) : w = n := by
  unfold single at h
  dsimp only at h
  split_ifs at h <;> exact Option.some.inj h
/-- The word of vector i comes after those of the vectors before it. -/
theorem word_at (run : B.run = true) (i : ℕ) (hi : i < (loads B r).length) {n} (h : (loads B r)[i].word = some n) :
    n = (((loads B r).take i).filter (·.word.isSome)).length := by
  have main : ∀ (L : List ℕ) (out : List Load), (∀ i (hi : i < out.length) n, out[i].word = some n → n = ((out.take i).filter (·.word.isSome)).length) →
      let all := L.foldl (init := out) fun out p => out ++ [single B p (out.filter (·.word.isSome)).length]
      ∀ i (hi : i < all.length) n, all[i].word = some n → n = ((all.take i).filter (·.word.isSome)).length := by
    intro L
    induction L with
    | nil => exact fun _ h => h
    | cons q L ih =>
      refine fun out h => ih _ fun i hi n e => ?_
      by_cases c : i < out.length
      · rw [List.getElem_append_left c] at e; rw [List.take_append_of_le_length c.le]; exact h i c n e
      · obtain rfl : i = out.length := by simp at hi; omega
        rw [List.getElem_concat_length rfl] at e
        rw [List.take_left' rfl]
        exact (single_word e).symm
  refine main _ _ (fun i hi n e => ?_) i hi n h
  simp only [bundles, run, if_true, List.getElem_mapIdx, Option.some.injEq] at e
  rw [List.filter_eq_self.2 fun a ha => ?_, List.length_take, ← e, min_eq_left hi.le]
  obtain ⟨k, _, rfl⟩ := List.mem_mapIdx.1 (List.mem_of_mem_take ha)
  simp [run]
theorem ask_at (run : B.run = true) (h1 : 1 ≤ r) (i : ℕ) (hi : i < (loads B r).length) {n} (h : (loads B r)[i].word = some n) :
    n < (worded B r).length ∧ (asks B r)[n]! = askFor (loads B r)[i].ring (loads B r)[i].count (loads B r)[i].slots := by
  have e := word_at run i hi h
  have split : (loads B r).filter (·.word.isSome) = ((loads B r).take i).filter (·.word.isSome) ++ (loads B r)[i] :: ((loads B r).drop (i + 1)).filter (·.word.isSome) := by
    conv_lhs => rw [← List.take_append_drop i (loads B r), List.drop_eq_getElem_cons hi, List.filter_append, List.filter_cons, h]
    rfl
  have lt : n < (worded B r).length := by rw [worded, if_neg (by omega), split]; simp [e]
  refine ⟨lt, ?_⟩
  rw [asks, getElem!_pos _ n (by simp; omega), List.getElem_append_left lt]
  simp only [worded, if_neg (show ¬ r = 0 by omega), split, List.map_append, List.map_cons]
  rw [List.getElem_append_right (by simp [e])]; simp [e]
theorem word_inj (run : B.run = true) {i k : ℕ} (hi : i < (loads B r).length) (hk : k < (loads B r).length) {n} (h : (loads B r)[i].word = some n)
    (h' : (loads B r)[k].word = some n) : i = k := by
  have more : ∀ {i k : ℕ} (hi : i < (loads B r).length) {n}, (loads B r)[i].word = some n → i < k →
      (((loads B r).take i).filter (·.word.isSome)).length < (((loads B r).take k).filter (·.word.isSome)).length := fun {i k} hi {n} e c => by
    have := (((List.take_sublist_take_left (l := loads B r) (show i + 1 ≤ k from c))).filter (·.word.isSome)).length_le
    rw [List.take_add_one, List.getElem?_eq_getElem hi, List.filter_append] at this
    simpa [e] using this
  have a := word_at run i hi h
  have b := word_at run k hk h'
  rcases lt_trichotomy i k with c | c | c
  · have := more hi h c; omega
  · exact c
  · have := more hk h' c; omega
theorem Online.count (h : Online B) (h1 : 1 ≤ r) (h2 : r ≤ rounds B) (hl : l ∈ loads B r) : l.count < 2 ^ 32 := by
  have pos : 0 < deg B := (degree_of h.laid.terms).1.bounds.1.trans_lt' (by norm_num)
  rcases h.kind h1 h2 hl with ⟨s, most, k, -⟩ | ⟨q, k, -, -, -, e, -⟩ | ⟨q, k, -, -, -, e, -⟩
  · exact (k.room pos).1.trans_lt k.full.2
  · obtain ⟨P, b, F, -, run, rfl⟩ := h
    have O : OnlineOk P := by simpa [run] using F.mode
    have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := fun s : Step => wordCount (deg (bent P b)) s.ring s.count.val + 8) (mem_steps k.place.1))
    have s : ((bent P b).steps.val.map fun s => wordCount (deg (bent P b)) s.ring s.count.val + 8).sum < 2 ^ 31 := by cases b <;> exact O.sizes.1
    rw [e, k.ring]; omega
  · exact e ▸ (h.laid.toFramed.sized k.place.1).count
theorem packed_ne (hl : l ∈ loads B r) {s} (e : l.carry = .packed s) : s ≠ [] := by
  rcases mem_fold _ _ hl with c | ⟨q, -, w, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 c
    obtain ⟨k, -, c⟩ := List.mem_flatMap.1 (List.getElem_mem hi)
    obtain ⟨ring, -, c⟩ := List.mem_filterMap.1 c
    dsimp only at e
    generalize List.flatMap _ _ = all at *
    generalize all[i] = y at c e
    unfold bundleOn at c
    dsimp only at c
    split at c
    · cases c
    rename_i z
    rw [← Option.some.inj c] at e
    rintro rfl
    rw [List.mapIdx_eq_nil_iff.1 (Carry.packed.inj e)] at z
    exact z (by simp)
  · unfold single at e; dsimp only at e; split_ifs at e
theorem Online.commit (h : Online B) {n} (hn : n < (tallies B).length) : commitIn B (tallies B)[n]!.commit.val = some n := by
  have pw : (tallies B).Pairwise fun a b => a.commit.val ≠ b.commit.val := by
    obtain ⟨P, b, F, -, -, rfl⟩ := h
    cases b <;> exact F.tallies.1.imp (by omega)
  have : (List.range (tallies B).length).filter (fun c => (tallies B)[c]!.commit.val = (tallies B)[n]!.commit.val) = [n] := by
    rw [← show (List.range (tallies B).length).filter (· = n) = [n] by rw [List.filter_eq, List.count_range, if_pos hn]; rfl]
    refine List.filter_congr fun c hc => decide_eq_decide.2 ⟨fun e => by_contra fun ne => ?_, fun e => by rw [e]⟩
    have hc := List.mem_range.1 hc
    rw [getElem!_pos _ c hc, getElem!_pos _ n hn] at e
    rcases Nat.lt_or_gt_of_ne ne with k | k
    exacts [List.pairwise_iff_getElem.1 pw c n hc hn k e, List.pairwise_iff_getElem.1 pw n c hn hc k e.symm]
  rw [commitIn, this]; rfl
theorem single_mem {q} (h : q ∈ places B r) (hq : (step B q).packed = none) : ∃ w, single B q w ∈ loads B r := by
  have main : ∀ (L : List ℕ) (out : List Load), q ∈ L ∨ (∃ w, single B q w ∈ out) →
      ∃ w, single B q w ∈ L.foldl (init := out) fun out p => out ++ [single B p (out.filter (·.word.isSome)).length] := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      refine fun out k => ih _ ?_
      rcases k with k | ⟨w, k⟩
      · rcases List.mem_cons.1 k with rfl | k
        exacts [.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩, .inl k]
      · exact .inr ⟨w, by simp [k]⟩
  exact main _ _ (.inl (List.mem_filter.2 ⟨h, by simpa⟩))
theorem Online.count_pos (h : Online B) (h1 : 1 ≤ r) (h2 : r ≤ rounds B) (hl : l ∈ loads B r) (hw : l.word.isSome) : 0 < l.count := by
  have hm := (degree_of h.laid.terms).1
  have : ∀ ring y, 0 < y → 0 < wordCount (deg B) ring y := fun ring y hy => by
    rcases hm with e | e | e <;> cases ring <;> simp only [wordCount, upto, show deg B = _ from e] <;> omega
  rcases h.kind h1 h2 hl with ⟨s, most, k, -⟩ | ⟨q, k, -, -, -, e, -⟩ | ⟨q, k, -, e, -⟩
  exacts [k.count ▸ this _ _ k.full.1, e ▸ this _ _ (h.place k.place.1).rules.2.1, by simp [e] at hw]
theorem Kind.places (k : Kind B l) : (l.places B).length < cap ∧ ∀ a ∈ l.places B, a.1 < B.steps.val.length ∧ (step B a.1).ring = l.ring := by
  rcases k with ⟨s, most, k, -⟩ | ⟨q, k, -⟩ | ⟨q, k, -⟩
  · simp only [Load.places, k.carry]; exact ⟨k.length, fun a ha => ⟨(k.places a ha).1, (k.places a ha).2.1⟩⟩
  all_goals rw [k.places]; exact ⟨by simp [cap], by simpa using ⟨k.place.1, k.ring.symm⟩⟩

end Refine.SeedEngineFirm.Proof.Sheet.Run

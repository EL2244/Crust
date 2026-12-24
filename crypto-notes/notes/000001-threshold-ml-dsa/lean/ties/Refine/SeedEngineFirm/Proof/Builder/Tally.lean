import Refine.SeedEngineFirm.Proof.Builder.Tally.Moves
import Refine.SeedEngineFirm.Proof.Builder.Tally.Pre
import Refine.SeedEngineFirm.Proof.Builder.Tally.Rows
/-! # The check of a firm program keeps its rules -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec snoc need Makes word_val vec_val snoc_val)
open Full (Firm Core Rest Marks Stage)
variable {c d : Program} {n m after : ℕ} {lines : List ℕ} {R : Ring × Ring × ℕ}

/-- The check rings that take part, the program on which the check makes its places, these places and the new tally. -/
def Takes' (c : Program) (lines : List ℕ) (ring : Ring) : Prop := ∃ R ∈ taking c.plan lines (rings c), ring = R.2.1
def before (c : Program) (lines : List ℕ) (after : ℕ) : Program := need { c with slot := 0#usize } (taking c.plan lines (rings c) ≠ [] ∧
  ∀ k ∈ tallies c.plan, k.commit.val + 1 < commitRound c.plan lines after (rings c) ∨ commitRound c.plan lines after (rings c) + 1 < k.commit.val)
def tests (c : Program) (lines : List ℕ) (after : ℕ) : List Test × Program :=
  (taking c.plan lines (rings c)).mapM (m := Makes) (test c.plan lines after (rings c)) (before c lines after)
def newTally (c : Program) (lines : List ℕ) (after : ℕ) : Tallied := let a := tests c lines after
  ⟨c.«name».1, vec a.1, word (commitRound c.plan lines after (rings c)), (word c.plan.regions.val.length, word a.2.plan.regions.val.length),
    (word c.plan.nodes.val.length, word a.2.plan.nodes.val.length), Build.ruled 36⟩
theorem tallied_eq (c : Program) (lines : List ℕ) (after : ℕ) : tallied lines after c = (word (tallies c.plan).length,
    onFirm (fun F => { F with tallies := snoc F.tallies (newTally c lines after) }) { (tests c lines after).2 with slot := c.slot }) := rfl
theorem map_of {α β : Type} {f : β → α} {G : α → β → Prop} {l : List α} {k : List β} (h : List.Forall₂ (fun i y => f y = i ∧ G i y) l k) :
    k.map f = l := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, a.1, ih]
theorem right_of {α β : Type} {G : α → β → Prop} {l : List α} {k : List β} (h : List.Forall₂ G l k) {y} (hy : y ∈ k) : ∃ x ∈ l, G x y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  exact ⟨_, List.getElem_mem (h.length_eq ▸ hi), h.get (h.length_eq ▸ hi) hi⟩
/-- Each line lies in one ring that takes part. -/
theorem taking_perm {P : Plan} (hl : lines.Nodup) (x : ∀ i ∈ lines, (line P i).slot.elim 0 (·.val) < P.terms.slots.val ∧
    Full.FormRing (line P i).ring) : ((taking P lines (rings c)).flatMap (linesOf P lines)).Perm lines := by
  have cl {R} (hR : R ∈ rings c) {i} (hi : i ∈ linesOf P lines R) : classOf (line P i).ring = classOf R.2.1 := by
    have := (mem_linesOf.1 hi).2.2
    generalize (line P i).ring = a at this
    rcases ring_cases hR with rfl | rfl | rfl | rfl <;> rcases this with (rfl | ⟨⟨_, rfl⟩, z⟩) | rfl | ⟨⟨_, rfl⟩, z⟩ <;>
      first | rfl | simp [Build.Binary] at z
  have pw : (rings c).Pairwise fun a b => classOf a.2.1 ≠ classOf b.2.1 := by simp [rings, Full.rings, classOf]
  refine (List.perm_ext_iff_of_nodup (List.nodup_flatMap.2 ⟨fun R hR => linesOf_nodup hl (taking_sub.subset hR),
    (pw.sublist taking_sub).imp_of_mem fun a b e _ y z => e ((cl (taking_sub.subset a) y).symm.trans (cl (taking_sub.subset b) z))⟩) hl).2
    fun i => ⟨fun y => let ⟨_, _, z⟩ := List.mem_flatMap.1 y; (mem_linesOf.1 z).1, fun y => ?_⟩
  obtain ⟨R, hR, z⟩ : ∃ R ∈ rings c, Likes (line P i).ring R.1 ∨ Likes (line P i).ring R.2.1 := by
    rcases (x i y).2 with ((e | e | e | e) | e | e) | ⟨-, k, e, -⟩ <;> simp [e, rings, Full.rings, Likes, Build.Binary]
  have m := mem_linesOf.2 ⟨y, (x i y).1, z⟩
  exact List.mem_flatMap.2 ⟨R, List.mem_filter.2 ⟨hR, decide_eq_true (.inl (List.ne_nil_of_mem m))⟩, m⟩
theorem linked_of (h : Firm c n) : Linked c.plan := ⟨fun i hi => (h.ties i hi).2, fun x hx => (h.numbers x hx).2.2⟩
theorem firm_before (h : Firm c n) (lines after) : Firm (before c lines after) n := (h.atSlot (s := 0#usize) (by simp)).need _

variable (h : Firm c n) (hl : lines.Nodup ∧ ∀ i ∈ lines, i < c.plan.lines.val.length)
include h hl
/-- One ring, on a program d that has grown from c. -/
theorem test_moves {A a} (hR : R ∈ taking c.plan lines (rings c)) (hA : A R.2.1) (ha : a ≤ c.plan.regions.val.length)
    (s : Moves A a (commitRound c.plan lines after (rings c) - 1) c d m) (hm : max n after + 35 ≤ m) (hs : m + 131000 < 2 ^ 32 - 2 ^ 22) :
    let x := test c.plan lines after (rings c) R d
    Moves A a (commitRound c.plan lines after (rings c) - 1) d x.2 (m + 131000) ∧ (x.2.refused = false → Core c →
      Rest c → Timely c n lines after → x.1.ring = R.2.1 ∧ Slots.order x.1 = linesOf c.plan lines R ∧ Rows c.plan c.«name».1 x.1 ∧
      Added x.2.plan c.«name».1 c.plan.nodes.val.length c.plan.regions.val.length (commitRound c.plan lines after (rings c)) x.1
        (RowPart c.plan x.1) (GapPart c.plan R.2.1)) := by
  have hR' := taking_sub.subset hR
  have hw := Sized.checks h hR'
  obtain ⟨c1, c2⟩ := Sized.counts_small h hl hR' after (rings c)
  obtain ⟨t0, t1, -⟩ := in_time (after := after) hR
  obtain ⟨r1, r2⟩ := Sized.rounds_le h hl after
  have o := open_lt (P := c.plan) (lines := lines) (after := after) (all := rings c)
  have sl := Sized.slots_le h
  have ll := Sized.length_le h hl
  have lz := h.lines_le
  have sm := h.small
  have rows := fun g r y => @rows_of c n after lines R h hl g r y hR
  unfold test
  dsimp only
  rw [show (if c.plan.run then if counts c.plan lines after (rings c) R = [] then commitRound c.plan lines after (rings c) - 1 else
    openRound c.plan lines after (rings c) - 1 - (counts c.plan lines after (rings c) R).length else after) =
    weighedAt c.plan lines after (rings c) R from rfl]
  generalize counts c.plan lines after (rings c) R = l at *
  generalize weighedAt c.plan lines after (rings c) R = w at *
  generalize openRound c.plan lines after (rings c) = op at *
  generalize commitRound c.plan lines after (rings c) = cm at *
  obtain ⟨a1, q1⟩ := levels_moves s hw hA (l := l) (w := w) (fun b hb => (c2 b hb).2) (by omega) (fun _ => by omega) (by omega)
  have l1 : (Full.levels R.2.1 c.plan.parties.wide l w d).1.length = l.length := (Full.mapM_length ..).trans List.length_zipIdx
  generalize Full.levels R.2.1 c.plan.parties.wide l w d = x at *
  generalize hF : (List.range c.plan.terms.slots.val).filter _ = F at *
  have f1 : F.length ≤ 11 := hF ▸ (List.length_filter_le ..).trans (by simpa using sl)
  have f2 (i) (hi : i ∈ F) : i < c.plan.terms.slots.val ∧ l ≠ [] := by
    have := List.mem_filter.1 (hF ▸ hi)
    exact ⟨List.mem_range.1 this.1, (of_decide_eq_true this.2).1⟩
  obtain ⟨a2, q2⟩ := lasts_moves (s.trans a1) hw hA (round := op) (fun i hi => (f2 i hi).1) (by omega) (by omega) (by omega)
  have l2 := Full.mapM_length (last R.2.1 op) F x.2
  generalize F.mapM (m := Makes) (last R.2.1 op) x.2 = y at *
  have s2 := (s.trans a1).trans a2
  generalize hB : (fun s => (∃ i ∈ linesOf c.plan lines R, PartIn c.plan (line c.plan i) s) ∨ s = 0 ∧ l ≠ []) = B
  obtain ⟨a3, l3, q3⟩ := blinds_moves s2 hw hA B (ha.trans s2.wider.regions) (by omega)
  generalize blinds R.2.1 B y.2 = u at *
  obtain ⟨a4, l4, q4⟩ := blinds_moves (s2.trans a3) hw hA (GapPart c.plan R.2.1) (ha.trans (s2.trans a3).wider.regions) (by omega)
  generalize blinds R.2.1 (GapPart c.plan R.2.1) u.2 = v at *
  refine ⟨(((a1.trans a2).trans a3).trans a4).mono (by omega) hs, fun ok g r z => ?_⟩
  have k3 := a4.marks.refused ok
  have k2 := a3.marks.refused k3
  have k1 := a2.marks.refused k2
  have g0 := s.core g (a1.marks.refused k1)
  have g1 := a1.core g0 k1
  have g2 := a2.core g1 k2
  replace q1 := q1 g0 k1
  replace q2 := q2 g1 k2
  replace q3 := q3 g2 k3
  replace q4 := q4 (a3.core g2 k3) ok
  have wd (q : Ring) : nats (vec ((bySlot c.plan lines q).map word)).val = bySlot c.plan lines q :=
    Full.nats_words (fun i hi => by have := hl.2 i (mem_bySlot.1 hi).1; omega) (by have := bySlot_length (P := c.plan) hl.1 q; omega)
  have lv : (vec (l.map word)).val = l.map word := vec_val (by simp; omega)
  have ln : nats (vec (l.map word)).val = l := Full.nats_words (fun x hx => by have := c2 x hx; omega) (by omega)
  have xv : (vec x.1).val = x.1 := vec_val (by omega)
  have yv : (vec y.1).val = y.1 := vec_val (by omega)
  have uv : (vec u.1).val = u.1 := vec_val (by omega)
  have vv : (vec v.1).val = v.1 := vec_val (by omega)
  have ww : (word w).val = w := word_val (by omega)
  generalize ht : (⟨R.2.1, vec ((bySlot c.plan lines R.1).map word), vec ((bySlot c.plan lines R.2.1).map word), word w, vec (l.map word),
    decide (Splits c.plan lines R), vec x.1, vec y.1, vec u.1, vec v.1⟩ : Test) = t
  have ro : Rows c.plan c.«name».1 t := ht ▸ rows g r z rfl (wd _) (wd _) ww ln rfl (by rw [yv]; exact map_of q2)
    fun ⟨j, hj⟩ e => q4.1.1 (vv ▸ e) j hj
  have od : Slots.order t = linesOf c.plan lines R := by rw [← ht, Slots.order, wd, wd]; rfl
  have bl : t.blocks.val ≠ [] ↔ l ≠ [] := by rw [← ht]; simp [lv]
  have part (j) : RowPart c.plan t j ↔ B j := by
    have := ro.order.2.1
    rw [← hB, RowPart, bl]
    rw [od, bl] at *
    exact ⟨fun ⟨i, hi, e⟩ => e.imp (⟨i, hi, ·⟩) id, fun e => e.elim (fun ⟨i, hi, e⟩ => ⟨i, hi, .inl e⟩) fun e =>
      let ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (this e.2); ⟨i, hi, .inr e⟩⟩
  refine ⟨rfl, od, ro, ?_⟩
  subst ht
  have m3 := (a3.trans a4).marks
  refine ⟨by simpa only [ww, lv, List.length_map] using t1, ⟨by simp [lv, xv, l1], fun k hk => ?_⟩, fun e he => ?_,
    by rw [uv]; exact q3.wider a4.wider part, by rw [vv]; exact q4⟩
  · have hk : k < l.length := by simpa [lv] using hk
    have := q1.get (i := k) (by simpa using hk) (by omega)
    simp only [List.get_eq_getElem, List.getElem_zipIdx, Nat.zero_add] at this
    simp only [Slots.blocks, ln, xv, ww]
    rw [getElem!_pos l k hk, getElem!_pos (nats x.1) k (by simp [nats]; omega), show (nats x.1)[k]'(by simp [nats]; omega) = x.1[k].val by simp [nats]]
    exact this.wider ((a2.trans a3).trans a4).wider
  · obtain ⟨i, hi, -, e⟩ := right_of q2 (yv ▸ he)
    exact ⟨op, by simpa only [ww, lv, List.length_map] using t0 (f2 i hi).2, o, e.wider m3.wider m3.fresh⟩
theorem tests_made (hs : n + after + 2 ^ 19 < 2 ^ 32 - 2 ^ 22) {l : List (Ring × Ring × ℕ)} (sub : l.Sublist (taking c.plan lines (rings c))) :
    let x := l.mapM (m := Makes) (test c.plan lines after (rings c)) (before c lines after)
    Moves (Takes' c lines) c.plan.regions.val.length (commitRound c.plan lines after (rings c) - 1) (before c lines after) x.2
      (n + after + 35 + 131000 * l.length) ∧ (x.2.refused = false → Core c → Rest c → Timely c n lines after → List.Forall₂ (fun R t =>
        t.ring = R.2.1 ∧ Slots.order t = linesOf c.plan lines R ∧ Rows c.plan c.«name».1 t ∧ Added x.2.plan c.«name».1 c.plan.nodes.val.length
          c.plan.regions.val.length (commitRound c.plan lines after (rings c)) t (RowPart c.plan t) (GapPart c.plan R.2.1)) l x.1) := by
  have len : l.length ≤ 4 := sub.length_le.trans taking_length
  have hb := firm_before h lines after
  have y := mapM_moves (A := Takes' c lines) (a := c.plan.regions.val.length) (top := commitRound c.plan lines after (rings c) - 1)
    (c := before c lines after) (test c.plan lines after (rings c)) 131000 (fun _ => True) (fun R t P => Core c → Rest c →
      Timely c n lines after → t.ring = R.2.1 ∧ Slots.order t = linesOf c.plan lines R ∧ Rows c.plan c.«name».1 t ∧
      Added P c.«name».1 c.plan.nodes.val.length c.plan.regions.val.length (commitRound c.plan lines after (rings c)) t (RowPart c.plan t)
        (GapPart c.plan R.2.1))
    (fun _ _ _ _ _ k x g r z => let ⟨x1, x2, x3, x4⟩ := x g r z; ⟨x1, x2, x3, x4.wider k.wider k.fresh (fun _ => .rfl) fun _ => .rfl⟩)
    l _ (n + after + 35) (.refl (hb.mono (by omega) (by omega))) trivial (by omega) fun R hR e k hk s _ hs' => by
      obtain ⟨x1, x2⟩ := test_moves hb hl (sub.subset hR) ⟨R, sub.subset hR, rfl⟩ le_rfl s (by omega) hs'
      exact ⟨x1, trivial, fun _ ok g r => x2 ok { g with slot := h.terms.2.2.2.2.1 } { r with }⟩
  exact ⟨y.1, fun ok g r z => (y.2.2 { g with slot := h.terms.2.2.2.2.1 } ok).imp fun _ _ x => x g r z⟩
/-- Some of the rings that take part. -/
theorem tests_moves (hs : n + after + 2 ^ 19 < 2 ^ 32 - 2 ^ 22) {l : List (Ring × Ring × ℕ)} (sub : l.Sublist (taking c.plan lines (rings c))) :
    Moves (Takes' c lines) c.plan.regions.val.length (commitRound c.plan lines after (rings c) - 1) (before c lines after)
      (l.mapM (m := Makes) (test c.plan lines after (rings c)) (before c lines after)).2 (n + after + 35 + 131000 * l.length) := by
  exact (tests_made h hl hs sub).1
theorem _root_.Refine.SeedEngine.Batch.Full.Firm.tallied (hs : n + after + 2 ^ 19 < 2 ^ 32 - 2 ^ 22) :
    Firm (tallied lines after c).2 (n + after + 2 ^ 19) := by
  have a : Moves _ _ _ _ (tests c lines after).2 _ := tests_moves h hl hs (.refl _)
  have len : (taking c.plan lines (rings c)).length ≤ 4 := taking_length
  have r := (Sized.rounds_le h hl after).2
  have k1 : (newTally c lines after).commit.val ≤ _ := Full.word_le _
  have k2 : (newTally c lines after).wires.2.val ≤ (tests c lines after).2.plan.nodes.val.length := Full.word_le _
  rw [tallied_eq]
  generalize (tests c lines after).2 = x at *
  generalize newTally c lines after = k at *
  obtain ⟨F, e⟩ := firm_some a.firm
  have l := (a.firm.extra F e).lengths
  have f := (a.firm.mono (m := n + after + 2 ^ 19) (by omega) hs).atSlot h.slot
  have v : (snoc F.tallies k).val = F.tallies.val ++ [k] := snoc_val _ (by omega)
  have x1 := f.extra F e
  have e' : (onFirm (fun F => { F with tallies := snoc F.tallies k }) { x with slot := c.slot }).plan.firm =
    some { F with tallies := snoc F.tallies k } := congrArg (Option.map _) e
  exact { f with
    mode := by rw [e']; rfl
    rounds := ⟨f.rounds.1.trans (max_le_max le_rfl (by
      simp only [Full.revealOf, Batch.tallies, e', e, Option.elim_some, v, List.map_append, Build.most_append]; omega)), f.rounds.2⟩
    extra := fun G hG => by
      obtain rfl := Option.mem_unique hG e'
      refine ⟨?_, fun j hj => ?_, x1.summed, x1.modes⟩
      · simp only [v, List.length_append, List.length_singleton, onFirm]; omega
      · exact (List.mem_append.1 (v ▸ hj)).elim (x1.tallies j) fun z => List.mem_singleton.1 z ▸ ⟨by omega, k2⟩ }
/-- **The check.** The program before it moves to x, and the new tally k is added. -/
theorem tallied_stage (hs : n + after + 2 ^ 19 < 2 ^ 32 - 2 ^ 22) (g : c.refused = false → Core c ∧ Rest c) : ∃ x m k,
    m ≤ n + after + 2 ^ 19 ∧ Stage (before c lines after) x m (k.commit.val - 1) ∧
    Moves (Takes' c lines) c.plan.regions.val.length (k.commit.val - 1) (before c lines after) x m ∧
    (tallied lines after c).2 = onFirm (fun F => { F with tallies := snoc F.tallies k }) { x with slot := c.slot } ∧
    (k.wires.1.val = c.plan.nodes.val.length ∧ k.wires.2.val = x.plan.nodes.val.length) ∧
    (k.regions.1.val = c.plan.regions.val.length ∧ k.regions.2.val = x.plan.regions.val.length) ∧
    (k.commit.val = commitRound c.plan lines after (rings c) ∧ k.«name» = c.«name».1) ∧
    (x.refused = false → (after < k.commit.val ∧ ∀ j ∈ tallies c.plan, j.commit.val + 1 < k.commit.val ∨ k.commit.val + 1 < j.commit.val) ∧
      (Timely c n lines after → Pre x.plan k ∧ (k.tests.val.flatMap Slots.order).Perm lines ∧
        k.tests.val.map (·.ring) = (taking c.plan lines (rings c)).map (·.2.1))) := by
  obtain ⟨a, q⟩ := tests_made h hl hs (.refl _)
  change Moves _ _ _ _ (tests c lines after).2 _ at a
  change (tests c lines after).2.refused = false → _ → _ → _ → List.Forall₂ (fun R t => _ ∧ _ ∧ _ ∧ Added (tests c lines after).2.plan _ _ _ _ _ _ _) _
    (tests c lines after).1 at q
  have len : (taking c.plan lines (rings c)).length ≤ 4 := taking_length
  have r := (Sized.rounds_le h hl after).2
  have l1 : (tests c lines after).1.length = _ := Full.mapM_length ..
  have e := congrArg Prod.snd (tallied_eq c lines after)
  have r0 := h.room
  have r1 := a.firm.room
  have k1 : (newTally c lines after).commit.val = commitRound c.plan lines after (rings c) := word_val (by omega)
  have k2 : (newTally c lines after).wires.1.val = c.plan.nodes.val.length := word_val (by omega)
  have k3 : (newTally c lines after).wires.2.val = (tests c lines after).2.plan.nodes.val.length := word_val (by omega)
  have k4 : (newTally c lines after).regions.1.val = c.plan.regions.val.length := word_val (by omega)
  have k5 : (newTally c lines after).regions.2.val = (tests c lines after).2.plan.regions.val.length := word_val (by omega)
  have k6 : (newTally c lines after).tests.val = (tests c lines after).1 := vec_val (by omega)
  have k7 : (newTally c lines after).«name» = c.«name».1 := rfl
  generalize newTally c lines after = k at *
  generalize tests c lines after = x at *
  have ok0 := (Build.need_refused (c := { c with slot := 0#usize }) _).1 ∘ a.marks.refused
  refine ⟨x.2, _, k, by omega, k1 ▸ a.stage fun ok => { (g ((Build.need_refused ..).1 ok).1).1 with slot := h.terms.2.2.2.2.1 }, k1 ▸ a, e,
    ⟨k2, k3⟩, ⟨k4, k5⟩, ⟨k1, k7⟩, fun ok => ?_⟩
  obtain ⟨ok', ne, far⟩ := ok0 ok
  obtain ⟨gc, rc⟩ := g ok'
  refine ⟨⟨?_, k1 ▸ far⟩, fun z => ?_⟩
  · obtain ⟨R, hR⟩ := List.exists_mem_of_ne_nil _ ne
    exact k1 ▸ Nat.lt_succ_of_le (after_le.trans (le_max_of_le_right (Build.le_most (List.mem_map_of_mem hR))))
  replace q := q ok gc rc z
  have W : Full.Wider c.plan x.2.plan := a.wider
  have hL : Full.Lined c.plan x.2.plan := a.marks.lines
  obtain ⟨⟨⟨-, -, s1, -⟩, -⟩, ⟨-, -, s2, s3, s4⟩, -⟩ := a.aside
  have rg : k.tests.val.map (·.ring) = (taking c.plan lines (rings c)).map (·.2.1) :=
    k6 ▸ map_of (G := fun _ _ => True) (List.forall₂_map_left_iff.2 (q.imp fun _ _ y => ⟨y.1, trivial⟩))
  have od : k.tests.val.map Slots.order = (taking c.plan lines (rings c)).map (linesOf c.plan lines) :=
    k6 ▸ map_of (G := fun _ _ => True) (List.forall₂_map_left_iff.2 (q.imp fun _ _ y => ⟨y.2.1, trivial⟩))
  refine ⟨⟨k1 ▸ Nat.succ_pos _, ⟨fun y => ne (by simpa [y] using rg), c.wide.getD 1#usize, rg ▸ taking_sub.map _⟩,
    ⟨by rw [k4, k5]; exact W.regions, k5.le, k3.le, by rw [k4, k5]; exact a.copies⟩,
    fun w hw G i o => k5 ▸ ((a.firm.wire (k3 ▸ hw)).2.2.2.2.1 G i (.inr o)).2, linked_of a.firm, fun t ht => ?_⟩, ?_, rg⟩
  · obtain ⟨R, -, y1, -, y2, y3⟩ := right_of q (k6 ▸ ht)
    rw [k1, k2, k3, k4, k7, y1]
    exact ⟨y2.mono W hL (fun _ i _ => by unfold line; rw [s1]; rfl) fun _ => s4, y3.wider (.refl _) (fun _ => .inl)
      (rowPart_wider W hL s3 (linked_of h) y2) (gapPart_wider W s2 (linked_of h) _), fun w hw => (y3.wires w hw).2⟩
  · rw [List.flatMap_def, od, ← List.flatMap_def]
    refine taking_perm hl.1 fun i hi => ?_
    have := (rc.lines (line c.plan i) (Full.mem_get (hl.2 i hi))).2.2.2
    split at this <;> rename_i o <;> rw [o]
    exacts [⟨this.1.1, this.1.2.1⟩, ⟨h.terms.2.2.2.2.1, this.1 ▸ .inl (.inl (.inr (.inr (.inl rfl))))⟩]

end Refine.SeedEngineFirm.Builder

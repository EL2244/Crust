import Refine.SeedEngine.Proof.Full.Rules.Folds
import Refine.SeedEngine.Proof.Full.Rules.MarksCalls
import Refine.SeedEngine.Proof.Full.Rules.Calls
import Refine.SeedEngine.Proof.Full.Grown
/-! # settle, check and grow keep the rules -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc Makes most vec_val snoc_val word_val need_refused)
open Code
variable {c d : Program} {m n : ℕ}

theorem Lined.both {P Q : Plan} (h : Lined P Q) (e : Q.lines.val.length = P.lines.val.length) :
    (∀ l ∈ P.lines.val, ∃ l' ∈ Q.lines.val, Alike l l') ∧ ∀ l ∈ Q.lines.val, ∃ l' ∈ P.lines.val, Alike l' l := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩ <;> obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  · exact ⟨_, mem_get (e ▸ hi), getElem!_pos P.lines.val i hi ▸ h.2 i hi⟩
  · exact ⟨_, mem_get (e ▸ hi), getElem!_pos Q.lines.val i hi ▸ h.2 i (e ▸ hi)⟩
/-- Rest after a step that adds no line, tie, number, early place or place with a form. -/
theorem Rest.keep [Mode] (h : Firm c n) (r : Rest c) (W : Wider c.plan d.plan) (hh : ∀ w, Own c w → Own d w) (hl : Lined c.plan d.plan)
    (e : d.plan.lines.val.length = c.plan.lines.val.length) (hs : ∀ s ∈ d.plan.steps.val, s ∈ c.plan.steps.val ∨ s.form = none)
    (e1 : d.plan.ties = c.plan.ties) (e2 : d.plan.numbers = c.plan.numbers) (e3 : d.plan.factors = c.plan.factors)
    (e4 : d.growth.ahead = c.growth.ahead) : Rest d :=
  have b := hl.both e
  r.grow h ⟨W, hh, reach_le h W b.1, e1 ▸ List.prefix_rfl, e3 ▸ List.prefix_rfl⟩ b.1 (fun l x => .inl (b.2 l x))
    (fun s x => (hs s x).imp id fun y f hf => by rw [y] at hf; cases hf) (fun _ x => .inl (e1 ▸ x)) (fun _ x => .inl (e2 ▸ x))
    fun a x => .inl ⟨a, e4 ▸ x, _, _, rfl⟩
theorem Ruled.settle [Mode] (h : Firm c n) (r : Ruled c) : Ruled (settle c) := fun ok => by
  have a := (Marks.refl h.under).settle (by have := h.small; omega)
  obtain ⟨g, r, u⟩ := r (a.refused ok)
  have k := (g.same (d := Full.settle c) rfl rfl rfl rfl rfl rfl rfl g.slot g.checks (fun x => ⟨(g.batch x).1, (g.batch x).2.1, (g.batch x).2.2.1⟩)).2
  exact ⟨k, r.keep h a.wider (fun _ => has_same rfl rfl rfl rfl) a.lines h.settle_lengths.1 (fun _ => .inl) rfl rfl rfl rfl,
    u.same g a.wider rfl rfl rfl rfl (fun k hk => ⟨k, hk, rfl⟩) fun k hk => ⟨k, hk, rfl⟩⟩

/-! ## A check -/
theorem Firm.opened' (h : Firm c n) (after : Usize) : Firm (opened' c after) n :=
  ((h.covered (l := c.growth.covered.val.mapIdx fun i b => b || decide (i ∈ uncovered c)) (by simp)).atSlot (s := 0#usize) (by simp)).need _
theorem rings_stage (h : Firm c n) {among : List ℕ} (ha : among.Sublist (everyLine c.plan) ∧ c.growth.covered.val.length = c.plan.lines.val.length)
    (after : ℕ) : ∀ (l : List (Ring × Ring × ℕ)) (d : Program) (m : ℕ), (∀ R ∈ l, R ∈ rings ∧ linesOf c.plan among R ≠ []) →
    Stage c d m (openRound c.plan among after) → max n after + 68 ≤ m → m + 60000 * l.length < 2 ^ 32 - 2 ^ 22 →
    let x := l.mapM (m := Makes) (folds c.plan among after) d
    Stage c x.2 (m + 60000 * l.length) (openRound c.plan among after) ∧ Marks d x.2 (m + 60000 * l.length) ∧ x.1.map (·.ring) = l.map (·.2.1) ∧
      (x.2.refused = false → Rest c ∧ Placed c ∧ c.plan.run = true → ∀ f ∈ x.1,
        Made x.2.plan (verdictRound c.plan among after) c.plan.nodes.val.length c.plan.regions.val.length f)
  | [], _, _, _, s, _, _ => ⟨s, .refl s.firm.under, rfl, fun _ _ _ hf => absurd hf List.not_mem_nil⟩
  | R :: l, d, m, hl, s, hm, hs => by
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm _ 60000, ← Nat.add_assoc] at hs ⊢
    obtain ⟨a1, a2, a3⟩ := folds_stage h ha after (hl R List.mem_cons_self).1 (hl R List.mem_cons_self).2 s hm ((Nat.le_add_right ..).trans_lt hs)
    obtain ⟨b1, b2, b3, b4⟩ := rings_stage h ha after l _ _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (s.trans a1)
      (hm.trans (Nat.le_add_right ..)) hs
    rw [mapM_cons']
    refine ⟨b1, a1.marks.trans b2, by rw [List.map_cons, a2, b3, List.map_cons], fun ok r f hf => (List.mem_cons.1 hf).elim (fun e => ?_) (b4 ok r f)⟩
    rw [e]
    exact (a3 (b2.refused ok) r).mono b2.wider b2.lines ((s.trans a1).marks.wider.run.trans r.2.2) b2.fresh
/-- The program on which a check makes its places. -/
abbrev before (c : Program) (after : Usize) : Program := opened' (settle c) after
theorem before_marks (h : Firm c n) (after : Usize) : Marks c (before c after) n := by
  have a := (Marks.refl h.under).settle (by have := h.small; omega)
  have x := (Adds.refl h.settle.under).opened' after (by have := h.small; omega)
  have e : (before c after).growth.covered.val.length = (settle c).growth.covered.val.length := by
    show (vec _).val.length = _
    rw [vec_val (by have := h.settle.grown.1; have := h.settle.lines_le; have := h.small; simp; omega)]; simp
  exact a.trans { Marks.refl h.settle.under with
    under := x.under, fixed := ⟨rfl, rfl, rfl, e.ge⟩, placed := fun _ y i hi => y i (e ▸ hi), refused := x.refused }
theorem before_ruled (h : Firm c n) (r : Ruled c) (after : Usize) : Ruled (before c after) := fun ok => by
  obtain ⟨g, r, u⟩ := r.settle h ((need_refused ..).1 ok).1
  exact ⟨{ g with slot := h.terms.2.2.2.2.1 }, { r with }, { u with }⟩
/-- The new check. -/
def newCheck (c : Program) (after : Usize) : runs.Checked := let s := settle c; let a := allFolds s after
  ⟨s.«name».1, vec a.1, word (verdictRound s.plan (uncovered s) after.val), (word s.plan.regions.val.length, word a.2.plan.regions.val.length),
    (word s.plan.nodes.val.length, word a.2.plan.nodes.val.length), Build.ruled 36⟩
theorem runCheck_new (c : Program) (after : Usize) : (runCheck after c).2 =
    { (allFolds (settle c) after).2 with slot := c.slot, plan.checks := snoc c.plan.checks (newCheck c after) } := by
  rw [runCheck_eq]
  unfold newCheck
  dsimp only
  generalize allFolds (settle c) after = a
  rfl
theorem check_stage (h : Firm c n) (r : Ruled c) (after : Usize) (hc : n + (after.val + 2 ^ 18) < 2 ^ 31) {b x k}
    (eb : b = before c after) (ex' : x = allFolds (settle c) after) (ek' : k = newCheck c after) :
    (∃ m, Stage b x.2 m (k.verdict.val - 1)) ∧ (k.folds.val.map (·.ring)).Sublist [.K, .F, .P26] ∧
    (runCheck after c).2 = { x.2 with slot := c.slot, plan.checks := snoc c.plan.checks k } ∧
    (snoc c.plan.checks k).val = c.plan.checks.val ++ [k] ∧
    (k.wires.1.val = c.plan.nodes.val.length ∧ k.wires.2.val = x.2.plan.nodes.val.length) ∧
    (k.regions.1.val = c.plan.regions.val.length ∧ k.regions.2.val = x.2.plan.regions.val.length) ∧
    (x.2.refused = false → c.plan.run = true ∧ (∀ j ∈ c.plan.checks.val, j.verdict ≠ k.verdict) ∧ k.folds.val ≠ [] ∧
      (Placed b → ∀ f ∈ k.folds.val, Made x.2.plan k.verdict.val k.wires.1.val k.regions.1.val f)) := by
  have hb : Firm b n := eb ▸ h.settle.opened' after
  have hs := h.settle
  have rb : Ruled b := eb ▸ before_ruled h r after
  have ep : b.plan = (settle c).plan := by rw [eb]; rfl
  have cov : b.growth.covered.val.length = b.plan.lines.val.length := le_antisymm hb.grown.1 (by
    rw [ep, h.settle_lengths.1, ← h.settle_lengths.2, eb]
    exact ((Adds.refl h.settle.under).opened' after (by omega)).lines.1)
  have ex : (rings.filter (linesOf (settle c).plan (uncovered (settle c)) · ≠ [])).mapM (m := Makes)
    (folds (settle c).plan (uncovered (settle c)) after.val) b = x := by rw [eb, ex']; rfl
  have ok1 : b.refused = false → (settle c).plan.run = true ∧ uncovered (settle c) ≠ [] ∧
    ¬ Judges (settle c).plan (verdictRound (settle c).plan (uncovered (settle c)) after.val) := fun ok => ((need_refused ..).1 (eb ▸ ok)).2
  have ek : k = ⟨c.«name».1, vec x.1, word (verdictRound (settle c).plan (uncovered (settle c)) after.val),
    (word c.plan.regions.val.length, word x.2.plan.regions.val.length), (word c.plan.nodes.val.length, word x.2.plan.nodes.val.length),
    Build.ruled 36⟩ := by rw [ek', ex']; rfl
  have e1 : (runCheck after c).2 = { x.2 with slot := c.slot, plan.checks := snoc c.plan.checks k } := by rw [ek', ex']; exact runCheck_new c after
  have e2 : (settle c).plan.nodes = c.plan.nodes ∧ (settle c).plan.regions = c.plan.regions ∧ (settle c).plan.checks = c.plan.checks ∧
    (settle c).plan.run = c.plan.run := ⟨rfl, rfl, rfl, rfl⟩
  have sub : (uncovered (settle c)).Sublist (everyLine (settle c).plan) := List.filter_sublist
  have ua := uncovered_among (settle c)
  clear eb ex' ek'
  generalize uncovered (settle c) = among at *
  generalize settle c = s at *
  have few := few (linesOf s.plan among · ≠ [])
  have t := rings_stage hb (among := among) ⟨ep ▸ sub, cov⟩ after.val (rings.filter (linesOf s.plan among · ≠ [])) b (n + after.val + 70)
  rw [ep] at t
  obtain ⟨s1, -, s2, s3⟩ := t (fun R hR => ⟨(List.mem_filter.1 hR).1, by simpa using (List.mem_filter.1 hR).2⟩)
    ((Stage.refl hb fun ok => (rb ok).1).mono (by omega) (by omega)) (by omega) (by omega)
  rw [ex] at s1 s2 s3
  have rm := s1.firm.room
  have r0 := h.room
  have v := (hs.rounds_small ua after.val).2
  have o := open_lt s.plan among after.val
  have kv : k.verdict.val = verdictRound s.plan among after.val := by rw [ek]; exact word_val (by omega)
  have kf : k.folds.val = x.1 := by rw [ek]; exact vec_val (by have := congrArg List.length s2; simp only [List.length_map] at this; omega)
  have k1 : k.wires.1.val = c.plan.nodes.val.length := by rw [ek]; exact word_val (by omega)
  have k2 : k.regions.1.val = c.plan.regions.val.length := by rw [ek]; exact word_val (by omega)
  refine ⟨⟨_, s1.firm, s1.marks, ?_, s1.core⟩, ?_, e1, snoc_val _ (by have := h.lengths; omega), ⟨k1, by rw [ek]; exact word_val (by omega)⟩,
    ⟨k2, by rw [ek]; exact word_val (by omega)⟩, fun ok => ?_⟩
  · obtain ⟨N, U, T, a1, a2, a3⟩ := s1.app
    exact ⟨N, U, T, a1, a2, fun s hs => ⟨(a3 s hs).1, (a3 s hs).2.trans (by rw [kv]; exact Nat.le_sub_one_of_lt o)⟩⟩
  · rw [kf, s2]
    exact List.filter_sublist.map _
  · have ok' := s1.marks.refused ok
    obtain ⟨y1, y2, y3⟩ := ok1 ok'
    refine ⟨e2.2.2.2 ▸ y1, fun j hj e => y3 ⟨j, e2.2.2.1 ▸ hj, by rw [e, kv]⟩, ?_, fun p => ?_⟩
    · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ y2
      have sv : Served (line s.plan i).ring := (hs.lines _ (mem_get (ua.2 i hi))).1.served
      obtain ⟨R, hR, y⟩ : ∃ R ∈ rings, (line s.plan i).ring = R.1 ∨ (line s.plan i).ring = R.2.1 := by
        rcases sv with (e | e | e | e) | e | e <;> simp [e, rings]
      have : R ∈ rings.filter (linesOf s.plan among · ≠ []) := List.mem_filter.2 ⟨hR, decide_eq_true (List.ne_nil_of_mem
        (List.mem_append.2 (y.imp (fun e => List.mem_filter.2 ⟨hi, decide_eq_true e⟩) fun e => List.mem_filter.2 ⟨hi, decide_eq_true e⟩)))⟩
      intro z
      rw [kf] at z
      rw [z] at s2
      exact List.ne_nil_of_mem (List.mem_map_of_mem this) s2.symm
    · rw [kf, kv, k1, k2, ← e2.1, ← e2.2.1]
      exact s3 ok ⟨(rb ok').2.1, p, y1⟩
theorem Ruled.check (h : Firm c n) (after : Usize) (hc : n + (Call.check after).cost c < 2 ^ 31) (r : Ruled c) : Ruled (runCheck after c).2 := by
  obtain ⟨⟨m, s⟩, -, e, ek, ⟨k1, k2⟩, -, y⟩ := check_stage h r after hc rfl rfl rfl
  have hb : Firm (before c after) n := h.settle.opened' after
  have rb := before_ruled h r after
  have sl : Ruled c := r
  have mb := before_marks h after
  have e0 : (before c after).plan.checks = c.plan.checks := rfl
  have e1 : (before c after).plan.nodes = c.plan.nodes := rfl
  rw [e]
  generalize (allFolds (Full.settle c) after).2 = x at *
  generalize newCheck c after = k at *
  generalize before c after = b at *
  intro ok
  obtain ⟨g, r, u⟩ := rb (s.marks.refused ok)
  obtain ⟨N, U, T, a, a2, a3⟩ := s.app
  obtain ⟨a4, a5, a6, -, -, -, a7, a8, a9, -⟩ := a.same
  have run := (y ok).1
  have gc := (sl (mb.refused (s.marks.refused ok))).1
  obtain ⟨W0, g'⟩ := (s.core ok).same (d := { x with slot := c.slot, plan.checks := snoc c.plan.checks k }) rfl rfl rfl rfl rfl rfl rfl
    (by rw [a.wider.terms, mb.wider.terms]; exact gc.slot) (fun j hj => (List.mem_append.1 (ek ▸ hj)).elim
      (fun z => (gc.checks j z).trans (mb.wider.trans a.wider).nodes) fun z => List.mem_singleton.1 z ▸ k2.le)
    (fun z => by rw [a.wider.run, mb.wider.run, run] at z; cases z)
  have W := a.wider.trans W0
  refine ⟨g', r.keep hb W (fun w hw => ?_) s.marks.lines (by simpa using a.lengths.2.2.2) (fun t ht => ?_) a4 a5 a6
    (congrArg (·.ahead) a.modes.2.2.2.2), ⟨a8 ▸ u.none.1, a7 ▸ u.none.2⟩, fun z => ?_, fun w hw G i o => ?_, ?_,
    fun w hw j o => absurd o ((s.firm.wire hw).1.served.form.small j)⟩
  · obtain ⟨z1, z2, z3⟩ := has_iff.1 (hw.append a a2).1
    refine ⟨has_iff.2 ⟨z1, z2, fun j hj => (List.mem_append.1 (ek ▸ hj)).elim (fun z => z3 j (by rw [a9, e0]; exact z)) fun z => .inl ?_⟩,
      (hw.append a a2).2⟩
    rw [List.mem_singleton.1 z, k1, ← e1]; exact hw.lt
  · exact (List.mem_append.1 (a.steps ▸ ht)).imp id fun z => (a3 t z).1
  · rw [W.run, mb.wider.run, run] at z; cases z
  · by_cases z : w < b.plan.nodes.val.length
    · rcases u.uses w z G i ((W.op z).symm.trans o) with q | ⟨t, ht, q⟩ | ⟨j, hj, q⟩ | q
      · exact .inl (W.from z (g.nodes w z) q)
      · exact .inr (.inl ⟨t, W.steps.subset ht, q⟩)
      · exact .inr (.inr (.inl ⟨j, ek ▸ List.mem_append_left _ (e0 ▸ hj), q⟩))
      · exact .inr (.inr (.inr (a.tallies ▸ q :)))
    · exact .inr (.inr (.inl ⟨k, ek ▸ List.mem_append_right _ (List.mem_singleton_self _), by rw [k1, ← e1]; omega, k2 ▸ hw⟩))
  · rw [W.run, W.parties]; exact u.panel

end Refine.SeedEngine.Batch.Full

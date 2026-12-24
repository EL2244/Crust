import Refine.LargeEngine.Proof.Program.Lifts
import Refine.LargeEngine.Proof.Program.Places
/-! # What each call keeps -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {c : Program} {P : Plan}

/-- All vectors stand by round b. -/
def Ready (P : Plan) (b : ℕ) : Prop := ∀ n ∈ P.nodes.val, n.ready.val ≤ b
/-- From c to d: the mass grows by m at most, all stays, and the rules hold unless d is refused. -/
structure Moves (c d : Program) (m : ℕ) : Prop where
  mass : mass d.plan ≤ mass c.plan + m
  grows : Grows c.plan d.plan
  tests : d.plan.tests = c.plan.tests
  flags : d.plan.groups = c.plan.groups ∧ d.plan.values = c.plan.values
  ready : Ready d.plan d.plan.last.val
  rules : d.refused = false → c.refused = false ∧ (Shaped c.plan → Shaped d.plan)
  first : ¬ IsRoot d.plan c.plan.nodes.val.length
theorem Moves.sane {d m} (h : Moves c d m) (hs : Sane c.plan) : Sane d.plan :=
  ⟨h.grows.terms ▸ hs.terms, h.tests ▸ hs.tests, hs.last.trans h.grows.last, h.ready⟩
theorem supply_none (h : P.tests.val = []) : supplyOf P = P.nodes.val.length := by simp [supplyOf, h]
/-- What stood open stays open, if the first new vector is no root and the check starts no earlier. -/
theorem Grows.opens {Q : Plan} (g : Grows P Q) (h : ¬ IsRoot Q P.nodes.val.length) (hs : P.nodes.val.length ≤ supplyOf Q) {w} (o : Open P w) :
    Open Q w := by
  refine ⟨o.1.trans_le g.nodes.length_le, o.1.trans_le hs, by unfold IsRoot; rw [g.node o.1]; exact o.2.2.1, ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt o.1) with c | c
  · unfold IsRoot; rw [g.node c]; exact o.2.2.2
  · exact (show w.val + 1 = _ from c) ▸ h
theorem refused_with (c : Program) (P : Plan) : ({ c with plan := P } : Program).refused = c.refused := rfl

variable [W : Fact Words64]
theorem ready_node (h : mass P < 2 ^ 60) {b} (a : Ready P b) (n : Node) (hn : n.ready.val ≤ b) : Ready (withNode P n) b := by
  intro x hx
  rw [withNode_nodes n h, List.mem_append, List.mem_singleton] at hx
  exact hx.elim (a x) fun e => e ▸ hn
theorem not_root {Q R : Plan} {n : Node} (h : mass R < 2 ^ 60) (g : Grows (withNode R n) Q) (hn : ∀ s, n.op ≠ .Root s) :
    ¬ IsRoot Q R.nodes.val.length := fun ⟨s, e⟩ => by
  rw [g.node (by rw [withNode_nodes n h]; simp), withNode_new n h] at e; exact hn s e
/-- A call that adds one vector, which draws nothing. -/
theorem moves_node (h : mass c.plan < 2 ^ 48) (hr : Ready c.plan c.plan.last.val) {p : Prop} {ρ k s op r m} (hk : k < 2 ^ 60)
    (ho : (∀ x, op ≠ .Drawn x) ∧ ∀ s, op ≠ .Root s) (hl : r ≤ c.plan.last.val) (hm : k + named op + 1 ≤ m) (ok : p → 0 < k → Shaped c.plan → Shaped (withNode c.plan ⟨ρ, word k, s, op, word r⟩)) :
    Moves c (addNode ρ k s op r (ruled c p)).2 m := by
  have := last_le c.plan
  have e := addNode_mass (c := ruled c p) ρ k s op r (by simp; omega) hk
  refine ⟨by rw [e, ruled_plan]; omega, grows_node (by omega) _ ho.1, rfl, ⟨rfl, rfl⟩,
    ready_node (by omega) hr _ (by rw [word_val (by omega)]; exact hl), fun a => ?_, not_root (R := c.plan) (by omega) (.refl _) ho.2⟩
  rw [addNode_run, ruled_refused, refused_with, ruled_refused] at a
  exact ⟨a.1.1, ok a.1.2 a.2⟩

theorem moves_source (h : mass c.plan < 2 ^ 46) (h2 : 2 ≤ c.plan.last.val) (hr : Ready c.plan c.plan.last.val) (ρ s k) (hk : k < 2 ^ 46) :
    Moves c (source ρ s k c).2 (2 * (k + 1)) := by
  have m := mass_withWords (P := c.plan) (.Source ρ s) k (by omega) (by omega)
  have e : (source ρ s k c).2.plan = withDrawn c.plan (.Source ρ s) ρ k s := rfl
  refine ⟨?_, e ▸ grows_drawn (by omega) _ _ _ _ (by omega) (by omega), rfl, ⟨rfl, rfl⟩,
    ready_node (P := withWords c.plan _ k) (by omega) hr _ (by simp; exact le_trans (by omega) h2), fun a => ?_,
    not_root (R := withWords c.plan _ k) (by omega) (.refl _) (by simp)⟩
  · rw [e, withDrawn, mass_withNode _ (by omega)]; simp only [word_val (show k < 2 ^ 64 by omega), named]; omega
  · simp only [source, bind_run, plan_run, rule_run, takeWords_run, addNode_run, ruled_refused, refused_with] at a
    exact ⟨a.1.1, fun hs => e ▸ shaped_source (by omega) hs (by omega) a.2 a.1.2⟩
theorem moves_sum (h : mass c.plan < 2 ^ 48) (hr : Ready c.plan c.plan.last.val) (l : List (Wire × U64)) (a : U64) (hl : l.length < 2 ^ 60) :
    Moves c (sum l a c).2 ((firstOf c.plan (l.map (·.1))).count.val + l.length + 1) := by
  have := count_le c.plan (((l.map (·.1)).head?.map (·.val)).getD c.plan.nodes.val.length)
  exact moves_node h hr (by unfold firstOf; omega) (by simp) (readyOf_le hr _) (by rw [named, vec_val (by omega)])
    fun p _ hs => shaped_sum h hs hl ⟨p.1, p.2.1, fun x hx => (p.2.2 x hx).2⟩
theorem moves_cast (h : mass c.plan < 2 ^ 48) (hr : Ready c.plan c.plan.last.val) (w : Wire) : Moves c (cast w c).2 (countAt c.plan w + 1) := by
  have := count_le c.plan w.val
  exact moves_node h hr (by omega) (by simp) (ready_le hr _) (by simp [named, countAt]) fun p _ hs => shaped_cast h hs ⟨p.1.1, p.2⟩

theorem moves_keep (hs : Sane c.plan) (f : Form) (h : mass c.plan + (Call.keep f).cost c.plan < 2 ^ 40) :
    Moves c (keep f c).2 ((Call.keep f).cost c.plan) := by
  simp only [Call.cost] at h ⊢
  have h2 := formCount_le c.plan f; have h3 := formRound_le hs f; have h4 := last_le c.plan
  have h5 : 2 ≤ formRound c.plan f := by unfold formRound; omega
  obtain ⟨code, hc⟩ : ∃ x, x = if c.plan.values then Code.Source (formRing c.plan f) .Lanes else .Gate (formRing c.plan f) := ⟨_, rfl⟩
  generalize hρ : formRing c.plan f = ρ at hc
  generalize hk : formCount c.plan f = k at *
  generalize hr : formRound c.plan f = r at *
  obtain ⟨x, hx⟩ : ∃ x, x = addNode ρ k .Lanes (.Kept (word c.plan.steps.val.length)) r
    (takeWords code k (ruled c (Reads c.plan f False ∧ f.star = none))).2 := ⟨_, rfl⟩
  have e : (keep f c).2 = (addStep r (.Gate (wordsOf c.plan code)) ρ k f (word c.plan.nodes.val.length) x.2).2 := by
    subst hx hc hρ hk hr; rfl
  have ex : x.2.plan = withNode (withWords c.plan code k) ⟨ρ, word k, .Lanes, .Kept (word c.plan.steps.val.length), word r⟩ := by rw [hx]; rfl
  have m1 := mass_withWords (P := c.plan) code k (by omega) (by omega)
  have m2 : mass x.2.plan = mass (withWords c.plan code k) + (k + 1) := by
    rw [ex, mass_withNode _ (by omega)]; simp only [word_val (show k < 2 ^ 64 by omega), named]
  have m3 := addStep_mass (c := x.2) r (.Gate (wordsOf c.plan code)) ρ k f (word c.plan.nodes.val.length) (by omega) (by omega) (by rw [ex]; exact h3)
  have h6 : (f.products.val.length + 4) * (k + 1) = (f.products.val.length + 2) * (k + 1) + 2 * (k + 1) := by ring
  rw [e]
  refine ⟨by omega, ?_, by rw [addStep_run, ex]; rfl, by rw [addStep_run, ex]; exact ⟨rfl, rfl⟩, ?_, fun a => ?_, ?_⟩
  · rw [addStep_run, ex]
    exact (grows_words (by omega) code k (by omega)).trans ((grows_node (by omega) _ (by simp)).trans (grows_step (by rw [← ex]; omega) _ _ (by omega)))
  · rw [addStep_run]; dsimp only
    rw [withStep_last _ _ (by omega) (by omega), ex]
    exact ready_node (P := withWords c.plan code k) (by omega) (fun n hn => (hs.ready n hn).trans (Nat.le_max_left ..)) _
      (by rw [word_val (by omega)]; omega)
  · simp only [addStep_run, refused_with, hx, addNode_run, takeWords_run, ruled_refused] at a
    refine ⟨a.1.1, fun s => ?_⟩
    rw [addStep_run, ex]
    exact shaped_keep (by omega) s hc (by omega) a.2 h5 (by omega) ⟨by rw [← hρ, ← hk, ← hr]; exact a.1.2.1.2, a.1.2.2⟩
  · rw [addStep_run, ex]
    exact not_root (R := withWords c.plan code k) (by omega) (grows_step (by rw [← ex]; omega) _ _ (by omega)) (by simp)

theorem moves_values (hs : Sane c.plan) (f : Form) (t : To) (h : mass c.plan + (Call.keepValues f t).cost c.plan < 2 ^ 40) :
    Moves c (keepValues f t c).2 ((Call.keepValues f t).cost c.plan) := by
  simp only [Call.cost] at h ⊢
  obtain ⟨h2, h3⟩ := placed_le hs f t
  have h4 := last_le c.plan
  have h5 : 2 ≤ (placed c.plan f t).1.2.2 := by unfold placed formRound; split <;> dsimp only <;> omega
  have h7 : (placed c.plan f t).2 → if t = .Load ∨ t = .Level then f.products.val = [] ∧ f.star = none ∧ ∃ w, f.linear = some w ∧
      (nodeAt c.plan w.val).ready.val < (placed c.plan f t).1.2.2 ∧ Has c.plan w (placed c.plan f t).1.1 (placed c.plan f t).1.2.1
        (if (placed c.plan f t).1.1 = .Q ∨ t = .Level then .OnePlain else .OneLanes)
      else FormOk c.plan f (placed c.plan f t).1.1 (placed c.plan f t).1.2.1 (placed c.plan f t).1.2.2 (∃ a, t = .Same a) := by
    unfold placed
    split
    · rintro ⟨⟨w, hw, k⟩, a, b, d⟩
      have e : f.linear = some w := hw
      simp only [e, Option.toList_some, firstOf, List.head?_cons, Option.map_some, Option.getD_some] at d ⊢
      exact ⟨a, b, w, rfl, by omega, k.1, rfl, rfl, d⟩
    · exact And.right
  obtain ⟨⟨⟨ρ, k, r⟩, good⟩, hp⟩ : ∃ x, x = placed c.plan f t := ⟨_, rfl⟩
  rw [← hp] at h h2 h3 h5 h7 ⊢
  dsimp only at h h2 h3 h5 h7 ⊢
  obtain ⟨y, hy⟩ : ∃ y, y = gives t c.plan.terms.slots.val ρ k := ⟨_, rfl⟩
  rw [← hy] at h ⊢
  obtain ⟨x, hx⟩ : ∃ x, x = addNode (heldIn t ρ) y.2 y.1 (.Kept (word c.plan.steps.val.length)) r
    (takeWords (.Source (heldIn t ρ) y.1) y.2 (ruled c (good ∧ Takes t ρ k))).2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = if Widens t then (cast (word c.plan.nodes.val.length) x.2).2 else x.2 := ⟨_, rfl⟩
  have e : (keepValues f t c).2 = (addStep r (.Values t (wordsOf c.plan (.Source (heldIn t ρ) y.1))) ρ k f (word c.plan.nodes.val.length) z).2 := by
    simp only [keepValues, bind_run, plan_run, ← hp, ← hy, rule_run, pure_run, ← hx, hz]
    split <;> (rw [hx]; rfl)
  have ex : x.2.plan = withNode (withWords c.plan (.Source (heldIn t ρ) y.1) y.2)
    ⟨heldIn t ρ, word y.2, y.1, .Kept (word c.plan.steps.val.length), word r⟩ := by rw [hx]; rfl
  have ez : z.plan = withKept c.plan t ρ y r := by rw [hz, withKept, ← ex]; split <;> rfl
  have m1 := mass_withWords (P := c.plan) (.Source (heldIn t ρ) y.1) y.2 (by omega) (by omega)
  have vy := word_val (show y.2 < 2 ^ 64 by omega); have vr := word_val (show r < 2 ^ 64 by omega)
  have m2 : mass x.2.plan = mass (withWords c.plan (.Source (heldIn t ρ) y.1) y.2) + (y.2 + 1) := by
    rw [ex, mass_withNode _ (by omega)]; simp only [vy, named]
  have nx : nodeAt x.2.plan (word c.plan.nodes.val.length).val = ⟨heldIn t ρ, word y.2, y.1, .Kept (word c.plan.steps.val.length), word r⟩ := by
    rw [len_val (by omega), ex]; exact withNode_new (P := withWords c.plan _ _) _ (by omega)
  have gx : Grows c.plan x.2.plan := ex ▸ (grows_words (by omega) _ _ (by omega)).trans (grows_node (by omega) _ (by simp))
  have rx : Ready x.2.plan (max c.plan.last.val r) := ex ▸ ready_node (P := withWords c.plan _ _) (by omega)
    (fun n hn => (hs.ready n hn).trans (Nat.le_max_left ..)) _ (by rw [vr]; omega)
  have tx : x.2.plan.tests = c.plan.tests ∧ x.2.plan.groups = c.plan.groups ∧ x.2.plan.values = c.plan.values ∧ x.2.plan.last = c.plan.last := by
    rw [ex]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨m3, gz, rz, tz, fz⟩ : mass z.plan ≤ mass x.2.plan + (y.2 + 1) ∧ Grows x.2.plan z.plan ∧ Ready z.plan (max c.plan.last.val r) ∧
      (z.plan.tests = c.plan.tests ∧ z.plan.groups = c.plan.groups ∧ z.plan.values = c.plan.values ∧ z.plan.last = c.plan.last) ∧
      (z.refused = false → x.2.refused = false) := by
    rw [hz]; split
    · have ec : (cast (word c.plan.nodes.val.length) x.2).2.plan = withNode x.2.plan (castOf x.2.plan (word c.plan.nodes.val.length)) := rfl
      rw [ec]
      refine ⟨by rw [mass_withNode _ (by omega)]; simp only [castOf, nx, word_of_val, vy, named]; omega, grows_node (by omega) _ (by simp [castOf]),
        ready_node (by omega) rx _ (by simp only [castOf, nx, word_of_val, vr]; omega), tx, fun a => ?_⟩
      simp only [cast, bind_run, plan_run, rule_run, addNode_run, ruled_refused, refused_with] at a
      exact a.1.1
    · exact ⟨by omega, .refl _, rx, tx, id⟩
  have m4 := addStep_mass (c := z) r (.Values t (wordsOf c.plan (.Source (heldIn t ρ) y.1))) ρ k f (word c.plan.nodes.val.length) (by omega) (by omega)
    (by rw [tz.2.2.2]; exact h3)
  rw [e]
  refine ⟨by omega, gx.trans (gz.trans (grows_step (by omega) _ _ (by omega))), tz.1, ⟨tz.2.1, tz.2.2.1⟩, ?_, fun a => ?_,
    not_root (R := withWords c.plan _ y.2) (by omega) (ex ▸ gz.trans (grows_step (by omega) _ _ (by omega))) (by simp)⟩
  · rw [addStep_run]; dsimp only
    rw [withStep_last _ _ (by omega) (by omega), tz.2.2.2]; exact rz
  · have a := fz a
    simp only [hx, addNode_run, takeWords_run, ruled_refused, refused_with] at a
    refine ⟨a.1.1, fun s => ?_⟩
    rw [addStep_run, ez]
    exact shaped_values (by omega) s hy (by omega) (by omega) a.2 h5 (by omega) a.1.2.2 (h7 a.1.2.1)

end Refine.LargeEngine.Build

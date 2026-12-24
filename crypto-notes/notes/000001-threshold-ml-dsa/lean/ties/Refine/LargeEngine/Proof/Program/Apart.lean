import Refine.LargeEngine.Proof.Program.Close
import Refine.LargeEngine.Statement.Apart
/-! # Words lie apart in the programs of callers -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {c : Program} {P : Plan} {l : List (Words × ℕ)}

theorem Off.symm {a b} (h : Off a b) : Off b a := h.elim (fun e => .inl e.symm) fun e => .inr e.symm
/-- The words that are read, and those in l that a later part of the call will read, lie apart inside their pools. -/
def Held (P : Plan) (l : List (Words × ℕ)) : Prop := (taken P ++ l).Pairwise Off ∧
  ∀ u ∈ taken P ++ l, u.1.pool.val < P.pools.val.length ∧ u.1.at.val + u.2 ≤ (poolAt P u.1.pool.val).2.val
theorem Held.perm {Q : Plan} {m} (h : Held P l) (e : Q.pools = P.pools) (p : (taken P ++ l).Perm (taken Q ++ m)) : Held Q m :=
  ⟨(p.pairwise_iff Off.symm).1 h.1, fun u hu => by unfold poolAt; rw [e]; exact h.2 u (p.symm.subset hu)⟩

variable [W : Fact Words64]
theorem held_words (h : mass P < 2 ^ 50) (code : Code) {k} (hk : k < 2 ^ 50) (a : Held P l) : Held (withWords P code k) (l ++ [(wordsOf P code, k)]) := by
  obtain ⟨e1, e2, -, -⟩ := words_facts h code k hk
  have g := grows_words h code k hk
  have li := lies_words h code k hk
  have t : taken (withWords P code k) = taken P := rfl
  unfold Held
  rw [t, ← List.append_assoc, List.pairwise_append]
  refine ⟨⟨a.1, by simp, fun u hu v hv => ?_⟩, List.forall_mem_append.2 ⟨fun u hu => ?_, List.forall_mem_singleton.2 ⟨li.1, li.2.2⟩⟩⟩
  · obtain rfl := List.mem_singleton.1 hv
    by_cases c : u.1.pool = (wordsOf P code).pool
    · exact .inr (.inl (by rw [e2, ← e1, ← c]; exact (a.2 u hu).2))
    · exact .inl c
  · obtain ⟨b1, -, b2, -⟩ := g.pools _ (a.2 u hu).1
    exact ⟨b1, (a.2 u hu).2.trans b2⟩
theorem held_node (h : mass P < 2 ^ 60) (n : Node) (a : Held P (l ++ nodeWords n)) : Held (withNode P n) l :=
  a.perm rfl (by
    simp only [taken, withNode_nodes n h, withNode_steps, withNode_tests, withNode_terms, List.flatMap_append, List.flatMap_singleton]
    exact List.perm_iff_count.2 fun _ => by simp only [List.count_append]; omega)
theorem held_step (h : mass P < 2 ^ 60) (s : Step) (r : ℕ) (a : Held P (stepWords P.terms.slots.val s)) : Held (withStep P s r) [] :=
  a.perm rfl (by
    simp only [taken, withStep_steps r s h, withStep_nodes, withStep_tests, withStep_terms, List.flatMap_append, List.flatMap_singleton]
    exact List.perm_iff_count.2 fun _ => by simp only [List.count_append, List.count_nil]; omega)
theorem held_test (h : P.tests.val.length < 8) (T : Test) (a : Held P (testWords T)) : Held { P with tests := snoc P.tests T } [] :=
  a.perm rfl (by simp only [taken, snoc_val T (show P.tests.val.length < _ by omega), List.flatMap_append, List.flatMap_singleton, List.append_assoc,
    List.append_nil, List.Perm.refl])
theorem held_plain (h : mass P < 2 ^ 60) (n : Node) (hn : nodeWords n = []) (a : Held P l) : Held (withNode P n) l :=
  held_node h n (by rwa [hn, List.append_nil])
theorem held_drawn (h : mass P < 2 ^ 48) (code ρ s) {k} (hk : k < 2 ^ 48) (a : Held P l) : Held (withDrawn P code ρ k s) l := by
  have := mass_withWords (P := P) code k (by omega) (by omega)
  refine held_node (by omega) _ ?_
  simp only [nodeWords, word_val (show k < 2 ^ 64 by omega)]
  exact held_words (by omega) code (by omega) a

theorem held_keep (f : Form) (h : mass c.plan + (Call.keep f).cost c.plan < 2 ^ 40) (a : Held c.plan []) : Held (keep f c).2.plan [] := by
  have h2 := formCount_le c.plan f
  obtain ⟨code, hc⟩ : ∃ x, x = if c.plan.values then Code.Source (formRing c.plan f) .Lanes else .Gate (formRing c.plan f) := ⟨_, rfl⟩
  have e : (keep f c).2.plan = withStep (withNode (withWords c.plan code (formCount c.plan f)) ⟨formRing c.plan f, word (formCount c.plan f), .Lanes,
      .Kept (word c.plan.steps.val.length), word (formRound c.plan f)⟩) ⟨word (formRound c.plan f), .Gate (wordsOf c.plan code), formRing c.plan f,
      word (formCount c.plan f), f, word c.plan.nodes.val.length⟩ (formRound c.plan f) := by subst hc; rfl
  have m1 := mass_withWords (P := c.plan) code (formCount c.plan f) (by omega) (by omega)
  have v := word_val (show formCount c.plan f < 2 ^ 64 by omega)
  rw [e]
  refine held_step (by rw [mass_withNode _ (by omega)]; simp only [v, named]; omega) _ _ (held_plain (by omega) _ rfl ?_)
  simp only [stepWords, v]
  exact held_words (l := []) (by omega) code (by omega) a
theorem held_values (hs : Sane c.plan) (f : Form) (t : To) (h : mass c.plan + (Call.keepValues f t).cost c.plan < 2 ^ 40) (a : Held c.plan []) :
    Held (keepValues f t c).2.plan [] := by
  simp only [Call.cost] at h
  obtain ⟨h2, -⟩ := placed_le hs f t
  obtain ⟨⟨⟨ρ, k, r⟩, good⟩, hp⟩ : ∃ x, x = placed c.plan f t := ⟨_, rfl⟩
  rw [← hp] at h h2
  dsimp only at h h2
  obtain ⟨y, hy⟩ : ∃ y, y = gives t c.plan.terms.slots.val ρ k := ⟨_, rfl⟩
  rw [← hy] at h
  have e : (keepValues f t c).2.plan = withStep (withKept c.plan t ρ y r)
      ⟨word r, .Values t (wordsOf c.plan (.Source (heldIn t ρ) y.1)), ρ, word k, f, word c.plan.nodes.val.length⟩ r := by
    simp only [keepValues, bind_run, plan_run, ← hp, ← hy, rule_run, pure_run, withKept]
    split <;> rfl
  have m1 := mass_withWords (P := c.plan) (.Source (heldIn t ρ) y.1) y.2 (by omega) (by omega)
  obtain ⟨R, hR⟩ : ∃ R, R = withNode (withWords c.plan (.Source (heldIn t ρ) y.1) y.2)
    ⟨heldIn t ρ, word y.2, y.1, .Kept (word c.plan.steps.val.length), word r⟩ := ⟨_, rfl⟩
  have m2 : mass R < 2 ^ 44 := by rw [hR, mass_withNode _ (by omega)]; simp only [word_val (show y.2 < 2 ^ 64 by omega), named]; omega
  have b : Held R [(wordsOf c.plan (.Source (heldIn t ρ) y.1), y.2)] := hR ▸ held_plain (by omega) _ rfl (held_words (l := []) (by omega) _ (by omega) a)
  have tR : R.terms = c.plan.terms := by rw [hR]; rfl
  have := count_le R (word c.plan.nodes.val.length).val
  rw [e, withKept, ← hR]
  split
  · refine held_step (by rw [mass_withNode _ (by omega)]; simp only [castOf, word_of_val, named]; omega) _ _ (held_plain (by omega) _ rfl ?_)
    simpa only [stepWords, withNode_terms, tR, word_val (show k < 2 ^ 64 by omega), ← hy] using b
  · refine held_step (by omega) _ _ ?_
    simpa only [stepWords, tR, word_val (show k < 2 ^ 64 by omega), ← hy] using b
theorem held_lift (hs : Sane c.plan) (ρ m f k) (h : mass c.plan + (Call.lift ρ m f k).cost c.plan < 2 ^ 40) (a : Held c.plan []) :
    Held (lift ρ m f k c).2.plan [] ∧ c.plan.nodes.val.length < (lift ρ m f k c).2.plan.nodes.val.length ∧
      ∃ s, (lift ρ m f k c).2.plan.steps = snoc c.plan.steps s ∧ liftSource s = [c.plan.nodes.val.length] ∧
        s.out.val = c.plan.nodes.val.length + 1 := by
  have top := (moves_lift hs ρ m f k h).mass
  simp only [Call.cost] at h top
  have h2 : 9 * (k + 1) ≤ ((f.getD noForm).products.val.length + 9) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨r, code, d, x1, x2, x3, x4, x5, x6, x7, x8, hr, hc, hd, e1, e2, e3, e4, e5, e6, e7, e8, e⟩ := lift_run ρ m f k c
  have vk := word_val (show k < 2 ^ 64 by omega)
  have p2 : x2.2.plan = withDrawn c.plan code ρ k .Lanes := by rw [← e2, ← e1, hd]; rfl
  have m0 := mass_withWords (P := c.plan) code k (by omega) (by omega)
  have m2 : mass x2.2.plan < 2 ^ 42 := by rw [p2, withDrawn, mass_withNode _ (by omega)]; simp only [vk, named]; omega
  have b2 : Held x2.2.plan [] := p2 ▸ held_drawn (by omega) _ _ _ (by omega) a
  have m2' := mass_withWords (P := x2.2.plan) (.Zero ρ false) k (by omega) (by omega)
  obtain ⟨m3, b3⟩ : mass x3.2.plan < 2 ^ 43 ∧ Held x3.2.plan (x3.1.toList.map (·, k)) := by
    rw [← e3]; unfold zeroWords; split
    · exact ⟨by show mass x2.2.plan < _; omega, b2⟩
    · exact ⟨lt_of_le_of_lt m2' (by omega), held_words (l := []) (by omega) _ (by omega) b2⟩
  have m4 := addNode_mass (c := x3.2) ρ k .Lanes (.Root (word c.plan.steps.val.length)) r (by omega) (by omega)
  simp only [e4, named] at m4
  have m5 := addNode_mass (c := x4.2) ρ k .Lanes (.Iota (word c.plan.steps.val.length)) r (by omega) (by omega)
  simp only [e5, named] at m5
  have b4 : Held x4.2.plan (x3.1.toList.map (·, k)) := e4 ▸ held_plain (P := x3.2.plan) (by omega) _ rfl b3
  have b5 : Held x5.2.plan (x3.1.toList.map (·, k)) := e5 ▸ held_plain (P := x4.2.plan) (by omega) _ rfl b4
  have b6 : Held x6.plan [] := e6 ▸ held_step (P := x5.2.plan) (by omega) _ _ (by simpa only [stepWords, vk] using b5)
  have h3 : r ≤ x5.2.plan.last.val + 1 := by
    have l3 : x3.2.plan.last = c.plan.last := by rw [← e3]; unfold zeroWords; split <;> (show x2.2.plan.last = _; rw [p2]; rfl)
    rw [← e5, ← e4]; show r ≤ x3.2.plan.last.val + 1
    rw [l3, hr]; clear * - hs
    cases f with
    | none => have := hs.last; simp; omega
    | some g => exact formRound_le hs g
  have h6 : ((f.getD noForm).products.val.length + 9) * (k + 1) = ((f.getD noForm).products.val.length + 2) * (k + 1) + 7 * (k + 1) := by ring
  have m6 := addStep_mass (c := x5.2) r (.Lift m x2.1 f.isSome x1.1 x3.1 x5.1) ρ k (f.getD noForm) x4.1 (by omega) (by omega) h3
  rw [e6] at m6
  have m7 := addNode_mass (c := x6) ρ k .Lanes (less x2.1 x4.1) r (by omega) (by omega)
  rw [e7, named_less] at m7
  have b7 : Held x7.2.plan [] := e7 ▸ held_plain (P := x6.plan) (by omega) _ rfl b6
  have l2 : x2.2.plan.nodes.val.length = c.plan.nodes.val.length + 1 := by rw [p2, withDrawn, nodes_node (by omega)]; rfl
  have s3 : x3.2.plan.nodes = x2.2.plan.nodes ∧ x3.2.plan.steps = c.plan.steps := by
    rw [← e3]; unfold zeroWords; split <;> exact ⟨rfl, by show x2.2.plan.steps = _; rw [p2]; rfl⟩
  have l4 : x4.2.plan.nodes.val.length = x3.2.plan.nodes.val.length + 1 := e4 ▸ nodes_node (P := x3.2.plan) (by omega) _
  have l5 : x6.plan.nodes.val.length = x4.2.plan.nodes.val.length + 1 := e6 ▸ e5 ▸ nodes_node (P := x4.2.plan) (by omega) _
  have l7 : x7.2.plan.nodes.val.length = x6.plan.nodes.val.length + 1 := e7 ▸ nodes_node (P := x6.plan) (by omega) _
  have l8 : x8.2.plan.nodes.val.length = x7.2.plan.nodes.val.length + 1 := e8 ▸ nodes_node (P := x7.2.plan) (by omega) _
  rw [s3.1] at l4
  rw [e]
  refine ⟨e8 ▸ held_plain (P := x7.2.plan) (by omega) _ rfl b7, by dsimp only; omega,
    ⟨word r, .Lift m x2.1 f.isSome x1.1 x3.1 x5.1, ρ, word k, f.getD noForm, x4.1⟩, ?_, ?_, ?_⟩
  · rw [← s3.2, ← e8, ← e7, ← e6, ← e5, ← e4]; rfl
  · rw [liftSource, ← len_val (P := c.plan) (by omega), ← e2, ← e1, hd]; rfl
  · rw [← l2, ← s3.1, ← e4]; exact len_val (P := x3.2.plan) (by omega)
theorem built_held {n : ℕ} (h : Built c n) : Held c.plan [] := by
  induction h with
  | new t m => simp [Held, taken, new]
  | @call c n m x hb h1 h2 ih =>
    obtain ⟨a, -, s, -⟩ := built_facts hb
    have h : mass c.plan + x.cost c.plan < 2 ^ 40 := by omega
    cases x <;> simp only [Call.next]
    case onGroups => exact ih
    case byValues => exact ih
    case keep f => exact held_keep f h ih
    case keepValues f t => exact held_values s f t h ih
    case lift ρ m f k => exact (held_lift s ρ m f k h ih).1
    case source ρ s k => simp only [Call.cost] at h; exact held_drawn (P := c.plan) (by omega) _ _ _ (by omega) ih
    all_goals exact held_plain (P := c.plan) (by omega) _ rfl ih
theorem built_sources {n : ℕ} (h : Built c n) :
    (c.plan.steps.val.flatMap liftSource).Nodup ∧ ∀ w ∈ c.plan.steps.val.flatMap liftSource, w < c.plan.nodes.val.length := by
  induction h with
  | new t m => simp [new]
  | @call c n m x hb h1 h2 ih =>
    obtain ⟨a, -, s, -⟩ := built_facts hb
    have h : mass c.plan + x.cost c.plan < 2 ^ 40 := by omega
    have g := (call_facts s x h).2.2.1.nodes.length_le
    have := steps_le c.plan
    have same (e : (x.next c).plan.steps.val.flatMap liftSource = c.plan.steps.val.flatMap liftSource) :=
      e ▸ And.intro ih.1 fun w hw => (ih.2 w hw).trans_le g
    have one {s : Step} (e : (x.next c).plan.steps = snoc c.plan.steps s) :
        (x.next c).plan.steps.val.flatMap liftSource = c.plan.steps.val.flatMap liftSource ++ liftSource s := by
      rw [e, snoc_val _ (by omega), List.flatMap_append, List.flatMap_singleton]
    cases x
    case keep f => exact same ((one rfl).trans (List.append_nil _))
    case keepValues f t =>
      obtain ⟨s, e, z⟩ : ∃ s, (keepValues f t c).2.plan.steps = snoc c.plan.steps s ∧ liftSource s = [] := by
        simp only [keepValues, bind_run, plan_run, pure_run]
        split <;> exact ⟨_, rfl, rfl⟩
      exact same (by rw [one e, z, List.append_nil])
    case lift ρ m f k =>
      obtain ⟨-, l, s, e, z, -⟩ := held_lift s ρ m f k h (built_held hb)
      rw [one e, z, List.nodup_append, List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨⟨ih.1, by simp, fun x hx y hy => by obtain rfl := List.mem_singleton.1 hy; exact (ih.2 x hx).ne⟩,
        fun w hw => (ih.2 w hw).trans l, l⟩
    all_goals exact same rfl
/-- The root of a lift follows its source. -/
theorem built_roots {n : ℕ} (h : Built c n) : ∀ s ∈ c.plan.steps.val, ∀ w ∈ liftSource s, s.out.val = w + 1 := by
  induction h with
  | new t m => simp [new]
  | @call c n m x hb h1 h2 ih =>
    obtain ⟨a, -, s, -⟩ := built_facts hb
    have := steps_le c.plan
    have one {s : Step} (e : (x.next c).plan.steps = snoc c.plan.steps s) (z : ∀ w ∈ liftSource s, s.out.val = w + 1) :
        ∀ s ∈ (x.next c).plan.steps.val, ∀ w ∈ liftSource s, s.out.val = w + 1 := by
      rw [e, snoc_val _ (by omega)]; exact List.forall_mem_append.2 ⟨ih, List.forall_mem_singleton.2 z⟩
    cases x
    case keep f => exact one rfl (by simp [liftSource])
    case keepValues f t =>
      obtain ⟨s, e, z⟩ : ∃ s, (keepValues f t c).2.plan.steps = snoc c.plan.steps s ∧ liftSource s = [] := by
        simp only [keepValues, bind_run, plan_run, pure_run]
        split <;> exact ⟨_, rfl, rfl⟩
      exact one e (by simp [z])
    case lift ρ m f k =>
      obtain ⟨-, -, s, e, z, o⟩ := held_lift s ρ m f k (by omega) (built_held hb)
      exact one e (by simp [z, o])
    all_goals exact ih

end Refine.LargeEngine.Build

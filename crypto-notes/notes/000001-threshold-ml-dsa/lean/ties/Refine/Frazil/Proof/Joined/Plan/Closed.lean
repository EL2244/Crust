import Refine.Frazil.Proof.Joined.Plan.Places
/-! # From the program to its plan -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has Binds)
variable {c : Program} {n : ℕ} {G : Plan}

theorem mapM_folds {α β : Type} (f : α → Build.Makes β) (h : ∀ a c, (f a c).2.plan.folds = c.plan.folds) (l : List α) (c : Program) :
    (l.mapM f c).2.plan.folds = c.plan.folds := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; exact (ih _).trans (h a c)
theorem check_folds (s w : Ring) (p l : ℕ) (c : Program) : ∀ f ∈ (Build.check s w p l c).plan.folds.val, f ∈ c.plan.folds.val ∨ f.ring = w := by
  intro f hf
  have a (x : List (ℕ × ℕ)) : (x.mapM (fun b => Build.level w b.1 b.2) c).2.plan.folds = c.plan.folds := mapM_folds _ (fun _ _ => rfl) x c
  have b (k s d) : (Build.blinded w k s d).2.plan.folds = d.plan.folds := mapM_folds _ (fun _ _ => rfl) _ _
  have d (k d) : (Build.lastMask w k d).2.plan.folds = d.plan.folds := rfl
  unfold Build.check at hf
  generalize Build.blocksIn c.plan s w p _ = blocks at hf
  unfold Build.checkWith at hf
  extract_lets P places last rows tested far z at hf
  have e : last.2.plan.folds = c.plan.folds := by
    simp only [last]; split
    exacts [a _, (d _ _).trans (a _)]
  split at hf
  · exact .inl (e ▸ hf)
  · rcases List.mem_append.1 (mem_vec hf) with x | x
    · exact .inl (by rwa [show z.2.plan.folds = c.plan.folds from (b _ _ _).trans e] at x)
    · exact .inr (by rw [List.mem_singleton.1 x])
/-- The check ring over 2^n has the bits that the program names. -/
theorem folds_bits (h : St c n) (hG : G ∈ Build.finish c) {b} (hb : c.wide = some b) : ∀ f ∈ G.folds.val, ∀ m, f.ring = .L m → m = b := by
  have e : G = (Build.closed c).plan := by
    unfold Build.finish at hG
    split at hG
    · exact (Option.some.inj hG).symm
    · cases hG
  have l : Build.linked (Build.opening c) = Build.opening c := if_neg (by simpa [Build.opening] using h.bare.2)
  have key (d : Program) (s w : Ring) (p l : ℕ) (x : ∀ f ∈ d.plan.folds.val, ∀ m, f.ring = .L m → m = b) (y : ∀ m, w = .L m → m = b) :
      ∀ f ∈ (Build.check s w p l d).plan.folds.val, ∀ m, f.ring = .L m → m = b :=
    fun f hf m hm => (check_folds s w p l d f hf).elim (fun z => x f z m hm) fun z => y m (z.symm.trans hm)
  have s1 (d : Program) : (Build.settle d).plan.folds = d.plan.folds := rfl
  have s2 (d : Program) : (Build.weigh (Build.opening d)).plan.folds = d.plan.folds ∧ (Build.weigh (Build.opening d)).wide = d.wide := ⟨rfl, rfl⟩
  rw [e, Build.closed, l, s1]
  obtain ⟨d1, d2⟩ := s2 c
  generalize Build.weigh (Build.opening c) = d at d1 d2
  have d3 : Build.bitsOf d = b := by simp [Build.bitsOf, d2, hb]
  have d4 : ∀ f ∈ d.plan.folds.val, ∀ m, f.ring = .L m → m = b := by simp [d1, h.bare.1]
  unfold Build.checked
  rw [d3]
  repeat first | exact d4 | refine key _ _ _ _ _ ?_ (by simp)
/-- No wire from place m on is a given wire. -/
def Tail (m : ℕ) (d : Program) : Prop := ∀ x ∈ d.plan.nodes.val.drop m, x.op ≠ .Given
theorem Tail.add {m d} (h : Tail m d) {y : Node} (hy : y.op ≠ .Given) {e : Program} (he : e.plan.nodes = snoc d.plan.nodes y) : Tail m e := by
  intro x hx
  rw [he, Build.snoc, Build.vec] at hx
  split at hx
  · have hx : x ∈ (d.plan.nodes.val ++ [y]).drop m := by simpa using hx
    rw [List.drop_append] at hx
    exact (List.mem_append.1 hx).elim (h x) fun t => List.eq_of_mem_singleton (List.mem_of_mem_drop t) ▸ hy
  · simp at hx
theorem mapM_tail {α β : Type} {m} (f : α → Build.Makes β) (h : ∀ a c, Tail m c → Tail m (f a c).2) (l : List α) (c : Program) (t : Tail m c) :
    Tail m (l.mapM f c).2 := by
  induction l generalizing c with
  | nil => exact t
  | cons a l ih => rw [List.mapM_cons]; exact ih _ (h a c t)
theorem drawn_tail {m} (u y r k s) {c : Program} (t : Tail m c) : Tail m (Build.drawn u y r k s c).2 := t.add (by simp) rfl
theorem Tail.same {m d e} (t : Tail m d) (h : e.plan.nodes = d.plan.nodes) : Tail m e := by unfold Tail at *; rwa [h]
theorem masked_tail {m} (s y k) {c : Program} (t : Tail m c) : Tail m (Build.masked s y k c).2 := by
  have a := drawn_tail .Mask y s.ring s.count false t
  have e : (Build.masked s y k c).2.plan.nodes = (Build.newNode s.ring s.count s.round k .Shown
      (Build.addShown s.ring s.count s.round false (Build.drawn .Mask y s.ring s.count false c).2).2).2.plan.nodes := by
    unfold Build.masked
    generalize Build.drawn .Mask y s.ring s.count false = D
    rfl
  have f (d : Program) (a : Tail m d) : Tail m (Build.newNode s.ring s.count s.round k .Shown (Build.addShown s.ring s.count s.round false d).2).2 :=
    a.add (y := ⟨_, _, _, _, _, _, _, .Shown⟩) (by simp) rfl
  exact (f _ a).same e
theorem apart_tail {m} (u r k s y) {c : Program} (t : Tail m c) : Tail m (Build.apart u r k s y c).2 := t.add (y := ⟨_, _, _, _, _, _, _, .Drawn _ _⟩) (by simp) rfl
theorem check_tail {m} (s w : Ring) (p l : ℕ) (c : Program) (t : Tail m c) : Tail m (Build.check s w p l c) := by
  have a (x : List (ℕ × ℕ)) : Tail m (x.mapM (fun b => Build.level w b.1 b.2) c).2 := mapM_tail _ (fun b d t => by unfold Build.level; dsimp only; exact masked_tail _ _ _ t) x c t
  have b (k s d) (t : Tail m d) : Tail m (Build.blinded w k s d).2 := mapM_tail _ (fun _ _ t => apart_tail _ _ _ _ _ t) _ _ (drawn_tail _ _ _ _ _ t)
  have d (k d) (t : Tail m d) : Tail m (Build.lastMask w k d).2 := (drawn_tail .Mask .All w 1#usize false t).same rfl
  unfold Build.check
  generalize Build.blocksIn c.plan s w p _ = blocks
  unfold Build.checkWith
  extract_lets P places last rows tested far z
  have e : Tail m last.2 := by
    simp only [last]; split
    exacts [a _, d _ _ (a _)]
  split
  · exact e
  · exact (b _ _ _ e).same (e := { z.2 with plan.folds := _ }) rfl
/-- finish adds no given wire. -/
theorem only_finish {S} (h : St c n) (hG : G ∈ Build.finish c) (K : Build.Keeps c G) (o : Only S c.plan) : Only S G := by
  have e : G = (Build.closed c).plan := by
    unfold Build.finish at hG
    split at hG
    · exact (Option.some.inj hG).symm
    · cases hG
  have l : Build.linked (Build.opening c) = Build.opening c := if_neg (by simpa [Build.opening] using h.bare.2)
  have t : Tail c.plan.nodes.val.length (Build.closed c) := by
    rw [Build.closed, l]
    have z : Tail c.plan.nodes.val.length (Build.weigh (Build.opening c)) := fun x hx => by
      have : x ∈ c.plan.nodes.val.drop c.plan.nodes.val.length := hx
      simp at this
    generalize Build.weigh (Build.opening c) = d at z
    refine Tail.same (d := Build.checked d) ?_ rfl
    unfold Build.checked
    exact check_tail _ _ _ _ _ (check_tail _ _ _ _ _ (check_tail _ _ _ _ _ (check_tail _ _ _ _ _ (check_tail _ _ _ _ _ z))))
  intro w hw op
  by_cases a : w < c.plan.nodes.val.length
  · have q : node G w = node c.plan w := (prefix_get K.lists.1 a).2
    rw [q] at op ⊢
    exact o w a op
  · refine absurd op (t _ ?_)
    rw [← e, node, getElem!_pos _ w hw]
    exact List.mem_drop_iff_getElem.2 ⟨w - c.plan.nodes.val.length, by omega, by simp only [Nat.add_sub_cancel' (not_lt.1 a)]⟩
theorem step_mem {p : ℕ} (hp : p < G.steps.val.length) : step G p ∈ G.steps.val := bang_mem hp
theorem step_of {s : Step} (h : s ∈ G.steps.val) : ∃ p < G.steps.val.length, step G p = s := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem h
  exact ⟨p, hp, getElem!_pos _ p hp⟩
theorem foldr_max {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x ≤ b) (e : b ∈ l) : l.foldr max 0 = b := by
  refine le_antisymm (most_le h) ?_
  clear h
  induction l with
  | nil => simp at e
  | cons a l ih =>
    rcases List.mem_cons.1 e with rfl | e
    exacts [le_max_left .., (ih e).trans (le_max_right ..)]
theorem checkBits_eq (h : St c n) (hG : G ∈ Build.finish c) (R : RunOk G) (B : Binds G) {b} (hb : c.wide = some b) {u m k r}
    (t : Told G u (.Z m) k r) : checkBits G = b.val := by
  obtain ⟨i, p, hp, e, -⟩ := t
  obtain ⟨ok, -, -, -, -, -, -, -, -, -, -, -, -, -, pub, -⟩ := R.plain.steps p hp
  have ring : (step G p).ring = .Z m := (pub u e).1.2.1.symm.trans i.2.1
  obtain ⟨f, hf⟩ : ∃ f, (step G p).form = some f := by
    rcases ok with x | x | x
    · simp [PlainRing, ring] at x
    · exact Option.ne_none_iff_exists'.1 fun z => by simpa [ring] using x.2.2.1.1 z
    · simp [ShortRing, ring] at x
  obtain ⟨L, hL, -, row⟩ := B.rows _ (step_mem hp) f hf
  obtain ⟨y, hy, z⟩ := B.rings L hL
  rw [row.1, ring] at z
  obtain ⟨b', z, -⟩ := z
  have all := folds_bits h hG hb
  rw [checkBits, R.plain.kind.1]
  refine foldr_max (fun x hx => ?_) (List.mem_map.2 ⟨y, hy, by rw [z, all y hy b' z]⟩)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
  split
  · exact (congrArg _ (all v hv _ ‹_›)).le
  · exact Nat.zero_le _

section
variable (K : Build.Keeps c G)
include K
theorem unspent {w : ℕ} (h : Has c w) : ∀ s ∈ G.steps.val, s.out.isSome → s.mask.map (·.val) ≠ some w := by
  intro s hs ho
  obtain ⟨t, ht⟩ := K.lists.2.1
  rcases List.mem_append.1 (ht ▸ hs) with hs | hs
  · exact h.2 s hs ho
  · intro m
    obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.1 m
    have := (K.later s (by rw [← ht]; simpa using hs)).1 y (by simp [hy])
    have := h.1
    omega
theorem source_of (F : FlowOk G) {w ring k} (h : Live c w ring k 0) (s : Sourced c.plan w) : Source G w ring k := by
  have g := grows_of_keeps K
  have x := g.wired h.2
  obtain ⟨-, r, a, e, -, u⟩ := g.sourced s
  exact ⟨x.1, K.fixed.2.2 ▸ h.1.1, ⟨x.1.1, x.2.le, fun s m => ⟨unspent K h.1 s m, not_also F (.inl ⟨r, a, e, u⟩) s m⟩, fun _ _ _ => .inl ⟨r, a, .inl e, u⟩⟩, r, a, e⟩
theorem output_of (F : FlowOk G) (R : RunOk G) {w k r} (h : Live c w .Bit k r) (s : Kept c.plan w) (m : Marked c.plan w) : Output G w k := by
  have g := grows_of_keeps K
  have x := g.wired h.2
  obtain ⟨⟨-, e⟩, t, ht, u⟩ := g.kept s
  obtain ⟨p, hp, rfl⟩ := step_of ht
  refine ⟨x.1, K.fixed.2.2 ▸ h.1.1, ⟨x.1.1, ?_, fun s m => ⟨unspent K h.1 s m, not_also F (.inr e) s m⟩, fun _ _ z => by simp [e] at z⟩, e, (g.marked m).2⟩
  rw [← u]; exact (R.plain.steps p hp).2.2.2.2.1
end
theorem read_lt (R : RunOk G) {w : ℕ} (h : Read G w) : (node G w).ready.val < rounds G := by
  obtain ⟨s, hs, f, hf, hw⟩ := h
  obtain ⟨p, hp, rfl⟩ := step_of hs
  obtain ⟨-, -, -, -, le, -, -, -, -, -, -, -, -, -, -, form, -⟩ := R.plain.steps p hp
  exact ((form f hf).2.2 w (List.mem_append_left _ hw)).trans_le le
theorem Told.last (R : RunOk G) {u ring k r} (h : Told G u ring k r) : Told G u ring k (rounds G) :=
  let ⟨a, p, hp, b, _, d⟩ := h; ⟨a, p, hp, b, (R.plain.steps p hp).2.2.2.2.1, d⟩

end Refine.Frazil.Joined

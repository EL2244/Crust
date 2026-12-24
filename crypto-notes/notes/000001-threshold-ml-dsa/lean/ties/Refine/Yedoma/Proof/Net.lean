import Refine.Yedoma.Statement.Builder
import Refine.Yedoma.Proof.Clear
/-! # Nets as they grow -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Function
open _root_.seed_engine.program (Wire Public Place Tie Picks Early Check Ring Family Parties)

namespace Net
variable {n n' n'' : Net} {w : Wire} {p : Public} {x : Node} {y : Shown} {r c : ℕ}
instance [Engine] {E : Sight} : CoeOut (Begins E) (Builds E) := ⟨(·.toBuilds)⟩
instance [Engine] {E : Sight} : CoeOut (Starts E) (Serves E) := ⟨(·.toServes)⟩
theorem Within.refl (n : Net) : n.Within n :=
  ⟨rfl, rfl, rfl, le_rfl, fun _ x h => ⟨x.output, h, id⟩, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
theorem Within.trans (a : n.Within n') (b : n'.Within n'') : n.Within n'' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := b
  refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, a4.trans b4, fun w x h => ?_, fun p x h => b6 p x (a6 p x h),
    fun p x h => b7 p x (a7 p x h), fun t x h => b8 t x (a8 t x h), fun e x h => b9 e x (a9 e x h), fun e x h => b10 e x (a10 e x h)⟩
  obtain ⟨o, h1, h2⟩ := a5 w x h
  obtain ⟨o', h3, h4⟩ := b5 w _ h1
  exact ⟨o', h3, fun h => h4 (h2 h)⟩
theorem Within.terms (a : n.Within n') : n'.terms = n.terms := a.1
theorem Within.parties (a : n.Within n') : n'.parties = n.parties := a.2.1
theorem Within.run (a : n.Within n') : n'.run = n.run := (Prod.mk.inj a.2.2.1).1
theorem Within.guards (a : n.Within n') : n'.guards = n.guards := (Prod.mk.inj a.2.2.1).2
theorem Within.last (a : n.Within n') : n.last ≤ n'.last := a.2.2.2.1
theorem Within.node (a : n.Within n') (h : n.node w = some x) : ∃ o, n'.node w = some { x with output := o } ∧ (x.output → o) :=
  a.2.2.2.2.1 w x h
theorem Within.shown (a : n.Within n') (h : n.shown p = some y) : n'.shown p = some y := a.2.2.2.2.2.1 p y h
theorem Within.sum (a : n.Within n') {s z} (h : n.sum s = some z) : n'.sum s = some z := a.2.2.2.2.2.2.1 s z h
theorem Within.tie (a : n.Within n') {t z} (h : n.tie t = some z) : n'.tie t = some z := a.2.2.2.2.2.2.2.1 t z h
theorem Within.early (a : n.Within n') {e z} (h : n.early e = some z) : n'.early e = some z := a.2.2.2.2.2.2.2.2.1 e z h
theorem Within.check (a : n.Within n') {e z} (h : n.check e = some z) : n'.check e = some z := a.2.2.2.2.2.2.2.2.2 e z h
theorem has_iff : n.Has w ↔ ∃ x, n.node w = some x := by unfold Has; cases n.node w <;> simp
theorem has_of (h : n.node w = some x) : n.Has w := has_iff.2 ⟨x, h⟩
theorem count_of (h : n.node w = some x) : n.count w = x.count := by simp [count, h]
theorem ring_of (h : n.node w = some x) : n.ring w = x.ring := by simp [ring, h]
theorem Within.has (a : n.Within n') (h : n.Has w) : n'.Has w := by
  obtain ⟨x, h⟩ := has_iff.1 h
  obtain ⟨o, h, -⟩ := a.node h
  exact has_of h
theorem Within.count (a : n.Within n') (h : n.Has w) : n'.count w = n.count w := by
  obtain ⟨x, h⟩ := has_iff.1 h
  obtain ⟨o, h', -⟩ := a.node h
  rw [count_of h, count_of h']
theorem Within.bits (a : n.Within n') (h : n.Bits w c) : n'.Bits w c := by
  obtain ⟨x, h, h1, h2, h3, h4⟩ := h
  obtain ⟨o, h', -⟩ := a.node h
  exact ⟨_, h', h1, h2, h3, h4.trans a.last⟩
theorem Bits.has (h : n.Bits w c) : n.Has w := by obtain ⟨x, h, -⟩ := h; exact has_of h
theorem Bits.count (h : n.Bits w c) : n.count w = c := by obtain ⟨x, h, -, e, -⟩ := h; rw [count_of h, e]
theorem Bits.ring (h : n.Bits w c) : n.ring w = .Bit := by obtain ⟨x, h, e, -⟩ := h; rw [ring_of h, e]
theorem Bits.lt (h : n.Bits w c) : c < lanes := by obtain ⟨x, -, -, -, e, -⟩ := h; exact e
theorem ready_le {l : List Wire} {k : ℕ} : n.ready l ≤ k ↔ ∀ w ∈ l, ∀ x ∈ n.node w, x.ready ≤ k := by
  unfold ready
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, max_le_iff, ih, List.forall_mem_cons]
    refine and_congr_left fun _ => ?_
    cases n.node a <;> simp
theorem ready_last {l : List Wire} (h : ∀ w ∈ l, ∃ c, n.Bits w c) : n.ready l ≤ n.last := ready_le.2 fun w m x e => by
  obtain ⟨c, z, e', -, -, -, h⟩ := h w m
  cases Option.mem_unique e e'; exact h

/-- One call: it keeps all, counts once, sends no later than round r, and names only vectors that exist. -/
structure Step (n : Net) (r : ℕ) (n' : Net) : Prop where
  within : n.Within n'
  calls : n'.calls = n.calls + 1
  last : n'.last = max n.last r
  closed : n.Closed → n'.Closed
theorem closed_of (a : n.Within n') (h : n.Closed)
    (h1 : ∀ w x, n'.node w = some x → (∃ z, n.node w = some z ∧ z.rule = x.rule) ∨ ∀ a ∈ x.rule.counted, n.Has a)
    (h2 : ∀ p x, n'.shown p = some x → n.shown p = some x ∨ ∀ a ∈ x.rule.counted, n.Has a) : n'.Closed := by
  refine ⟨fun w x e b m => a.has ?_, fun p x e b m => a.has ?_⟩
  · rcases h1 w x e with ⟨z, e, e'⟩ | k
    · exact h.1 w z e b (e' ▸ m)
    · exact k b m
  · rcases h2 p x e with e | k
    · exact h.2 p x e b m
    · exact k b m
theorem sends_zero (n : Net) : n.sends 0 = n := by simp [sends]
theorem tick_step (n : Net) : n.Step 0 n.tick := ⟨Within.refl n, rfl, by simp [tick], id⟩
theorem Adds.node (h : n.Adds w x n') : n'.node w = some x := by rw [h.2]; simp
theorem Shows.shown (h : n.Shows p y n') : n'.shown p = some y := by rw [h.2]; simp
theorem Adds.step (h : (n.sends r).Adds w x n') (hc : ∀ a ∈ x.rule.counted, n.Has a) : n.Step r n' := by
  obtain ⟨h0, rfl⟩ := h
  have h0 : n.node w = none := h0
  have a : n.Within { (n.sends r).tick with node := update (n.sends r).node w (some x) } :=
    ⟨rfl, rfl, rfl, le_max_left _ _, fun v z e => ⟨z.output, by
      have : v ≠ w := by rintro rfl; simp [h0] at e
      simpa [this, sends] using e, id⟩, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  refine ⟨a, rfl, rfl, fun c => closed_of a c (fun v z e => ?_) fun _ _ e => .inl e⟩
  by_cases k : v = w
  · subst k; simp at e; subst e; exact .inr hc
  · exact .inl ⟨z, by simpa [k, sends] using e, rfl⟩
theorem Adds.step0 (h : n.Adds w x n') (hc : ∀ a ∈ x.rule.counted, n.Has a) : n.Step 0 n' := Adds.step (by rwa [sends_zero]) hc
/-- The same for a public vector, where m is n with a new place. -/
theorem Shows.step {m : Net} (h : m.Shows p y n') (a : n.Within m) (e : m.node = n.node ∧ m.shown = n.shown ∧ m.calls = n.calls ∧
    m.last = max n.last r) (hc : ∀ a ∈ y.rule.counted, n.Has a) : n.Step r n' := by
  obtain ⟨h0, rfl⟩ := h
  have b : m.Within { m.tick with shown := update m.shown p (some y), forced := if m.sealing ∧ y.reply then (p, y.ready) :: m.forced else m.forced } :=
    ⟨rfl, rfl, rfl, le_rfl, fun _ x h => ⟨x.output, h, id⟩, fun v z k => by
      have : v ≠ p := by rintro rfl; simp [h0] at k
      simpa [this] using k, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  refine ⟨a.trans b, by simp [tick, e.2.2.1], e.2.2.2, fun c => closed_of (a.trans b) c (fun v z k => .inl ⟨z, e.1 ▸ k, rfl⟩) fun v z k => ?_⟩
  by_cases j : v = p
  · subst j; simp at k; subst k; exact .inr hc
  · exact .inl (by simpa [j, e.2.1] using k)
theorem sends_within (n : Net) (r : ℕ) : n.Within (n.sends r) :=
  ⟨rfl, rfl, rfl, le_max_left _ _, fun _ x h => ⟨x.output, h, id⟩, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
theorem Shows.sent (h : (n.sends r).Shows p y n') (hc : ∀ a ∈ y.rule.counted, n.Has a) : n.Step r n' :=
  h.step (sends_within n r) ⟨rfl, rfl, rfl, rfl⟩ hc
theorem Shows.step0 (h : n.Shows p y n') (hc : ∀ a ∈ y.rule.counted, n.Has a) : n.Step 0 n' := Shows.sent (by rwa [sends_zero]) hc
theorem output_step (h : n.node w = some x) : n.Step 0 { n.tick with node := update n.node w (some { x with output := true }) } := by
  have a : n.Within { n.tick with node := update n.node w (some { x with output := true }) } :=
    ⟨rfl, rfl, rfl, le_rfl, fun v z e => by
      by_cases k : v = w
      · subst k; cases Option.mem_unique e h; exact ⟨true, by simp, fun _ => rfl⟩
      · exact ⟨z.output, by simpa [k] using e, id⟩, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  refine ⟨a, rfl, by simp [tick], fun c => closed_of a c (fun v z e => .inl ?_) fun _ _ e => .inl e⟩
  by_cases k : v = w
  · subst k; simp at e; subst e; exact ⟨x, h, rfl⟩
  · exact ⟨z, by simpa [k] using e, rfl⟩
theorem many_step {ws : List Wire} (h0 : ∀ w ∈ ws, n.node w = none) (hc : ∀ a ∈ x.rule.counted, n.Has a) :
    n.Step r { (n.sends r).tick with node := fun w => if w ∈ ws then some x else n.node w } := by
  have a : n.Within { (n.sends r).tick with node := fun w => if w ∈ ws then some x else n.node w } :=
    ⟨rfl, rfl, rfl, le_max_left _ _, fun v z e => ⟨z.output, by
      have : v ∉ ws := fun m => by simp [h0 v m] at e
      simpa [this] using e, id⟩, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  refine ⟨a, rfl, rfl, fun c => closed_of a c (fun v z e => ?_) fun _ _ e => .inl e⟩
  by_cases k : v ∈ ws
  · simp [k] at e; subst e; exact .inr hc
  · exact .inl ⟨z, by simpa [k] using e, rfl⟩
end Net

theorem Rule.at_within {R : Type} [CommRing R] {n n' : Net} (a : n.Within n') (rule : Rule) (h : ∀ w ∈ rule.counted, n.Has w)
    (list v u) (own : R) (l : ℕ) : rule.at n' list v u own l = rule.at n list v u own l := by
  cases rule <;> simp only [Rule.at]
  · rw [List.map_congr_left fun w m => by rw [a.count (h w m)]]
  all_goals simp only [Rule.counted, List.forall_mem_cons] at h; simp only [a.count, h]
/-- Values that agree with a net agree with each closed net within it. -/
theorem Values.Agree.within {V : Values} {n n' : Net} (h : V.Agree n') (c : n.Closed) (a : n.Within n') : V.Agree n := by
  refine ⟨fun w x e l hl => ?_, fun p x e l hl => ?_⟩
  · obtain ⟨o, e', -⟩ := a.node e
    simpa only [Rule.at_within a _ (c.1 w x e)] using h.1 w _ e' l hl
  · simpa only [Rule.at_within a _ (c.2 p x e)] using h.2 p _ (a.shown e) l hl
theorem Values.Agree.bit {V : Values} {n : Net} (h : V.Agree n) {w x l} (e : n.node w = some x) (r : x.ring = .Bit) (hl : l < x.count) :
    V.bit w l = x.rule.at n V.list V.bit V.shownBit (V.bit w l) l := (h.1 w x e l hl).1 r
theorem Values.Agree.shownBit {V : Values} {n : Net} (h : V.Agree n) {p x l} (e : n.shown p = some x) (r : x.ring = .Bit) (hl : l < x.count) :
    V.shownBit p l = x.rule.at n V.list V.bit V.shownBit (V.shownBit p l) l := (h.2 p x e l hl).1 r

end Refine.Yedoma

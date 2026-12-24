import Refine.LargeEngine.Proof.Program.Mass
/-! # The rules of old vectors and places stand in a longer plan -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {P Q : Plan}

/-- The lanes that a vector draws from pool k. -/
def drawsFrom (k : ℕ) (n : Node) : ℕ := if ∃ x, n.op = .Drawn x ∧ x.pool.val = k then n.count.val else 0
theorem drawnLanes_eq (P : Plan) (k : ℕ) : drawnLanes P k = (P.nodes.val.map (drawsFrom k)).sum := by
  have e : P.nodes.val.map (drawsFrom k) = (List.range P.nodes.val.length).map fun i => drawsFrom k (nodeAt P i) := by
    apply List.ext_getElem (by simp)
    intro i h _
    simp only [List.getElem_map, List.getElem_range]
    rw [nodeAt_lt (by simpa using h)]
  rw [e, drawnLanes, drawnOf]
  induction List.range P.nodes.val.length with
  | nil => rfl
  | cons i l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih, drawsFrom]
    split <;> rename_i h
    · rw [if_pos (of_decide_eq_true h)]; rfl
    · rw [if_neg fun h' => h (decide_eq_true h'), Nat.zero_add]

/-- Q keeps all of P, and each pool gains at least the words that new vectors draw from it. -/
structure Grows (P Q : Plan) : Prop where
  terms : Q.terms = P.terms
  nodes : P.nodes.val <+: Q.nodes.val
  steps : P.steps.val <+: Q.steps.val
  last : P.last.val ≤ Q.last.val
  pools : ∀ k < P.pools.val.length, k < Q.pools.val.length ∧ (poolAt Q k).1 = (poolAt P k).1 ∧ (poolAt P k).2.val ≤ (poolAt Q k).2.val ∧
    drawnLanes Q k + (poolAt P k).2.val ≤ drawnLanes P k + (poolAt Q k).2.val
namespace Grows
theorem refl (P : Plan) : Grows P P := ⟨rfl, List.prefix_rfl, List.prefix_rfl, le_rfl, fun _ h => ⟨h, rfl, le_rfl, le_rfl⟩⟩
theorem trans {R : Plan} (a : Grows P Q) (b : Grows Q R) : Grows P R :=
  ⟨b.terms.trans a.terms, a.nodes.trans b.nodes, a.steps.trans b.steps, a.last.trans b.last, fun k h => by
    obtain ⟨a1, a2, a3, a4⟩ := a.pools k h
    obtain ⟨b1, b2, b3, b4⟩ := b.pools k a1
    exact ⟨b1, b2.trans a2, by omega, by omega⟩⟩
variable (g : Grows P Q)
include g
theorem node {w : ℕ} (h : w < P.nodes.val.length) : nodeAt Q w = nodeAt P w := by
  rw [nodeAt_lt h, nodeAt_lt (h.trans_le g.nodes.length_le)]; exact (g.nodes.getElem h).symm
theorem step {s : ℕ} (h : s < P.steps.val.length) : stepAt Q s = stepAt P s := by
  rw [stepAt_lt h, stepAt_lt (h.trans_le g.steps.length_le)]; exact (g.steps.getElem h).symm
theorem count {w : Wire} (h : w.val < P.nodes.val.length) : countAt Q w = countAt P w := by unfold countAt; rw [g.node h]
theorem has {w ρ k s} (h : Has P w ρ k s) : Has Q w ρ k s :=
  ⟨h.1.trans_le g.nodes.length_le, g.node h.1 ▸ h.2.1, g.count h.1 ▸ h.2.2.1, g.node h.1 ▸ h.2.2.2⟩
theorem has' {w ρ s} (h : Has P w ρ (countAt P w) s) : Has Q w ρ (countAt Q w) s := g.count h.1 ▸ g.has h
theorem lies {x code k} (h : Lies P x code k) : Lies Q x code k := by
  obtain ⟨a, b, d, -⟩ := g.pools _ h.1
  exact ⟨a, b.trans h.2.1, h.2.2.trans d⟩
theorem spare {x code k} (h : Spare P x code k) : Spare Q x code k := by
  obtain ⟨-, -, -, d⟩ := g.pools _ h.1.1
  exact ⟨g.lies h.1, by have := h.2; omega⟩
theorem before {w i} (hi : i < P.nodes.val.length) (h : Before P w i) : Before Q w i :=
  ⟨h.1, by rw [g.node hi, g.node (h.1.trans hi)]; exact h.2⟩
theorem sourced {w ρ k s} (h : Sourced P w ρ k s) : Sourced Q w ρ k s := ⟨g.has h.1, g.node h.1.1 ▸ h.2⟩
theorem nodeOk {i : ℕ} (hi : i < P.nodes.val.length) (h : NodeOk P i) : NodeOk Q i := by
  unfold NodeOk at h ⊢
  rw [g.node hi, g.terms]
  obtain ⟨a, b, d, h⟩ := h
  refine ⟨a, b.trans g.last, d, ?_⟩
  have st {s : Usize} (hs : s.val < P.steps.val.length) := And.intro (hs.trans_le g.steps.length_le) (g.step hs)
  revert h
  cases (nodeAt P i).op <;> dsimp only
  case Drawn => exact fun h => ⟨h.1, h.2.1, h.2.2.imp g.lies fun e => ⟨e.1, g.lies e.2⟩⟩
  case Given => exact id
  case Chosen => exact id
  case Kept => exact fun h => ⟨(st h.1).1, (st h.1).2 ▸ h.2⟩
  case Root => exact fun h => ⟨(st h.1).1, (st h.1).2 ▸ h.2⟩
  case Iota => exact fun h => ⟨(st h.1).1, (st h.1).2 ▸ h.2⟩
  case Sum =>
    refine fun h => ⟨h.1, h.2.1, h.2.2.1, fun x hx => ?_⟩
    obtain ⟨e1, e2, s, e3, e4, e5⟩ := h.2.2.2 x hx
    exact ⟨g.before hi e1, e2, s, e3, e4, g.has e5⟩
  case Parity => exact fun ⟨e1, e2, e3, ρ, e4, e5⟩ => ⟨g.before hi e1, e2, e3, ρ, e4, g.has e5⟩
  case Cast => exact fun ⟨e1, e2, ρ, e4, e5⟩ => ⟨g.before hi e1, e2, ρ, e4, g.has e5⟩
  case Part => exact fun ⟨e1, e2, e3⟩ => ⟨g.before hi e1, g.count e3.1 ▸ e2, g.has' e3⟩
  case Join =>
    refine fun h => ⟨h.1, h.2.1.trans (congrArg _ (List.map_congr_left fun w hw => (g.count (h.2.2 w hw).2.1).symm)), fun w hw => ?_⟩
    exact ⟨g.before hi (h.2.2 w hw).1, g.has' (h.2.2 w hw).2⟩
  case Pick => exact fun ⟨e1, e2, e3, e4, e5⟩ => ⟨g.before hi e1, e2, g.has' e3, e4, g.count e3.1 ▸ e5⟩
theorem formOk {f ρ k r e} (h : FormOk P f ρ k r e) : FormOk Q f ρ k r e := by
  have kn (w) (hw : w ∈ formWires f) : w.val < P.nodes.val.length := by obtain ⟨-, _, -, a⟩ := h.wires w hw; exact a.1
  refine ⟨h.some, fun w hw => ?_, fun e w hw => g.count (kn w hw) ▸ h.plain e w hw, fun x hx => ?_⟩
  · obtain ⟨a, s, b, d⟩ := h.wires w hw
    exact ⟨g.node d.1 ▸ a, s, b, g.has' d⟩
  · have e : f.star = some x := hx
    rw [g.count (kn x.x (by simp [formWires, e])), g.count (kn x.s (by simp [formWires, e]))]
    exact h.star x hx
theorem made {w op s} (hw : w.val < P.nodes.val.length) (hs : s < P.steps.val.length) (h : Made P w op s) : Made Q w op s := by
  unfold Made; rw [g.node hw, g.step hs]; exact h
theorem stepOk (hv : Q.values = P.values) {i : ℕ} (hi : i < P.steps.val.length) (h : StepOk P i) : StepOk Q i := by
  unfold StepOk at h ⊢
  rw [g.step hi, g.terms, hv]
  obtain ⟨a, b, d, e, h⟩ := h
  refine ⟨a, b.trans g.last, d, e, ?_⟩
  revert h
  cases (stepAt P i).kind <;> dsimp only
  case Gate => exact fun ⟨e1, e2, e3, e4, e5⟩ => ⟨g.formOk e1, e2, g.has e3, g.made e3.1 hi e4, g.spare e5⟩
  case Lift =>
    refine fun ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, f1, f2, f3, f4⟩ => ⟨e1, e2, e3, ?_, g.has e5, g.node e5.1 ▸ e6, g.lies e7, e8,
      fun z hz => g.spare (e9 z hz), g.has f1, g.made f1.1 hi f2, g.has f3, g.made f3.1 hi f4⟩
    split at e4 <;> rename_i c
    · rw [if_pos c]; exact ⟨g.formOk e4.1, e4.2⟩
    · rwa [if_neg c]
  case Values =>
    refine fun ⟨e1, e2, e3, e4, e5, e6⟩ => ⟨e1, g.has e2, g.made e2.1 hi e3, g.spare e4, fun c => ?_, ?_⟩
    · exact ⟨(e5 c).1.trans_le g.nodes.length_le, g.node (e5 c).1 ▸ (e5 c).2⟩
    · split at e6 <;> rename_i c
      · obtain ⟨a1, a2, w, a3, a4, a5⟩ := e6
        rw [if_pos c]; exact ⟨a1, a2, w, a3, g.node a5.1 ▸ a4, g.has a5⟩
      · rw [if_neg c]; exact g.formOk e6
end Grows

/-- The rules of pools. -/
structure Pooled (P : Plan) : Prop where
  apart : (P.pools.val.map (·.1)).Nodup
  each : ∀ k < P.pools.val.length, CodeOk P.terms.slots.val (poolAt P k).1 ∧ 1 ≤ (poolAt P k).2.val ∧
    drawnLanes P k ≤ (poolAt P k).2.val ∧ ∀ ρ, (poolAt P k).1 = .Lift ρ → drawnLanes P k = (poolAt P k).2.val
  beyond : ∀ k, P.pools.val.length ≤ k → drawnLanes P k = 0
theorem pooled_of (h : Shaped P) : Pooled P := by
  refine ⟨h.pools.1, h.pools.2, fun k hk => ?_⟩
  rw [drawnLanes_eq]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
  refine if_neg fun ⟨x, e, e'⟩ => ?_
  have := (h.nodes i hi).2.2.2
  rw [nodeAt_lt hi, e] at this
  have : x.pool.val < P.pools.val.length := this.2.2.elim (·.1) (·.2.1)
  omega

variable [W : Fact Words64] (h : mass P < 2 ^ 50)
include h
theorem drawn_withNode (n : Node) (k : ℕ) : drawnLanes (withNode P n) k = drawnLanes P k + drawsFrom k n := by
  rw [drawnLanes_eq, drawnLanes_eq, withNode_nodes n (by omega)]; simp
theorem grows_node (n : Node) (hn : ∀ x, n.op ≠ .Drawn x) : Grows P (withNode P n) :=
  ⟨rfl, by rw [withNode_nodes n (by omega)]; exact List.prefix_append .., List.prefix_rfl, le_rfl, fun k hk =>
    ⟨hk, rfl, le_rfl, by rw [drawn_withNode h, drawsFrom, if_neg fun ⟨x, e, _⟩ => hn x e]; rfl⟩⟩
theorem pooled_node (n : Node) (hn : ∀ x, n.op ≠ .Drawn x) (p : Pooled P) : Pooled (withNode P n) := by
  have e (k) : drawnLanes (withNode P n) k = drawnLanes P k := by rw [drawn_withNode h, drawsFrom, if_neg fun ⟨x, e, _⟩ => hn x e]; rfl
  exact ⟨p.apart, fun k hk => e k ▸ p.each k hk, fun k hk => e k ▸ p.beyond k hk⟩
theorem grows_step (s : Step) (r : ℕ) (hr : r < 2 ^ 60) : Grows P (withStep P s r) :=
  ⟨rfl, List.prefix_rfl, by rw [withStep_steps r s (by omega)]; exact List.prefix_append .., by rw [withStep_last r s (by omega) (by omega)]; omega,
    fun k hk => ⟨hk, rfl, le_rfl, le_rfl⟩⟩
omit W h in
theorem pooled_step (s : Step) (r : ℕ) (p : Pooled P) : Pooled (withStep P s r) := ⟨p.apart, p.each, p.beyond⟩
/-- What more words change. -/
theorem words_facts (code : Code) (k : ℕ) (hk : k < 2 ^ 50) : (wordsOf P code).pool.val = poolOf P code ∧
    (wordsOf P code).at.val = (poolAt P (poolOf P code)).2.val ∧
    (withWords P code k).pools.val.length = max P.pools.val.length (poolOf P code + 1) ∧ ∀ j, (poolAt (withWords P code k) j).1 =
      (if j = poolOf P code then code else (poolAt P j).1) ∧
      (poolAt (withWords P code k) j).2.val = (poolAt P j).2.val + if j = poolOf P code then k else 0 := by
  have h1 := pools_le P; have h2 := poolOf_le (P := P) code
  refine ⟨word_val (by omega), word_val (by have := pool_le P (poolOf P code); omega),
    by rw [withWords_pools code k (by omega), morePools_length], fun j => ?_⟩
  have := pool_le P j
  rw [withWords_poolAt code k (by omega)]
  split
  · exact ⟨rfl, word_val (by omega)⟩
  · exact ⟨rfl, rfl⟩
theorem grows_words (code : Code) (k : ℕ) (hk : k < 2 ^ 50) : Grows P (withWords P code k) := by
  obtain ⟨-, -, a, b⟩ := words_facts h code k hk
  refine ⟨rfl, List.prefix_rfl, List.prefix_rfl, le_rfl, fun j hj => ⟨by omega, ?_, by rw [(b j).2]; omega, ?_⟩⟩
  · rw [(b j).1]; split
    · rename_i e; subst e; exact (poolOf_code code hj).symm
    · rfl
  · rw [(b j).2, show drawnLanes (withWords P code k) j = drawnLanes P j from rfl]; omega
theorem lies_words (code : Code) (k : ℕ) (hk : k < 2 ^ 50) : Lies (withWords P code k) (wordsOf P code) code k := by
  obtain ⟨e1, e2, a, b⟩ := words_facts h code k hk
  unfold Lies
  rw [e1, e2, (b _).1, (b _).2, if_pos rfl, if_pos rfl]
  exact ⟨by omega, rfl, le_rfl⟩
theorem spare_words (p : Pooled P) (code : Code) (k : ℕ) (hk : k < 2 ^ 50) : Spare (withWords P code k) (wordsOf P code) code k := by
  obtain ⟨e1, -, a, b⟩ := words_facts h code k hk
  refine ⟨lies_words h code k hk, ?_⟩
  rw [e1, (b _).2, if_pos rfl, show drawnLanes (withWords P code k) _ = drawnLanes P _ from rfl]
  by_cases c : poolOf P code < P.pools.val.length
  · have := (p.each _ c).2.2.1; omega
  · have := p.beyond _ (not_lt.1 c); omega
theorem apart_words (p : Pooled P) (code : Code) (k : ℕ) : ((withWords P code k).pools.val.map (·.1)).Nodup := by
  rw [withWords_pools code k (by omega), morePools]
  split <;> rename_i c
  · have e := poolOf_code code c
    rw [poolAt_lt c] at e
    have := List.set_getElem_self (show poolOf P code < (P.pools.val.map (·.1)).length by simpa)
    rw [List.getElem_map, e] at this
    rw [List.map_set, this]
    exact p.apart
  · rw [List.map_append, List.nodup_append]
    refine ⟨p.apart, by simp, fun a ha b hb => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain rfl : b = code := by simpa using hb
    exact poolOf_new _ c x hx
/-- More words, of which new vectors draw d, in a plan Q with these pools. -/
theorem pooled_more (p : Pooled P) (code : Code) (k d : ℕ) (hk : k < 2 ^ 50) (h1 : 1 ≤ k) (hc : CodeOk P.terms.slots.val code) (hd : d ≤ k)
    (hl : ∀ ρ, code = .Lift ρ → d = k) (ht : Q.terms = P.terms) (hq : Q.pools = (withWords P code k).pools)
    (hn : ∀ j, drawnLanes Q j = drawnLanes P j + if j = poolOf P code then d else 0) : Pooled Q := by
  obtain ⟨-, -, a, b⟩ := words_facts h code k hk
  have := poolOf_le (P := P) code
  have e (j) : poolAt Q j = poolAt (withWords P code k) j := by unfold poolAt; rw [hq]
  refine ⟨hq ▸ apart_words h p code k, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hq, a] at hj
    rw [ht, e, (b j).1, (b j).2, hn]
    by_cases c : j = poolOf P code
    · simp only [if_pos c]
      by_cases c' : j < P.pools.val.length
      · obtain ⟨-, p2, p3, p4⟩ := p.each j c'
        refine ⟨hc, by omega, by omega, fun ρ e => ?_⟩
        rw [hl ρ e, p4 ρ (by rw [c, poolOf_code code (c ▸ c'), e])]
      · have := p.beyond j (not_lt.1 c')
        rw [poolAt_ge (not_lt.1 c')]
        exact ⟨hc, by omega, by omega, fun ρ e => by rw [hl ρ e, this]; simp⟩
    · simp only [if_neg c]; exact p.each j (by omega)
  · rw [hq, a] at hj
    rw [hn, if_neg (by omega), p.beyond j (by omega)]
theorem pooled_words (p : Pooled P) (code : Code) (k : ℕ) (hk : k < 2 ^ 50) (h1 : 1 ≤ k) (hc : CodeOk P.terms.slots.val code)
    (hl : ∀ ρ, code ≠ .Lift ρ) : Pooled (withWords P code k) :=
  pooled_more h p code k 0 hk h1 hc (by omega) (fun ρ e => (hl ρ e).elim) rfl rfl fun j => by simp; rfl
/-- A plan with a vector that draws new words. -/
def withDrawn (P : Plan) (code : Code) (ρ : Ring) (k : ℕ) (s : Shape) : Plan :=
  withNode (withWords P code k) ⟨ρ, word k, s, .Drawn (wordsOf P code), word 1⟩
theorem drawn_withDrawn (code ρ k s) (hk : k < 2 ^ 49) (hm : mass P < 2 ^ 48) (j : ℕ) :
    drawnLanes (withDrawn P code ρ k s) j = drawnLanes P j + if j = poolOf P code then k else 0 := by
  have := mass_withWords (P := P) code k (by omega) (by omega)
  rw [withDrawn, drawn_withNode (by omega), drawsFrom, show drawnLanes (withWords P code k) _ = drawnLanes P _ from rfl]
  simp only [Op.Drawn.injEq, exists_eq_left', (words_facts h code k (by omega)).1, word_val (show k < 2 ^ 64 by omega), eq_comm (a := poolOf P code)]
theorem grows_drawn (code ρ k s) (hk : k < 2 ^ 49) (hm : mass P < 2 ^ 48) : Grows P (withDrawn P code ρ k s) := by
  have := mass_withWords (P := P) code k (by omega) (by omega)
  have g := grows_words h code k (by omega)
  refine ⟨rfl, by rw [withDrawn, withNode_nodes _ (by omega)]; exact List.prefix_append .., List.prefix_rfl, le_rfl, fun j hj => ?_⟩
  obtain ⟨a, b, d, -⟩ := g.pools j hj
  refine ⟨a, b, d, ?_⟩
  rw [drawn_withDrawn h _ _ _ _ hk hm, show poolAt (withDrawn P code ρ k s) j = poolAt (withWords P code k) j from rfl,
    ((words_facts h code k (by omega)).2.2.2 j).2]
  omega
theorem pooled_drawn (p : Pooled P) (code ρ k s) (hk : k < 2 ^ 49) (hm : mass P < 2 ^ 48) (h1 : 1 ≤ k) (hc : CodeOk P.terms.slots.val code) :
    Pooled (withDrawn P code ρ k s) :=
  pooled_more h p code k k (by omega) h1 hc le_rfl (fun _ _ => rfl) rfl rfl (drawn_withDrawn h _ _ _ _ hk hm)

end Refine.LargeEngine.Build

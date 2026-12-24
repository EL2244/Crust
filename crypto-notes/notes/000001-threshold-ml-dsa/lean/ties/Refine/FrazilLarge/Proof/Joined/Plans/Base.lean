import Refine.FrazilLarge.Statement.Batch
import Refine.LargeEngine.Proof.Program
import Refine.Frazil.Proof.Joined.Depth.Scripts
/-! # Calls that break no rule -/
noncomputable section
namespace Refine.FrazilLarge.Plans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.LargeEngine Classical
open large_engine.base (Ring)
open large_engine.program (Program Plan Wire Shape To Lifted)
open Refine.LargeEngine.Build (Built May Call Extends withNode withWords withStep ruled word_val vec_val formCount formRound firstOf)
open Refine.Frazil.Joined.Depth (Tr)
open Refine.Frazil.Tables (slice vector)
variable {α β ι : Type} {c d e : Program} {P Q : Plan} {j m u k : ℕ} {ρ : Ring} {s : Shape} {w : Wire}

/-- No rule is broken, and the mass lies under j units of 2^16. -/
def St (c : Program) (j : ℕ) : Prop := c.refused = false ∧ ∃ n ≤ 65536 * j, Built c n
def Go (c d : Program) : Prop := Extends c.plan d.plan
/-- x returns within j units, keeps what stood, and its result meets R. -/
abbrev Does (x : Script.Calls α) (c : Program) (j : ℕ) (R : Program → α → Prop) : Prop := Tr St Go x c j R
theorem St.mono (h : St c j) (e : j ≤ m) : St c m := let ⟨a, n, b, z⟩ := h; ⟨a, n, by omega, z⟩
theorem Go.refl (c : Program) : Go c c := ⟨rfl, List.prefix_rfl, List.prefix_rfl, fun _ => id⟩
theorem Go.trans (a : Go c d) (b : Go d e) : Go c e := ⟨b.1.trans a.1, a.2.1.trans b.2.1, a.2.2.1.trans b.2.2.1, fun w h => b.2.2.2 w (a.2.2.2 w h)⟩
/-- A caller may read w, which has this ring, count and shape. -/
def Has (P : Plan) (w : Wire) (ρ : Ring) (k : ℕ) (s : Shape) : Prop :=
  Open P w ∧ (nodeAt P w.val).ring = ρ ∧ countAt P w = k ∧ (nodeAt P w.val).shape = s
theorem Has.raw (h : Has P w ρ k s) : LargeEngine.Has P w ρ k s := ⟨h.1.1, h.2⟩
theorem has_of (g : P.nodes.val <+: Q.nodes.val) (o : Open Q w) (h : Has P w ρ k s) : Has Q w ρ k s := by
  have e : nodeAt Q w.val = nodeAt P w.val := by
    rw [Build.nodeAt_lt h.1.1, Build.nodeAt_lt (h.1.1.trans_le g.length_le)]; exact (g.getElem h.1.1).symm
  unfold Has countAt at *
  rw [e]; exact ⟨o, h.2⟩
theorem has_ext (g : Extends P Q) (h : Has P w ρ k s) : Has Q w ρ k s := has_of g.2.1 (g.2.2.2 w h.1) h
theorem Go.has (g : Go c d) (h : Has c.plan w ρ k s) : Has d.plan w ρ k s := has_ext g h
theorem Go.terms (g : Go c d) : d.plan.terms = c.plan.terms := g.1
theorem Go.steps (g : Go c d) (h : c.plan.steps.val ≠ []) : d.plan.steps.val ≠ [] := fun e => h (List.prefix_nil.1 (e ▸ g.2.2.1))

section
variable {x : Script.Calls α} {R R' : Program → α → Prop} {Z : Program → β → Prop}
theorem ret {a : α} (h : St c j) (e : j ≤ m) (r : R c a) : Does (pure a) c m R := .ret ⟨h.mono e, .refl c, r⟩
theorem weak (h : Does x c j R) (e : j ≤ m) (r : ∀ d a, Go c d → R d a → R' d a) : Does x c m R' :=
  spec_mono h fun _ p => ⟨p.1.mono e, p.2.1, r _ _ p.2.1 p.2.2⟩
theorem next {f : α → Script.Calls β} (h : Does x c j R) (r : ∀ d a, St d j → Go c d → R d a → Does (f a) d m Z) : Does (x >>= f) c m Z :=
  spec_bind (m := x c) h fun y p => spec_mono (r y.2 y.1 p.1 p.2.1 p.2.2) fun _ q => ⟨q.1, p.2.1.trans q.2.1, q.2.2⟩
theorem map {f : α → β} (h : Does x c j R) (e : j ≤ m) (r : ∀ d a, Go c d → R d a → Z d (f a)) : Does (f <$> x) c m Z := Tr.map (weak h e r)
/-- A map over a list, at u units for each item. -/
theorem each (f : ι → Script.Calls α) (Z : Program → ι → α → Prop) (u : ℕ) (l : List ι) (h : St c j) (hj : j + l.length * u < 262144)
    (up : ∀ {c d i a}, Go c d → Z c i a → Z d i a)
    (hs : ∀ i ∈ l, ∀ d m, Go c d → St d m → m + u < 262144 → Does (f i) d (m + u) fun e a => Z e i a) :
    Does (l.mapM f) c (j + l.length * u) fun d r => List.Forall₂ (Z d) l r := by
  induction l generalizing c j with
  | nil => exact ret h (by omega) .nil
  | cons a l ih =>
    rw [List.length_cons, show j + (l.length + 1) * u = j + u + l.length * u by ring] at *
    rw [List.mapM_cons]
    refine next (hs a (by simp) c j (.refl c) h (by omega)) fun d y s g z => ?_
    refine next (ih s hj fun b hb d' m g' => hs b (by simp [hb]) d' m (g.trans g')) fun d' r s' g' z' => ?_
    exact ret s' le_rfl (.cons (up g' z) z')
/-- The same, if the claim does not read the item. -/
theorem every (f : ι → Script.Calls α) (Z : Program → α → Prop) (u : ℕ) (l : List ι) (h : St c j) (hj : j + l.length * u < 262144)
    (up : ∀ {c d a}, Go c d → Z c a → Z d a)
    (hs : ∀ i ∈ l, ∀ d m, Go c d → St d m → m + u < 262144 → Does (f i) d (m + u) Z) :
    Does (l.mapM f) c (j + l.length * u) fun d r => r.length = l.length ∧ ∀ a ∈ r, Z d a :=
  weak (each f (fun d _ a => Z d a) u l h hj up hs) le_rfl fun _ _ _ p =>
    ⟨p.length_eq.symm, Frazil.Joined.Depth.right_of p fun _ _ => id⟩
end

theorem node_run {p : Prop} (hp : p) (k0 : 0 < k) (op r) : Build.addNode ρ k s op r (ruled c p) =
    (word c.plan.nodes.val.length, { c with plan := withNode c.plan ⟨ρ, word k, s, op, word r⟩ }) := by
  rw [Build.ruled_true c hp, Build.addNode_run, Build.ruled_true _ k0]
theorem first_has {l : List Wire} (hl : l ≠ []) (h : ∀ w ∈ l.head?, Has P w ρ k s) :
    (firstOf P l).ring = ρ ∧ (firstOf P l).count.val = k ∧ (firstOf P l).shape = s := by
  obtain ⟨w, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  exact (h w rfl).2
theorem sum_run {l : List (Wire × U64)} {a} (hl : l ≠ []) (hw : ∀ x ∈ l, Has c.plan x.1 ρ k s) (hs : Laned' s) (hρ : ρ ≠ .Q) (k0 : 0 < k) :
    ∃ r, Build.sum l a c = (word c.plan.nodes.val.length, { c with plan := withNode c.plan ⟨ρ, word k, s, .Sum (vec l) a, r⟩ }) := by
  obtain ⟨e1, e2, -⟩ := first_has (P := c.plan) (l := l.map (·.1)) (by simpa) fun w h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? h); exact hw x hx
  have e3 (i) : @ite _ (∀ x ∈ l, (nodeAt c.plan x.1.val).shape = .Equal) i Shape.Equal .Lanes = s := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
    rcases hs with rfl | rfl
    · exact if_neg fun q => by have := q x hx; rw [(hw x hx).2.2.2] at this; cases this
    · exact if_pos fun x hx => (hw x hx).2.2.2
  simp only [Build.sum, Build.bind_run, Build.plan_run, Build.rule_run, e1, e2]
  erw [e3]
  exact ⟨_, node_run (p := _ ∧ _) ⟨hl, fun q => (hρ q).elim, fun x hx => ⟨(hw x hx).1, fun q => (hρ q).elim, s, hs, (hw x hx).raw⟩⟩ k0 _ _⟩

/-- The form reads wires over ρ, keeps the rules and has k lanes. -/
def Fine (P : Plan) (f : large_engine.program.Form) (ρ : Ring) (k : ℕ) (equal : Prop) : Prop :=
  Build.formRing P f = ρ ∧ formCount P f = k ∧ Build.Reads P f equal
theorem ready_lt {f} (h : w ∈ formWires f) : (nodeAt P w.val).ready.val < formRound P f := by
  have : _ ≤ Build.readyOf P (formWires f) := Build.le_most (List.mem_map_of_mem (f := fun w : Wire => (nodeAt P w.val).ready.val) h)
  unfold formRound; omega
theorem fine_plain {f} {equal : Prop} (star : f.star = none) (h0 : formWires f ≠ [])
    (h : ∀ w ∈ formWires f, ∃ s, (s = .Equal ∨ s = .Lanes ∧ ¬ equal) ∧ Has P w ρ k s) : Fine P f ρ k equal := by
  obtain ⟨w, l, e⟩ := List.exists_cons_of_ne_nil (show (formWires f).reverse ≠ [] by simpa)
  obtain ⟨s, -, a⟩ := h w (List.mem_reverse.1 (e ▸ List.mem_cons_self))
  have e1 : Build.formRing P f = ρ := by rw [Build.formRing, e]; exact a.2.1
  have e2 : formCount P f = k := by rw [formCount, star, e]; exact a.2.2.1
  refine ⟨e1, e2, ?_⟩
  rw [Build.Reads, e1, e2]
  refine ⟨fun w hw => (h w hw).choose_spec.2.1, h0, fun w hw => ?_, fun _ w hw => (h w hw).choose_spec.2.2.2.1, by simp [star]⟩
  obtain ⟨s, a, b⟩ := h w hw
  exact ⟨ready_lt hw, s, a, b.2.2.1.symm ▸ b.raw⟩

variable [W : Fact Words64]
theorem slice_val {l : List α} (h : l.length < 2 ^ 64) : (slice l).val = l := by
  have : l.length ≤ Usize.max := by rw [Build.umax]; omega
  simp [slice, this]
theorem vector_val {l : List α} (h : l.length < 2 ^ 64) : (vector l).val = l := by
  have : l.length ≤ Usize.max := by rw [Build.umax]; omega
  simp [vector, this]
theorem fine_star {x y : Wire} {s' period runs n} {equal : Prop} (hx : Has P x ρ (k * runs) s) (hy : Has P y ρ n s') (hρ : ρ ≠ .Q)
    (hs : s = .Equal ∨ s = .Lanes ∧ ¬ equal) (hs' : s' = .Equal ∨ s' = .Lanes ∧ ¬ equal) (hp : period = 128 ∨ period = 256)
    (hr : 1 ≤ runs ∧ runs < 2 ^ 64) (dvd : period ∣ k) (hn : n = period * runs ∨ n = k * runs) : Fine P (Script.star x y period runs) ρ k equal := by
  have vp : (word period).val = period := word_val (by omega)
  have vr : (word runs).val = runs := word_val hr.2
  have e : formWires (Script.star x y period runs) = [x, y] := by simp [formWires, Script.star]
  have e1 : Build.formRing P (Script.star x y period runs) = ρ := by rw [Build.formRing, e]; exact hy.2.1
  have e2 : formCount P (Script.star x y period runs) = k := by
    simp only [formCount, Script.star, Option.map_some, Option.getD_some, vr, hx.2.2.1]
    rw [max_eq_left hr.1, Nat.mul_div_cancel _ hr.1]
  refine ⟨e1, e2, ?_⟩
  rw [Build.Reads, e1, e2]
  refine ⟨by simpa [e] using ⟨hx.1, hy.1⟩, by simp [e], fun w hw => ⟨ready_lt hw, ?_⟩, by simp [Script.star], fun z hz => ?_⟩
  · rw [e] at hw
    rcases List.mem_pair.1 hw with rfl | rfl
    exacts [⟨s, hs, hx.2.2.1.symm ▸ hx.raw⟩, ⟨s', hs', hy.2.2.1.symm ▸ hy.raw⟩]
  · cases hz
    simp only [vp, vr, hx.2.2.1, hy.2.2.1]
    exact ⟨by simp [Script.star], rfl, hρ, hp, hr.1, Nat.mul_dvd_mul_right dvd _, hn, trivial⟩
theorem St.facts (h : St c j) : mass c.plan < 2 ^ 34 ∧ c.plan.nodes.val.length < 2 ^ 34 ∧ LargeEngine.Shaped c.plan := by
  obtain ⟨a, n, -, b⟩ := h
  obtain ⟨e1, e2, -, e3⟩ := Build.built_facts b
  exact ⟨by omega, by have := Build.nodes_le c.plan; omega, e3 a⟩
theorem St.tests (h : St c j) : c.plan.tests.val = [] := let ⟨_, n, _, b⟩ := h; (Build.keeps_holds W.out c n b).2.2.1
theorem St.count (h : St c j) (a : Has c.plan w ρ k s) : 0 < k ∧ k ≤ 2 ^ 34 := by
  have := Build.count_pos h.facts.2.2 a.1.1
  have := Build.count_le c.plan w.val
  have := h.facts.1
  have : (nodeAt c.plan w.val).count.val = k := a.2.2.1
  unfold countAt at *; omega
theorem nodes_new (h : P.nodes.val.length < 2 ^ 40) (n) : (withNode P n).nodes.val = P.nodes.val ++ [n] := Build.snoc_val _ (by omega)
/-- The vector is no root of a lift. -/
def Plain (op : large_engine.program.Op) : Prop := ∀ s, op ≠ .Root s
theorem root_new (h : P.nodes.val.length < 2 ^ 40) {n} (o : Plain n.op) {i} (a : IsRoot (withNode P n) i) : i < P.nodes.val.length ∧ IsRoot P i := by
  obtain ⟨s, a⟩ := a
  rcases Nat.lt_trichotomy i P.nodes.val.length with l | l | l
  · exact ⟨l, s, by simpa [nodeAt, nodes_new h, List.getElem?_append_left l] using a⟩
  · exact (o s (by simpa [nodeAt, nodes_new h, l] using a)).elim
  · simp [nodeAt, nodes_new h, List.getElem?_eq_none (show (P.nodes.val ++ [n]).length ≤ i by simp; omega)] at a
theorem has_new (h : P.nodes.val.length < 2 ^ 40) (t : P.tests.val = []) (hk : k < 2 ^ 64) {op r} (o : Plain op := by nofun) :
    Has (withNode P ⟨ρ, word k, s, op, r⟩) (word P.nodes.val.length) ρ k s := by
  have e : nodeAt (withNode P ⟨ρ, word k, s, op, r⟩) P.nodes.val.length = ⟨ρ, word k, s, op, r⟩ := by simp [nodeAt, nodes_new h]
  have t' : (withNode P ⟨ρ, word k, s, op, r⟩).tests.val = [] := t
  unfold Has Open countAt supplyOf
  rw [word_val (by omega), e, t', nodes_new h]
  exact ⟨⟨by simp, by simp, fun a => by have := (root_new h o a).1; omega, fun a => by have := (root_new h o a).1; omega⟩, rfl, word_val hk, rfl⟩
theorem has_old (h : P.nodes.val.length < 2 ^ 40) (t : P.tests.val = []) {n} (o : Plain n.op) (a : Has P w ρ k s) : Has (withNode P n) w ρ k s := by
  have t' : (withNode P n).tests.val = [] := t
  refine has_of (by rw [nodes_new h]; exact List.prefix_append ..) ?_ a
  have := a.1.1
  unfold Open supplyOf
  rw [t', nodes_new h]
  exact ⟨by simp; omega, by simp; omega, fun b => a.1.2.2.1 (root_new h o b).2, fun b => a.1.2.2.2 (root_new h o b).2⟩
/-- One call of the builder. -/
theorem St.call {x : Script.Calls α} {a : α} {R : Program → α → Prop} (h : St c j) (y : Call) (hc : y.cost c.plan ≤ 65536 * u) (hj : j + u < 262144)
    (e : May c y → x c = ok (a, y.next c)) (hd : y.next c = d) (r : d.refused = false) (p : R d a) : Does x c (j + u) R := by
  obtain ⟨-, n, hn, b⟩ := h
  have may : May c y := ⟨n, b, by omega⟩
  subst hd
  exact Build.of_eq (e may) ⟨⟨r, n + y.cost c.plan, by omega, .call y b le_rfl (by omega)⟩, ((Build.keeps_holds W.out c n b).2.2.2.2 y may).1, p⟩
/-- A call that adds one vector. -/
theorem St.node {x : Script.Calls Wire} {z : Wire × Program} {op r} (h : St c j) (y : Call) (hc : y.cost c.plan ≤ 65536 * u) (hj : j + u < 262144)
    (run : z = (word c.plan.nodes.val.length, { c with plan := withNode c.plan ⟨ρ, word k, s, op, r⟩ })) (hz : y.next c = z.2) (hk : k < 2 ^ 64)
    (e : May c y → x c = ok z) (o : Plain op := by nofun) : Does x c (j + u) fun d w => Has d.plan w ρ k s := by
  refine h.call (a := z.1) y hc hj (fun m => by rw [e m, hz]) hz ?_ ?_ <;> rw [run]
  exacts [h.1, has_new (by have := h.facts.2.1; omega) h.tests hk o]

end Refine.FrazilLarge.Plans

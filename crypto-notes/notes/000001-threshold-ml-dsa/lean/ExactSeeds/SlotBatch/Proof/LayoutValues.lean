import ExactSeeds.SlotBatch.Statement.Layout
import SeedEngine.Statement.Plain
/-! # Values do not read the layout -/
noncomputable section
namespace ExactSeeds.SlotBatch
open Classical Finset Function Common
open SeedEngine (Setting Kind)
open SeedEngine.Setting
open scoped BigOperators

variable {G : Setting} [G.Chosen] {P P' : G.Program}
/-- The two places stand in one row of the table of places. -/
inductive Beside (P : G.Program) {k : Kind G.H G.σ} : G.Role k → G.Role k → Prop
  | idle : Beside P .idle .idle
  | input j v : Beside P (.input j v) (.input j v)
  | note j v : Beside P (.note j v) (.note j v)
  | kept S S' {φ φ'} : SameForm P φ φ' → Beside P (.kept S φ) (.kept S' φ')
  | opened S S' a {φ φ'} : SameForm P φ φ' → Beside P (.opened S φ a) (.opened S' φ' a)
  | sum S t c a {w w'} : SameForm P ⟨[], w⟩ ⟨[], w'⟩ → Beside P (.sum S t w c a) (.sum S t w' c a)
theorem SameRole.beside {k : Kind G.H G.σ} {x y : G.Role k} (h : SameRole P x y) : Beside P x y := by
  cases x <;> cases y <;> simp only [SameRole] at h
  · exact .idle
  · obtain ⟨rfl, rfl⟩ := h; exact .input ..
  · obtain ⟨rfl, rfl⟩ := h; exact .note ..
  · exact .kept _ _ h
  · obtain ⟨h, rfl⟩ := h; exact .opened _ _ _ h
  · obtain ⟨h, rfl, rfl, rfl, rfl⟩ := h; exact .sum _ _ _ _ h

namespace Relaid
variable (h : Relaid P P')
include h
/-- A fact on two roles follows from its six cases. -/
theorem cases (p : G.Place) : ∃ x y, P.role p = x ∧ P'.role p = y ∧ Beside P x y := ⟨_, _, rfl, rfl, (h.roles p).beside⟩
theorem round : P'.round = P.round := (congrArg (·.round) h.rest :)
theorem mask : P'.mask = P.mask := (congrArg (·.mask) h.rest :)
theorem depth : P'.depth = P.depth := (congrArg (·.depth) h.rest :)
theorem tied : P'.tied = P.tied := (congrArg (·.tied) h.rest :)
theorem targets : P'.targets = P.targets := (congrArg (·.targets) h.rest :)
theorem allowed : P'.allowed = P.allowed := (congrArg (·.allowed) h.rest :)
theorem test : P'.test = P.test := (congrArg (·.test) h.rest :)
theorem early : P'.early = P.early := (congrArg (·.early) h.rest :)
theorem late : P'.late = P.late := (congrArg (·.late) h.rest :)
theorem dealers : P'.dealers = P.dealers := (congrArg (·.dealers) h.rest :)
theorem numbers : P'.numbers = P.numbers := (congrArg (·.numbers) h.rest :)
theorem weight : P'.weight = P.weight := (congrArg (·.weight) h.rest :)
theorem factor : P'.factor = P.factor := (congrArg (·.factor) h.rest :)
theorem layers : P'.layers = P.layers := (congrArg (·.layers) h.rest :)
theorem leafAt : P'.leafAt = P.leafAt := (congrArg (·.leafAt) h.rest :)
theorem order : P'.order = P.order := (congrArg (·.order) h.rest :)
theorem into : P'.into = P.into := (congrArg (·.into) h.rest :)
theorem pair : P'.pair = P.pair := (congrArg (·.pair) h.rest :)
theorem scale : P'.scale = P.scale := (congrArg (·.scale) h.rest :)
theorem under : P'.under = P.under := (congrArg (·.under) h.rest :)
theorem dealing : P'.dealing = P.dealing := by funext m; simp only [Program.dealing, h.dealers, h.under]
theorem linked : P'.Linked = P.Linked := by simp only [Program.Linked, h.dealers]
theorem reads_map {α : Type} (s c) (g : G.Address → α) (hg : ∀ a t, g { a with slot := t } = g a) :
    (P'.reads s c).map g = (P.reads s c).map g := by
  have := congrArg (Option.map g) (h.reads s c)
  simpa only [Option.map_map, comp_def, hg] using this
theorem knows : P'.knows = P.knows := by
  funext s c
  simp only [Program.knows, h.reads_map s c (·.knows) fun _ _ => rfl]
theorem within : P'.within = P.within := by funext U x s c; simp only [Program.within, h.knows]
theorem wire {k : Kind G.H G.σ} (w : G.Wire k) (a e) : P'.wire w none a e = P.wire w none a e := by
  simp only [Program.wire, h.within]
theorem form {k : Kind G.H G.σ} (φ : G.Form k) (a e) : P'.form φ 1 none a e = P.form φ 1 none a e := by
  simp only [Program.form, Program.linear, h.wire]
theorem before : P'.before = P.before := by funext r e p; simp only [Program.before, h.round]
theorem mine : P'.mine = P.mine := by funext j a; simp only [Program.mine, h.knows]
theorem own : P'.own = P.own := by funext j a x; simp only [Program.own, h.mine]
theorem values : P'.Values = P.Values := by
  funext a
  simp only [Program.Values, fun s c => h.reads_map s c (fun _ => a.car s c) fun _ _ => rfl]
theorem pub : P'.pub = P.pub := by
  funext e p
  obtain ⟨x, y, a, b, c⟩ := h.cases p
  cases c <;> simp only [Program.pub, a, b]
theorem privately : P'.privately = P.privately := by
  funext j o e y p
  obtain ⟨x, y, a, b, c⟩ := h.cases p
  cases c <;> simp only [Program.privately, a, b, h.pub, h.before, h.round]
theorem opens : P'.Opens = P.Opens := by
  funext p how
  obtain ⟨x, y, a, b, c⟩ := h.cases p
  cases c <;> simp [Program.Opens, a, b]
theorem loose (p) : ¬ P.Loose p ∧ ¬ P'.Loose p := by
  obtain ⟨x, y, a, b, c⟩ := h.cases p
  cases c <;> simp [Program.Loose, a, b]
theorem masked : P'.Masked = P.Masked := by
  funext p
  obtain ⟨x, y, a, b, c⟩ := h.cases p
  cases c <;> simp only [Program.Masked, a, b]
theorem matched : P'.Matched = P.Matched := by
  funext p
  obtain ⟨x, y, a, b, c⟩ := h.cases p
  cases c
  case opened how _ _ _ => cases how <;> simp only [Program.Matched, a, b]
  all_goals simp only [Program.Matched, a, b]
theorem formed : P'.Formed = P.Formed := by
  funext p
  obtain ⟨x, y, a, b, c⟩ := h.cases p
  cases c <;> simp only [Program.Formed, a, b]
theorem checked : P'.Checked = P.Checked := by
  funext p
  obtain ⟨x, y, a, b, c⟩ := h.cases p
  cases c <;> simp [Program.Checked, Program.Opens, a, b]
theorem sealed : P'.Sealed = P.Sealed := by
  refine propext (forall_congr' fun p => ?_)
  obtain ⟨x, y, a, b, c⟩ := h.cases p
  cases c
  case opened how _ _ _ => cases how <;> simp only [a, b]
  case sum fixed _ _ _ => cases fixed <;> simp only [a, b]
  all_goals simp only [a, b]
/-- The value of a mask. -/
theorem maskValue (p a) : P'.masked p none a = P.masked p none a := by
  obtain ⟨x, y, a, b, c⟩ := h.cases p
  cases c <;> simp only [Program.masked, a, b, h.mask, SeedEngine.Points.at]
theorem truth : P'.truth = P.truth := by
  funext g x e p
  obtain ⟨_, _, a, b, c⟩ := h.cases p
  cases c <;> simp only [Program.truth, a, b, h.own, h.pub, h.before, h.round, h.maskValue, h.form]
  all_goals rename_i k; rw [k]
theorem run : P'.run = P.run := by
  funext g x e r
  induction r with
  | zero => rfl
  | succ r ih => funext p; simp only [Program.run, ih, h.round, h.formed, h.truth]
theorem summed : P'.summed = P.summed := by
  funext g e p
  obtain ⟨_, _, a, b, c⟩ := h.cases p
  cases c <;> simp only [Program.summed, a, b, h.before, h.round]
  rename_i k
  have := (h.form _ g _).trans (k g (P.before (P.round p) e))
  simp only [Program.form, List.map_nil, List.sum_nil, zero_add] at this
  rw [this]
/-- Claims stand side by side. -/
theorem claim (c) : P.claim c = none ∧ P'.claim c = none ∨
    ∃ j φ φ', P.claim c = some (j, φ) ∧ P'.claim c = some (j, φ') ∧ SameForm P φ φ' := by
  obtain ⟨a, b⟩ := h.claims c
  rcases e : P.claim c with _ | ⟨j, φ⟩ <;> rcases e' : P'.claim c with _ | ⟨j', φ'⟩ <;> simp only [e, e', Option.map_none,
    Option.map_some, reduceCtorEq, Option.some.injEq] at a
  · exact .inl ⟨rfl, rfl⟩
  · subst a; exact .inr ⟨_, _, _, rfl, rfl, b _ _ _ e e'⟩
theorem holds : P'.Holds = P.Holds := by
  funext g e c
  rcases h.claim c with ⟨a, b⟩ | ⟨j, φ, φ', a, b, k⟩ <;> simp only [Program.Holds, a, b]
  · simp
  · simp only [Option.some.injEq, Prod.mk.injEq, and_imp, forall_apply_eq_imp_iff, h.form, h.before, h.depth, k g,
      forall_eq_apply_imp_iff]
theorem bit (j l i a e) : P'.wire (P'.bit j l i) none a e = P.wire (P.bit j l i) none a e := (h.wire ..).trans (h.bits j l i a e)
theorem gap : P'.gap = P.gap := by
  funext g e ι
  simp only [Program.gap, Program.num, h.dealers, h.numbers, h.factor, h.pub, h.before, h.tied, h.weight, h.bit, h.wire,
    h.sides ι g]
theorem open' : P'.open' = P.open' := by funext x s c; simp only [Program.open', h.knows]
theorem showsOn : P'.showsOn = P.showsOn := by
  funext g x y e p
  obtain ⟨_, _, a, b, c⟩ := h.cases p
  cases c <;> simp only [Program.showsOn, a, b, h.truth, h.privately, h.own, h.round, h.summed]
theorem stands : P'.Stands = P.Stands := by
  funext g x e j
  refine propext (forall_congr' fun p => ?_)
  obtain ⟨_, _, a, b, c⟩ := h.cases p
  cases c <;> simp [a, b, h.truth]
theorem natural (L g) : P'.natural L g = P.natural L g := by
  simp only [Program.natural, h.mask, h.masked, h.matched, h.round]
theorem gaps (M) : P'.Gaps M = P.Gaps M := by
  simp only [Program.Gaps, h.linked, h.values, h.targets, h.allowed, h.stands, h.sealed, h.checked, h.truth, h.gap, h.open',
    h.showsOn]
end Relaid
end ExactSeeds.SlotBatch

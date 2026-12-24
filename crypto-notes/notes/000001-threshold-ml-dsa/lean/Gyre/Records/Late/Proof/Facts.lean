import Gyre.Records.Late.Proof.Steps
/-! # Facts of a sane record, and the node of a process in both games -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- The line is the path of a stored share. -/
def State.Held (s : State κ) (a : Line κ) : Prop := ∃ k ∈ s.disk, k.line = a
theorem Under.held {ρ : Record κ} {s : State κ} (hu : Under ρ s) {k : Share κ} (hk : k ∈ s.disk) : ρ.Held k.line :=
  ⟨{ k with s1 := 0 }, hu.2.2.1.subset (List.mem_map.2 ⟨k, hk, rfl⟩), rfl⟩
/-- Numbers are one to one on the members of a committee. -/
theorem num_inj {c : Committee p} (hc : c.Ok) {i j : Party p} (hi : i ∈ c.members) (hj : j ∈ c.members) (e : num c i = num c j) :
    i = j := hc.2.2.2.2.1 hi hj (ZMod.val_injective _ e)
theorem image_num_inj {c : Committee p} (hc : c.Ok) {G G' : Finset (Party p)} (hG : G ⊆ c.members) (hG' : G' ⊆ c.members)
    (e : G.image (num c) = G'.image (num c)) : G = G' := by
  have sub {A B : Finset (Party p)} (hA : A ⊆ c.members) (hB : B ⊆ c.members) (e : A.image (num c) = B.image (num c)) : A ⊆ B := by
    intro a ha
    obtain ⟨b, hb, eb⟩ := mem_image.1 (e ▸ mem_image_of_mem (num c) ha)
    exact num_inj hc (hB hb) (hA ha) eb ▸ hb
  exact (sub hG hG' e).antisymm (sub hG' hG e.symm)
theorem name'_com (ρ : Record κ) (a : Line κ) : (name' ρ a).com = a.com := by cases a <;> rfl
theorem name'_key (ρ : Record κ) (a : Line κ) : (name' ρ a).key = a.key := by
  induction a with
  | born => rfl
  | moved _ _ _ _ _ ih => exact ih
theorem name'_root (ρ : Record κ) (a : Line κ) : (name' ρ a).root = name' ρ a.root := by
  induction a with
  | born => rfl
  | moved _ _ _ _ _ ih => exact ih
theorem name'_fit (ρ : Record κ) (a : Line κ) : (name' ρ a).Fit ↔ a.Fit := by
  induction a with
  | born => exact Iff.rfl
  | moved _ _ _ _ _ ih => exact and_congr_left fun _ => ih
theorem Line.root_fit {a : Line κ} (h : a.Fit) : a.root.Fit := by
  induction a with
  | born => exact h
  | moved _ _ _ _ _ ih => exact ih h.1
theorem Line.root_key (a : Line κ) : a.root.key = a.key := by
  induction a with
  | born => rfl
  | moved _ _ _ _ _ ih => exact ih
theorem Line.root_root (a : Line κ) : a.root.root = a.root := by
  induction a with
  | born => rfl
  | moved _ _ _ _ _ ih => exact ih
theorem Line.Fit.com {a : Line κ} (h : a.Fit) : a.com.Fit := by
  cases a with
  | born => exact h
  | moved => exact h.2
theorem task'_rows (ρ : Record κ) (x : Job κ) : (task' ρ x).rows = x.setting := rfl
theorem task'_name (ρ : Record κ) (x : Job κ) : (task' ρ x).name = x.name.map (nameOf ρ) := by cases x <;> rfl

/-- What the steps read of a sane record. It follows from `Sane`. -/
structure Facts (ν : Fin p.procs → κ.Digest) (ρ : Record κ) : Prop where
  listOf_eq : ∀ job M obj key sid, .datum (.list job M obj key) sid ∈ ρ.log → ∃ n, listOf ρ sid = some (job, M, n)
  comOf_eq : ∀ job M obj key sid, .datum (.list job M obj key) sid ∈ ρ.log → comOf ρ sid = job.com
  settingOf_eq : ∀ job M obj key sid, .datum (.list job M obj key) sid ∈ ρ.log → settingOf ρ sid = job.setting
  list_ok : ∀ job M obj key sid, .datum (.list job M obj key) sid ∈ ρ.log →
    job.com.Ok ∧ (task' ρ job).com = job.com ∧ (task' ρ job).Ok ∧ ∀ i, (M i).isSome → i ∈ job.com.members
  members_eq : ∀ job M obj key sid, .datum (.list job M obj key) sid ∈ ρ.log → ∀ i, ((members ρ sid i).isSome ↔ (M i).isSome) ∧
    (i ∉ p.C → ∀ m ∈ M i, ∃ n, members ρ sid i = some n ∧ ∃ y, ρ.procs[n]? = some y ∧ y.hello = m ∧ y.party = i)
  view_eq : ∀ sid c m D h u head rest, .datum (.first sid c m D h u) head ∈ ρ.log →
    view ρ head rest = .dealt D (fun i => (h i).map (header' ρ sid i)) :: rest
  viewAt_eq : ∀ head rest V, Heads ρ head → Chain ρ.log head rest V → viewAt ρ V = view ρ head rest
  /-- A name has one path. -/
  line_eq : ∀ a b, ρ.Held a → ρ.Held b → a.name = b.name → a = b
  lineOf_eq : ∀ a, ρ.Held a → lineOf ρ a.name = some a
  name_eq : ∀ a, ρ.Held a → nameOf ρ a.name = name' ρ a
  name_sid : ∀ a, ρ.Held a → (name' ρ a).sid = sid' ρ a.sid
  name_inj : ∀ a b, ρ.Held a → ρ.Held b → name' ρ a = name' ρ b → a = b
  held_old : ∀ a old c sid V, ρ.Held (.moved a old c sid V) → ρ.Held old
  held_root : ∀ a, ρ.Held a → ρ.Held a.root
  held_line : ∀ x ∈ ρ.procs, ∀ a ∈ x.line, ρ.Held a ∧ x.job.name = some a.name ∧ a.com = x.job.com
  line_job : ∀ x ∈ ρ.procs, ∀ y ∈ ρ.procs, x.job.name = y.job.name → x.line = y.line
  task_com : ∀ x ∈ ρ.procs, (task' ρ x.job).com = x.job.com
  task_name : ∀ x ∈ ρ.procs, (task' ρ x.job).name = x.line.map (name' ρ)
  body_eq : ∀ v d, .datum (.body v) d ∈ ρ.log → body ρ d = v
  gamma_eq : ∀ sid i d a γ, .datum (.dealt sid (num (comOf ρ sid) i) d) a ∈ ρ.log → .read (.challenge a) γ ∈ ρ.log → gamma ρ sid i d = γ
  sid_inj : ∀ sid₁ sid₂ j₁ j₂ M₁ M₂ o₁ o₂ k₁ k₂, .datum (.list j₁ M₁ o₁ k₁) sid₁ ∈ ρ.log → .datum (.list j₂ M₂ o₂ k₂) sid₂ ∈ ρ.log →
    sid' ρ sid₁ = sid' ρ sid₂ → sid₁ = sid₂
  view_inj : ∀ sid c₁ c₂ m₁ m₂ D₁ D₂ g₁ g₂ u₁ u₂ h₁ h₂ r₁ r₂, .datum (.first sid c₁ m₁ D₁ g₁ u₁) h₁ ∈ ρ.log →
    .datum (.first sid c₂ m₂ D₂ g₂ u₂) h₂ ∈ ρ.log → view ρ h₁ r₁ = view ρ h₂ r₂ → h₁ = h₂ ∧ r₁ = r₂
  hello_inj : ∀ (n n' : ℕ) y y', ρ.procs[n]? = some y → ρ.procs[n']? = some y' → y.hello = y'.hello → n = n'
  member_eq : ∀ sid i (n : ℕ) y, ρ.procs[n]? = some y → y.party = i → y.batch.map (·.1) = some sid → ρ.member sid i = some (y, n)
  accepted : ∀ sid i d j v, i ∈ p.C → j ∉ p.C → ρ.Accepted sid i d j v → pointsFor ρ sid i d j = v
  routeG_eq : ∀ a y, Leads ρ a y → routeG ρ a = some y
  routeP_eq : ∀ k sid d u i l y, Pads ρ F Γ H E k sid d u i l y → routeP ρ F Γ H E k sid d u i l = some y
end Gyre.Records.Late

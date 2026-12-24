import Refine.FrazilRobust.Statement.Rules
/-! # The books keep the task, the list beside and the names -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Tasks
open Aeneas Aeneas.Std Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine.keys (Terms)
open Common (Bytes Vec)
variable {g : Group} {μ : Option Bytes} {β : Option (Course × Got)} {m : ℕ} {O N : Office}

/-- No job is open, the task is μ, the list β beside is on it, and at most f holders are named, those of m among them. -/
structure At (g : Group) (μ : Option Bytes) (β : Option (Course × Got)) (m : ℕ) (O : Office) : Prop where
  work : O.work = .none
  task : O.task = μ
  beside : O.beside = β
  on : ∀ x ∈ β, μ = some x.1.mu
  named : m &&& O.named = m ∧ card O.named ≤ g.profile.f.val
/-- The end of a step. -/
def Fine (g : Group) (μ : Option Bytes) (m : ℕ) (y : Office × Said) : Prop := y.1.Tasked ∧ m &&& y.1.named = m ∧ card y.1.named ≤ g.profile.f.val ∧
  ∀ σ n u, y.2 = .signed σ n u → ∃ ν ∈ μ, Fips204.verifyMu Fips204.ml65 Fips204.real Mldsa.used (bytes g.pk.val) ν σ = some true
/-- The lists of a job. -/
def lists : Work → List Course
  | .list c | .lanes c _ | .places c _ | .dispute c _ | .signs c .. | .pair c .. | .trial _ _ _ (.lanes c _) | .trial _ _ _ (.dispute c) => [c]
  | _ => []
theorem tasked_iff : O.Tasked ↔ (∀ x ∈ O.beside, O.task = some x.1.mu) ∧ ∀ c ∈ lists O.work, O.task = some c.mu := by
  show (∀ c ∈ O.beside.toList.map (·.1) ++ lists O.work, _) ↔ _
  cases O.beside <;> simp [or_imp, forall_and]

theorem fold {α σ : Type} {P : σ → Prop} {f : σ → α → σ} {s} {l : List α} (h : P s) (hf : ∀ s a, P s → P (f s a)) : P (l.foldl f s) := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih => exact ih (hf s a h)
/-- What At reads. -/
abbrev seen (O : Office) := (O.work, O.task, O.beside, O.named)

namespace At
theorem of (e : seen N = seen O) (h : At g μ β m O) : At g μ β m N := by
  simp only [seen, Prod.mk.injEq] at e
  obtain ⟨a, b, c, d⟩ := e
  exact ⟨a ▸ h.work, b ▸ h.task, c ▸ h.beside, h.on, d ▸ h.named⟩
variable (h : At g μ β m O)
include h
theorem same (e : seen N = seen O := by rfl) : At g μ β m N := of e h
theorem alone : At g μ none m { O with beside := none } := ⟨h.work, h.task, rfl, nofun, h.named⟩
theorem owe {U kind b} : At g μ β m (O.owe U kind b) := h.same
theorem erase {c} : At g μ β m (O.erase c) := h.same
theorem draw {x} : At g μ β m (O.draw x).1 := h.same
theorem spend {kind x} : At g μ β m (O.spend kind x) := by
  unfold Office.spend
  cases (O.place x).bind _ with
  | none => exact h
  | some b => dsimp only [Option.elim]; split <;> exact h.same
theorem sift {kind} : At g μ β m (O.sift g kind) :=
  fold h.same fun N x k => by split; exacts [k.same, k.spend]
theorem settle {b} : At g μ β m (O.settle g b) := by
  unfold Office.settle
  dsimp only
  split
  · exact h.same
  refine of (O := Office.sift g (Office.sift g (Office.sift g _ 0) 1) 2) rfl (sift (sift (sift ?_)))
  refine ⟨h.work, h.task, h.beside, h.on, ?_, Nat.le_of_not_lt ‹_›⟩
  show m &&& (O.named ||| b.named) = m
  rw [Nat.and_or_distrib_left, h.named.1]
  exact Nat.eq_of_testBit_eq fun i => by simp +contextual
theorem finish {c keep} : At g μ β m (O.finish c keep) :=
  spend (fold h.same fun N x k => by dsimp only; split <;> split; exacts [k.spend.spend, k.spend, k.spend, k])
theorem rest : At g μ β m (O.rest g).1 := by
  unfold Office.rest
  split
  · exact h
  extract_lets x
  exact of (O := x.1) rfl (fold (P := fun x : Office × _ => At g μ β m x.1) h fun _ _ k => k.same)

/-! ## Ends -/
theorem idle {s} (hs : ∀ σ n u, s ≠ .signed σ n u) : Fine g μ m (O, s) :=
  ⟨tasked_iff.2 ⟨h.task ▸ h.beside ▸ h.on, h.work ▸ nofun⟩, h.named.1, h.named.2, fun _ _ _ e => (hs _ _ _ e).elim⟩
theorem send {w U kind bodies} (hw : ∀ c ∈ lists w, μ = some c.mu) : Fine g μ m (O.send w U kind bodies) := by
  unfold Office.send
  extract_lets x
  have k : At g μ β m x.1 := fold (P := fun x : Office × _ => At g μ β m x.1) h fun _ _ k => k.same
  exact ⟨tasked_iff.2 ⟨k.task ▸ k.beside ▸ k.on, k.task ▸ hw⟩, k.named.1, k.named.2, nofun⟩
theorem start {ν S y} (e : O.start g ν S = some y) : At g μ β m y.1 ∧ y.2.1.mu = ν := by
  simp only [Office.start, Option.bind_eq_bind, Option.pure_def] at e
  split at e
  · cases e
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨_, -, _, -, _, -, rfl⟩ := e
  exact ⟨h.same, rfl⟩
theorem list {ν} (e : μ = some ν) : Fine g μ m (O.list g ν) := by
  unfold Office.list
  cases k : List.findSome? .. with
  | none => exact h.idle nofun
  | some x =>
    obtain ⟨a, -, k⟩ := List.exists_of_findSome?_eq_some k
    split at k
    · cases k
    obtain ⟨u, v⟩ := h.start k
    exact u.send (List.forall_mem_singleton.2 (v ▸ e))
theorem next : Fine g μ m (O.next g) := by
  unfold Office.next
  extract_lets N x
  have k : At g μ β m N := ⟨rfl, h.task, h.beside, h.on, h.named⟩
  split
  · exact send k.same nofun
  split
  · exact k.list (k.task ▸ (Option.filter_eq_some_iff.1 ‹_›).1)
  · exact k.rest.idle nofun
theorem dismiss {c b} : Fine g μ m (O.dismiss g c b) := h.erase.settle.next
theorem lose {s last b} : Fine g μ m (O.lose g s last b) := by
  refine next (β := β) (settle ?_)
  split <;> exact h.same
end At
theorem At.signed (h : At g μ none m O) {ν σ} (e : μ = some ν)
    (v : Fips204.verifyMu Fips204.ml65 Fips204.real Mldsa.used (bytes g.pk.val) ν σ = some true) : Fine g μ m (O.signed g σ) :=
  have k := (rest (⟨h.work, rfl, h.beside, nofun, h.named⟩ : At g none none m { O with task := none })).idle (s := .empty) nofun
  ⟨k.1, k.2.1, k.2.2.1, fun _ _ _ u => by cases u; exact ⟨ν, e, v⟩⟩

end Refine.FrazilRobust.Proof.Tasks

import Gyre.Reshare.Proof.Defs
import Gyre.Engine.Proof.GuardRun
import Gyre.Engine.Proof.Run
/-! # Echoes and locks in the programs of all three tasks -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
open Gyre.Engine (Pre Post St runFrom stepRun keygen sign)
variable {p : Setup} {S : Type}

/-- A batch with a check, or a program that locks on its first echo. -/
def Guarded (c : Plan S) : Prop := Pre c false ∨ ∃ k, c = .echo (.lock k) ∧ Post k false
theorem guarded_program [CommRing S] [Algebra Fq S] (Γ : Suite) (H E) (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S) (kind : Kind p) :
    Guarded (program Γ H E n s1 τ kind) := by
  cases kind with
  | keygen c => exact .inl (Engine.pre_programIn (p := p) Γ H E n s1 τ .keygen)
  | sign name w B => exact .inl (Engine.pre_programIn (p := p) Γ H E n s1 τ (.sign ⟨fun _ => none, [], name.key.1, name.key.2⟩ w B))
  | reshare old new =>
    simp only [program]
    split
    · exact .inr ⟨_, rfl, rfl, trivial⟩
    · exact .inl trivial
theorem quick_run (k : Plan S) (e : Event p) (V : View p) :
    (Plan.echo (.lock k)).run (e :: V) = if e = .echoed then runFrom (k, true) V else (.stop, false) := by
  split
  · subst e; rfl
  · rw [Plan.run_cons]
    have : (Plan.echo (.lock k)).after e = (.stop, false) := by cases e <;> first | rfl | contradiction
    rw [this, Plan.stop_run]; rfl
variable {c : Plan S} (hc : Guarded c)
include hc
theorem echo_before {V : View p} (hV : (c.run V).1.front.1 ∈ ({3, 4, 7} : Set ℕ)) :
    ∃ U, U ++ [.echoed] <+: V ∧ (c.run U).2 = (c.run V).2 := by
  rcases hc with hc | ⟨k, rfl, hk⟩
  · exact Engine.echo_before hc hV
  cases V with
  | nil => simp [Plan.run_nil, Plan.front] at hV
  | cons e V =>
    rw [quick_run] at hV ⊢
    split at hV
    · subst e
      obtain ⟨b, hb, h⟩ := St.run (x := (k, true)) (b := false) (by simpa [St] using hk) V
      rcases h (hb.guard hV) with ⟨h, -⟩ | ⟨U, hU, hl⟩
      · cases h
      · exact ⟨.echoed :: U, List.cons_prefix_cons.2 ⟨rfl, hU⟩, by rw [quick_run]; simpa using hl⟩
    · simp [Plan.front] at hV
theorem echo_between {W V : View p} {e : Event p} (hW : (c.run W).1.front.1 ∉ ({2, 3, 4} : Set ℕ)) (h : W ++ [e] <+: V)
    (hV : (c.run V).1.front.1 ∈ ({3, 4, 7} : Set ℕ)) : ∃ U, W ++ [e] <+: U ∧ U ++ [.echoed] <+: V := by
  rcases hc with hc | ⟨k, rfl, hk⟩
  · exact Engine.echo_between hc hW h hV
  obtain ⟨X, rfl⟩ := h
  cases W with
  | nil => simp [Plan.run_nil, Plan.front] at hW
  | cons e₀ W =>
    rw [List.cons_append, List.cons_append, quick_run] at hV
    rw [quick_run] at hW
    split at hV
    · rename_i he
      rw [if_pos he] at hW
      obtain ⟨b, hb, -⟩ := St.run (x := (k, true)) (b := false) (by simpa [St] using hk) W
      obtain ⟨b₁, h₁, hb₁, -⟩ := hb.step e
      have hf : b₁ = false := by
        cases b₁ with
        | false => rfl
        | true => rcases (hb₁ rfl).2 with ⟨-, h⟩ | ⟨-, h⟩ <;> simp_all
      subst hf
      obtain ⟨b₂, h₂, h⟩ := h₁.run X
      rw [Engine.runFrom_append, Engine.runFrom_concat] at hV
      rcases h (h₂.guard hV) with ⟨h, -⟩ | ⟨U, hU, -⟩
      · cases h
      · exact ⟨e₀ :: W ++ [e] ++ U, List.prefix_append _ _, by
          rw [List.append_assoc (e₀ :: W ++ [e])]; exact (List.prefix_append_right_inj _).2 hU⟩
    · simp [Plan.front] at hV
/-- A program locks on the opening of a show, or on its first echo. -/
theorem lock_step {V : View p} {e : Event p} (h₀ : (c.run V).2 = false) (h₁ : (c.run (V ++ [e])).2 = true) :
    ((c.run V).1.front.1 = 3 ∧ Pre c false ∧ ∃ o, e = .shown o) ∨ (V = [] ∧ e = .echoed ∧ c.front.1 = 2) := by
  rcases hc with hc | ⟨k, rfl, hk⟩
  · obtain ⟨a, b⟩ := Engine.lock_step hc h₀ h₁; exact .inl ⟨a, hc, b⟩
  cases V with
  | nil =>
    rw [List.nil_append, quick_run] at h₁
    split at h₁
    · exact .inr ⟨rfl, ‹_›, rfl⟩
    · cases h₁
  | cons e₀ V =>
    rw [List.cons_append, quick_run] at h₁
    rw [quick_run] at h₀
    split at h₁
    · rename_i he; rw [if_pos he, Engine.runFrom_locked _ _ rfl] at h₀; cases h₀
    · cases h₁
theorem no_sum_after {V : View p} (h : (c.run V).2 = true) : (c.run V).1.front.1 ≠ 0 := by
  rcases hc with hc | ⟨k, rfl, hk⟩
  · exact Engine.no_sum_after hc h
  cases V with
  | nil => cases h
  | cons e V =>
    rw [quick_run] at h ⊢
    split
    · obtain ⟨b, hb, -⟩ := St.run (x := (k, true)) (b := false) (by simpa [St] using hk) V
      exact hb.no_sum (Engine.runFrom_locked _ _ rfl)
    · simp [Plan.front]
/-- A tell or a store comes after the lock. -/
theorem locked_of_kind {V : View p} (h : (c.run V).1.front.1 ∈ ({4, 7} : Set ℕ)) : (c.run V).2 = true := by
  rcases hc with hc | ⟨k, rfl, hk⟩
  · obtain ⟨b, hb⟩ := Engine.st_run hc V
    by_contra hl
    simp only [St, hl] at hb
    generalize (c.run V).1 = d at h hb
    cases d <;> first | exact hb.elim | simp [Plan.front] at h
  cases V with
  | nil => simp [Plan.run_nil, Plan.front] at h
  | cons e V =>
    rw [quick_run] at h ⊢
    split at h
    · rename_i he; rw [if_pos he]; exact Engine.runFrom_locked _ _ rfl
    · simp [Plan.front] at h
end Gyre.Reshare

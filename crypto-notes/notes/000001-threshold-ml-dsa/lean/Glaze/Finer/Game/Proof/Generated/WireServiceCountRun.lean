import Glaze.Finer.Game.Proof.Generated.WireServiceCountRules
-- A copy of `Glaze.Game.Proof.Generated.WireServiceCountRun` for cells of 11 bits and more signers.
/-! # One step of a run: its signatures, and its view -/
noncomputable section
namespace Glaze.Game.Generated.WireService
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Views (Starts)
variable {Γ : Setting} {test : Pair → Prop} {binds : Prop}

/-- Marks the signatures among the operations of a run, and among the calls that answer them. -/
def signs : Op₅ Γ → Bool | .sign _ => true | _ => false
def asks : ((Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ → Bool | .inr (.sign _) => true | _ => false
/-- The signatures that a run may still make. -/
def left (r : Option (Run Γ.ρ)) : ℕ := r.elim 0 fun r => 7 - r.trail.length + r.dealt.toNat
/-- The view of the run is empty. -/
def Fresh (r : Option (Run Γ.ρ)) : Prop := ∃ s ∈ r, s.trail = []

theorem op₀ {x : Op₅ Γ} (h : signs x = false) {n} : (op₅ x).Calls signs n := Prog.Calls.call_zero h n
theorem post_owes (t : Trail Γ.ρ) (b : Body Γ.ρ) {n} (h : 7 - t.length + 1 ≤ n) : Owes signs (post t b) n fun y m => left y.2 ≤ m :=
  .after 1 (7 - t.length) (by omega) (Prog.Calls.call_one _) fun _ => .ret (m := 7 - t.length) le_rfl le_rfl
theorem stop_owes {n} : Owes signs (pure (.quiet, none) : Code₅ Γ (Said₅ Γ × Option (Run Γ.ρ))) n fun y m => left y.2 ≤ m :=
  .ret (m := 0) le_rfl (Nat.zero_le _)
theorem expand₀ (t : Trail Γ.ρ) : (expand t).Calls signs 0 := bind₀ (op₀ rfl) fun _ => bind₀ (op₀ rfl) fun _ => trivial
theorem advance_owes (i : Party Γ.ρ) (r : Run Γ.ρ) (es : Entries Γ.ρ) : Owes signs (advance binds i r es) (left (some r)) fun y m => left y.2 ≤ m := by
  have len : (r.trail ++ [es]).length = r.trail.length + 1 := by simp
  have e : left (some r) = 7 - r.trail.length + r.dealt.toNat := rfl
  unfold advance
  refine .free (each₀ fun _ => op₀ rfl) fun ok => .branch (fun _ => stop_owes) fun _ => ?_
  split
  · exact .free (op₀ rfl) fun _ => .ret (m := 7) (by simp only [left, Option.elim, Bool.toNat_true]; omega) (by omega)
  · refine .free (op₀ rfl) fun d => ?_
    cases d
    exacts [stop_owes, post_owes _ _ (by omega)]
  · exact .branch (fun _ => .free (op₀ rfl) fun _ => post_owes _ _ (by omega)) fun _ => stop_owes
  · exact .free (each₀ fun _ => op₀ rfl) fun _ => .branch (fun _ => .free (expand₀ _) fun _ => .free (op₀ rfl) fun _ => post_owes _ _ (by omega))
      fun _ => stop_owes
  · exact post_owes _ _ (by omega)
  · exact .free (op₀ rfl) fun _ => post_owes _ _ (by omega)
  · exact .free (each₀ fun _ => op₀ rfl) fun _ => .branch (fun _ => .free (expand₀ _) fun _ => .free (op₀ rfl) fun _ => .branch
      (fun _ => .after 1 0 (by omega) (Prog.Calls.call_one _) fun _ => .ret (m := 0) (by simp only [left, Option.elim, Bool.toNat_false]; omega) le_rfl)
      fun _ => stop_owes) fun _ => stop_owes
  · exact stop_owes
theorem control_owes (i : Party Γ.ρ) (x : Command (types₅ Γ) ⊕ In₅ Γ) (r : Option (Run Γ.ρ)) :
    Owes signs (control₅ binds i x r) (left r + if Starts x then 8 else 0) fun y m => left y.2 ≤ m := by
  have inner (x y k) : Owes signs ((fun o => (o.elim .quiet .inner, r)) <$> op₅ (.session x y) : Code₅ Γ (Said₅ Γ × _)) (left r + k) fun y m => left y.2 ≤ m :=
    .mapped (op₀ rfl) (Nat.le_add_right _ _) fun _ => le_rfl
  have still (k) : Owes signs (pure (.quiet, r) : Code₅ Γ (Said₅ Γ × _)) (left r + k) fun y m => left y.2 ≤ m := .ret le_rfl (Nat.le_add_right _ _)
  rcases x with (_ | _ | _ | _ | _) | (es | tag | _ | _)
  · exact .free (op₀ rfl) fun _ => post_owes _ _ (by simp [Starts])
  · exact still _
  · exact inner ..
  · exact still _
  · exact still _
  · cases r
    exacts [stop_owes, (advance_owes _ _ _).mono (Nat.le_add_right _ _)]
  · show Owes _ ((r.filter (·.dealt)).elim _ _) _ _
    generalize e : r.filter _ = o
    rcases o with _ | s
    · exact stop_owes
    · obtain ⟨rfl, d⟩ := Option.filter_eq_some_iff.1 e
      exact post_owes _ _ (by simp only [left, Option.elim, d, Bool.toNat_true]; omega)
  · show Owes _ ((r.bind (·.ident)).elim _ _) _ _
    cases r.bind (·.ident)
    · exact stop_owes
    · exact .free (each₀ fun _ => op₀ rfl) fun _ => .branch (fun _ => .free (op₀ rfl) fun _ => .ret (m := 0) le_rfl (Nat.zero_le _)) fun _ => stop_owes
  · exact inner ..

theorem not_fresh : ¬ Fresh (Γ := Γ) none := fun ⟨_, e, _⟩ => nomatch e
theorem fresh_some {s : Run Γ.ρ} : Fresh (some s) ↔ s.trail = [] := ⟨fun ⟨_, e, h⟩ => Option.some.inj e ▸ h, fun h => ⟨s, rfl, h⟩⟩
theorem advance_leaves (i : Party Γ.ρ) (r : Run Γ.ρ) (es : Entries Γ.ρ) : Leaves (fun y => ¬ Fresh y.2) (advance binds i r es) := by
  have h : r.trail ++ [es] ≠ [] := by simp
  have posts (b) : Leaves (fun y => ¬ Fresh y.2) (post (r.trail ++ [es]) b) := Views.seq fun _ f => h (fresh_some.1 f)
  unfold advance
  refine Views.seq fun ok => Views.branch (fun _ => not_fresh) fun _ => ?_
  split
  · exact Views.seq fun _ f => h (fresh_some.1 f)
  · refine Views.seq fun d => ?_
    cases d
    exacts [not_fresh, posts _]
  · exact Views.branch (fun _ => Views.seq fun _ => posts _) fun _ => not_fresh
  · exact Views.seq fun _ => Views.branch (fun _ => Views.seq fun _ => Views.seq fun _ => posts _) fun _ => not_fresh
  · exact posts _
  · exact Views.seq fun _ => posts _
  · exact Views.seq fun _ => Views.branch (fun _ => Views.seq fun _ => Views.seq fun _ => Views.branch
      (fun _ => Views.seq fun _ f => h (fresh_some.1 f)) fun _ => not_fresh) fun _ => not_fresh
  · exact not_fresh
/-- A delivery of messages. -/
def Delivers : Command (types₅ Γ) ⊕ In₅ Γ → Prop | .inr (.next _) => True | _ => False
theorem control_leaves (i : Party Γ.ρ) (x : Command (types₅ Γ) ⊕ In₅ Γ) (r : Option (Run Γ.ρ)) :
    Leaves (fun y => Fresh y.2 → Starts x ∨ Fresh r ∧ ¬ Delivers x) (control₅ binds i x r) := by
  rcases x with (_ | _ | _ | _ | _) | (es | tag | _ | _)
  · exact Views.within (Views.any _) fun _ _ _ => .inl trivial
  · exact fun f => .inr ⟨f, id⟩
  · exact Views.mapped fun _ f => .inr ⟨f, id⟩
  · exact fun f => .inr ⟨f, id⟩
  · exact fun f => .inr ⟨f, id⟩
  · cases r
    exacts [fun f => (not_fresh f).elim, Views.within (advance_leaves _ _ _) fun _ n f => (n f).elim]
  · show Leaves _ ((r.filter (·.dealt)).elim _ _)
    generalize e : r.filter _ = o
    rcases o with _ | s
    · exact fun f => (not_fresh f).elim
    · obtain ⟨rfl, d⟩ := Option.filter_eq_some_iff.1 e
      exact Views.seq fun _ f => .inr ⟨fresh_some.2 (by have := fresh_some.1 f; exact this), id⟩
  · show Leaves _ ((r.bind (·.ident)).elim _ _)
    cases r.bind (·.ident)
    · exact fun f => (not_fresh f).elim
    · exact Views.seq fun _ => Views.branch (fun _ => Views.seq fun _ f => (not_fresh f).elim) fun _ f => (not_fresh f).elim
  · exact Views.mapped fun _ f => .inr ⟨f, id⟩

theorem ora₀ (z : Ora₅ Γ.ρ) {n} : (ora₅ z).Calls asks n := Prog.Calls.call_zero rfl n
theorem ask₀ {x : Ask₅ Γ} (h : asks (.inr x) = false) {n} : (ask₅ x).Calls asks n := Prog.Calls.call_zero h n
theorem operate_calls (i : Party Γ.ρ) (run : ℕ) (x : Op₅ Γ) (s) : (operate₅ test i run x s).Calls asks (signs x).toNat := by
  cases x with
  | ora z => exact (ora₀ z).map
  | sign x => exact (Prog.Calls.call_one _).map
  | check l x => exact (ask₀ rfl).map
  | toss => exact fun _ => (ora₀ _).map
  | deal v =>
    refine .sample_bind fun _ => bind₀ (across₀ ?_) fun _ => trivial
    exact fun (_, _) => .ite (ask₀ rfl) (.pure _ _)
  | digests v =>
    refine bind₀ (across₀ fun _ => .ite (.pure _ _) (ask₀ rfl)) fun _ => .ite (.map (across₀ fun _ => ?_)) (.pure _ _)
    exact elim₀ (.pure _ _) fun _ => ora₀ _
  | commit t salt A =>
    refine bind₀ (across₀ fun _ => ?_) fun _ => bind₀ (across₀ fun _ => ?_) fun _ => bind₀ (each₀ fun _ => ora₀ _) fun _ => .sample_bind fun _ =>
      bind₀ (each₀ fun _ => ?_) fun _ => .sample_bind fun _ => (ora₀ _).map
    · exact elim₀ (.pure _ _) fun _ => ora₀ _
    · exact .ite (.pure _ _) (bind₀ (ora₀ _) fun _ => (ora₀ _).map)
    · exact .ite (ask₀ rfl) (.pure _ _)
  | session x y => exact elim₀ trivial fun _ => (via₀ (fun | .inl _ => Prog.Calls.call_zero rfl _ | .inr _ => ask₀ rfl) _).map
  | _ => trivial

/-! ## The step of the scheme over ideal signatures and channels -/
variable (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₅ Γ) (s : (scheme₅ Γ test binds).State)
theorem step_owes : Owes asks ((scheme₅ Γ test binds).step i run x () s) (left (s.1 run).1 + if Starts x then 8 else 0)
    fun y m => left (y.2.1 run).1 ≤ m ∧ ∀ n ≠ run, y.2.1 n = s.1 n :=
  ((control_owes i x (s.1 run).1).serve (operate_calls i run) _).map fun r m h => ⟨by simpa only [update_self] using h, fun n hn => update_of_ne hn _ _⟩
theorem step_leaves : Leaves (fun y => (Fresh (y.2.1 run).1 → Starts x ∨ Fresh (s.1 run).1 ∧ ¬ Delivers x) ∧ ∀ n ≠ run, y.2.1 n = s.1 n)
    ((scheme₅ Γ test binds).step i run x () s) :=
  Views.map_of (Views.served (control_leaves i x (s.1 run).1) _ _) fun r h => ⟨by simpa only [update_self] using h, fun n hn => update_of_ne hn _ _⟩

end Glaze.Game.Generated.WireService

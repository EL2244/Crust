import Gyre.Async.Proof.Fallback.ActsStep
import Gyre.Async.Proof.Fallback.Veil
import Gyre.Async.Proof.Signing.RelMove
import Gyre.Async.Statement.Game.FallbackView
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Fallback
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {σ σ' σf : State ℕ (V L)}

def imageOf (μ : Both.Move₂ Fq (V L) ℕ) (σ : State ℕ (V L)) : Act ℕ (V L) → Act ℕ (V L)
  | .loc pid b => .loc pid (((σ.running pid).map (μ.act · b)).getD b)
  | .inject pid q (.frame ⟨s, i, a, l, b, .proofEcho st run j pf⟩) =>
      .inject pid q (.frame ⟨s, i, a, l, b, .proofEcho st run j (μ.proof s st j pf)⟩)
  | a => a
theorem resolve_old {τ τ' : Place (V L) → V L} {o} (μ : Both.Move₂ Fq (V L) ℕ) {a : Act ℕ (V L)}
    (h1 : ∀ pid s b ks N, a ≠ .loc pid (.deal (.deal s b ks N))) (h2 : ∀ pid s st v, a ≠ .loc pid (.arith (.mulSend s st v)))
    (h3 : ∀ pid s l y, a ≠ .loc pid (.send s l y))
    (h4 : ∀ pid q s i x l b st run j pf, a ≠ .inject pid q (.frame ⟨s, i, x, l, b, .proofEcho st run j pf⟩)) :
    resolve τ' o (μ.state σ) a = (resolve τ o σ a).map (imageOf μ σ) := by
  have e : imageOf μ σ a = a := by
    unfold imageOf
    split
    · rename_i pid b
      have : ∀ x, μ.act x b = b := fun x => by
        unfold Both.Move₂.act
        split
        · exact (h3 _ _ _ _ rfl).elim
        · exact (h2 _ _ _ _ rfl).elim
        · rfl
      simp only [this]
      cases σ.running pid <;> rfl
    · exact (h4 _ _ _ _ _ _ _ _ _ _ _ rfl).elim
    · rfl
  unfold resolve
  split
  · split
    · exact congrArg some e.symm
    · rfl
  · exact (h1 _ _ _ _ _ rfl).elim
  · exact congrArg some e.symm
  · rfl
  · rfl
  · exact congrArg some e.symm
theorem resolve_state {p : Setup L} {τ τ' : Place (V L) → V L} {ς} (h : keys τ' = keys τ) {μ : Both.Move₂ Fq (V L) ℕ}
    (hn : p.Names μ) (o) (a : Act ℕ (V L)) :
    p.resolve₂ τ' (p.open ς) o (μ.state σ) a = (p.resolve₂ τ ς o σ a).map (imageOf μ σ) := by
  unfold Setup.resolve₂
  split
  · rename_i pid s b _ N
    rw [h, Both.Two.running_state]
    cases hx : σ.running pid with
    | none => rfl
    | some x => simp only [Option.map_some, positionOf_proc, imageOf, hx, Both.Move₂.act, Option.getD_some]
  · rename_i pid s st _
    rw [Both.Two.running_state]
    cases hx : σ.running pid with
    | none => rfl
    | some x =>
      simp only [Option.map_some, positionOf_proc, imageOf, hx, Both.Move₂.act, Option.getD_some]
      congr 4
      refine List.ext_getElem (by simp) fun k h1 _ => ?_
      have e : s.positions[k]'(by simpa using h1) = k + 1 := by simp [Sid.positions, Nat.add_comm]
      have e2 : Both.Move.position x s = positionOf x s := rfl
      simp only [List.getElem_map, List.getElem_mapIdx, e, Setup.open, e2, both_iff hn]
  · rename_i pid s l y
    rw [Both.Two.running_state]
    cases hx : σ.running pid with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.bind_some]
      refine (named_proc hn x pid s l y).trans ?_
      simp only [List.map_findSome?]
      refine congrArg (List.findSome? · x.mem) (funext fun z => ?_)
      cases z <;> simp only [Function.comp, Option.map_none]
      split_ifs
      · simp only [Option.map_some, imageOf, hx, Option.getD_some]
      · rfl
  · simp only [Option.map_some, imageOf, unveil_state hn]
  · rename_i h1 h2 h3 h4
    exact resolve_old μ (fun _ _ _ _ _ e => h1 _ _ _ _ _ e) (fun _ _ _ _ e => h2 _ _ _ _ e) (fun _ _ _ _ e => h3 _ _ _ _ e)
      fun _ _ _ _ _ _ _ _ _ _ _ e => h4 _ _ _ _ _ _ _ _ _ _ _ e
theorem resolve_some {p : Setup L} {τ : Place (V L) → V L} {ς o} {a b : Act ℕ (V L)} (h : p.resolve₂ τ ς o σ a = some b) :
    (∀ pid y, b = .loc pid y → Both.Runs₂ y) ∧ (∀ pid s, b = .loc pid (.join s) → a = b) ∧
      ∀ pid s st, b = .loc pid (.arith (.showPts s st)) → a = b := by
  unfold Setup.resolve₂ at h
  split at h
  · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨fun _ _ e => by cases e; trivial, fun _ _ e => (nomatch e), fun _ _ _ e => nomatch e⟩
  · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨fun _ _ e => by cases e; trivial, fun _ _ e => (nomatch e), fun _ _ _ e => nomatch e⟩
  · obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, -, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    · split at h <;> cases h
      exact ⟨fun _ _ e => by cases e; trivial, fun _ _ e => (nomatch e), fun _ _ _ e => nomatch e⟩
    · cases h
  · cases h
    exact ⟨fun _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ _ e => nomatch e⟩
  · obtain ⟨hr, he⟩ := Base.resolve_some h
    refine ⟨fun pid y e => ?_, fun _ _ e => ?_, fun _ _ _ e => ?_⟩
    · have := hr pid y e
      cases y with
      | out d => cases d <;> trivial
      | _ => trivial
    all_goals
      rcases he with rfl | ⟨_, _, _, _, _, -, rfl⟩
      · rfl
      · cases e

end Gyre.Async.Fallback

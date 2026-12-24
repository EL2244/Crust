import Sylvanite.Proof.Impl.Pw.WebLedger
/-! The store of records does what Spec/Passwords/Web says. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.WebPlay
open Sylvanite.Pw Sylvanite.Pw.Web

variable {η K St SK α β ρ : Type}

def ShelfWf (r : Shelf) : Prop := ∀ a, ∀ x ∈ r.records a, Small x.val

theorem done {x : Result ρ} {Q : ρ → Prop} (a) (e : x = .ok a) (h : Q a) : WP.spec x Q := e ▸ (WP.spec_ok _).2 h

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {I : host.Host η K St SK} (H : HostSpec I) {w : harden.Web K} {v : Harden.Web K}

theorem ev_lookup (a : ∀ q : Call K St SK, η → q.Ans × η) (f l r h) (x : Str) (hr : ShelfWf r) : ∃ y, shelf.get r x = .ok (y, r) ∧
    ev a (lookup (sV x)) (desk f l r) h = some ((failV (·.map bV) y, desk f l r), h) ∧ ∀ z, y = .Ok (some z) → Small z.val := by
  refine ⟨_, rfl, ?_, ?_⟩
  swap
  · obtain ⟨_ | _ | _, _, g, _⟩ := r
    · exact fun z e => hr _ z (core.result.Result.Ok.inj e)
    · exact nofun
    · intro z e
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (core.result.Result.Ok.inj e)
      exact (by decide : 0 < 2 ^ 20)
  obtain ⟨_ | _ | _, _, g, _⟩ := r
  · rfl
  · rfl
  · show some ((Except.ok (Option.map _ (Option.map bV (g (sV x)))), _), _) = some ((Except.ok (Option.map bV (Option.map _ (g (sV x)))), _), _)
    cases g (sV x) <;> rfl

theorem ev_swap (a : ∀ q : Call K St SK, η → q.Ans × η) (f l r h) (x new : Str) (old) (hr : ShelfWf r) (hn : Small new.val) :
    ∃ y r', shelf.swap r x old new = .ok (y, r') ∧
    ev a (swap (sV x) (old.map bV) (sV new)) (desk f l r) h = some ((failV id y, desk f l r'), h) ∧ ShelfWf r' := by
  have u : (fun a => (Function.update r.records (sV x) (some ⟨new⟩) a).map bV) =
      Function.update (fun a => (r.records a).map bV) (sV x) (some (sV new)) := by
    funext a; by_cases e : a = sV x <;> simp [e]; rfl
  by_cases c : r.swap = .fails
  · exact ⟨.Err .Host, r, by simp [shelf, c], by simp [ev, swap, ExceptT.run, desk, c, failV, errV], hr⟩
  by_cases d : (r.records (sV x)).map bV ≠ old.map bV
  · exact ⟨.Err .Conflict, r, by simp [shelf, c, d], by simp [ev, swap, ExceptT.run, desk, c, d, failV, errV], hr⟩
  refine ⟨doneOr (r.swap = .works), { r with records := Function.update r.records (sV x) (some ⟨new⟩), stored := true },
    by simp only [shelf, c, d, if_false], ?_, fun y z e => ?_⟩
  · simp only [ev, swap, ExceptT.run, desk, c, d, if_false, exec_pure, u]
    by_cases e : r.swap = .works <;> simp [e, doneOr, failV, errV]
  · by_cases g : y = sV x
    · subst g; simp only [Function.update_self, Option.mem_def, Option.some.injEq] at e; exact e ▸ hn
    · exact hr y z (by simpa [g] using e)

end Sylvanite.Impl.Pw.WebPlay

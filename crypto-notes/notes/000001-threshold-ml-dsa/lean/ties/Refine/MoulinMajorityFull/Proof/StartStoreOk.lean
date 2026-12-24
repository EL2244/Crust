import Refine.MoulinMajorityFull.Proof.JoinSettleLocal
import Refine.MoulinMajorityFull.Proof.StartStore
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup}

private theorem prog_ask_bind {Q α β : Type} {R : Q → Type} (x : Q) (k : R x → Prog Q R α) (f : α → Prog Q R β) :
    (Prog.ask x k >>= f) = Prog.ask x fun r => k r >>= f := rfl
private theorem prog_ret_bind {Q α β : Type} {R : Q → Type} (a : α) (f : α → Prog Q R β) : (Prog.ret a >>= f) = f a := rfl
private theorem prog_ite_bind {Q α β : Type} {R : Q → Type} (p : Prop) [Decidable p] (a b : Prog Q R α) (f : α → Prog Q R β) :
    ((if p then a else b) >>= f) = if p then a >>= f else b >>= f := by split <;> rfl

theorem store_next (X : Tables) (d : Duty G) (key : KeyInfo) (share : Vals) (H : Here G) (l : Line) :
    next X (Run.prog (store d key share) H) l = (let s := storedAt X d key share H
      match l.lacks (fix 64 s.rh) with
      | (some (.lacks b), l₁) => if b then (match l₁.create (fix 64 s.rh) s.keyShare with
        | (some (.create c), l₂) => if c then .done (.ok ((), { H with report := s.report })) l₂ else .done (.error .disk) l₂
        | (_, l₂) => .stop l₂) else .done (.error .disk) l₁
      | (_, l₁) => .stop l₁) := by
  simp only [Run.prog, store, storedAt, hashAt, lift, need, query, StateT.run_bind, StateT.run_get, StateT.run_lift,
    StateT.run_set, ExceptT.run_bind, ExceptT.lift, ExceptT.run_mk, Tables.hashOf, ExceptT.run_pure, map_eq_pure_bind,
    prog_ask_bind, prog_ret_bind, pure_bind, apply_ite ExceptT.run, ExceptT.run_throw, prog_ite_bind]
  simp only [next, Tables.call]
  rcases l.lacks (fix 64 (List.ofFn (X.fn (Fun.hash (encode [label "cohort", d.committee]))))) with ⟨_ | (_ | _ | b | _ | _ | _), l₁⟩
  all_goals try rfl
  cases b
  · rfl
  · simp only [if_true, next]
    rcases l₁.create _ _ with ⟨_ | (_ | _ | _ | c | _ | _), l₂⟩
    all_goals try rfl
    cases c <;> rfl

theorem store_ok (X : Tables) (d : Duty G) : StoreOk X d := by
  intro key sh H l hp hs
  rw [store_next]
  dsimp only
  generalize fix 64 (storedAt X d key sh H).rh = a
  generalize storedAt X d key sh H = s
  obtain ⟨past, host, made, out, left, stopped⟩ := l
  simp only at hp hs
  subst hp hs
  cases host with
  | none => right; right; exact ⟨_, rfl⟩
  | some h =>
    simp only [Line.lacks, Line.onHost, Bool.false_eq_true, if_false]
    cases hl : h.lacks a
    · simp only [Bool.false_eq_true, if_false]
      exact Or.inr (Or.inl ⟨_, rfl⟩)
    · simp only [if_true, Line.create, Line.onHost, Bool.false_eq_true, if_false]
      cases hc : (h.create a s.keyShare).1
      · simp only [Bool.false_eq_true, if_false]
        exact Or.inr (Or.inl ⟨_, rfl⟩)
      · simp only [if_true]
        refine Or.inl ⟨s.report, _, rfl, rfl, rfl, ?_⟩
        simp only [HostKeeps, Option.map_some]
        unfold Host.create at hc ⊢
        split_ifs <;> rfl
end Refine.MoulinMajorityFull

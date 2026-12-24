import Gyre.Async.Witness.Control.OutBase
import Gyre.Async.Witness.Control.OutLeak

namespace Gyre.Async

namespace Leak

open Gyre.Async.Wit Gyre.Async.Fallback

def giveAt (σ : St) (i j : ℕ) : Share Z :=
  (σ.net.findSome? fun y => match y.x.2 with
    | .give s j' v => if y.x.1 = 3 ∧ y.p = i - 1 ∧ s = late ∧ j' = j then some v else none
    | _ => none).getD []

def decodedAt (σ : St) (j : ℕ) : Share Z := List.zipWith (fun u v => u + u - v) (giveAt σ 1 j) (giveAt σ 2 j)

def givenAway (σ : St) : Bool :=
  joinedB σ late && ([1, 2, 3].all fun j => gaveB σ 3 late j) && fixesPass σ fun _ => false

def readsGives (σ : St) : Bool :=
  onDeal σ fun D => ([1, 2, 3].all fun j => decide (decodedAt σ j = trueShare D j)) &&
    decide (keyFrom (decodedAt σ) = trueVal D 0)

theorem give_run : playK ctx (Faults.only .giveAnyParty) acked State.init
    (fun σ => noLuckIn ctx σ && (givenAway σ && readsGives σ)) = true := by
  decide +kernel

end Leak

namespace Wit

open Gyre.Async.Leak Gyre.Async.Fallback

theorem shares_need_receiver : ctx.Fails (Faults.only .giveAnyParty) (ctx.SharesCounted Faults.none) ∧
    ctx.Fails (Faults.only .giveAnyParty) (ctx.SharesTotal Faults.none) ∧
    ctx.Fails (Faults.only .giveAnyParty) (ctx.KeyHidden Faults.none) := by
  have key : ∀ σ, (givenAway σ && readsGives σ) = true → ¬ ctx.SharesCounted Faults.none σ ∧
      ¬ ctx.SharesTotal Faults.none σ ∧ ¬ ctx.KeyHidden Faults.none σ := fun σ k => by
    simp only [givenAway, Bool.and_eq_true, List.all_eq_true] at k
    have hJ := joinedB_sound k.1.1.1
    have hk : ∀ j ∈ [1, 2, 3], ctx.Knows Faults.none σ (.share late j) := fun j hj =>
      (gaveB_sound (k.1.1.2 j hj)).elim fun _ hv => .shareGiven hv rfl
    refine ⟨fun hS => ?_, not_of_shares hJ hk⟩
    obtain ⟨acks, hf, -⟩ := hS late 1 hJ (by decide) (by decide) (hk 1 (by simp))
    cases fixesPass_sound k.1.2 hf
  exact ⟨fails_of_run good preFree give_run fun σ k => (key σ k).1,
    fails_of_run good preFree give_run fun σ k => (key σ k).2.1,
    fails_of_run good preFree give_run fun σ k => (key σ k).2.2⟩

end Wit

end Gyre.Async

import Gyre.Async.Proof.Model.OutputOpen
import Gyre.Async.Proof.Model.OutputRead
import Gyre.Async.Witness.Control.OutBase
import Gyre.Async.Witness.Control.OutLeak

namespace Gyre.Async

namespace Leak

open Gyre.Async.Wit Gyre.Async.Fallback

def kingsSent : List (St → List Ac) :=
  acked ++ deciding (fun _ => late) .fix (fun σ => .fix late (acksOf σ late)) ++ (opening (fun _ => late) .coms).take 2

def fromKing (σ : St) (k : ℕ) : List Z :=
  (σ.net.findSome? fun y => match y.x.2 with
    | .frame ⟨s, src, _, _, _, .fromKing .coms _ xs⟩ => if y.x.1 = 3 ∧ s = late ∧ src = k then some xs else none
    | _ => none).getD []

def pastComs (σ : St) : List Z :=
  (List.zipWith (fun y1 y2 => [2 * y1 - y2, y2 - y1]) (fromKing σ 1) (fromKing σ 2)).flatten.drop 24

def openedAt (σ : St) (j : ℕ) : Share Z := pairsAt (pastComs σ) (6 * j) 3

def longComs (σ : St) : Bool :=
  (σ.net.any fun y => match y.x.2 with
    | .frame ⟨s, _, _, _, _, .toKing .coms xs⟩ => decide (s = late ∧ xs.length ≠ 15)
    | _ => false) && fixesPass σ fun acks => decide (unacked late acks = [4])

theorem offForm_of_long {σ : St} (h : longComs σ = true) : ctx.OffForm Faults.none σ late := by
  simp only [longComs, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨pid, p, q, m⟩, hy, h1⟩, h2⟩ := h
  split at h1
  case h_2 => cases h1
  rename_i s a b d e xs hm
  cases hm
  obtain ⟨rfl, hl⟩ := of_decide_eq_true h1
  refine Or.inl ⟨q, _, ⟨_, hy, rfl⟩, rfl, fun k => hl ?_⟩
  obtain ⟨⟨pub, hP, -, e⟩, -⟩ := k
  obtain ⟨acks, ha, hf⟩ := Output.presc_fix hP rfl
  have hu : unacked late acks = [4] := of_decide_eq_true (fixesPass_sound h2 hf)
  dsimp only at e
  rw [e, (ctx.reshare_opens late pub _).1, ha, Option.getD_some, hu]
  simp only [kingVec, colsOf, List.length_map, List.length_range, List.length_append, List.length_flatMap,
    Output.flat_length, Ctx.giveVals, Output.newShare_length]
  decide

theorem fails_of_long {F : Faults} {t : St → Bool} (h : playK ctx F kingsSent State.init
      (fun σ => noLuckIn ctx σ && ((joinedB σ late && longComs σ) && t σ)) = true) :
    ctx.Fails F (ctx.SharesCounted Faults.none) ∧ ctx.Fails F (ctx.KeyHidden Faults.none) := by
  have key : ∀ σ, ((joinedB σ late && longComs σ) && t σ) = true →
      ¬ ctx.SharesCounted Faults.none σ ∧ ¬ ctx.KeyHidden Faults.none σ := fun σ k => by
    rw [Bool.and_eq_true, Bool.and_eq_true] at k
    have hJ := joinedB_sound k.1.1
    have hp : ctx.Knows Faults.none σ (.pairs late) :=
      .pairsOfPts (ls := [1, 2]) (by decide) (by decide) fun _ _ => .sptOff (offForm_of_long k.1.2)
    refine ⟨fun hS => ?_, fun hK => (hK late rfl hJ).1 (.valOfPairs hJ hp)⟩
    obtain ⟨acks, hf, h1, -⟩ := hS late 1 hJ (by decide) (by decide) (.shareOfPairs hp)
    have h2 := k.1.2
    simp only [longComs, Bool.and_eq_true] at h2
    rw [of_decide_eq_true (fixesPass_sound h2.2 hf)] at h1
    simp at h1
  exact ⟨fails_of_run good preFree h fun σ k => (key σ k).1, fails_of_run good preFree h fun σ k => (key σ k).2⟩

def readsShares (σ : St) : Bool :=
  onDeal σ fun D => ([1, 2, 3].all fun j => decide (openedAt σ j = trueShare D j)) &&
    decide (keyFrom (openedAt σ) = trueVal D 0)

def readsBlank (σ : St) : Bool :=
  onDeal σ fun D => [0, 1, 2].all fun k => decide ((pastComs σ)[6 + k]? = some (trueVal D k))

theorem acked_run : playK ctx (Faults.only .revealAcked) kingsSent State.init
    (fun σ => noLuckIn ctx σ && ((joinedB σ late && longComs σ) && readsShares σ)) = true := by
  decide +kernel

theorem blank_run : playK ctx (Faults.only .keygenOpensKey) kingsSent State.init
    (fun σ => noLuckIn ctx σ && ((joinedB σ late && longComs σ) && readsBlank σ)) = true := by
  decide +kernel

end Leak

namespace Wit

theorem shares_need_unacked : ctx.Fails (Faults.only .revealAcked) (ctx.SharesCounted Faults.none) ∧
    ctx.Fails (Faults.only .revealAcked) (ctx.KeyHidden Faults.none) :=
  Leak.fails_of_long Leak.acked_run

theorem key_needs_blank : ctx.Fails (Faults.only .keygenOpensKey) (ctx.SharesCounted Faults.none) ∧
    ctx.Fails (Faults.only .keygenOpensKey) (ctx.KeyHidden Faults.none) :=
  Leak.fails_of_long Leak.blank_run

end Wit

end Gyre.Async

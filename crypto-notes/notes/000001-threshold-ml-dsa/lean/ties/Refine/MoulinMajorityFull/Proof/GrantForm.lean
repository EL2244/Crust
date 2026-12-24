import Refine.MoulinMajorityFull.Proof.KeyShareMath
import Refine.MoulinMajorityFull.Proof.PartyAdmit
import Refine.MoulinMajorityFull.Proof.PartyWords
/-! # The approvals of resharings on plain data

reshare and join model the two calls of resharing/approval.rs that add approvals. The approvals of Signer make them
after their own tests. -/
open Common Refine.MoulinMajorityFull.Words Rust Shared.Gauss MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
open Refine.MoulinMajorityFull.Words (top keyBytes)

/-- The runs left for the pair p of a name and a committee's hash, or 0 if it has no approval. -/
def runsAt {β : Type} (f : Common.Dig × Common.Dig → Option (β × ℕ)) (p : Common.Dig × Common.Dig) : ℕ := (f p).elim 0 (·.2)
/-- The approvals after a new one for the pair p. Its runs add to those left, up to 2^64 - 1, and its values replace the
earlier ones. -/
def added {β : Type} (f : Common.Dig × Common.Dig → Option (β × ℕ)) (p : Common.Dig × Common.Dig) (v : β) (runs : ℕ) : Common.Dig × Common.Dig → Option (β × ℕ) :=
  Function.update f p (some (v, min MoulinMajorityFull.Words.top (runsAt f p + runs)))
/-- The approval j stands on an old committee with the hash of old, and on a key with the hash of the key in y. -/
def JoinQ.Same (X : Tables) (j : JoinQ) (old : Bytes) (y : Report) : Prop := committeeHash X j.old = committeeHash X old ∧
  ∃ z : Report, keyBytes z = j.key ∧ X.keyHash z.rho z.t = X.keyHash y.rho y.t
namespace ApprovalsQ
variable (X : Tables) (a : ApprovalsQ)
/-- Approvals::reshare, at an old party. It gives none if the new committee does not read or the count of runs is 0. -/
def reshare (named : Common.Dig) (new : Bytes) (runs : ℕ) : Option ApprovalsQ :=
  if CommitteeFits new ∧ runs ≠ 0 then some { a with old := added a.old (named, fix 64 (committeeHash X new)) new runs } else none
/-- Approvals::join, at a new party. Both committees must read and have one title, the count of runs must be above 0, and
the report must read on the old committee. It also gives none if an earlier approval for the pair has runs left and
stands on another old committee or key. -/
def join (report old new : Bytes) (runs : ℕ) : Option ApprovalsQ :=
  if CommitteeFits old ∧ CommitteeFits new ∧ runs ≠ 0 ∧ MoulinMajority.Approvals.titleOf old = MoulinMajority.Approvals.titleOf new then
    (reportOn X old report).bind fun y => let p := (fix 64 y.«name», fix 64 (committeeHash X new))
      if ∀ e ∈ a.new p, e.2 = 0 ∨ e.1.Same X old y then some { a with new := added a.new p ⟨old, new, keyBytes y⟩ runs } else none
  else none
end ApprovalsQ

theorem keyBytes_inj {rho rho' : Key} {T T' : Vec 6 Fq} (e : List.ofFn rho ++ packT T = List.ofFn rho' ++ packT T') :
    rho = rho' ∧ T = T' :=
  let h := List.append_inj e (by simp)
  ⟨List.ofFn_injective h.1, packT_inj h.2⟩
theorem keyOf_eq (rho : Key) (T : Vec 6 Fq) : keyOf (List.ofFn rho ++ packT T) = some (rho, T) := by
  have h : ∃ x : Key × Vec 6 Fq, List.ofFn x.1 ++ packT x.2 = List.ofFn rho ++ packT T := ⟨(rho, T), rfl⟩
  rw [keyOf, dif_pos h]
  exact congrArg some (Prod.ext (keyBytes_inj h.choose_spec).1 (keyBytes_inj h.choose_spec).2)

namespace Words
variable {X : Tables} {B W : Type} {q : SignerQ B W} {d new old rep : Bytes} {x : Report} {runs : ℕ}
def after (q : SignerQ B W) (o : Option ApprovalsQ) : Aeneas.Std.Result (Shown × SignerQ B W) :=
  .ok (.word o.isSome, { q with party := { q.party with approvals := o.getD q.party.approvals } })
theorem resharing_reshare (h : fromStored X d = some (old, x, rep)) (takes : committeeTakes X new) (le : runs ≤ top)
    (held : holds X q rep) (may : mayReshare old new) :
    resharing X q d new runs = after q (q.party.approvals.reshare X (fix 64 x.«name») new runs) := by
  rw [resharing, h]
  dsimp only
  rw [if_neg (not_not.2 ⟨takes, le⟩), if_neg (not_not.2 held), if_neg (not_not.2 may), ApprovalsQ.reshare]
  by_cases z : runs = 0
  · rw [if_pos z, if_neg fun c => c.2 z]; rfl
  · rw [if_neg z, if_pos ⟨takes.1, z⟩, after, added, runsAt]
    cases q.party.approvals.old (fix 64 x.«name», fix 64 (committeeHash X new)) <;> rfl
theorem joining_join (h : fromStored X d = some (old, x, rep)) (takes : committeeTakes X new) (le : runs ≤ top)
    (may : mayReshare old new) (lacks : q.party.host.lacks (fix 64 (committeeHash X new))) :
    joining X q d new runs = after q (q.party.approvals.join X rep old new runs) := by
  have fits : CommitteeFits old := by
    unfold fromStored at h
    split at h
    · split_ifs at h with c
      split at h
      · split_ifs at h
        cases h
        exact c.1
      · cases h
    · cases h
  rw [joining, h]
  dsimp only
  rw [if_neg (not_not.2 ⟨takes, le⟩), if_neg (not_not.2 may), ApprovalsQ.join]
  by_cases z : runs = 0
  · rw [if_pos z, if_neg fun c => c.2.2.1 z]; rfl
  rw [if_neg z, if_neg (not_not.2 lacks), if_pos ⟨fits, takes.1, z, may.2.2.1⟩]
  rcases reportOn X old rep with _ | y
  · rfl
  simp only [Option.bind_some, added, runsAt]
  rcases q.party.approvals.new (fix 64 y.«name», fix 64 (committeeHash X new)) with _ | ⟨j, n⟩
  · rw [if_pos (by simp), Option.elim_none, Nat.zero_add, min_eq_right le]; rfl
  · by_cases c : n = 0 ∨ j.Same X old y
    · rw [if_pos (by simpa using c)]; exact if_neg (not_not.2 c)
    · rw [if_neg (by simpa using c)]; exact if_pos c
end Words
end Refine.MoulinMajorityFull

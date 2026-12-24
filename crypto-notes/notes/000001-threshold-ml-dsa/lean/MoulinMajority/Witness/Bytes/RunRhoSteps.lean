import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
import MoulinMajority.Witness.Bytes.Spec
import MoulinMajority.Witness.OnBytes.RunBytesKey
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open MoulinMajority.ByteMove.Run (Sit kit keyTask dgOf ridOf commonOf privateOf at' heard listOf)
open MoulinMajority.ByteMove.Run.OnBytes (Script tK)
open MoulinMajority.Witness (servedLog)
variable {α β : Type}
theorem fly_step {g : Oracles} {p : PostCommit ByteMove.Run.Tri β} {A : List Ask} {q : PostCommit ByteMove.Run.Tri β}
    (sv : servedLog g p = (A, q)) {m : Outgoing ByteMove.Run.Tri OutputShares} {k : Broadcast ByteMove.Run.Tri → (Sit → Vals) → PostCommit ByteMove.Run.Tri β}
    (hp : p = .send m k) : A = [] ∧ q = .send m k := by
  subst hp; exact ⟨(Prod.mk.inj sv).1.symm, (Prod.mk.inj sv).2.symm⟩
theorem served_fly {g : Oracles} {p : PostCommit ByteMove.Run.Tri β} {A : List Ask} {q : PostCommit ByteMove.Run.Tri β}
    (sv : servedLog g p = (A, q)) {B : List Ask} {m : Outgoing ByteMove.Run.Tri OutputShares}
    {k : Broadcast ByteMove.Run.Tri → (Sit → Vals) → PostCommit ByteMove.Run.Tri β}
    (hp : servedLog g p = (B, .send m k)) : A = B ∧ q = .send m k := by
  rw [hp] at sv; exact ⟨(Prod.mk.inj sv).1.symm, (Prod.mk.inj sv).2.symm⟩
theorem fail_not_fly {g : Oracles} {p : PostCommit ByteMove.Run.Tri β} {A : List Ask} {q : PostCommit ByteMove.Run.Tri β}
    (sv : servedLog g p = (A, q)) (hp : p = .fail) (hq : ∃ m k, q = .send m k) : False := by
  subst hp
  obtain ⟨m, k, e⟩ := hq
  have := (Prod.mk.inj sv).2
  rw [e] at this; cases this
theorem fd_bind (a : α) (f : α → PostCommit ByteMove.Run.Tri β) : (PartySteps.done a).bind f = f a := rfl
theorem ff_bind (f : α → PostCommit ByteMove.Run.Tri β) : (PartySteps.fail : PostCommit ByteMove.Run.Tri α).bind f = .fail := rfl
theorem ff_bind' (f : α → PostCommit ByteMove.Run.Tri β) : ((PartySteps.fail : PostCommit ByteMove.Run.Tri α) >>= f) = .fail := rfl
theorem fd_bind' (a : α) (f : α → PostCommit ByteMove.Run.Tri β) : ((PartySteps.done a : PostCommit ByteMove.Run.Tri α) >>= f) = f a := rfl
theorem fp_bind' (a : α) (f : α → PostCommit ByteMove.Run.Tri β) : ((pure a : PostCommit ByteMove.Run.Tri α) >>= f) = f a := rfl
theorem fp_bind (a : α) (f : α → PostCommit ByteMove.Run.Tri β) : (pure a : PostCommit ByteMove.Run.Tri α).bind f = f a := rfl
theorem kl_script_key (S : Script) (ok : S.Ok) (j : Sit) : ∃ c₁ c₃,
    fit ByteMove.Run.Tri.point tK.parties tK.f (S.got 24).list = some c₁ ∧
    fit ByteMove.Run.Tri.point tK.parties tK.f (S.got 26).list = some c₃ ∧
    S.key.rho = rhoOf (fun l => (c₁ 0 l).1) ∧
    S.key.t = Moulin.Proof.reduced (fun c => ((cut (1536, 0) fun k => c₃ (k % (tK.f + 1)) (k / (tK.f + 1))) c).1) := by
  have sv := ok.enter j
  obtain ⟨a0, q0⟩ := fly_step sv rfl
  obtain ⟨-, sv0⟩ := ok.late 0 (by decide) j _ _ q0
  obtain ⟨a1, q1⟩ := fly_step sv0 rfl
  obtain ⟨-, sv1⟩ := ok.late 1 (by decide) j _ _ q1
  clear sv sv0 q0 a0
  simp only [fitted, fd_bind, Function.comp, Bool.false_eq_true, if_false, Nat.reduceAdd] at sv1
  have fl (n : ℕ) (hn : n ≤ 4) : ∃ m k, S.q n j = .send m k := by obtain ⟨m, k, e, -⟩ := ok.flies n hn j; exact ⟨m, k, e⟩
  cases hfit : fit ByteMove.Run.Tri.point tK.parties tK.f (S.got 24).list with
  | none =>
    simp only [hfit, Option.elim, ff_bind'] at sv1
    exact (fail_not_fly sv1 rfl (fl 2 (by decide))).elim
  | some c₁ =>
  simp only [hfit, Option.elim] at sv1
  obtain ⟨-, q2⟩ := served_fly sv1 rfl
  obtain ⟨-, sv2⟩ := ok.late 2 (by decide) j _ _ q2
  clear sv1 q1 a1 q2
  simp only [fitted, fd_bind, if_true, Nat.reduceAdd] at sv2
  cases hown : fit ByteMove.Run.Tri.point tK.parties tK.f ((S.mine 25 j).received false) with
  | none =>
    simp only [hown, Option.elim, ff_bind', ff_bind] at sv2
    exact (fail_not_fly sv2 rfl (fl 3 (by decide))).elim
  | some own =>
  simp only [hown, Option.elim, fd_bind] at sv2
  obtain ⟨-, q3⟩ := served_fly sv2 rfl
  obtain ⟨-, sv3⟩ := ok.late 3 (by decide) j _ _ q3
  clear sv2 q3
  simp only [fitted, fd_bind, Bool.false_eq_true, if_false, Nat.reduceAdd] at sv3
  simp only [Function.comp] at sv3
  simp only [fd_bind] at sv3
  cases hc3 : fit ByteMove.Run.Tri.point tK.parties tK.f (S.got 26).list with
  | none =>
    simp only [hc3, ff_bind', ff_bind] at sv3
    exact (fail_not_fly sv3 rfl (fl 4 le_rfl)).elim
  | some c₃ =>
  simp only [hc3, fd_bind', fp_bind'] at sv3
  simp only [fp_bind] at sv3
  unfold require at sv3
  split_ifs at sv3 with r1 r2
  · obtain ⟨a4, -⟩ := served_fly sv3 rfl
    obtain ⟨sh, hs, -⟩ := (ok.stores j).2
    rw [a4] at hs
    simp only [ByteMove.Run.stores, List.filterMap_cons] at hs
    obtain ⟨h1, -⟩ := List.cons.inj hs
    obtain ⟨hk, -⟩ := Prod.mk.inj h1
    refine ⟨c₁, c₃, rfl, rfl, ?_, ?_⟩
    · rw [← hk]
    · rw [← hk]
  all_goals exact (fail_not_fly sv3 rfl (fl 4 le_rfl)).elim
end MoulinMajority.OnBytes.Witness

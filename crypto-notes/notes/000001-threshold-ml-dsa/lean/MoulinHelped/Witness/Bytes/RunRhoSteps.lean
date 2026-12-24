import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.Simulation.ShapeDigest
import MoulinHelped.Witness.Bytes.Spec
import MoulinHelped.Witness.OnBytes.RunBytesKey
open MoulinMajority
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open MoulinHelped.ByteMove.Run (Sit kit keyTask dgOf ridOf commonOf privateOf at' heard listOf)
open MoulinHelped.ByteMove.Run.OnBytes (Script tK)
open MoulinHelped.Witness (servedLog)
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
  have fl (n : ℕ) (hn : n ≤ 8) : ∃ m k, S.q n j = .send m k := by obtain ⟨m, k, e, -⟩ := ok.flies n hn j; exact ⟨m, k, e⟩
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
  simp only [hown, Option.elim] at sv2
  obtain ⟨-, q3⟩ := served_fly sv2 rfl
  obtain ⟨-, sv3⟩ := ok.late 3 (by decide) j _ _ q3
  clear sv2 q3
  simp only [fd_bind, Bool.false_eq_true, if_false, Nat.reduceAdd] at sv3
  simp only [Function.comp] at sv3
  simp only [fd_bind] at sv3
  cases hc3 : fit ByteMove.Run.Tri.point tK.parties tK.f (S.got 26).list with
  | none =>
    simp only [hc3, ff_bind', ff_bind] at sv3
    exact (fail_not_fly sv3 rfl (fl 4 (by decide))).elim
  | some c₃ =>
  simp only [hc3, fd_bind'] at sv3
  simp only [fp_bind] at sv3
  unfold require at sv3
  split_ifs at sv3 with r1 r2
  · obtain ⟨-, q4⟩ := served_fly sv3 rfl
    obtain ⟨-, sv4⟩ := ok.late 4 (by decide) j _ _ q4
    clear sv3 q4
    beta_reduce at sv4
    simp only [fitted, fd_bind, Function.comp, Bool.false_eq_true, if_false, Nat.reduceAdd] at sv4
    cases h4 : fit ByteMove.Run.Tri.point tK.testers (tK.degree true) (S.got 27).list with
    | none =>
      simp only [h4, Option.elim, ff_bind', ff_bind] at sv4
      exact (fail_not_fly sv4 rfl (fl 5 (by decide))).elim
    | some c4 =>
    simp only [h4, Option.elim] at sv4
    obtain ⟨-, q5⟩ := served_fly sv4 rfl
    obtain ⟨-, sv5⟩ := ok.late 5 (by decide) j _ _ q5
    clear sv4 q5
    beta_reduce at sv5
    simp only [fd_bind, Function.comp, Bool.false_eq_true, if_false, Nat.reduceAdd] at sv5
    cases h5 : fit ByteMove.Run.Tri.point tK.testers (tK.degree true) (S.got 28).list with
    | none =>
      simp only [h5, ff_bind', ff_bind] at sv5
      exact (fail_not_fly sv5 rfl (fl 6 (by decide))).elim
    | some c5 =>
    simp only [h5] at sv5
    obtain ⟨-, q6⟩ := served_fly sv5 rfl
    obtain ⟨-, sv6⟩ := ok.late 6 (by decide) j _ _ q6
    clear sv5 q6
    beta_reduce at sv6
    simp only [fd_bind, Function.comp, Bool.false_eq_true, if_false, Nat.reduceAdd] at sv6
    cases h6 : fit ByteMove.Run.Tri.point tK.testers (tK.degree true) (S.got 29).list with
    | none =>
      simp only [h6, ff_bind', ff_bind] at sv6
      exact (fail_not_fly sv6 rfl (fl 7 (by decide))).elim
    | some c6 =>
    simp only [h6] at sv6
    obtain ⟨-, q7⟩ := served_fly sv6 rfl
    obtain ⟨-, sv7⟩ := ok.late 7 (by decide) j _ _ q7
    clear sv6 q7
    beta_reduce at sv7
    simp only [fd_bind, Function.comp, Bool.false_eq_true, if_false, Nat.reduceAdd] at sv7
    cases h7 : fit ByteMove.Run.Tri.point tK.testers (tK.degree true) (S.got 30).list with
    | none =>
      simp only [h7, ff_bind', ff_bind] at sv7
      exact (fail_not_fly sv7 rfl (fl 8 (by decide))).elim
    | some c7 =>
    simp only [h7] at sv7
    simp only [fd_bind', fp_bind] at sv7
    unfold require at sv7
    split_ifs at sv7 with r7
    · obtain ⟨a8, -⟩ := served_fly sv7 rfl
      obtain ⟨sh, hs, -⟩ := (ok.stores j).2
      rw [a8] at hs
      simp only [ByteMove.Run.stores, List.filterMap_cons] at hs
      obtain ⟨h1, -⟩ := List.cons.inj hs
      obtain ⟨hk, -⟩ := Prod.mk.inj h1
      refine ⟨c₁, c₃, rfl, rfl, ?_, ?_⟩
      · rw [← hk]
      · rw [← hk]
    · exact (fail_not_fly sv7 rfl (fl 8 le_rfl)).elim
  all_goals exact (fail_not_fly sv3 rfl (fl 4 (by decide))).elim

end MoulinHelped.OnBytes.Witness

import Freshet.Proof.Views.NotarizeT
import Common.Tools.Calls
/-! # Two locks: the reduction's calls of H

The reduction to the core calls `H` through the core once for each call of `H` by the adversary and four times for each
vote (`toCore_calls`): the game's finalize vote computes `μ` and the challenge (four calls of `H`), and the reduction's
tail after a notarize vote that fills a digest of another key does the same. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function

variable {St : Setting}

/-- A call of `H` through the core. -/
def isCoreHash : Call St → Bool | .core m => Core.Move.isHash m | _ => false
/-- A call of `H` among the game's calls. -/
def isPointH : Point St → Bool | .h _ => true | .g _ => false

section Count
variable {Q β γ : Type} {R : Q → Type} {o : Q → Bool}
theorem zbind {p : Prog Q R β} {f : β → Prog Q R γ} {m : ℕ} (hp : p.Calls o 0) (hf : ∀ x, (f x).Calls o m) :
    (p >>= f).Calls o m := by simpa using Prog.Calls.bind hp hf
theorem tbind {p : Prog Q R β} {f : β → Prog Q R γ} {m : ℕ} (hp : p.Calls o 2) (hf : ∀ x, (f x).Calls o m) :
    (p >>= f).Calls o (m + 2) := by simpa [add_comm] using Prog.Calls.bind hp hf
theorem zeach {n : ℕ} {f : Fin n → Prog Q R β} (hf : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := by
  simpa using Prog.Calls.each hf
end Count

theorem coreH_calls (x : Bytes) : (coreH (St := St) x).Calls isCoreHash 1 := Prog.Calls.call_one _
theorem digest_coreH (pk : PK) (m : Bytes) : (digest (coreH (St := St)) pk m).Calls isCoreHash 2 := by
  simpa using Prog.Calls.digest coreH_calls pk m
theorem challengeOf_coreH (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    (challengeOf (coreH (St := St)) mu w1).Calls isCoreHash 2 := by
  simpa using Prog.Calls.challengeOf coreH_calls mu w1
theorem hashH_calls (x : Bytes) : (hashH (St := St) x).Calls isPointH 1 := Prog.Calls.call_one _
theorem digest_hashH (pk : PK) (m : Bytes) : (digest (hashH (St := St)) pk m).Calls isPointH 2 := by
  simpa using Prog.Calls.digest hashH_calls pk m
theorem challengeOf_hashH (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    (challengeOf (hashH (St := St)) mu w1).Calls isPointH 2 := by
  simpa using Prog.Calls.challengeOf hashH_calls mu w1

theorem ofPoint_calls (z : Point St) : (ofPoint z).Calls isCoreHash (1 * (isPointH z).toNat) := by
  cases z with
  | h x => simp only [ofPoint, isPointH, Bool.toNat_true, one_mul]; exact Prog.Calls.call_one _
  | g w => exact Prog.Calls.call_zero (by simp [isCoreHash]) _

theorem via_calls {α : Type} {p : O St α} {m : ℕ} (hp : p.Calls isPointH m) : (p.via ofPoint).Calls isCoreHash m := by
  simpa using Prog.Calls.via ofPoint_calls hp

theorem lift_calls {α : Type} {p : O St (α × State St)} {m : ℕ} (hp : p.Calls isPointH m) (e : Extra St) :
    (lift p e).Calls isCoreHash m := Prog.Calls.map (via_calls hp)

theorem tabHost_calls (c : Call St) (T : GTab St) : (tabHost St c T).Calls Core.Move.isHash (1 * (isCoreHash c).toNat) := by
  cases c with
  | core m => simpa [tabHost, isCoreHash] using Prog.Calls.map (f := fun x => (x, T)) (Prog.Calls.call (o := Core.Move.isHash) m)
  | g z =>
    simp only [tabHost]
    split
    · exact Prog.Calls.pure _ _
    · exact Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
  | write z v => exact Prog.Calls.pure _ _

theorem callG0 (z : GIn St) (m : ℕ) : (call (Point.g z) : O St z.Ans).Calls isPointH m := Prog.Calls.call_zero rfl m
theorem callTabG0 (z : GIn St) (m : ℕ) : (call (Call.g z) : Prog (Call St) Call.Reply z.Ans).Calls isCoreHash m :=
  Prog.Calls.call_zero rfl m
theorem callWrite0 (z : GIn St) (v : z.Ans) (m : ℕ) :
    (call (Call.write z v) : Prog (Call St) Call.Reply Unit).Calls isCoreHash m := Prog.Calls.call_zero rfl m
theorem callBind0 (n : ℕ) (M : Bytes) (w1 : Vec 6 (ZMod 16)) (m : ℕ) :
    (call (Call.core (Core.Move.bind n (St.body M) w1)) : Prog (Call St) Call.Reply _).Calls isCoreHash m := Prog.Calls.call_zero rfl m
theorem callAnswer0 (n : ℕ) (m : ℕ) :
    (call (Call.core (Core.Move.answer n)) : Prog (Call St) Call.Reply _).Calls isCoreHash m := Prog.Calls.call_zero rfl m
theorem callKey0 (r : ZMod 512) (o : Vec 6 Fq) (m : ℕ) :
    (call (Call.core (Core.Move.key r o)) : Prog (Call St) Call.Reply _).Calls isCoreHash m := Prog.Calls.call_zero rfl m
theorem callShow0 (n : ℕ) (g : ZMod 512) (m : ℕ) :
    (call (Call.core (Core.Move.show n g)) : Prog (Call St) Call.Reply _).Calls isCoreHash m := Prog.Calls.call_zero rfl m

/-- The game's step calls `H` once for a call of `H` and four times for a finalize vote. -/
theorem step_calls (a : Rho × Mat) (x : Move St) (s : State St) :
    (step St a x s).Calls isPointH (if x.isH then 1 else if x.isVote then 4 else 0) := by
  cases x <;> simp only [step, Move.isH, Move.isVote, hashG, hashH, passes, if_true, if_false, Bool.false_eq_true] <;>
  repeat' (first
    | exact Prog.Calls.pure _ _ | exact Prog.Calls.sample _ _
    | refine Prog.Calls.sample_bind fun _ => ?_
    | refine tbind (digest_coreH _ _) fun _ => ?_ | refine tbind (challengeOf_coreH _ _) fun _ => ?_
    | refine tbind (digest_hashH _ _) fun _ => ?_ | refine tbind (challengeOf_hashH _ _) fun _ => ?_
    | exact callG0 _ _ | exact callTabG0 _ _ | exact callWrite0 _ _ _ | exact callBind0 _ _ _ _
    | exact callAnswer0 _ _ | exact callKey0 _ _ _ | exact callShow0 _ _ _ | exact Prog.Calls.call_one _
    | refine zbind (zeach fun _ => ?_) fun _ => ?_
    | refine zbind ?_ fun _ => ?_
    | refine Prog.Calls.map ?_
    | refine Prog.Calls.ite ?_ ?_ | split)

theorem passes_calls (s : State St) (v : ℕ) (M : Bytes) (dig : Dig) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) : (passes s v M dig φ listed chks).Calls isPointH 0 := by
  simp only [passes, hashG]
  repeat' (first
    | exact Prog.Calls.pure _ _ | exact Prog.Calls.sample _ _
    | refine Prog.Calls.sample_bind fun _ => ?_
    | refine tbind (digest_coreH _ _) fun _ => ?_ | refine tbind (challengeOf_coreH _ _) fun _ => ?_
    | refine tbind (digest_hashH _ _) fun _ => ?_ | refine tbind (challengeOf_hashH _ _) fun _ => ?_
    | exact callG0 _ _ | exact callTabG0 _ _ | exact callWrite0 _ _ _ | exact callBind0 _ _ _ _
    | exact callAnswer0 _ _ | exact callKey0 _ _ _ | exact callShow0 _ _ _ | exact Prog.Calls.call_one _
    | refine zbind (zeach fun _ => ?_) fun _ => ?_)

theorem step_notarize_calls (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) :
    (step St a (.notarize i v M) s).Calls isPointH 0 := by
  simp only [step, hashG]
  repeat' (first
    | exact Prog.Calls.pure _ _ | exact Prog.Calls.sample _ _
    | refine Prog.Calls.sample_bind fun _ => ?_
    | refine tbind (digest_coreH _ _) fun _ => ?_ | refine tbind (challengeOf_coreH _ _) fun _ => ?_
    | refine tbind (digest_hashH _ _) fun _ => ?_ | refine tbind (challengeOf_hashH _ _) fun _ => ?_
    | exact callG0 _ _ | exact callTabG0 _ _ | exact callWrite0 _ _ _ | exact callBind0 _ _ _ _
    | exact callAnswer0 _ _ | exact callKey0 _ _ _ | exact callShow0 _ _ _ | exact Prog.Calls.call_one _
    | refine zbind (zeach fun _ => ?_) fun _ => ?_
    | refine zbind ?_ fun _ => ?_
    | refine Prog.Calls.map ?_
    | refine Prog.Calls.ite ?_ ?_ | split)

/-- The reduction calls `H` through the core once for a call of `H` and at most four times for a vote. -/
theorem redStep_calls (a : Rho × Mat) (κ : ℕ) (x : Move St) (u : State St × Extra St) :
    (redStep St a κ x u).Calls isCoreHash (if x.isH then 1 else if x.isVote then 4 else 0) := by
  obtain ⟨s, e⟩ := u
  have hl : ∀ y : Move St, (lift (step St a y s) e).Calls isCoreHash (if y.isH then 1 else if y.isVote then 4 else 0) :=
    fun y => lift_calls (step_calls a y s) e
  cases x with
  | hash y => exact hl _
  | oracle z => exact hl _
  | entry i κ' ex ent => exact hl _
  | deal v ψ => exact hl _
  | key κ' r o =>
    simp only [redStep, Move.isH, Move.isVote, Bool.false_eq_true, if_false]
    split_ifs
    · simpa [Move.isH, Move.isVote] using hl (.key κ' r o)
    all_goals repeat' (first
    | exact Prog.Calls.pure _ _ | exact Prog.Calls.sample _ _
    | refine Prog.Calls.sample_bind fun _ => ?_
    | refine tbind (digest_coreH _ _) fun _ => ?_ | refine tbind (challengeOf_coreH _ _) fun _ => ?_
    | refine tbind (digest_hashH _ _) fun _ => ?_ | refine tbind (challengeOf_hashH _ _) fun _ => ?_
    | exact callG0 _ _ | exact callTabG0 _ _ | exact callWrite0 _ _ _ | exact callBind0 _ _ _ _
    | exact callAnswer0 _ _ | exact callKey0 _ _ _ | exact callShow0 _ _ _ | exact Prog.Calls.call_one _
    | refine zbind (zeach fun _ => ?_) fun _ => ?_
    | refine zbind ?_ fun _ => ?_
    | refine Prog.Calls.map ?_
    | refine Prog.Calls.ite ?_ ?_ | split)
  | table κ' g =>
    simp only [redStep, Move.isH, Move.isVote, Bool.false_eq_true, if_false]
    split_ifs
    · simpa [Move.isH, Move.isVote] using hl (.table κ' g)
    all_goals repeat' (first
    | exact Prog.Calls.pure _ _ | exact Prog.Calls.sample _ _
    | refine Prog.Calls.sample_bind fun _ => ?_
    | refine tbind (digest_coreH _ _) fun _ => ?_ | refine tbind (challengeOf_coreH _ _) fun _ => ?_
    | refine tbind (digest_hashH _ _) fun _ => ?_ | refine tbind (challengeOf_hashH _ _) fun _ => ?_
    | exact callG0 _ _ | exact callTabG0 _ _ | exact callWrite0 _ _ _ | exact callBind0 _ _ _ _
    | exact callAnswer0 _ _ | exact callKey0 _ _ _ | exact callShow0 _ _ _ | exact Prog.Calls.call_one _
    | refine zbind (zeach fun _ => ?_) fun _ => ?_)
  | notarize i v M =>
    simp only [redStep, Move.isH, Move.isVote, Bool.false_eq_true, if_false, if_true]
    refine zbind (lift_calls (step_notarize_calls a i v M s) e) fun r => ?_
    repeat' (first
    | exact Prog.Calls.pure _ _ | exact Prog.Calls.sample _ _
    | refine Prog.Calls.sample_bind fun _ => ?_
    | refine tbind (digest_coreH _ _) fun _ => ?_ | refine tbind (challengeOf_coreH _ _) fun _ => ?_
    | refine tbind (digest_hashH _ _) fun _ => ?_ | refine tbind (challengeOf_hashH _ _) fun _ => ?_
    | exact callG0 _ _ | exact callTabG0 _ _ | exact callWrite0 _ _ _ | exact callBind0 _ _ _ _
    | exact callAnswer0 _ _ | exact callKey0 _ _ _ | exact callShow0 _ _ _ | exact Prog.Calls.call_one _
    | refine zbind (zeach fun _ => ?_) fun _ => ?_
    | refine zbind ?_ fun _ => ?_
    | refine Prog.Calls.map ?_
    | refine Prog.Calls.ite ?_ ?_ | split)
  | finalize i v M φ listed chks =>
    simp only [redStep, Move.isH, Move.isVote, Bool.false_eq_true, if_false, if_true]
    split_ifs
    · simpa [Move.isH, Move.isVote] using hl (.finalize i v M φ listed chks)
    all_goals (repeat' (first
    | refine zbind (via_calls (passes_calls _ _ _ _ _ _ _)) fun _ => ?_
    | exact Prog.Calls.pure _ _ | exact Prog.Calls.sample _ _
    | refine Prog.Calls.sample_bind fun _ => ?_
    | with_reducible_and_instances refine tbind (digest_coreH _ _) fun _ => ?_
    | with_reducible_and_instances refine tbind (challengeOf_coreH _ _) fun _ => ?_
    | exact callG0 _ _ | exact callTabG0 _ _ | exact callWrite0 _ _ _ | exact callBind0 _ _ _ _
    | exact callAnswer0 _ _ | exact callKey0 _ _ _ | exact callShow0 _ _ _ | exact Prog.Calls.call_one _
    | refine zbind (zeach fun _ => ?_) fun _ => ?_
    | refine zbind ?_ fun _ => ?_
    | refine Prog.Calls.map ?_
    | refine Prog.Calls.ite ?_ ?_ | split))

/-- **The reduction's calls of `H`**: one for each call of `H` by the adversary and four for each vote. -/
theorem toCore_calls (κ : ℕ) (𝒜 : Adversary St) (qH qV : ℕ) (hH : ∀ a, (𝒜 a).Calls Move.isH qH)
    (hV : ∀ a, (𝒜 a).Calls Move.isVote qV) (a : Rho × Mat) : (toCore κ 𝒜 a).Calls Core.Move.isHash (qH + 4 * qV) := by
  have hin : ((𝒜 a).serve (redStep St a κ) (.empty, .empty)).Calls isCoreHash (1 * qH + 4 * qV) := by
    have := Prog.Calls.serve_sum (o' := isCoreHash) (univ : Finset Bool)
      (fun b x => if b then Move.isH x else Move.isVote x) (fun b => if b then 1 else 4) (h := redStep St a κ)
      (fun x u => by
        refine (redStep_calls a κ x u).mono ?_
        cases x <;> simp [Move.isH, Move.isVote])
      (p := 𝒜 a) (m := fun b => if b then qH else qV) (fun b _ => by cases b <;> simp [hH a, hV a]) (.empty, .empty)
    simpa [Fintype.sum_bool] using this
  have hout := Prog.Calls.serve (o := isCoreHash) (o' := Core.Move.isHash) (k := 1) (h := tabHost St)
    (fun c T => tabHost_calls c T) hin (fun _ => none)
  simp only [toCore]
  exact Prog.Calls.bind_le hout (fun _ => Prog.Calls.pure _ 0) (by omega)
end Freshet.Views

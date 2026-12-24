import Gyre.Async.Witness.Control.EndsFour

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def lengthPhases (js : List ℕ) (m : ℕ) : List (St → List Ac) :=
  [fun σ => each fun a => [ar a (.showPts (ssFour σ) (.w 0))],
    fun σ => [fourSends σ 0 (.shown (.w 0) []), ar 0 (.showDec (ssFour σ) (.w 0) js m),
      ar 1 (.showDec (ssFour σ) (.w 0) [1, 2, 3] 1), ar 2 (.showDec (ssFour σ) (.w 0) [1, 2, 3] 1)] ++
      each fun a => [ar a (.toKings (ssFour σ) (.psi 0))]]

def viewsOf (σ : St) (s : Sd) : List (Pub ℕ Z) :=
  σ.procs.flatMap fun x => x.mem.filterMap fun y => match y with
    | .used s' st run pub => if run = 1 ∧ st = .psi 0 ∧ s' = s then some pub else none
    | _ => none

theorem viewsOf_had {σ : St} {s : Sd} {pub : Pub ℕ Z} (hp : pub ∈ viewsOf σ s) : σ.Had (.used s (.psi 0) 1 pub) := by
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hp
  cases y <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
  exact ⟨x, hx, hy⟩

def twoChallenges (σ : St) (s : Sd) : Bool :=
  (viewsOf σ s).any fun pub => (viewsOf σ s).any fun pub' => pub.vals.any fun y => pub'.vals.any fun y' =>
    decide (y.1 = .w 0 ∧ y'.1 = .w 0 ∧ y.2 ≠ y'.2)

theorem twoChallenges_sound {σ : St} {s : Sd} (h : twoChallenges σ s = true) : ∃ pub pub' xs xs',
    σ.Had (.used s (.psi 0) 1 pub) ∧ σ.Had (.used s (.psi 0) 1 pub') ∧ (Step.w 0, xs) ∈ pub.vals ∧
      (Step.w 0, xs') ∈ pub'.vals ∧ xs ≠ xs' := by
  obtain ⟨pub, hp, h⟩ := List.any_eq_true.1 h
  obtain ⟨pub', hp', h⟩ := List.any_eq_true.1 h
  obtain ⟨⟨u, xs⟩, hy, h⟩ := List.any_eq_true.1 h
  obtain ⟨⟨u', xs'⟩, hy', h⟩ := List.any_eq_true.1 h
  obtain ⟨rfl, rfl, hne⟩ := of_decide_eq_true h
  exact ⟨pub, pub', xs, xs', viewsOf_had hp, viewsOf_had hp', hy, hy', hne⟩

def readsKeyTwice (σ : St) : Bool :=
  (fourGot σ 10 (.psi 0) 1).any fun a => (fourGot σ 10 (.psi 0) 2).any fun y2 => (fourGot σ 10 (.psi 0) 3).any fun y3 =>
    (fourReads σ 16 (.w 0)).any fun w => ((σ.procs[0]?).bind (·.startedOn (ssFour σ) (.w 0) 1)).any fun pub =>
      let z := (ctxE false plan0).wires Faults.none (ssFour σ) pub ((ctxE false plan0).truePt (ssFour σ) 4) (.key 0)
      decide (w ≠ 0 ∧ 4 * (2 * y2 - y3 - a) - w * z = 3 * w * keygenS1)

theorem length_run : playK (ctxE false plan0)
    (fun g => Faults.only .decodeAnyLength g || Faults.only .decodeOffPlan g) (toSignFour ++ lengthPhases [1, 2, 4] 0)
    State.init (fun σ => noLuckIn (ctxE false plan0) σ &&
      (twoChallenges σ (ssFour σ) && originB σ (ssFour σ) && readsKeyTwice σ)) = true := by
  decide +kernel

theorem oneChallenge_needs_oneLength : (ctxE false plan0).Fails
    (fun g => Faults.only .decodeAnyLength g || Faults.only .decodeOffPlan g) State.OneChallenge :=
  fails_of_run goodE preFreeE length_run fun _ h k => by
    simp only [Bool.and_eq_true] at h
    obtain ⟨pub, pub', xs, xs', h1, h2, h3, h4, hne⟩ := twoChallenges_sound h.1.1
    exact hne ((k _ 0 _ _ _ _ _ _ rfl rfl h1 h2).2.2.1 _ _ _ h3 h4)

theorem keyHidden_needs_oneLength : (ctxE false plan0).Fails
    (fun g => Faults.only .decodeAnyLength g || Faults.only .decodeOffPlan g)
    ((ctxE false plan0).KeyHidden Faults.none) :=
  fails_of_run goodE preFreeE length_run fun _ h => by
    simp only [Bool.and_eq_true] at h
    obtain ⟨pub, pub', xs, xs', h1, h2, h3, h4, hne⟩ := twoChallenges_sound h.1.1
    exact not_keyHidden_of (.inr (.inl ⟨_, _, _, _, pub, pub', h1, h2,
      .inr (.inr (.inr (.inr ⟨_, xs, xs', h3, h4, hne⟩)))⟩)) h.1.2

end Fallback

end Gyre.Async

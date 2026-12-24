import Gyre.Async.Proof.Lemmas.WitDrop
import Gyre.Async.Witness.Model.Turns

namespace Gyre.Async

namespace Wit

def pickedEarly (c : Ctx Z Z ℕ) (s : Sd) (η : Shape) (pub : Pub ℕ Z) (st : Step) (r : ℕ) : Bool :=
  decide (st = .lam r) && c.firstAccepted s η (valsAt pub.vals) r &&
    (List.range r).any fun a => c.liveAttempt s η (valsAt pub.vals) a &&
      decide (c.attemptSetNumber s η (valsAt pub.vals) a = c.attemptSetNumber s η (valsAt pub.vals) r) &&
      !c.voidAttempt s η (valsAt pub.vals) a && (c.circ.reads s η (.lam a)).any fun u => decide (u ∉ pub.vals.map (·.1))

theorem pickedEarly_run : playDrop ctxSigns (Faults.only .pickUntested)
    (toSignE ++ attemptSetTests ssE [1] ++ showsEight 1 ++ attemptSetTests ssE [0] ++ showsEight 0) State.init
    (fun σ => noLuckIn ctxSigns σ && (twoSignedB ctxSigns σ 0 1 && turnB ctxSigns σ (pickedEarly ctxSigns))) = true := by
  rw [playDrop_each]; decide +kernel

theorem oneSignedAttempt_needs_tests : ctxSigns.Fails (Faults.only .pickUntested) (ctxSigns.OneSignedAttempt Faults.none) :=
  fails_of_drop goodR preFreeR pickedEarly_run (fun _ _ => rfl) fun _ h => not_oneSignedAttempt (by decide) (Bool.and_eq_true_iff.1 h).1

theorem attemptsInTurn_needs_tests : ctxSigns.Fails (Faults.only .pickUntested) (ctxSigns.AttemptsInTurn Faults.none) :=
  fails_of_drop goodR preFreeR pickedEarly_run (fun _ _ => rfl) fun _ h => by
    refine not_attemptsInTurn (Bool.and_eq_true_iff.1 h).2 fun s η pub st r hq hT => ?_
    simp only [pickedEarly, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
      Bool.not_eq_true'] at hq
    obtain ⟨⟨e, -⟩, a, ha, ⟨⟨hl, hw⟩, hv⟩, u, hu, hn⟩ := hq
    exact hn (((hT.2.2.2.2.2 e).2 a ha.le hl hw).2 hv u hu)

def ctxPre : Ctx Z Z ℕ :=
  { ctxE false plan0 with circ := { circE false plan0 with
      npre := fun s η => if s.hd.kind = .sign ∧ 2 ≤ η.eta then 1 else 0
      forms := fun s η m vals st => match st with
        | .pre _ => [one (.a 1 0 0)]
        | st => (circE false plan0).forms s η m vals st
      live := fun _ _ vals r => decide (r ≠ 0 ∨ (valsAt vals (.pre 0)).headD 0 = 0) } }

theorem goodPre : ctxPre.Good :=
  { (goodE : (ctxE false plan0).Good) with
    chkComplete := by intro s η pub k j dg x h; simp [ctxPre, circE] at h
    mulComplete := by intro s ys pub k j x salts h; simp [ctxPre, circE] at h
    mulFresh := by
      intro s ys vals vals' u u' hu
      cases u <;> simp [Ctx.UseIn, Ctx.MulOn, ctxPre, circE] at hu
    attemptOnly := by
      intro s η m vals st r x y hst hk hw φ hφ
      have k := (goodE (stop := false) (p := plan0)).attemptOnly s η m vals st r x y hst hk hw φ
      cases st <;> cases hst <;> exact k hφ
    oneUse := by
      intro s η V
      obtain ⟨role, h1, -, h3⟩ := goodE_oneUse (stop := false) (p := plan0) s η V
      refine ⟨role, h1, fun k hk _ => ?_, h3⟩
      have hs : s.hd.kind = .sign ∧ 2 ≤ η.eta := by
        by_contra h
        simp only [ctxPre, h, if_false] at hk
        omega
      rw [if_neg (by simp [ctxPre, circE])]
      intro φ hφ
      obtain rfl : φ = one (.a 1 0 0) := List.mem_singleton.1 hφ
      exact ⟨.attemptNo 0, trivial, serves_one (h1 hs.1 0 (by simp [ctxE, circE, hs]) _ (by simp [ctxE, circE]))⟩
    reads_lower := by
      intro s η st u hu
      obtain ⟨h1, h2, h3⟩ := (goodE (stop := false) (p := plan0)).reads_lower s η st u hu
      refine ⟨List.mem_append_right _ h1, ?_, h3⟩
      have h0 : (ctxE false plan0).circ.npre s η = 0 := rfl
      rw [h0] at h2
      generalize ctxPre.circ.npre s η = m
      cases st
      case pre k =>
        rw [show ctxPre.circ.reads s η (.pre k) = [] from preFreeE (stop := false) (p := plan0) s η k] at hu
        cases hu
      all_goals cases u <;> simp only [Step.rank] at h2 ⊢ <;> omega }

theorem attemptsInTurn_needs_early_steps : ctxPre.Fails (Faults.only .attemptSetsUnfixed) (ctxPre.AttemptsInTurn Faults.none) :=
  fails_of_drop goodPre (preFreeE (stop := false) (p := plan0))
    (ps := toSignE ++ [fun σ => [ar 0 (.showPts (ssE σ) (.w 0))]])
    (t := fun σ => turnB ctxPre σ fun s η pub _ r =>
      decide (0 < ctxPre.circ.npre s η ∧ Step.pre 0 ∉ pub.vals.map (·.1)) && !ctxPre.liveAttempt s η
        (fun _ => padded s.f (ctxPre.stepVals Faults.none s ⟨pub.deals, [], none, []⟩ (.pre 0) (ctxPre.truePt s 0))) r)
    (by rw [playDrop_each]; decide +kernel) (fun _ _ => rfl) fun _ h => not_attemptsInTurn h fun s η pub st r hq hT => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      exact hq.1.2 (hT.1 0 hq.1.1)

end Wit

end Gyre.Async

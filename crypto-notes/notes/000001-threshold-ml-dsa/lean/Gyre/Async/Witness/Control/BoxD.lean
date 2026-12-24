import Gyre.Async.Proof.Model.DealingInv
import Gyre.Async.Proof.Model.DealingWit

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def partShownB (σ : St) (q : ℕ) (s : Sd) (i l h : ℕ) : Bool :=
  σ.net.any fun y => decide (y.x.1 = q) && match y.x.2 with
    | .frame fr => fr.pay.leavesIn.any fun lf => decide (lf.sid = s ∧ lf.b = 1 ∧ lf.i = i ∧ lf.l = l ∧ lf.h = h)
    | _ => false

theorem partShown_sound {c : Ctx Z Z ℕ} {σ : St} {q : ℕ} {s : Sd} {i l h : ℕ} (hq : c.cor q = true)
    (hb : partShownB σ q s i l h = true) : c.Knows Faults.none σ (.part s 1 i l h) := by
  obtain ⟨⟨pid, p, q', m⟩, hy, h1⟩ := List.any_eq_true.1 hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨rfl, h1⟩ := h1
  cases m with
  | frame fr =>
    obtain ⟨lf, hl, he⟩ := List.any_eq_true.1 h1
    obtain ⟨e1, e2, e3, e4, e5⟩ := of_decide_eq_true he
    have hk := Ctx.Knows.leafShown (c := c) (F := Faults.none) (σ := σ) ⟨⟨pid, p, q', .frame fr⟩, hy, rfl⟩ hq hl
    rwa [e1, e2, e3, e4, e5] at hk
  | _ => simp at h1

theorem not_hidden {σ : St} {h h' : ℕ} (hs : positionSet fourSid.n [h, h'] = true)
    (h1 : ctxD.Knows Faults.none σ (.part fourSid 1 1 3 h)) (h2 : ctxD.Knows Faults.none σ (.part fourSid 1 1 3 h')) :
    ¬ ctxD.DealingsHidden Faults.none σ := fun hD =>
  (hD fourSid 1 1 3 (by decide) (by decide) (by decide)).2
    (.keyOfParts hs (Nat.lt_succ_self 1) (List.forall_mem_cons.2 ⟨h1, List.forall_mem_singleton.2 h2⟩))

def countedB (F : Faults) (σ : St) (s : Sd) (i : ℕ) (H : Header ℕ Z) : Bool :=
  someB σ fun y => match y with
    | .echoed (.deal s' b sts) => decide (s' = s ∧ b = 1 ∧ (i, H) ∈ Ctx.counted F s 1 sts)
    | _ => false

theorem counted_sound {F : Faults} {σ : St} {s : Sd} {i : ℕ} {H : Header ℕ Z} (h : countedB F σ s i H = true) :
    ∃ sts, σ.Had (.echoed (.deal s 1 sts)) ∧ (i, H) ∈ Ctx.counted F s 1 sts := by
  obtain ⟨y, hy, h⟩ := someB_sound h
  split at h
  · obtain ⟨rfl, rfl, hm⟩ := of_decide_eq_true h
    exact ⟨_, hy, hm⟩
  · cases h

def fewGoodB (F : Faults) (H : Header ℕ Z) (σ : St) : Bool :=
  countedB F σ fourSid 4 H && σ.procs.all fun x => decide (x.party = 0) || x.mem.all fun y => match y with
    | .good s i H' .. => !decide (s = fourSid ∧ i = 4 ∧ H' = H)
    | _ => true

theorem not_countedGood {F : Faults} {H : Header ℕ Z} (σ : St) (h : fewGoodB F H σ = true) :
    ¬ ctxD.CountedGood F σ := by
  intro hC
  rw [fewGoodB, Bool.and_eq_true] at h
  obtain ⟨sts, he, hm⟩ := counted_sound h.1
  obtain ⟨⟨js, hset, hlt, hjs⟩, -⟩ := hC fourSid 1 sts he _ hm
  have hone : ∀ j ∈ js, j = 1 := fun j hj => by
    obtain ⟨x, hx, hp, key, item, hg⟩ := hjs j hj
    rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 h.2 x hx) with h0 | h0
    · exact Dealing.party_inj (s := fourSid) (by decide) hp (of_decide_eq_true h0 ▸ rfl)
    · simpa using List.all_eq_true.1 h0 _ hg
  have hle := (List.subperm_of_subset (Dealing.memberSet_spec.1 hset).1
    fun j hj => List.mem_singleton.2 (hone j hj)).length_le
  exact absurd hlt (Nat.not_lt.2 hle)

def offPtsB (c : Ctx Z Z ℕ) (s : Sd) (i : ℕ) (H : Header ℕ Z) (a : ℕ) (σ : St) : Bool :=
  countedB Faults.none σ s i H && (σ.procs[a]?).any fun x => (x.joinedAt s).any fun y =>
    x.has (.joined s (a + 1) y.2) && (x.ptsOn s i H).any fun xs =>
      x.has (.pts s i H xs) && decide (xs ≠ (c.layout s H.prev).map (c.truePt s (a + 1) i H))

theorem not_oneFamily_in {c : Ctx Z Z ℕ} {s : Sd} {i a : ℕ} {H : Header ℕ Z} {σ σ' : St}
    (h : offPtsB c s i H a σ = true) (hsub : ∀ x ∈ σ.procs, x ∈ σ'.procs) : ¬ c.OneFamily Faults.none σ' := by
  intro hO
  rw [offPtsB, Bool.and_eq_true] at h
  obtain ⟨sts, ⟨z, hz, he⟩, hm⟩ := counted_sound h.1
  obtain ⟨x, hx, h2⟩ := (Option.any_eq_true _ _).1 h.2
  obtain ⟨y, -, h2⟩ := (Option.any_eq_true _ _).1 h2
  rw [Bool.and_eq_true] at h2
  obtain ⟨xs, -, h3⟩ := (Option.any_eq_true _ _).1 h2.2
  rw [Bool.and_eq_true] at h3
  exact of_decide_eq_true h3.2 ((hO s 1 sts ⟨z, hsub z hz, he⟩ _ hm).2 x (hsub x (List.mem_of_getElem? hx)) _ _ xs
    (of_decide_eq_true h2.1) (of_decide_eq_true h3.1))

theorem not_oneFamily {c : Ctx Z Z ℕ} {s : Sd} {i a : ℕ} {H : Header ℕ Z} (σ : St) (h : offPtsB c s i H a σ = true) :
    ¬ c.OneFamily Faults.none σ :=
  not_oneFamily_in h fun _ hx => hx

def failedB (b : ℕ) (σ : St) : Bool := someB σ (· = .failed fourSid b 1 0)

theorem not_neverFails {b : ℕ} (σ : St) (h : failedB b σ = true) : ¬ ctxD.NeverFails σ := fun hN => by
  obtain ⟨y, hy, e⟩ := someB_sound h
  exact absurd (hN.1 _ _ _ _ (of_decide_eq_true e ▸ hy)).1 (by decide)

def zeroItem (c : Ctx Z Z ℕ) (s : Sd) (i : ℕ) (H : Header ℕ Z) (l : ℕ) : List Z :=
  (c.itemVals s i H.prev H.N l).map fun _ => 0

def hdOn (c : Ctx Z Z ℕ) (s : Sd) (i : ℕ) (N : List ℕ) (ks : List (List Z)) (item : ℕ → List Z) (pt : Val → ℕ → Z)
    (ms : List Z) (ends : List (List Z)) : Header ℕ Z :=
  let ro := s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then c.mkRoot s i [] N l (Ctx.keyOf ks l) (item l) else []
  let W := c.colW s i [] N ro
  let roots := ro ++ [s.members.map fun l => if l = i ∨ c.itemVals s i [] N l = [] then Ctx.totLeaf s 1 i 0 [] else
    Ctx.totLeaf s 1 i l (c.total W s [] (c.itemAt s i [] N l (item l)))]
  ⟨[], N, roots, ms, ends ++ [(List.range (s.f + 1)).map fun x =>
    weighted (c.coefW s i [] N roots) (c.total W s [] fun v => pt v x)]⟩

def zeroLeaf (c : Ctx Z Z ℕ) (s : Sd) (i l h : ℕ) : Leaf ℕ Z := ⟨s, 1, i, l, h, 0, (c.cols s []).map fun _ => 0⟩

def oneDeals : List (St → List Ac) := [joinBy fourSid [0], fun _ => [dealBy fourSid 1 0]]

def offFormB (σ : St) : Bool :=
  (σ.procs[0]?).any fun x => x.has (.joined fourSid 1 []) && (x.dealtAt fourSid 1).any fun g =>
    x.has (.dealt fourSid g.1 g.2) && decide (g.2.b = 1 ∧ g.2 ≠ ctxD.mkHeader fourSid 1 g.2.prev g.2.N g.1 [])

theorem not_hidden_of_offForm (σ : St) (h : offFormB σ = true) : ¬ ctxD.DealingsHidden Faults.none σ := by
  intro hD
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
  rw [Bool.and_eq_true] at h
  obtain ⟨g, -, h2⟩ := (Option.any_eq_true _ _).1 h.2
  rw [Bool.and_eq_true] at h2
  obtain ⟨hb, hne⟩ := of_decide_eq_true h2.2
  have hk := Ctx.Knows.dealOff (c := ctxD) (F := Faults.none) (List.mem_of_getElem? hx) (of_decide_eq_true h.1)
    (of_decide_eq_true h2.1) fun k => hne k.2
  rw [hb] at hk
  exact (hD fourSid 1 1 2 (by decide) (by decide) (by decide)).1 (.ptOfDealing hk)

theorem dealingsHidden_needs_masks : ctxD.Fails (Faults.only .dealNoMasks) (ctxD.DealingsHidden Faults.none) :=
  fails_from (ps := oneDeals) (p := offFormB) (by decide +kernel) not_hidden_of_offForm

def twiceB (σ : St) : Bool :=
  (σ.procs[0]?).any fun x => [0, 1].all fun a => x.has (.dealt fourSid (keys a) (ctxD.mkHeader fourSid 1 [] [2] (keys a) []))

theorem oneDealing_needs_once : ctxD.Fails (Faults.only .dealTwice) State.OneDealing := by
  refine fails_from (ps := oneDeals ++ [fun _ => [dl 0 (.deal fourSid 1 (keys 1) [2])]]) (p := twiceB)
    (by decide +kernel) fun σ h hO => ?_
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
  have hm := List.mem_of_getElem? hx
  have h0 := of_decide_eq_true (List.all_eq_true.1 h 0 (by simp))
  have h1 := of_decide_eq_true (List.all_eq_true.1 h 1 (by simp))
  exact absurd (hO x hm x hm rfl _ _ _ _ _ h0 h1 rfl).1 (by decide)

def allSays (H : Header ℕ Z) (σ : St) : Stmt ℕ Z :=
  { calmSays false σ with about := (calmSays false σ).about.set 3 (some ⟨H, true, true⟩) }

def oneTests (as : List ℕ) : List (St → List Ac) :=
  opening4 (as.map (fourDeals fourSid (fourHd fourSid))) ++
  [fun σ => each fun a => testBy σ fourSid 1 a (if a = 0 then [2, 3, 4] else [1, 2, 3].erase (a + 1))] ++
  (holding4 (allSays (fourHd fourSid))).take 1

theorem countedGood_needs_dones : ctxD.Fails (Faults.only .countShort) (ctxD.CountedGood (Faults.only .countShort)) :=
  fails_from (ps := oneTests [0]) (p := fewGoodB (Faults.only .countShort) (fourHd fourSid)) (by decide +kernel)
    not_countedGood

theorem countedGood_needs_allGood :
    ctxD.Fails (Faults.only .countSomeGood) (ctxD.CountedGood (Faults.only .countSomeGood)) :=
  fails_from (ps := oneTests [0]) (p := fewGoodB (Faults.only .countSomeGood) (fourHd fourSid)) (by decide +kernel)
    not_countedGood

theorem countedGood_needs_test : ctxD.Fails (Faults.only .goodUntested) (ctxD.CountedGood Faults.none) :=
  fails_from (ps := oneTests [0, 1, 2]) (p := fewGoodB Faults.none (fourHd fourSid)) (by decide +kernel)
    not_countedGood

def forged (j : ℕ) : Stmt ℕ Z :=
  ⟨fourSid, 1, j, (fourSid.life j).getD 0, 1, [1, 2, 3, 4].map fun i =>
    if i = 3 then none else some ⟨fourHd fourSid, true, false⟩⟩

theorem countedGood_needs_signatures : ctxD.Fails (Faults.only .dealUnsigned) (ctxD.CountedGood Faults.none) :=
  fails_from (ps := [joinBy fourSid [0], fun _ => [.read 0 0 (.deal fourSid 1 ([1, 2, 3, 4].map fun j => (j, forged j))),
    .loc 0 (.echo fourSid (.deal 1))]]) (p := fewGoodB Faults.none (fourHd fourSid)) (by decide +kernel) not_countedGood

end BoxD

end Gyre.Async

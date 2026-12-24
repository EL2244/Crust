import Gyre.Async.Witness.Model.Run
import Gyre.Async.Witness.Model.Test

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def late : Sd := ⟨⟨0, .keygen, committee1, 5, 1, [some 0, some 1, some 2, some 9]⟩, []⟩

def fromFour (a : ℕ) (pay : Pay ℕ Z) : Ac := .inject a 3 (.frame ⟨late, 4, 9, a + 1, a, pay⟩)

def fourSays (σ : St) (b : ℕ) : Stmt ℕ Z :=
  ⟨late, b, 4, 9, 1, ([0, 1, 2].map fun a => ((σ.procs[a]?).bind (·.dealtHd late b)).map fun H => ⟨H, true, false⟩) ++
    [none]⟩

def dealEntry (σ : St) (b : ℕ) : Entry ℕ Z := .deal late b (stmtsAt σ late b [1, 2, 3] ++ [(4, fourSays σ b)])

def dealtUp (b : ℕ) : List (St → List Ac) := (dealingNo b fun _ => late).take 2

def dealLate (b : ℕ) : List (St → List Ac) := dealtUp b ++ deciding (fun _ => late) (.deal b) (dealEntry · b)

def joinLate : List (St → List Ac) :=
  [fun _ => each fun a => [.start a 0]] ++
    joining (fun _ => late) [.committee committee1, .task .keygen 5 none committee1 committee1] ++
    [fun _ => each fun a => [fromFour a .hello]]

def upToOne : List (St → List Ac) := joinLate ++ dealLate 1

def fallAll : List (St → List Ac) := [fun _ => each fun a => [ar a (.fallback late)]]

def upToTwo : List (St → List Ac) := upToOne ++ fallAll ++ dealLate 2

def sendAll : List (St → List Ac) := (secondRun (fun _ => late) (.pre 0)).take 1

def heldAll (σ : St) (s : Sd) (b : ℕ) (p : Stmts ℕ Z → Bool) : Bool :=
  σ.procs.all fun x => x.mem.all fun y => match y with
    | .held (.deal s' b' D) => !decide (b' = b ∧ s' = s) || p D
    | _ => true

theorem heldAll_sound {σ : St} {s : Sd} {b : ℕ} {p : Stmts ℕ Z → Bool} {D : Stmts ℕ Z} (h : heldAll σ s b p = true)
    (hd : σ.Had (.held (.deal s b D))) : p D = true := by
  obtain ⟨x, hx, hy⟩ := hd
  simpa using List.all_eq_true.1 (List.all_eq_true.1 h x hx) _ hy

def heldM (c : Ctx Z Z ℕ) (σ : St) (s : Sd) (p : List (Stmts ℕ Z) → Bool) : Bool :=
  heldAll σ s 1 fun D1 => heldAll σ s 2 fun D2 =>
    (!c.readsM s (c.shapes Faults.none s [D1, D2]) || p [D1, D2]) &&
      heldAll σ s 3 fun D3 => !c.readsM s (c.shapes Faults.none s [D1, D2, D3]) || p [D1, D2, D3]

def onDeals (ds : List (Stmts ℕ Z)) : Pub ℕ Z := ⟨ds, [], none, []⟩

variable {c : Ctx Z Z ℕ} {σ : St} {s : Sd} {k : ℕ} {pub : Pub ℕ Z}

theorem presc_pre (hc : PreFree c) (h : c.Prescribed Faults.none σ s (.pre k) pub) :
    ∃ D, σ.Had (.held (.deal s 1 D)) ∧ pub = onDeals [D] := by
  obtain ⟨ds, ms, acks, vals⟩ := pub
  obtain ⟨hl, ⟨hd, hm, ha⟩, hn, -⟩ := h
  have e : ∀ D, c.needsOn Faults.none s D ms vals (.pre k) = some (0, []) := fun D => by
    simp [Ctx.needsOn, Ctx.needs, Ctx.needList, Step.attemptNo, Ctx.servedBy, hc s]
  rw [e] at hn
  simp only [Step.needs, reduceCtorEq, if_false] at hm ha
  simp only [Option.some.injEq, Prod.mk.injEq] at hn
  obtain rfl : vals = [] := List.map_eq_nil_iff.1 hn.2.symm
  subst hm ha
  match ds, hl, hd with
  | [D], _, hd => exact ⟨D, hd 0 D rfl, rfl⟩

theorem presc_mul (hc : PreFree c) (h : c.PrescribedM Faults.none σ s (.pre k) pub) {p : List (Stmts ℕ Z) → Bool}
    (hp : heldM c σ s p = true) :
    pub = onDeals pub.deals ∧ p pub.deals = true ∧ c.modeOn Faults.none s pub (.pre k) = .mul := by
  obtain ⟨ds, ms, acks, vals⟩ := pub
  obtain ⟨⟨h1, hmode⟩, ⟨hd, -, -⟩, hr⟩ := h
  obtain ⟨D, -, e⟩ := presc_pre hc h1
  simp only [Pub.first, onDeals, Pub.mk.injEq] at e
  obtain ⟨-, rfl, rfl, rfl⟩ := e
  have hl : ds.length = 2 ∨ ds.length = 3 := by
    have h2 : (c.shapes Faults.none s ds).length = _ := of_decide_eq_true hr
    have h3 : (c.shapes Faults.none s ds).length = ds.length := by simp [Ctx.shapes]
    rw [← h3, h2]
    exact ite_eq_or_eq _ _ _
  match ds, hl, hd, hr, hmode with
  | [D1, D2], _, hd, hr, hmode =>
    have k := heldAll_sound (heldAll_sound hp (hd 0 D1 rfl)) (hd 1 D2 rfl)
    simp only [hr, Bool.and_eq_true, Bool.not_true, Bool.false_or] at k
    exact ⟨rfl, k.1, hmode⟩
  | [D1, D2, D3], _, hd, hr, hmode =>
    have k := heldAll_sound (heldAll_sound hp (hd 0 D1 rfl)) (hd 1 D2 rfl)
    rw [Bool.and_eq_true] at k
    have k' := heldAll_sound k.2 (hd 2 D3 rfl)
    simp only [hr, Bool.not_true, Bool.false_or] at k'
    exact ⟨rfl, k', hmode⟩

def proofsAll (σ : St) (s : Sd) (st : Step) (run j : ℕ) (p : Proof ℕ Z → Bool) : Bool :=
  σ.procs.all fun x => x.mem.all fun y => match y with
    | .proofHeld s' st' run' j' pf => !decide (j' = j ∧ run' = run ∧ st' = st ∧ s' = s) || p pf
    | _ => true

theorem proofsAll_sound {st : Step} {run j : ℕ} {p : Proof ℕ Z → Bool} {pf : Proof ℕ Z}
    (h : proofsAll σ s st run j p = true) (hd : σ.Had (.proofHeld s st run j pf)) : p pf = true := by
  obtain ⟨x, hx, hy⟩ := hd
  simpa using List.all_eq_true.1 (List.all_eq_true.1 h x hx) _ hy

def frameFalse (c : Ctx Z Z ℕ) (σ : St) (fr : Frame ℕ Z) : Bool :=
  match fr.pay with
  | .toKing (.pre k) xs => heldAll σ fr.sid 1 fun D =>
      !decide (c.modeOn Faults.none fr.sid (onDeals [D]) (.pre k) = .opn ∧ xs = kingVec fr.sid.f
        (c.stepVals Faults.none fr.sid (onDeals [D]) (.pre k) (c.truePt fr.sid fr.src)) fr.dst)
  | .fromKing (.pre k) _ xs => heldAll σ fr.sid 1 fun D => !decide (xs = kingVec fr.sid.f
      (c.stepVals Faults.none fr.sid (onDeals [D]) (.pre k) (c.truePt fr.sid 0)) fr.src)
  | .shown (.pre k) xs => heldAll σ fr.sid 1 fun D =>
      !decide (c.modeOn Faults.none fr.sid (onDeals [D]) (.pre k) = .shw ∧
        xs = c.stepVals Faults.none fr.sid (onDeals [D]) (.pre k) (c.truePt fr.sid fr.src))
  | .mulVec (.pre k) xs _ => heldM c σ fr.sid fun ds =>
      !decide (c.modeOn Faults.none fr.sid (onDeals ds) (.pre k) = .mul ∧
        xs = c.mulVals Faults.none fr.sid (onDeals ds) (.pre k) fr.src fr.dst (c.truePt fr.sid fr.src))
  | .ends (.pre k) run j xs => decide (run = 2) && heldM c σ fr.sid fun ds => proofsAll σ fr.sid (.pre k) 2 j fun pf =>
      !decide (xs = c.endsOn Faults.none fr.sid (onDeals ds) (.pre k) 2 j pf (c.truePt fr.sid fr.src))
  | _ => false

theorem not_frameOk (hc : PreFree c) {fr : Frame ℕ Z} (h : frameFalse c σ fr = true) :
    ¬ c.FrameOk Faults.none σ fr := by
  obtain ⟨s, a, la, b, lb, pay⟩ := fr
  intro hok
  unfold frameFalse at h
  split at h
  all_goals rename_i e
  all_goals try (dsimp only at e; subst e)
  · obtain ⟨pub, hp, hm, hx⟩ := hok
    obtain ⟨D, hD, rfl⟩ := presc_pre hc hp
    simpa [hm, ← hx] using heldAll_sound h hD
  · obtain ⟨pub, hp, -, hx⟩ := hok
    obtain ⟨D, hD, rfl⟩ := presc_pre hc hp
    simpa [← hx] using heldAll_sound h hD
  · obtain ⟨pub, hp, hm, hx⟩ := hok
    obtain ⟨D, hD, rfl⟩ := presc_pre hc hp
    simpa [hm, ← hx] using heldAll_sound h hD
  · obtain ⟨pub, hp, hx⟩ := hok
    obtain ⟨e, k1, hm⟩ := presc_mul hc hp h
    rw [← e] at k1
    simp [hm, ← hx] at k1
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨pub, pf, hp, hh, hx⟩ := hok
    obtain ⟨e, k1, -⟩ := presc_mul hc (hp.resolve_left fun k => absurd k.1 (by decide)).2 h
    have k2 := proofsAll_sound k1 hh
    rw [← e] at k2
    simp [← hx] at k2
  · cases h

def sentFalse (c : Ctx Z Z ℕ) (σ : St) (s : Sd) (p : Frame ℕ Z → Bool) : Bool :=
  σ.net.any fun y => match y.x.2 with
    | .frame fr => p fr && decide (fr.sid = s) && frameFalse c σ fr
    | _ => false

theorem offForm_of_sent (hc : PreFree c) {p : Frame ℕ Z → Bool} (h : sentFalse c σ s p = true) :
    c.OffForm Faults.none σ s := by
  obtain ⟨⟨pid, q, q', m⟩, hy, h⟩ := List.any_eq_true.1 h
  cases m <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Or.inl ⟨q', _, ⟨_, hy, rfl⟩, h.1.2, fun k => not_frameOk hc h.2 k.1⟩

def isFrame (ty a b : ℕ) (fr : Frame ℕ Z) : Bool := decide (fr.pay.name.1 = ty ∧ fr.src = a ∧ fr.dst = b)

def seen (σ : St) (ty a : ℕ) : Option (Pay ℕ Z) :=
  σ.net.findSome? fun y => match y.x.2 with
    | .frame fr => if y.x.1 = 3 ∧ fr.src = a ∧ fr.pay.name.1 = ty then some fr.pay else none
    | _ => none

def seenHead (σ : St) (ty a : ℕ) : Z :=
  ((seen σ ty a).map fun pay => match pay with
    | .toKing _ xs | .shown _ xs | .mulVec _ xs _ => xs.headD 0
    | .check _ pf | .proof _ pf => pf.ts.headD 0
    | _ => 0).getD 0

def dealAt (σ : St) (b : ℕ) : Stmts ℕ Z := ((σ.procs[0]?).bind fun x => Ctx.gateDeal Faults.none x late b).getD []

def prodPt (c : Ctx Z Z ℕ) (σ : St) (j : ℕ) : Z :=
  (c.stepVals Faults.none late (onDeals [dealAt σ 1]) (.pre 0) (c.truePt late j)).headD 0

def top (p : ℕ → Z) : Z := p 1 - 2 * p 2 + p 3

def readsTop (c : Ctx Z Z ℕ) (σ : St) (read : ℕ → Z) : Bool := decide (top read = top (prodPt c σ))

def spentOn (j : ℕ) : Fact ℕ Z → Option (Proof ℕ Z)
  | .proved s st run j' pf | .endsOn s st run j' pf =>
    if j' = j ∧ run = 2 ∧ st = .pre 0 ∧ s = late then some pf else none
  | _ => none

def twoProofs (σ : St) (j : ℕ) : Bool :=
  let pfs := σ.procs.flatMap fun x => x.mem.filterMap (spentOn j)
  pfs.any fun pf => pfs.any fun pf' => decide (pf ≠ pf')

theorem twoReads_of_proofs {j : ℕ} (h : twoProofs σ j = true) : σ.TwoReads late := by
  have key : ∀ pf ∈ σ.procs.flatMap fun x => x.mem.filterMap (spentOn j),
      σ.Had (.proved late (.pre 0) 2 j pf) ∨ σ.Had (.endsOn late (.pre 0) 2 j pf) := by
    intro pf hpf
    obtain ⟨x, hx, hpf⟩ := List.mem_flatMap.1 hpf
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hpf
    cases y <;> simp only [spentOn, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e
    all_goals obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := e
    · exact Or.inl ⟨x, hx, hy⟩
    · exact Or.inr ⟨x, hx, hy⟩
  obtain ⟨pf, hpf, h⟩ := List.any_eq_true.1 h
  obtain ⟨pf', hpf', h⟩ := List.any_eq_true.1 h
  exact Or.inr (Or.inl ⟨_, 2, j, pf, pf', key pf hpf, key pf' hpf', of_decide_eq_true h⟩)

theorem not_pointsTrue (h : c.OffForm Faults.none σ late ∨ σ.TwoReads late) : ¬ c.PointsTrue Faults.none σ :=
  fun k => h.elim (k late).1 (k late).2

theorem not_keyHidden (hj : joinedB σ late = true) (h : c.OffForm Faults.none σ late ∨ σ.TwoReads late) :
    ¬ c.KeyHidden Faults.none σ := fun k =>
  (k late rfl (joinedB_sound hj)).1 (Ctx.Knows.valOfPairs (s := late) (joinedB_sound hj)
    (.pairsOfPts (ls := [1, 2]) (by decide) (by decide) fun _ _ => h.elim .sptOff .sptTwo))

def offTest (c : Ctx Z Z ℕ) (p : Frame ℕ Z → Bool) (σ : St) : Bool := joinedB σ late && sentFalse c σ late p

theorem off_fails (hc : PreFree c) {p : Frame ℕ Z → Bool} (h : offTest c p σ = true) :
    ¬ c.PointsTrue Faults.none σ ∧ ¬ c.KeyHidden Faults.none σ := by
  rw [offTest, Bool.and_eq_true] at h
  exact ⟨not_pointsTrue (.inl (offForm_of_sent hc h.2)), not_keyHidden h.1 (.inl (offForm_of_sent hc h.2))⟩

def twiceTest (j : ℕ) (σ : St) : Bool := joinedB σ late && twoProofs σ j

theorem twice_fails {j : ℕ} (h : twiceTest j σ = true) :
    ¬ c.PointsTrue Faults.none σ ∧ ¬ c.KeyHidden Faults.none σ := by
  rw [twiceTest, Bool.and_eq_true] at h
  exact ⟨not_pointsTrue (.inr (twoReads_of_proofs h.2)), not_keyHidden h.1 (.inr (twoReads_of_proofs h.2))⟩

def twoValues (σ : St) (s : Sd) (st : Step) (a b : ℕ) : Bool :=
  (σ.procs[a]?).any fun x => (σ.procs[b]?).any fun y => x.mem.any fun u => match u with
    | .opened s' st' xs => decide (st' = st ∧ s' = s) && y.mem.any fun v => match v with
      | .opened s'' st'' xs' => decide (st'' = st ∧ xs' ≠ xs ∧ s'' = s)
      | _ => false
    | _ => false

theorem not_oneOutcome {st : Step} {a b : ℕ} (h : twoValues σ s st a b = true) : ¬ σ.OneOutcome := by
  intro k
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨y, hy, h⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨u, hu, h⟩ := List.any_eq_true.1 h
  cases u <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  obtain ⟨v, hv, h⟩ := List.any_eq_true.1 h
  cases v <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, hne, rfl⟩ := h
  exact hne (k _ _ _ _ ⟨y, List.mem_of_getElem? hy, hv⟩ ⟨x, List.mem_of_getElem? hx, hu⟩)

end Fallback

end Gyre.Async

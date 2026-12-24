import Gyre.Async.Statement.Model.Claims
import Gyre.Async.Witness.Model.Fast

namespace Gyre.Async

namespace Wit

instance (c : Ctx Z Z ℕ) (s : Sd) (i : ℕ) (H : Header ℕ Z) : Decidable (c.FalseLeaf s i H) :=
  decidable_of_iff (∃ l ∈ s.members, c.agree s i H l (Ctx.hashedKey s H l) = true ∧ ∃ h ∈ s.members,
      ∃ lf ∈ Ctx.leafAt s H l h, c.leafOk Faults.none s i H l h lf = true ∧ lf.frag ≠ c.slice s H.prev
        (fun v => c.truePt s l i H v - c.stream s H.b i l [Ctx.hashedKey s H l] (.point v)) h) <| by
    refine ⟨fun ⟨l, _, ha, h, _, lf, _, hok, hne⟩ => ⟨l, h, lf, hok, ha, hne⟩, fun ⟨l, h, lf, hok, ha, hne⟩ => ?_⟩
    have hs := hok
    simp only [Ctx.leafOk, Ctx.stubOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact ⟨l, hs.1.1.1.1.1, ha, h, hs.1.1.1.1.2.2, lf, hs.1.1.1.2, hok, hne⟩

instance (c : Ctx Z Z ℕ) (s : Sd) (i : ℕ) (H : Header ℕ Z) : Decidable (c.Lucky s i H) := by
  unfold Ctx.Lucky Ctx.Claims
  infer_instance

instance (e : List Z) : Decidable (Ctx.endsMeet e) := by
  unfold Ctx.endsMeet
  infer_instance

instance (c : Ctx Z Z ℕ) (s : Sd) (D : List (Stmts ℕ Z)) (st : Step) (j k : ℕ) (pf : Proof ℕ Z) (xs : List Z) :
    Decidable (c.sumMeets s D st j k pf xs) := by
  unfold Ctx.sumMeets
  infer_instance

def PreFree (c : Ctx Z Z ℕ) : Prop := ∀ s η k, c.circ.reads s η (.pre k) = []

theorem preFree : PreFree ctx := by
  intro s η k
  cases hk : s.hd.kind <;> simp only [ctx, circ, hk]

theorem mulTrue_nil {c : Ctx Z Z ℕ} (hc : PreFree c) {s : Sd} {D : Stmts ℕ Z} {st : Step}
    {vals : List (Step × List Z)} (h : c.MulTrue s D st vals) : vals = [] := by
  obtain ⟨hn, -, hm⟩ := h
  cases st with
  | pre k =>
    have e : c.needsOn Faults.none s D [] vals (.pre k) = some (0, []) := by
      simp [Ctx.needsOn, Ctx.needs, Ctx.needList, Step.attemptNo, Ctx.servedBy, hc s]
    rw [e] at hn
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hn
    exact List.map_eq_nil_iff.1 hn.symm
  | _ => simp [Ctx.mode] at hm

def sumsOk (c : Ctx Z Z ℕ) (dg : Digest ℕ Z) : Bool :=
  let xs := c.stepVals Faults.none dg.sid ⟨[dg.deal], [], none, []⟩ dg.st (c.truePt dg.sid 0)
  decide (dg.sums = xs) ||
    !decide (dg.sums.length = xs.length ∧ weighted (c.digestW dg) dg.sums = weighted (c.digestW dg) xs)

def checkOk (c : Ctx Z Z ℕ) (s : Sd) (st : Step) (j : ℕ) (pf : Proof ℕ Z) : Bool :=
  pf.dg.all fun dg =>
    decide (pf.ts.headD 0 = c.chkOn Faults.none s ⟨[dg.deal], [], none, []⟩ st j dg (c.truePt s j)) ||
    !decide (dg.sid = s ∧ dg.st = st ∧ (c.shape Faults.none s 1 dg.deal).proved = true ∧
      Ctx.endsMeet (c.endsOn Faults.none s ⟨[dg.deal], [], none, []⟩ st 1 j pf (c.truePt s j)))

def vecOk (c : Ctx Z Z ℕ) (s : Sd) (st : Step) (j k : ℕ) (Ds : List (Stmts ℕ Z)) (pf : Proof ℕ Z) (xs : List Z) :
    Bool :=
  decide (xs = c.mulVals Faults.none s ⟨Ds, [], none, []⟩ st j k (c.truePt s j)) ||
    !decide (c.readsM s (c.shapes Faults.none s Ds) = true ∧
      Ctx.endsMeet (c.endsOn Faults.none s ⟨Ds, [], none, []⟩ st 2 j pf (c.truePt s j)) ∧
      (pf.hashes[k - 1]?).map (·.1) = some xs ∧ c.sumMeets s Ds st j k pf xs ∧ pf.ts.length = s.f + 1 ∧
      xs.length = (c.mulVals Faults.none s ⟨Ds, [], none, []⟩ st j k (c.truePt s j)).length)

def factOk (c : Ctx Z Z ℕ) : Fact ℕ Z → Bool
  | .echoed (.deal s b sts) => (Ctx.counted Faults.none s b sts).all fun d => !decide (c.Lucky s d.1 d.2)
  | .tookSums dg => sumsOk c dg
  | .tookCheck s st j pf => checkOk c s st j pf
  | .took s st j k Ds pf xs => vecOk c s st j k Ds pf xs
  | _ => true

def noLuckIn (c : Ctx Z Z ℕ) (σ : St) : Bool := σ.procs.all fun x => x.mem.all (factOk c)

theorem noLuckIn_sound {c : Ctx Z Z ℕ} (hc : PreFree c) {σ : St} (h : noLuckIn c σ = true) : c.NoLuck σ := by
  have hall : ∀ y, σ.Had y → factOk c y = true := fun y ⟨x, hx, hy⟩ =>
    List.all_eq_true.1 (List.all_eq_true.1 h x hx) y hy
  refine ⟨fun s b sts hy d hd => ?_, ?_, ?_, ?_⟩
  · simpa using List.all_eq_true.1 (hall _ hy) d hd
  · rintro dg hy ⟨vals, hmt, h1, h2, hne⟩
    obtain rfl := mulTrue_nil hc hmt
    have h0 := hall _ hy
    simp only [factOk, sumsOk, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h0
    exact h0.elim hne fun h3 => h3 ⟨h1, h2⟩
  · rintro s st j pf hy ⟨dg, vals, hdg, hs, hst, hmt, h1, h2, hne⟩
    obtain rfl := mulTrue_nil hc hmt
    have h0 := hall _ hy
    simp only [factOk, checkOk, hdg, Option.all_some, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at h0
    exact h0.elim hne fun h3 => h3 ⟨hs, hst, h1, h2⟩
  · rintro s st j k Ds pf xs hy ⟨vals, hmt, h1, h2, ⟨salt, h3⟩, h4, h5, h6, hne⟩
    obtain rfl := mulTrue_nil hc hmt
    have h0 := hall _ hy
    simp only [factOk, vecOk, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h0
    exact h0.elim hne fun h7 => h7 ⟨h1, h2, by rw [h3]; rfl, h4, h5, h6⟩

theorem fails_of_run {c : Ctx Z Z ℕ} (hg : c.Good) (hc : PreFree c) {F : Faults} {ps : List (St → List Ac)}
    {t : St → Bool} {Q : St → Prop} (h : playK c F ps State.init (fun σ => noLuckIn c σ && t σ) = true)
    (hq : ∀ σ, t σ = true → ¬ Q σ) : c.Fails F Q := by
  obtain ⟨σ, hσ, ht⟩ := play_reach h
  rw [Bool.and_eq_true] at ht
  exact ⟨hg, σ, hσ, noLuckIn_sound hc ht.1, hq σ ht.2⟩

theorem bitsOk : ctx.BitsOk := by
  intro s η x vals _ _ _ j _
  simp [binaryOpenings, Ctx.newShare, Ctx.newChunk, ctx, circ, Form.ev]

def hasB (x : Proc ℕ Z) (p : Fact ℕ Z → Bool) : Bool := x.mem.any p

theorem hasB_sound {x : Proc ℕ Z} {p : Fact ℕ Z → Bool} (h : hasB x p = true) : ∃ y ∈ x.mem, p y = true :=
  List.any_eq_true.1 h

def joinedB (σ : St) (s : Sd) : Bool :=
  σ.procs.any fun x => x.mem.any fun y => match y with
    | .joined s' .. => decide (s' = s)
    | _ => false

theorem joinedB_sound {σ : St} {s : Sd} (h : joinedB σ s = true) : σ.Joined s := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  cases y <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at h
  subst h
  exact ⟨_, _, x, hx, hy⟩

def gaveB (σ : St) (q : ℕ) (s : Sd) (j : ℕ) : Bool :=
  σ.net.any fun y => decide (y.x.1 = q) && match y.x.2 with
    | .give s' j' _ => decide (s' = s ∧ j' = j)
    | _ => false

theorem gaveB_sound {σ : St} {q : ℕ} {s : Sd} {j : ℕ} (h : gaveB σ q s j = true) : ∃ v, σ.Sent q (.give s j v) := by
  obtain ⟨⟨pid, p, q', m⟩, hy, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  cases m <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, hy, rfl⟩

end Wit

end Gyre.Async

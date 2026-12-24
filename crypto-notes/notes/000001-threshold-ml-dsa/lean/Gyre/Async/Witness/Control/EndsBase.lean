import Gyre.Async.Witness.Control.EndsDef

namespace Gyre.Async

namespace Wit

variable {c : Ctx Z Z ℕ} {σ : St}

def keygenS1 : Z := wiresAt keygenE (fun _ => 0) (.a 1 0 0)

def committee7 : Committee ℕ := ⟨[0, 1, 2, 4, 3, 5, 6], 3, 7⟩

theorem positionSet_first {s : Sd} (hn : s.f < s.n) : positionSet s.n (List.range' 1 (s.f + 1)) = true := by
  simp only [positionSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨List.nodup_range', fun j hj => ?_⟩
  have := List.mem_range'_1.1 hj
  omega

def stepOf : Msg ℕ Z → Option (Sd × Step)
  | .frame fr => match fr.pay with
    | .shown st _ | .toKing st _ => some (fr.sid, st)
    | _ => none
  | .give s _ _ => some (s, .give)
  | _ => none

def sentB (σ : St) (s : Sd) (st : Step) : Bool := σ.net.any fun y => decide (stepOf y.x.2 = some (s, st))

theorem offForm_of_sent {s : Sd} {st : Step} (h : sentB σ s st = true)
    (hno : ∀ pub, ¬ c.Prescribed Faults.none σ s st pub) : c.OffForm Faults.none σ s := by
  obtain ⟨⟨pid, p, q, m⟩, hy, e⟩ := List.any_eq_true.1 h
  rw [decide_eq_true_eq] at e
  cases m with
  | frame fr =>
    refine Or.inl ⟨q, fr, ⟨_, hy, rfl⟩, ?_, fun ⟨hok, _⟩ => ?_⟩
    · simp only [stepOf] at e
      split at e <;> simp_all
    · simp only [stepOf] at e
      unfold Ctx.FrameOk at hok
      split at e
      · next st' xs hp =>
        rw [hp] at hok
        obtain ⟨pub, hP, -⟩ := hok
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact hno pub hP
      · next st' xs hp =>
        rw [hp] at hok
        obtain ⟨pub, hP, -⟩ := hok
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact hno pub hP
      · cases e
  | give s' j v =>
    simp only [stepOf, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inr ⟨_, hy, j, v, rfl, fun ⟨_, i, pub, _, hP, _⟩ => hno pub hP⟩
  | obj q' b => simp [stepOf] at e

theorem position_of_party {r : Committee ℕ} {i p : ℕ} (h : r.party i = some p) : 1 ≤ i ∧ i ≤ r.n := by
  unfold Committee.party at h
  split_ifs at h with h0
  have := (List.getElem?_eq_some_iff.1 h).1
  simp only [Committee.n]
  omega

theorem presc_give {s : Sd} {pub : Pub ℕ Z} (hr : ∀ η, c.circ.reads s η .give = [])
    (h : c.Prescribed Faults.none σ s .give pub) : ∃ D, pub = ⟨[D], [], none, []⟩ ∧ σ.Had (.held (.deal s 1 D)) := by
  obtain ⟨hl, ⟨hd, hm, ha⟩, hn, -⟩ := h
  simp only [Step.needs, reduceCtorEq, if_false] at hm ha
  unfold Ctx.needsOn Ctx.needs Ctx.needList at hn
  simp only [Step.attemptNo, hr, List.all_nil, if_true, Option.map_eq_some_iff, Prod.mk.injEq] at hn
  obtain ⟨_, _, _, hv⟩ := hn
  have hv' : pub.vals = [] := List.map_eq_nil_iff.1 hv.symm
  obtain ⟨D, hD⟩ : ∃ D, pub.deals = [D] := List.length_eq_one_iff.1 hl
  refine ⟨D, ?_, hd 0 D (by simp [hD])⟩
  cases pub
  simp_all

def badGiveB (c : Ctx Z Z ℕ) (σ : St) (s : Sd) : Bool :=
  σ.net.any fun y => match y.x.2 with
    | .give s' j v => decide (s' = s) && σ.procs.all fun x => x.mem.all fun f => match f with
      | .held (.deal s'' 1 D) => !decide (s'' = s) || s.positions.all fun i => !decide (s.party i = some y.p) ||
          !decide (v = c.giveVals Faults.none s ⟨[D], [], none, []⟩ j (c.truePt s i))
      | _ => true
    | _ => false

theorem offForm_of_badGive {s : Sd} (hr : ∀ η, c.circ.reads s η .give = []) (h : badGiveB c σ s = true) :
    c.OffForm Faults.none σ s := by
  obtain ⟨⟨pid, p, q, m⟩, hy, h⟩ := List.any_eq_true.1 h
  cases m <;> simp only [Bool.false_eq_true] at h
  case give s' j v =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    refine Or.inr ⟨_, hy, j, v, rfl, fun ⟨_, i, pub, hi, hP, hv⟩ => ?_⟩
    obtain ⟨D, rfl, x, hx, hf⟩ := presc_give hr hP
    have := h x hx _ hf
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_true_eq_false, false_or,
      List.all_eq_true] at this
    have hs := position_of_party hi
    have := this i (List.mem_range'_1.2 ⟨hs.1, by simp only [Sid.n]; omega⟩)
    simp only [hi, not_true_eq_false, false_or] at this
    exact this hv

theorem not_keyHidden {s : Sd} (ho : c.OffForm Faults.none σ s ∨ σ.TwoReads s) (hj : σ.Joined s)
    (hg : s.origin.hd.kind = .keygen) (hgj : σ.Joined s.origin) (hn : s.f < s.n) : ¬ c.KeyHidden Faults.none σ := by
  intro hK
  have hp : c.Knows Faults.none σ (.pairs s) := by
    refine Ctx.Knows.pairsOfPts (positionSet_first hn) (by simp) fun l _ => ?_
    rcases ho with h | h
    · exact .sptOff h
    · exact .sptTwo h
  exact (hK s.origin hg hgj).1 (.valOfPairs hj hp)

def originB (σ : St) (s : Sd) : Bool :=
  joinedB σ s && joinedB σ s.origin && decide (s.origin.hd.kind = .keygen ∧ s.f < s.n)

theorem not_keyHidden_of {s : Sd} (ho : c.OffForm Faults.none σ s ∨ σ.TwoReads s) (h : originB σ s = true) :
    ¬ c.KeyHidden Faults.none σ := by
  simp only [originB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, h3⟩, h4, h5⟩ := h
  exact not_keyHidden ho (joinedB_sound h2) h4 (joinedB_sound h3) h5

def keyB (σ : St) (s : Sd) (st : Step) : Bool := sentB σ s st && originB σ s

theorem not_keyHidden_of_sent {s : Sd} {st : Step} (h : keyB σ s st = true)
    (hno : ∀ pub, ¬ c.Prescribed Faults.none σ s st pub) : ¬ c.KeyHidden Faults.none σ := by
  simp only [keyB, Bool.and_eq_true] at h
  exact not_keyHidden_of (.inl (offForm_of_sent h.1 hno)) h.2

theorem not_prescribed_attempt {s : Sd} {st : Step} {r : ℕ} (hr : st.attemptNo = some r)
    (hrun : ∀ η V, c.runsAttempt Faults.none s η (c.liveAttempts s η V) V st = false) (pub : Pub ℕ Z) :
    ¬ c.Prescribed Faults.none σ s st pub := by
  intro h
  obtain ⟨-, -, hn, -⟩ := h
  unfold Ctx.needsOn Ctx.needs at hn
  simp only at hn
  split_ifs at hn
  obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.1 hn
  unfold Ctx.servedBy at hz
  rw [hr] at hz
  simp only [hrun, Bool.false_eq_true, if_false] at hz
  cases hz

def twoB (σ : St) (s : Sd) (r : ℕ) : Bool :=
  σ.procs.any fun x => x.mem.any fun y => match y with
    | .used s' st _ pub => decide (s' = s ∧ st.attemptNo = some r) && σ.procs.any fun x' => x'.mem.any fun y' =>
        match y' with
        | .used s'' st' _ pub' => decide (s'' = s ∧ st'.attemptNo = some r ∧ pub.msgs.length ≠ pub'.msgs.length)
        | _ => false
    | _ => false

theorem twoB_sound {s : Sd} {r : ℕ} (h : twoB σ s r = true) : ∃ st st' run run' pub pub', st.attemptNo = some r ∧
    st'.attemptNo = some r ∧ σ.Had (.used s st run pub) ∧ σ.Had (.used s st' run' pub') ∧
    pub.msgs.length ≠ pub'.msgs.length := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  cases y <;> simp only [Bool.false_eq_true] at h
  case used s' st run pub =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h1⟩, h⟩ := h
    obtain ⟨x', hx', h⟩ := List.any_eq_true.1 h
    obtain ⟨y', hy', h⟩ := List.any_eq_true.1 h
    cases y' <;> simp only [Bool.false_eq_true] at h
    case used s'' st' run' pub' =>
      simp only [decide_eq_true_eq] at h
      obtain ⟨rfl, h2, h3⟩ := h
      exact ⟨st, st', run, run', pub, pub', h1, h2, ⟨x, hx, hy⟩, ⟨x', hx', hy'⟩, h3⟩

theorem twoReads_of {s : Sd} {r : ℕ} (h : twoB σ s r = true) : σ.TwoReads s := by
  obtain ⟨st, st', run, run', pub, pub', h1, h2, h3, h4, h5⟩ := twoB_sound h
  exact Or.inl ⟨st, st', run, run', pub, pub', h3, h4, Or.inr (Or.inr (Or.inl ⟨r, h1, h2, h5⟩))⟩

def twoResultsB (σ : St) (s : Sd) (j : ℕ) : Bool :=
  σ.procs.any fun x => x.mem.any fun y => match y with
    | .result s' j' a => decide (s' = s ∧ j' = j) && x.mem.any fun y' => match y' with
        | .result s'' j'' b => decide (s'' = s ∧ j'' = j ∧ a ≠ b)
        | _ => false
    | _ => false

theorem not_oneSignature {s : Sd} {j : ℕ} (h : twoResultsB σ s j = true) : ¬ σ.OneSignature := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  cases y <;> simp only [Bool.false_eq_true] at h
  case result s' j' a =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    obtain ⟨y', hy', h⟩ := List.any_eq_true.1 h
    cases y' <;> simp only [Bool.false_eq_true] at h
    case result s'' j'' b =>
      simp only [decide_eq_true_eq] at h
      obtain ⟨rfl, rfl, hne⟩ := h
      exact fun hO => hne (hO _ _ _ _ ⟨x, hx, hy⟩ ⟨x, hx, hy'⟩)

def pastB (σ : St) (s : Sd) (m : ℕ) : Bool :=
  σ.procs.any fun x => x.mem.any fun y => match y with
    | .used s' st _ _ => decide (s' = s ∧ ∃ r ∈ st.attemptNo, m ≤ r)
    | _ => false

theorem not_planUse {s : Sd} {m : ℕ} (hm : ∀ s, c.circ.maxAttempts s = m) (h : pastB σ s m = true) :
    ¬ c.PlanUse Faults.none σ := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  cases y <;> simp only [Bool.false_eq_true] at h
  case used s' st run pub =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, r, hr, hle⟩ := h
    intro hP
    obtain ⟨-, -, h1, h2, -⟩ := hP.1 s' st run pub r ⟨x, hx, hy⟩ hr
    rw [hm] at h2
    omega

def badReadB (c : Ctx Z Z ℕ) (σ : St) (j : ℕ) : Bool :=
  σ.procs.any fun x => x.mem.any fun y => match y with
    | .holds o => decide (j ∈ o.sid.positions') && (o.body.committee.party j).any fun p => !c.cor p &&
        (c.readShare p o j).any fun sh => !c.sharePass Faults.none o j sh
    | _ => false

theorem not_outputsTrue {j : ℕ} (hb : c.BitsOk) (h : badReadB c σ j = true) : ¬ c.OutputsTrue Faults.none σ := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  cases y <;> simp only [Bool.false_eq_true] at h
  case holds o =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hj, p, hp, hc, sh, hr, hs⟩ := h
    intro hO
    obtain ⟨-, -, ys, -, -, sh', ⟨-, hT⟩, hread⟩ := hO hb o ⟨x, hx, hy⟩
    rw [hread j p hp hc, Option.some.injEq] at hr
    rw [← hr, hT j hj] at hs
    cases hs

def twoKeysB (σ : St) : Bool :=
  σ.procs.any fun x => x.mem.any fun y => match y with
    | .holds o => σ.procs.any fun x' => x'.mem.any fun y' => match y' with
      | .holds o' => decide (o.sid.origin = o'.sid.origin ∧ o.body.key.isSome ∧ o'.body.key.isSome ∧
          o.body.key ≠ o'.body.key)
      | _ => false
    | _ => false

theorem not_oneKey' (hb : c.BitsOk) (h : twoKeysB σ = true) : ¬ c.OneKey σ := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  cases y <;> simp only [Bool.false_eq_true] at h
  case holds o =>
    obtain ⟨x', hx', h⟩ := List.any_eq_true.1 h
    obtain ⟨y', hy', h⟩ := List.any_eq_true.1 h
    cases y' <;> simp only [Bool.false_eq_true] at h
    case holds o' =>
      simp only [decide_eq_true_eq, Option.isSome_iff_exists] at h
      obtain ⟨ho, ⟨a, ha⟩, ⟨b, hb'⟩, hne⟩ := h
      intro hO
      have := (hO hb).2 o o' a b ⟨x, hx, hy⟩ ⟨x', hx', hy'⟩ ho ha hb'
      rw [ha, hb', this] at hne
      exact hne rfl

def ackedB (c : Ctx Z Z ℕ) (σ : St) (s : Sd) (j : ℕ) : Bool :=
  joinedB σ s && decide (s.hd.kind ≠ .sign) && c.honest' s j &&
    σ.sigs.any (fun y => match y.x with
      | .ack s' _ _ => decide (s' = s ∧ s.party' j = some y.p)
      | _ => false) &&
    σ.procs.all fun x => x.mem.all fun y => match y with
      | .held e => !decide ((e.dec.map (·.1)) = some s)
      | _ => true

theorem not_sharesCounted_ack {s : Sd} {j : ℕ} (h : ackedB c σ s j = true) : ¬ c.SharesCounted Faults.none σ := by
  simp only [ackedB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hj, hk⟩, hh⟩, ⟨⟨pid, p, b⟩, hy, hb⟩⟩, hnone⟩ := h
  cases b <;> simp only [Bool.false_eq_true] at hb
  case ack s' r z =>
    simp only [decide_eq_true_eq] at hb
    obtain ⟨rfl, hp⟩ := hb
    have hno : ∀ e, σ.Had (.held e) → (e.dec.map (·.1)) ≠ some s' := fun e ⟨x, hx, he⟩ => by
      have := hnone x hx _ he
      simpa using this
    have hK : c.Knows Faults.none σ (.share s' j) := by
      refine .shareAcked (r := r) (z := z) ⟨_, hy, rfl, rfl⟩ hp fun hE => ?_
      obtain ⟨pub, hP, -⟩ := hE
      obtain ⟨hl, hheld, -⟩ := hP
      obtain ⟨D, hD⟩ : ∃ D, pub.deals[0]? = some D := by
        cases e : pub.deals with
        | nil => rw [e] at hl; cases hl
        | cons D _ => exact ⟨D, rfl⟩
      exact hno _ (hheld.1 0 D hD) (by simp [Entry.dec])
    intro hS
    obtain ⟨acks, hf, -⟩ := hS s' j (joinedB_sound hj) hk hh hK
    exact hno _ hf (by simp [Entry.dec])

def revealedB (c : Ctx Z Z ℕ) (σ : St) (s : Sd) (j : ℕ) : Bool :=
  joinedB σ s && decide (s.hd.kind ≠ .sign ∧ s.a' = 0) && c.honest' s j &&
    σ.procs.any fun x => x.mem.any fun y => match y with
      | .used s' .coms _ pub => decide (s' = s ∧ j ∈ unacked s (pub.acks.getD []))
      | _ => false

theorem not_sharesCounted_open {s : Sd} {j : ℕ} (h : revealedB c σ s j = true) : ¬ c.SharesCounted Faults.none σ := by
  simp only [revealedB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨hj, hk, ha⟩, hh⟩, x, hx, y, hy, h⟩ := h
  cases y <;> try simp only [Bool.false_eq_true] at h
  case used s' st run pub =>
    cases st <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hu⟩ := h
    intro hS
    obtain ⟨acks, -, hu', hl⟩ := hS s' j (joinedB_sound hj) hk hh (.shareOpened ⟨x, hx, hy⟩ hu)
    rw [ha] at hl
    have := List.length_pos_of_mem hu'
    omega

end Wit

end Gyre.Async

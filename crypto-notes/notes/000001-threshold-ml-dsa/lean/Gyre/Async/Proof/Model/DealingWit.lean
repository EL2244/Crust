import Gyre.Async.Witness.Model.Run
import Gyre.Async.Witness.Model.Test

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def testForms (s : Sd) (prev : List Shape) (k : ℕ) : Form Z Z Val :=
  if prev = [] ∧ 0 < s.chunks then ⟨LinearMap.proj (Val.opn 0), 0⟩
  else if k = 1 ∧ 0 < circ.rows s prev then ⟨LinearMap.proj (Val.a 0), 0⟩ else ⟨0, 0⟩

def ctxFrom (k : ℕ) : Ctx Z Z ℕ :=
  { ctx with
    cor := fun p => decide (k ≤ p)
    dealTag := fun sts => (sts.map (·.2.count)).sum
    nmask := fun _ _ => 1
    masked := fun _ _ _ _ _ x => [x (.a 0) - x (.mask 0)]
    forms := fun s _ prev _ _ _ j => testForms s prev j }

theorem goodFrom (k : ℕ) : (ctxFrom k).Good :=
  { good with
    complete := by
      intro s i prev N roots x h
      by_cases hs : prev = [] ∧ 0 < s.chunks
      · simpa [ctxFrom, testForms, hs, Form.ev] using (h hs.1 0 hs.2).1
      · simp [ctxFrom, testForms, hs, Form.ev]
    forms_dealt := by
      intro s i prev N roots ms j x y h
      simp only [ctxFrom, testForms]
      split
      · next hs => exact h _ (by simp [Ctx.layout, hs.1, hs.2])
      · split
        · next hj => exact h _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.2 ⟨0, List.mem_range.2 hj.2, rfl⟩)))
        · rfl }

abbrev ctxD : Ctx Z Z ℕ := ctxFrom 3

theorem preFrom (k : ℕ) : PreFree (ctxFrom k) := fun s η j => preFree s η j

def someB (σ : St) (p : Fact ℕ Z → Bool) : Bool := σ.procs.any fun x => x.mem.any p

theorem someB_sound {σ : St} {p : Fact ℕ Z → Bool} (h : someB σ p = true) : ∃ y, σ.Had y ∧ p y = true := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  exact ⟨y, ⟨x, hx, hy⟩, h⟩

theorem fails_from {k : ℕ} {F : Faults} {ps : List (St → List Ac)} {p : St → Bool} {Q : St → Prop}
    (h : playK (ctxFrom k) F ps State.init (fun σ => noLuckIn (ctxFrom k) σ && p σ) = true)
    (hQ : ∀ σ, p σ = true → ¬ Q σ) : (ctxFrom k).Fails F Q :=
  fails_of_run (goodFrom k) (preFrom k) h hQ

/-- `runK`, where the later steps are evaluated as a value of their own. -/
def runSteps (c : Ctx Z Z ℕ) (F : Faults) (acts : List Ac) : St → (St → Bool) → Bool :=
  List.rec (fun σ k => k σ) (fun a _ ih σ k => stepK c F a σ fun τ => ih τ k && true) acts

/-- `playK` over `runSteps`. -/
def playSteps (c : Ctx Z Z ℕ) (F : Faults) (ps : List (St → List Ac)) : St → (St → Bool) → Bool :=
  List.rec (fun σ k => k σ) (fun p _ ih σ k => fN σ.net.length fun n => runSteps c F (p σ) σ fun σ1 =>
    runSteps c F (sendsNew σ1) σ1 fun σ2 => runSteps c F (arrivalsAll n σ2) σ2 fun τ => ih τ k) ps

theorem playK_steps (c : Ctx Z Z ℕ) (F : Faults) (ps : List (St → List Ac)) : playK c F ps = playSteps c F ps := by
  simp only [playK, playSteps, runK, runSteps, Bool.and_true]

def fourSid : Sd := ⟨⟨0, .keygen, committee1, 5, 1, [some 0, some 1, some 2, some 9]⟩, []⟩

def dl (a : ℕ) (y : DealAct ℕ Z) : Ac := .loc a (.deal y)

def sentBy (s : Sd) (j a : ℕ) (pay : Pay ℕ Z) : Ac := .inject a (j - 1) (.frame ⟨s, j, j + 5, a + 1, a, pay⟩)

def joinBy (s : Sd) (as : List ℕ) : St → List Ac := fun _ =>
  as.flatMap fun a => [.start a 0, .approve a (.committee s.committee), .approve a (.task .keygen 5 none s.committee s.committee),
    .read a 0 (.opn s), .loc a (.join s)]

def dealBy (s : Sd) (b a : ℕ) : Ac := dl a (.deal s b (keys a) [(a + 1) % 3 + 1])

def testBy (σ : St) (s : Sd) (b a : ℕ) (ds : List ℕ) : List Ac :=
  (ds.filterMap fun i => ((σ.procs[a]?).bind (·.firstHd s b i)).map fun H => dl a (.good s i H)) ++ [dl a (.state s b)]

def hdOf (σ : St) (s : Sd) (b a : ℕ) : Header ℕ Z := ((σ.procs[a]?).bind (·.dealtHd s b)).getD ⟨[], [], [], [], []⟩

def saidBy (s : Sd) (b j count : ℕ) (about : List (Option (Say ℕ Z))) : Stmt ℕ Z := ⟨s, b, j, j + 5, count, about⟩

def lastOf (σ : St) (s : Sd) (b : ℕ) (hs : List ℕ) : Stmts ℕ Z :=
  hs.filterMap fun h => ((σ.procs[h - 1]?).bind (·.lastSaid s b)).map fun st => (h, st)

def fourHd (s : Sd) : Header ℕ Z := ctxD.mkHeader s 4 [] [1] (keys 3) []

def bend (H : Header ℕ Z) (l : ℕ) : Header ℕ Z :=
  { H with roots := H.roots.modify (l - 1) fun r => r.modify 0 fun lf => { lf with part := lf.part + 1 } }

def fourDeals (s : Sd) (H : Header ℕ Z) (a : ℕ) : Ac :=
  sentBy s 4 a (.deal H (Ctx.keyOf (keys 3) (a + 1)) (ctxD.mkItem s 4 [] [1] (keys 3) [] (a + 1)))

def opening4 (more : List Ac) : List (St → List Ac) :=
  [joinBy fourSid [0, 1, 2], fun _ => more ++ each fun a => [sentBy fourSid 4 a .hello, dealBy fourSid 1 a]]

def holding4 (st : St → Stmt ℕ Z) : List (St → List Ac) :=
  deciding (fun _ => fourSid) (.deal 1) fun σ => .deal fourSid 1 (lastOf σ fourSid 1 [1, 2, 3] ++ [(4, st σ)])

def badHd : Header ℕ Z := bend (fourHd fourSid) 3

def badSays : Stmt ℕ Z := saidBy fourSid 1 4 1 [none, none, none, some ⟨badHd, true, true⟩]

def badDeal : List (St → List Ac) :=
  opening4 [fourDeals fourSid badHd 0, fourDeals fourSid badHd 1] ++
  [fun σ => each fun a => sentBy fourSid 4 a (.stmt badSays) :: testBy σ fourSid 1 a ([1, 2, 3, 4].erase (a + 1)),
    fun _ => each fun a => ([1, 2, 3] ++ if a < 2 then [4] else []).map fun i => dl a (.ask fourSid 1 i),
    fun _ => each fun a => ([1, 2, 3].map fun h => dl a (.answer fourSid 1 h)) ++
      if a < 2 then [sentBy fourSid 4 a (.answer 1 [] (Ctx.leafAt fourSid badHd 3 (a + 1)).toList)] else [],
    fun _ => each fun a => ([1, 2, 3].map fun i => dl a (.forward fourSid 1 i 4)) ++
      (if a < 2 then [dl a (.forward fourSid 1 4 3)] else []) ++ [dl a (.state fourSid 1)]] ++
  holding4 fun _ => badSays

def badRepair : List (St → List Ac) :=
  [fun _ => [dl 2 (.rebuild fourSid 1 4 [1, 2])],
    fun _ => [0, 1].flatMap fun a => [dl a (.confirm fourSid 1 4 3), dl a (.help fourSid 1 4)]]

def badRelay : List (St → List Ac) := [fun _ => each fun a => [dl a (.relay fourSid 1 4 3 [1, 2])]]

def complaintOn (i : ℕ) : Fact ℕ Z → Bool
  | .made s _ (.complaint i' b _) => decide (s = fourSid ∧ i' = i ∧ b = 1)
  | _ => false

def helpOn (i : ℕ) : Fact ℕ Z → Bool
  | .made s _ (.help i' b ..) => decide (s = fourSid ∧ i' = i ∧ b = 1)
  | _ => false

def relayOn (i : ℕ) : Fact ℕ Z → Bool
  | .made s _ (.relay i' b _) => decide (s = fourSid ∧ i' = i ∧ b = 1)
  | _ => false

theorem relayOn_sound {σ : St} {i : ℕ} (h : someB σ (relayOn i) = true) :
    ∃ l xs, σ.Had (.made fourSid l (.relay i 1 xs)) := by
  obtain ⟨y, hy, h⟩ := someB_sound h
  unfold relayOn at h
  split at h
  · obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true h
    exact ⟨_, _, hy⟩
  · cases h

theorem complaintOn_sound {σ : St} {i : ℕ} (h : someB σ (complaintOn i) = true) :
    ∃ l lvs, σ.Had (.made fourSid l (.complaint i 1 lvs)) := by
  obtain ⟨y, hy, h⟩ := someB_sound h
  unfold complaintOn at h
  split at h
  · obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true h
    exact ⟨_, _, hy⟩
  · cases h

theorem helpOn_sound {σ : St} {i : ℕ} (h : someB σ (helpOn i) = true) :
    ∃ l k lf, σ.Had (.made fourSid l (.help i 1 k lf)) := by
  obtain ⟨y, hy, h⟩ := someB_sound h
  unfold helpOn at h
  split at h
  · obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true h
    exact ⟨_, _, _, hy⟩
  · cases h

def calmSays (done : Bool) (σ : St) : Stmt ℕ Z :=
  saidBy fourSid 1 4 1 [some ⟨hdOf σ fourSid 1 0, true, done⟩, some ⟨hdOf σ fourSid 1 1, true, false⟩,
    some ⟨hdOf σ fourSid 1 2, true, false⟩, none]

def lagStart : List (St → List Ac) :=
  opening4 [] ++ [fun σ => each fun a => sentBy fourSid 4 a (.stmt (calmSays true σ)) ::
    testBy σ fourSid 1 a (if a = 2 then [2] else [1, 2, 3].erase (a + 1))]

def lagAsk : List (St → List Ac) :=
  [fun _ => [dl 0 (.ask fourSid 1 1), dl 1 (.ask fourSid 1 1)],
    fun _ => [dl 0 (.answer fourSid 1 1), dl 0 (.answer fourSid 1 2)],
    fun _ => [0, 1].flatMap fun a => [dl a (.forward fourSid 1 1 3), dl a (.state fourSid 1)]]

def lagRebuild : List (St → List Ac) := holding4 (calmSays true) ++ [fun _ => [dl 2 (.rebuild fourSid 1 1 [1, 2])]]

end BoxD

end Gyre.Async

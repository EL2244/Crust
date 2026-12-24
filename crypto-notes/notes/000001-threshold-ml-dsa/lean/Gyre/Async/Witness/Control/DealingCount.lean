import Gyre.Async.Witness.Control.DealingHeader

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def usedFewB (σ : St) : Bool :=
  joinedB σ fourSid && someB σ fun y => match y with
    | .used s _ _ pub => decide (s = fourSid) && pub.deals.zipIdx.any fun z =>
        decide ((Ctx.counted Faults.none s (z.2 + 1) z.1).length < s.t)
    | _ => false

theorem not_pairsHidden (σ : St) (h : usedFewB σ = true) : ¬ ctxD.PairsHidden Faults.none σ := by
  intro hP
  rw [usedFewB, Bool.and_eq_true] at h
  obtain ⟨y, hy, h1⟩ := someB_sound h.2
  split at h1
  · rw [Bool.and_eq_true] at h1
    obtain rfl := of_decide_eq_true h1.1
    obtain ⟨z, hz, h2⟩ := List.any_eq_true.1 h1.2
    exact ((hP _ (joinedB_sound h.1)).1 1 (by decide)).1
      (.sptFew hy (List.mem_zipIdx_iff_getElem?.1 hz) (of_decide_eq_true h2))
  · cases h1

def twoSays (σ : St) : Stmt ℕ Z :=
  saidBy fourSid 1 4 1 [some ⟨hdOf σ fourSid 1 0, true, false⟩, some ⟨hdOf σ fourSid 1 1, true, false⟩, none,
    some ⟨fourHd fourSid, true, true⟩]

def fewPhases (more : List Ac) (as : List ℕ) : List (St → List Ac) :=
  opening4 more ++
  [fun σ => each fun a => testBy σ fourSid 1 a ([1, 2].erase (a + 1) ++ if a ∈ as then [4] else [])] ++
  holding4 twoSays ++ [fun _ => [ar 0 (.part fourSid (.pre 0))]]

theorem pairsHidden_needs_dones : ctxD.Fails (Faults.only .countShort) (ctxD.PairsHidden Faults.none) :=
  fails_from (ps := fewPhases [fourDeals fourSid (fourHd fourSid) 0] [0]) (p := usedFewB) (by decide +kernel)
    not_pairsHidden

theorem pairsHidden_needs_allGood : ctxD.Fails (Faults.only .countSomeGood) (ctxD.PairsHidden Faults.none) :=
  fails_from (ps := fewPhases [fourDeals fourSid (fourHd fourSid) 0] [0]) (p := usedFewB) (by decide +kernel)
    not_pairsHidden

theorem pairsHidden_needs_oneHeader : ctxD.Fails (Faults.only .countAnyHeader) (ctxD.PairsHidden Faults.none) :=
  fails_from (ps := fewPhases [fourDeals fourSid (fourHd fourSid) 0, otherDeals 4 1, otherDeals 5 2] [0, 1, 2])
    (p := usedFewB) (by decide +kernel) not_pairsHidden

def replayPhases : List (St → List Ac) :=
  opening4 [] ++ [fun σ => each fun a => testBy σ fourSid 1 a ([1, 2, 3].erase (a + 1))] ++ holding4 (calmSays false) ++
  deciding (fun _ => fourSid) (.deal 2)
    (fun σ => .deal fourSid 2 (lastOf σ fourSid 1 [1, 2, 3] ++ [(4, calmSays false σ)])) ++
  [fun _ => [ar 0 (.fallback fourSid), ar 0 (.mulSend fourSid (.pre 0) [1, 5, 9, 13])]]

theorem pairsHidden_needs_number : ctxD.Fails (Faults.only .stmtAnyDealing) (ctxD.PairsHidden Faults.none) :=
  fails_from (ps := replayPhases) (p := usedFewB) (by decide +kernel) not_pairsHidden

def lowSid : Sd := ⟨⟨0, .keygen, ⟨[3, 0, 1, 2], 1, 3⟩, 5, 1, [some 9, some 0, some 1, some 2]⟩, []⟩

def fromOne (a : ℕ) (pay : Pay ℕ Z) : Ac := .inject a 3 (.frame ⟨lowSid, 1, 9, a + 2, a, pay⟩)

def lowHd : Header ℕ Z := ctxD.mkHeader lowSid 1 [] [2] (keys 3) []

def madeHd : Header ℕ Z := bend (ctxD.mkHeader lowSid 2 [] [3] (keys 4) []) 1

def framesTwo (y : Say ℕ Z) (σ : St) : Stmt ℕ Z :=
  ⟨lowSid, 1, 1, 9, 1, [some ⟨lowHd, true, false⟩, some y, some ⟨hdOf σ lowSid 1 1, true, false⟩,
    some ⟨hdOf σ lowSid 1 2, true, false⟩]⟩

def framing (done : Bool) : List (St → List Ac) :=
  [joinBy lowSid [0, 1, 2],
    fun _ => each fun a => [fromOne a (.deal lowHd (Ctx.keyOf (keys 3) (a + 2))
      (ctxD.mkItem lowSid 1 [] [2] (keys 3) [] (a + 2))), dl a (.deal lowSid 1 (keys a) [(a + 1) % 3 + 2])],
    fun σ => each fun a => fromOne a (.stmt (framesTwo ⟨hdOf σ lowSid 1 0, true, false⟩ σ)) ::
      testBy σ lowSid 1 a ([1, 2, 3, 4].erase (a + 2)),
    fun _ => each fun a => [dl a (.state lowSid 1)]] ++
  deciding (fun _ => lowSid) (.deal 1) (fun σ => .deal lowSid 1 ((1, framesTwo ⟨madeHd, false, done⟩ σ) ::
    [0, 1, 2].filterMap fun a => ((σ.procs[a]?).bind (·.lastSaid lowSid 1)).map (a + 2, ·))) ++
  [fun _ => [fromOne 1 (.complaint 2 1 ((Ctx.rootOf madeHd 1).take 2))]]

theorem not_neverFails_low (σ : St) (h : someB σ (· = .failed lowSid 1 2 0) = true) : ¬ ctxD.NeverFails σ := fun hN => by
  obtain ⟨y, hy, e⟩ := someB_sound h
  exact absurd (hN.1 _ _ _ _ (of_decide_eq_true e ▸ hy)).1 (by decide)

theorem neverFails_needs_dones : ctxD.Fails (Faults.only .countShort) ctxD.NeverFails :=
  fails_from (ps := framing true ++ [fun _ => [dl 1 (.confirm lowSid 1 2 1)]]) (by decide +kernel) not_neverFails_low

theorem neverFails_needs_oneHeader : ctxD.Fails (Faults.only .countAnyHeader) ctxD.NeverFails :=
  fails_from (ps := framing false ++ [fun _ => [dl 1 (.confirm lowSid 1 2 1)]]) (by decide +kernel) not_neverFails_low

end BoxD

end Gyre.Async

import Gyre.Async.Witness.Control.BaseGate

namespace Gyre.Async

namespace ControlBase

open Gyre.Async.Wit

def colsBy (σ : St) (a : ℕ) (s : Sd) (st : Step) (j k : ℕ) : List (List Z) :=
  ((σ.procs[a]?).map fun x => List.zipWith
    (fun y1 y2 => [y1 - (j : Z) * ((y2 - y1) * nodes.inv (k - j)), (y2 - y1) * nodes.inv (k - j)])
    ((x.vecOf s j (11, some st, 1, 0)).getD []) ((x.vecOf s k (11, some st, 1, 0)).getD [])).getD []

def opens (s : Sd) (st : Step) (as : List ℕ) : List (St → List Ac) :=
  let js := as.map (positionOf s)
  [fun _ => as.map fun a => ar a (.toKings s st),
    fun σ => as.map fun a => ar a (.king s st js
      (((σ.procs[a]?).bind fun x => (x.vecOf s (positionOf s a) (10, some st, 1, 0)).map (·.length)).getD 0)),
    fun σ => as.map fun a => ar a (.opened s st js (colsBy σ a s st (js.getD 0 0) (js.getD 1 0)))]

def decides (s : Sd) (k : Dec) (e : St → Entry ℕ Z) (as : List ℕ) : List (St → List Ac) :=
  [fun σ => echoes s k (e σ) as, fun _ => holds s k as]

def toFix (s : Sd) (as js : List ℕ) : List (St → List Ac) :=
  stated (fun _ => s) as ++ decides s (.deal 1) (fun σ => dealA σ s as []) as ++
  [fun _ => as.flatMap fun a => gives s a js,
    fun _ => as.flatMap fun a => [.loc a (.out (.decode s (as.map (positionOf s)))), .loc a (.out (.ack s))]] ++
  decides s .fix (fun σ => .fix s (acksOf σ s)) as

def shows (s : Sd) (as : List ℕ) : St → List Ac := fun _ => as.map fun a => .loc a (.out (.endorse s))

def keeps (s : Sd) (a : ℕ) (js : List ℕ) : St → List Ac := fun σ =>
  ((madeOut σ s).map fun o => [.loc a (.out (.holdOut o s.committee js))]).getD []

def toHeld (s : Sd) (js ks : List ℕ) : List (St → List Ac) :=
  toFix s [0, 1, 2] js ++ opens s .coms [0, 1, 2] ++ [shows s [0, 1, 2], keeps s 0 ks]

def heldB (σ : St) (p : Out ℕ Z → Bool) : Bool :=
  anyB σ fun y => match y with
    | .holds o => p o
    | _ => false

theorem heldB_sound {σ : St} {p : Out ℕ Z → Bool} (h : heldB σ p = true) : ∃ o, σ.Had (.holds o) ∧ p o = true := by
  obtain ⟨y, hy, h⟩ := anyB_sound h
  split at h
  · exact ⟨_, hy, h⟩
  · cases h

def noKeygen : Sd := keygen committee2 [some 7, some 8, some 9]

def madeUp : Out ℕ Z :=
  ⟨noKeygen, committee2, some (1, 2), [[(0, 6)], [(0, 7)], [(0, 8)]], [.shown [(6, 0)], .shown [(7, 0)], .shown [(8, 0)]]⟩

def fromMadeUp : Sd := ⟨⟨0, .reshare, committee2, 6, 1, [some 0, some 1, some 2]⟩, madeUp.chain⟩

def madeUpB (σ : St) : Bool :=
  heldB σ (fun o => decide (o.sid.origin = noKeygen ∧ o.body.key = some (1, 2))) && allB σ fun y => match y with
    | .joined s .. => decide (s ≠ noKeygen)
    | _ => true

theorem outputsTrue_needs_held : one3.Fails (Faults.only .joinUnheld) (one3.OutputsTrue Faults.none) :=
  fails (ps := [fun _ => starts [0, 1, 2] ++ joins fromMadeUp [0, 1, 2]] ++ toHeld fromMadeUp [1, 2, 3] [1, 2])
    (t := madeUpB) (by decide +kernel) fun σ h hO => by
      rw [madeUpB, Bool.and_eq_true] at h
      obtain ⟨o, ho, e⟩ := heldB_sound h.1
      obtain ⟨j, sh, hj⟩ := (hO (par_bitsOk _) o ho).2.1
      exact of_decide_eq_true (allB_sound h.2 hj) (of_decide_eq_true e).1

def fromNothing : Sd := ⟨⟨0, .reshare, committee2, 6, 1, [some 0, some 1, some 2]⟩, []⟩

theorem outputsTrue_needs_form : one3.Fails (Faults.only .openNoOutput) (one3.OutputsTrue Faults.none) :=
  fails (ps := [fun _ => starts [0, 1, 2] ++ joins fromNothing [0, 1, 2]] ++ toHeld fromNothing [1, 2, 3] [1, 2])
    (t := fun σ => heldB σ fun o => decide (o.sid.origin.hd.kind ≠ .keygen)) (by decide +kernel) fun σ h hO => by
      obtain ⟨o, ho, e⟩ := heldB_sound h
      exact of_decide_eq_true e (hO (par_bitsOk _) o ho).1

def gTwice : Sd := keygen ⟨[0, 0, 1, 2], 1, 3⟩ [some 0, none, some 1, some 2]

def falseShareB (σ : St) : Bool :=
  heldB σ fun o => decide (o.body.committee.party 1 = some 0 ∧ 1 ∈ o.sid.positions') &&
    (one3.readShare 0 o 1).any fun sh => !one3.sharePass Faults.none o 1 sh

theorem outputsTrue_needs_distinct : one3.Fails (Faults.only .committeeRepeats) (one3.OutputsTrue Faults.none) :=
  fails (ps := [fun _ => starts [0, 1, 2] ++ joins gTwice [0, 1, 2]] ++ toHeld gTwice [2, 3, 4] [3, 4])
    (t := falseShareB) (by decide +kernel) fun σ h hO => by
      obtain ⟨o, ho, e⟩ := heldB_sound h
      obtain ⟨-, -, ys, -, -, sh, hT, hR⟩ := hO (par_bitsOk _) o ho
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      rw [hR 1 0 e.1.1 rfl, Option.any_some, hT.2 1 e.1.2] at e
      exact absurd e.2 (by decide)

end ControlBase

end Gyre.Async

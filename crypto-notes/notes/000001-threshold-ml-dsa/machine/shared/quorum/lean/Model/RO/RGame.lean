import Model.RO.RParty
namespace E2E.RO
open Lean.Grind MM Fields Classical Skel E2E
variable {K : Kem1}

section
variable (U : Setup) (s : RWorld K)
/-- The session rid can open: all its honest places have sent view tags on one th in a round of all places, or all have sent tags on
failed. Before that no wrapped message and no disclosure opens, and the premise below is not asked. -/
def Opens (hd : Head) (rid : Y) : Prop :=
  (U.par hd).hon (U.par hd).places ≠ [] ∧
  ((∃ r th, ∀ i ∈ (U.par hd).hon (U.par hd).places, .tagged hd rid i r th ∈ s.log) ∨
    ∀ i ∈ (U.par hd).hon (U.par hd).places, .failed hd rid i ∈ s.log)
/-- specs/moulin-majority.md, section 15: a party is good in a session if it is never corrupted, no second run ever has its nonce, in this process or another, and
no second process ever holds any state of the session but the stored share, before or after it. procs lists all processes that
ever were, and a process keeps its nonce. A snapshot that never resumed is no process. -/
def GoodParty (hd : Head) (rid : Y) (i : Id) : Prop :=
  ∃ (h : Nat) (P : RProc K), s.procs[h]? = some P ∧ h ∉ s.idle ∧ P.hd = hd ∧ P.rid = some rid ∧ P.i = i ∧
    ∀ (h' : Nat) Q, s.procs[h']? = some Q → h' ∉ s.idle → Q.p = P.p → Q.nonce = P.nonce → h' = h
/-- The sets that carry a session: 2t − w holders of a batch, and all places of a key run. -/
def Supports (hd : Head) (L : List Id) : Prop :=
  if hd.kind = .batch then L.Nodup ∧ L ⊆ (U.par hd).S ∧ (U.com hd.desc).gap (U.par hd).S.length ≤ L.length else L = (U.par hd).places
/-- Each such set holds a good party. -/
def HoldsGood : Prop := ∀ hd rid L, Opens U s hd rid → Supports U hd L → ∃ i ∈ (U.par hd).hon L, GoodParty s hd rid i
/-- The parties of S that are corrupt or not good number less than b, or, in a resharing, those of the new committee less than b'. -/
def FewHits : Prop := ∀ hd rid, Opens U s hd rid →
  ((U.par hd).S.filter fun i => (U.par hd).C i ∨ ¬ GoodParty s hd rid i).length < (U.com hd.desc).b ∨
  (hd.kind = .reshare ∧ ((U.par hd).N.filter fun i => (U.par hd).C i ∨ ¬ GoodParty s hd rid i).length < (U.com hd.newDesc).b)
/-- What the proof needs of a good party: all processes at its place tag one th in each round, never send both tags on failed and
the echo committed (round 17, or 18 if packed), and use each item of a phase on one th. -/
def OneLine (rid : Y) (i : Id) : Prop :=
  (∀ hd hd' r th th', .tagged hd rid i r th ∈ s.log → .tagged hd' rid i r th' ∈ s.log → th = th') ∧
  (∀ hd hd' th, .failed hd rid i ∈ s.log → .tagged hd' rid i ((U.par hd').k + 8) th ∉ s.log) ∧
  ∀ a th th', .started rid i a th ∈ s.log → .started rid i a th' ∈ s.log → th = th'
def Borne : Prop := ∀ hd rid L, Opens U s hd rid → Supports U hd L → ∃ i ∈ (U.par hd).hon L, OneLine U s rid i
end

def RBorn (s : RWorld K) (k : Key) : Prop := ∃ hd p, .wrote hd p k ∈ s.log ∧ hd.kind = .keygen
/-- All honest ones among enough holders, t of them in A, have taken one request on M. -/
def RSigned (U : Setup) (s : RWorld K) (k : Key) (M : Bytes) : Prop :=
  ∃ hd rid k' th I ms, ∃ L : List Id, hd.kind = .batch ∧ hd.kh = some k' ∧ k'.pk = k.pk ∧ ms.length = 32 ∧ L.Nodup ∧ L ⊆ (U.par hd).S ∧
    (U.com hd.desc).need (U.par hd).S.length ≤ L.length ∧ (U.com hd.desc).t ≤ (L.filter (· ∈ inMask ms 16)).length ∧ (U.par hd).hon L ≠ [] ∧ ∀ i ∈ (U.par hd).hon L, .begun hd rid i th I (ms ++ M) ∈ s.log
abbrev RAdv (K : Kem1) (α : Type) := Env → Prog (RCmd K) (RAns K) α
/-- The adversary wins only if the premise pr on hits holds at the end. -/
noncomputable def rprog (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (pr : RWorld K → Prop) {α : Type} (A : RAdv K α)
    (fin : Env → α → RWorld K → BP K Bool) (E : Env) : BP K Bool :=
  ((A E).via (rctrl U cap E np named) {}).bind fun r => if pr r.2 then fin E r.1 r.2 else .ret false
noncomputable def rplay (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (pr : RWorld K → Prop) {α : Type} (A : RAdv K α)
    (fin : Env → α → RWorld K → BP K Bool) (S : Sys (BQ K) (BA K)) : Rat :=
  envLaw.E fun E => ((rprog U cap np named pr A fin E).out S).Pr id
noncomputable def rforged (exc : RWorld K → Key → Bytes → Prop) (E : Env) (o : Key × Bytes × Bytes) (s : RWorld K) : BP K Bool :=
  if RBorn s o.1 ∧ ¬ exc s o.1 o.2.1 then liftB (verifyProg E o.1 o.2.1 o.2.2) else .ret false
/-- The adversary names a party and one of its stored shares. -/
noncomputable def rguessed (_ : Env) (o : (Party × Nat) × Vec) (s : RWorld K) : BP K Bool :=
  .ret (decide (∃ d, (s.disk o.1.1)[o.1.2]? = some d ∧ Hit d.share o.2))
noncomputable def rkeyed (E : Env) (o : Key × (Nat → Int)) (s : RWorld K) : BP K Bool :=
  .ret (decide (RBorn s o.1 ∧ Short o.2 ∧ tOf (E.xa o.1.ρ) o.2 = o.1.t))

end E2E.RO

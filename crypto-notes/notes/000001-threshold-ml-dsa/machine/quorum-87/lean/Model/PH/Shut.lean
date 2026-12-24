import Model.PH.Fit
/-! Shares under keys: encrypted shares of responses, and the first values of parts. -/
namespace E2E
open MM Fields Classical Skel

def OnLineQ (R : Par) (F : Id → List Fq → Prop) : Prop := ∃ (fam : Nat → Id → Fq) (x : Nat → Fq),
  (∀ t, Fit ptQ R.f (R.hon R.S) (fam t) (x t)) ∧ ∀ j l, F j l → j ∈ R.hon R.S ∧ l = tab 1792 (fam · j)
def FitShut (U : Setup) (s : World) (v : VSt) : Prop := ∀ (n : Nat) r p (g : Nat), s.runs[n]? = some r →
  (OnLineQ (U.par r.hd) fun j l => ∃ st I L u a t c, s.Said n j (.v st I L) u ∧ phNo I = p ∧ L[g]? = some (a, t, c) ∧
    l = zShare (v.out n j) (v.key n j).sec ((nonces I).getD (g / 2) 0) c) ∧
  OnLine (U.par r.hd) fun j l => ∃ G I L u, s.Said n j (.row G I L) u ∧ phNo I = p ∧ g < (nonces I).length ∧
    l = (partOf G (v.out n j) I L g).take 1
/-- The chance of an event that reads the vault. -/
noncomputable def playV (U : Setup) (cap : Caps) {α : Type} (A : Adv α) (G : α → World → VSt → Prop) (S : Sys EngQ RunOut) : Rat :=
  envLaw.E fun E => ((((A E).via (ctrl U cap E false) {}).via (vault E) .init).out (low S cap.run)).Pr fun r => decide (G r.1.1 r.1.2 r.2)

namespace RO
variable {K : Kem1}
def OneKey (s : RWorld K) : Prop :=
  ∀ P ∈ s.procs, ∀ Q ∈ s.procs, P.hd.kind = .batch → Q.hd.kind = .batch → P.name = Q.name → P.hd.kh = Q.hd.kh
/-- The responses that living processes hold for challenge g. -/
def REncResp (U : Setup) (s : RWorld K) : Prop := OneKey s ∧ ∀ hd rid p g, OnLineQ (U.par hd) fun j l => ∃ P ∈ s.procs, ∃ φ ∈ P.phases,
  P.dead = false ∧ P.cs ≠ none ∧ P.hd = hd ∧ P.rid = some rid ∧ P.i = j ∧ phNo φ.I = p ∧ φ.r = 3 ∧ g < 2 * (nonces φ.I).length ∧
    l = zShare P.out P.share.sec ((nonces φ.I).getD (g / 2) 0) (φ.picks.getD g 0)
noncomputable def rlock (U : Setup) {α : Type} (_ : Env) (_ : α) (s : RWorld K) : BP K Bool := .ret (decide ¬ REncResp U s)
/-- The first values of the parts g that the answered replies give. -/
def RPart (U : Setup) (s : RWorld K) (o : List ((Nat × Nat × RReply × Bytes × Nat) × Nat × Nat × Vec)) : Prop := OneKey s ∧
  ((o.map (·.1.1)).Nodup → ∀ hd rid p g, OnLine (U.par hd) fun j l => ∃ e ∈ o, e.2.2.2.p ≠ [] ∧ ∃ P φ cs, s.procs[e.1.1]? = some P ∧
    P.hd = hd ∧ P.rid = some rid ∧ P.i = j ∧ P.cs = some cs ∧ P.phases[e.1.2.1]? = some φ ∧ phNo φ.I = p ∧ φ.r = 3 ∧ g < (nonces φ.I).length ∧
    l = (partOf ((U.par hd).partySlot j) P.out φ.I ((U.par hd).opens cs φ.I e.1.2.2.1.x.com.ents) g).take 1)
noncomputable def replay2 (l : List (Nat × Nat × RReply × Bytes × Nat)) :
    Prog (RCmd K) (RAns K) (List ((Nat × Nat × RReply × Bytes × Nat) × Nat × Nat × Vec)) := (replay l).map (l.zip ·)
end RO
end E2E

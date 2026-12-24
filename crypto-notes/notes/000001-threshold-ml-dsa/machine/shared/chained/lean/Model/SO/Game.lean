import Model.SO.Copy
namespace E2E.RO.Open
open MM Classical Skel E2E E2E.RO
variable {K : Kem1}

/-- The committee is within its bound (the body of Setup.fit). -/
def _root_.E2E.Cmt.Fit2 (c : Cmt) : Prop := 3 ≤ c.T ∧ c.T ≤ c.N ∧ c.N ≤ 128 ∧ (c.parties.filter c.cor).length ≤ c.f
/-- A party joins only if the formats hold (sizes in range), with the sizes of specs/moulin-majority.md, section 1. -/
def _root_.E2E.Cmt.Form (c : Cmt) : Prop := 3 ≤ c.T ∧ c.T ≤ c.N ∧ c.N ≤ 128
/-- A description that the parties take has at most f corrupt parties. -/
def _root_.E2E.Cmt.Within (c : Cmt) : Prop := c.Form → (c.parties.filter c.cor).length ≤ c.f
theorem _root_.E2E.Cmt.Within.fit {c : Cmt} (h : c.Within) (f : c.Form) : c.Fit2 := ⟨f.1, f.2.1, f.2.2, h f⟩
theorem _root_.E2E.Cmt.Fit2.form {c : Cmt} (h : c.Fit2) : c.Form := ⟨h.1, h.2.1, h.2.2.1⟩
/-- The test of the descriptions in a task. -/
def Forms (W : Nat → Cmt) (hd : Head) : Prop := (W hd.desc).Form ∧ (W hd.newDesc).Form
/-- p is an honest party of its committee. -/
def Honest (W : Nat → Cmt) (p : Party) : Prop := p.2.val < (W p.1).N ∧ (W p.1).cor p.2 = false
/-- An approval of a run goes toward a committee within its bound, and at a new party (the approval holds a key) from such a
committee. -/
def Allowed (W : Nat → Cmt) (p : Party) (a : RRAp) : Prop :=
  (W a.new).Within ∧ (p.1 = a.new → a.key.isSome → (W a.old).Within)
/-- An approval at a new party names a sharing that an honest party has stored by then: a new party starts only on a sharing that an
honest party stored, which the key file serves (specs/moulin-majority.md, section 14). -/
def Src (D : Party → List RDisk) (p : Party) (a : RRAp) : Prop :=
  p.1 = a.new → a.key.isSome → ∃ p', ∃ d ∈ D p', some d.name = a.name
/-- The task of a key generation or batch has no new description. -/
def Plain (hd : Head) : Prop := hd.kind ≠ .reshare → hd.newDesc = hd.desc

/-- RAdmit without its last test: it reads the party's own disk only. -/
def RAdmit1 (U : Pre) (s : RWorld K) (p : Party) (hd : Head) (name : Option Y) : Prop :=
  hd.S.Pairwise (· < ·) ∧ (∀ i ∈ hd.S, i.val < (U.com hd.desc).N) ∧ (U.com hd.desc).T ≤ hd.S.length ∧
  match hd.kind with
  | .keygen => p.1 = hd.desc ∧ hd.S = (U.com hd.desc).parties ∧ hd.K = 0 ∧ name = none ∧ hd.kh = none
  | .batch => (rloads s p hd name).isSome ∧ hd.K = 32 ∧ hd.kap ≠ 0 ∧ (hd.kap ≠ 0 → 2 ≤ hd.kap ∧
      2 * ((U.com hd.desc).f + hd.kap - 1) + 1 ≤ hd.S.length ∧ (U.com hd.desc).T ≤ hd.w ∧ hd.w ≤ hd.S.length)
  | .reshare => hd.K = 0 ∧ (U.com hd.desc).order < (U.com hd.newDesc).order ∧ ((rloads s p hd name).isSome ∨ p.1 = hd.newDesc)
/-- The step on a task (the case task of rstep), as a function of the own committee c, the verdict A of Admit, the setting R and
round 1 f. -/
noncomputable def taskStep (np : Nat) (s : RWorld K) (p : Party) (hd : Head) (name : Option Y) (c : Cmt) (A : Prop) (R : Par)
    (f : RWorld K → RP K) : RP K :=
  if ¬ (p.2.val < c.N ∧ c.cor p.2 = false ∧ A ∧ ∀ j ∈ keyPlaces R
      (if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2), R.C j → s.eks (partyAt hd j) ≠ none) then still s
  else if np ≤ s.procs.length then Prog.fail
  else if hd.kind = .batch then f s
  else match s.okRun.find? fun x => x.1 = p ∧ RGrants p hd name x.2 with
    | some x => f { s with okRun := s.okRun.erase x }
    | none => still s
/-- **The honest parties of the game with open descriptions.** Admit is the test of the forms and RAdmit1. The game ends if an honest operator is told to approve a run against the rule.
Corrupt operators approve anything, which has no effect on honest parties. -/
noncomputable def xstep (W : Nat → Cmt) (cap : Caps) (E : Env) (np : Nat) (named : Bool) (s : RWorld K) : RCmd K → RP K
  | .okRun p a => if ¬ Honest W p then still s else if Allowed W p a ∧ Src s.disk p a then rstep0 (ofW W) cap E np named s (.okRun p a)
      else Prog.fail
  | .task p hd name per seed => if Plain hd then taskStep np s p hd name (W p.1) (Forms W hd ∧ RAdmit1 (ofW W) s p hd name) (parOf W hd)
      fun t => rhello0 (ofW W) t p hd name per seed else still s
  | q => rstep0 (ofW W) cap E np named s q
noncomputable def xctrl (W : Nat → Cmt) (cap : Caps) (E : Env) (np : Nat) (named : Bool) (s : RWorld K) (q : RCmd K) : RP K :=
  xstep W cap E np named (s.wake q) q
/-- **The game with open descriptions**, over any store S: rplay with xctrl for rctrl. -/
noncomputable def wplay (W : Nat → Cmt) (cap : Caps) (np : Nat) (named : Bool) (pr : RWorld K → Prop) {α : Type} (A : RAdv K α)
    (fin : Env → α → RWorld K → BP K Bool) (S : Sys (BQ K) (BA K)) : Rat :=
  envLaw.E fun E => ((((A E).via (xctrl W cap E np named) {}).bind fun r => if pr r.2 then fin E r.1 r.2 else .ret false).out S).Pr id

def WSigned (W : Nat → Cmt) (s : RWorld K) (k : Key) (M : Bytes) : Prop :=
  ∃ hd rid k' th I, hd.kind = .batch ∧ hd.kh = some k' ∧ k'.pk = k.pk ∧ (W hd.desc).Fit2 ∧ Quorum0 (ofW W) hd.desc hd.W ∧
    ∀ i ∈ hd.W, (W hd.desc).cor i = false → .begun hd rid (oldId i) th I M ∈ s.log
def WLevel1 (W : Nat → Cmt) (s : RWorld K) (k : Key) (M : Bytes) : Prop :=
  ∃ d L, (W d).Fit2 ∧ Quorum0 (ofW W) d L ∧ ∀ i ∈ L, (W d).cor i = true ∨ ∃ name V, RTook s k M name V (d, i)
def WLevel4 (W : Nat → Cmt) (s : RWorld K) (k : Key) (M : Bytes) : Prop :=
  ∃ d V name, (W d).Fit2 ∧ Quorum0 (ofW W) d V ∧ ∀ i ∈ V, (W d).cor i = true ∨ RTook s k M name (some V) (d, i)

/-- A fixed fit committee with no corrupt party. -/
def dummy : Cmt := ⟨3, 3, 0, fun _ => false⟩
theorem dummy_fit : dummy.Fit2 := ⟨Nat.le_refl 3, Nat.le_refl 3, by decide, by
  have e : dummy.parties.filter dummy.cor = [] := List.filter_eq_nil_iff.2 fun _ _ => Bool.false_ne_true
  rw [e]; exact Nat.zero_le _⟩
/-- W, with the dummy for each unfit committee. -/
noncomputable def fitted (W : Nat → Cmt) : Setup where
  com d := if (W d).Fit2 then W d else dummy
  fit d := by
    by_cases c : (W d).Fit2
    · rw [if_pos c]; exact c
    · rw [if_neg c]; exact dummy_fit
def FitHd (W : Nat → Cmt) (hd : Head) : Prop := (W hd.desc).Fit2 ∧ (W hd.newDesc).Fit2
/-- The commands that the filter hands on: all but tasks that name an unfit committee and approvals of runs at corrupt parties. -/
def Pass (W : Nat → Cmt) : RCmd K → Prop
  | .okRun p _ => Honest W p
  | .task p hd .. => Plain hd ∧ FitHd W hd ∧ (W p.1).Fit2
  | _ => True
/-- **The filter** has no state. It answers quiet to each command that does not pass. -/
noncomputable def filt (W : Nat → Cmt) {α : Type} : Prog (RCmd K) (RAns K) α → Prog (RCmd K) (RAns K) α
  | .ret x => .ret x
  | .ask q k => if Pass W q then .ask q fun a => filt W (k a) else filt W (k .quiet)
  | .coin d k => .coin d fun b => filt W (k b)
noncomputable def filtered (W : Nat → Cmt) {α : Type} (A : RAdv K α) : RAdv K α := fun E => filt W (A E)

end E2E.RO.Open

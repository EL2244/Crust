import Frm.AbbSlots
import Frm.AdExtTop
import Frm.AdMutGame
import Frm.AdPadFree
import Frm.AdPadLev
import Frm.AdRuns
import Frm.AdTagTop
import Frm.AdWallTests
import Frm.ArrDealt
import Frm.ArrEddsa
import Frm.ArrLatHonest
import Frm.ArrMutSumOnce
import Frm.ArrRowsLat
import Frm.CmaTag
import Frm.ConComStd
import Frm.ConEddsa
import Frm.ConDrawn
import Frm.DlArrPair
import Frm.DlInt
import Frm.DlMix
import Frm.DlTwo
import Frm.EvKey
import Frm.GameSecTwo
import Frm.InvByKey
import Frm.InvPickStd
import Frm.InvPreBbs
import Frm.InvStored
import Frm.InvWeak
import Frm.KeyDeriveLin
import Frm.KeyPoolDealt
import Frm.KeyRelNamed
import Frm.KeyReshSeed
import Frm.KeyWideArr
import Frm.LateExact
import Frm.LateLevel
import Frm.LateSumTop
import Frm.LssDual
import Frm.LssTagSum
import Frm.LssTagWhole
import Frm.PreAlg
import Frm.PubPreAvg
import Frm.PubPreInst
import Frm.RunForAll
import Frm.RunForDoor
import Frm.RunForReq
import Frm.RunLiveLower
import Frm.SelCheck
import Frm.SelGame
import Frm.SigStd
import Frm.SigTweak
import Frm.StdCut
import Frm.StdGuardKey
import Frm.SumPreEx
import Frm.SumSeed
import Frm.UovRank
/-! The security results of the paper in its order, each with a description, its statement and its axioms as Lean prints them. -/
set_option pp.deepTerms true
set_option pp.maxSteps 100000

/-! ## Resources and realization (Section 2) -/

-- If R realizes I with error δ via simulator S, then for every one-bit distinguisher T whose run with R produces an output with
-- total probability 1, Pr[T R outputs 1] and Pr[T (S I) outputs 1] differ by at most δ in both directions, where T (S I) runs
-- S's steps against I's adversary interface.
/--
info: Frm.Ev.two_sided {H B A C A' C' : Type} {δ : Rat} {R : Comp.Res H B A' C'} {S : Comp.Simu A' C' A C}
  {I : Comp.Res H B A C} (h : Comp.Realizes δ R S I) {T : Skel.Prog (H ⊕ A') (B ⊕ C') Bool}
  (hT : (T.out R.sys).mass = 1) :
  Frm.Ev.pr R T ≤ Frm.Ev.pr I (S.absorb T) + δ ∧ Frm.Ev.pr I (S.absorb T) ≤ Frm.Ev.pr R T + δ
-/
#guard_msgs in #check Frm.Ev.two_sided
/-- info: 'Frm.Ev.two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.two_sided

-- If R realizes I with error δ and simulator S, and protocol π attached to I realizes J with error δ′ and simulator S₂, then π
-- attached to R realizes J with error δ+δ′. The simulator runs S on R's adversary calls, forwards π's network calls unchanged,
-- and feeds the result into S₂.
/--
info: Comp.Realizes.serial {H B A C H' B' N D A' C' A₂ C₂ : Type} {δ δ' : Rat} {R : Comp.Res H B A' C'}
  {S : Comp.Simu A' C' A C} {I : Comp.Res H B A C} (π : Comp.Proto H' B' N D H B) {S₂ : Comp.Simu (N ⊕ A) (D ⊕ C) A₂ C₂}
  {J : Comp.Res H' B' A₂ C₂} (h : Comp.Realizes δ R S I) (h₂ : Comp.Realizes δ' (π.on I) S₂ J) :
  Comp.Realizes (δ + δ') (π.on R) ((S.right N D).comp S₂) J
-/
#guard_msgs in #check Comp.Realizes.serial
/-- info: 'Comp.Realizes.serial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.Realizes.serial

-- If R realizes I with error δ and simulator S, then for every independent resource Q, R ∥ Q realizes I ∥ Q with error δ. The
-- simulator runs S on adversary calls to the first component and passes calls to Q through unchanged.
/--
info: Comp.Realizes.parL {H B A C A' C' H₂ B₂ A₂ C₂ : Type} {δ : Rat} {R : Comp.Res H B A' C'} {S : Comp.Simu A' C' A C}
  {I : Comp.Res H B A C} (h : Comp.Realizes δ R S I) (Q : Comp.Res H₂ B₂ A₂ C₂) :
  Comp.Realizes δ (R.par Q) (S.left A₂ C₂) (I.par Q)
-/
#guard_msgs in #check Comp.Realizes.parL
/-- info: 'Comp.Realizes.parL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.Realizes.parL

-- If R realizes I with error δ and simulator S, then for every independent resource Q, Q ∥ R realizes Q ∥ I with error δ. The
-- simulator passes adversary calls to Q through unchanged and runs S on calls to the second component.
/--
info: Comp.Realizes.parR {H B A C A' C' H₂ B₂ A₂ C₂ : Type} {δ : Rat} {R : Comp.Res H B A' C'} {S : Comp.Simu A' C' A C}
  {I : Comp.Res H B A C} (h : Comp.Realizes δ R S I) (Q : Comp.Res H₂ B₂ A₂ C₂) :
  Comp.Realizes δ (Q.par R) (S.right A₂ C₂) (Q.par I)
-/
#guard_msgs in #check Comp.Realizes.parR
/-- info: 'Comp.Realizes.parR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.Realizes.parR

-- For real resource R, ideal resource I, fixed simulator S and error δ, R realizes I with S and error δ, a one-sided bound on
-- every [0,1]-valued test of any output, exactly when Pr[D outputs true with R] ≤ Pr[D outputs true with S attached to I] + δ
-- for every interactive Boolean distinguisher D.
/--
info: Comp.realizes_iff {H B A C A' C' : Type} {δ : Rat} {R : Comp.Res H B A' C'} {S : Comp.Simu A' C' A C}
  {I : Comp.Res H B A C} : Comp.Realizes δ R S I ↔ ∀ (D : Skel.Prog (H ⊕ A') (B ⊕ C') Bool), Comp.RealizesAt D δ R S I
-/
#guard_msgs in #check Comp.realizes_iff
/-- info: 'Comp.realizes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.realizes_iff

-- For one distinguisher D: if R realizes I with error δ and simulator S for D with protocol π run inside, and πI realizes J
-- with error δ′ and simulator S₂ for D with S run inside, then πR realizes J for D with error δ+δ′, using S then S₂.
/--
info: Comp.RealizesAt.serial {H B A C H' B' N M A' C' A₂ C₂ : Type} {δ δ' : Rat} {R : Comp.Res H B A' C'}
  {S : Comp.Simu A' C' A C} {I : Comp.Res H B A C} (π : Comp.Proto H' B' N M H B) {S₂ : Comp.Simu (N ⊕ A) (M ⊕ C) A₂ C₂}
  {J : Comp.Res H' B' A₂ C₂} {D : Skel.Prog (H' ⊕ N ⊕ A') (B' ⊕ M ⊕ C') Bool} (h : Comp.RealizesAt (π.absorb D) δ R S I)
  (h₂ : Comp.RealizesAt ((S.right N M).absorb D) δ' (π.on I) S₂ J) :
  Comp.RealizesAt D (δ + δ') (π.on R) ((S.right N M).comp S₂) J
-/
#guard_msgs in #check Comp.RealizesAt.serial
/-- info: 'Comp.RealizesAt.serial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.RealizesAt.serial

-- For one distinguisher D and extra resource Q on the right: if R realizes I with error δ and simulator S for D with Q run
-- inside, then R∥Q realizes I∥Q for D with error δ. The simulator applies S to R's adversary queries and passes Q's on
-- unchanged.
/--
info: Comp.RealizesAt.parL {H B A C A' C' H₂ B₂ A₂ C₂ : Type} {δ : Rat} {R : Comp.Res H B A' C'} {S : Comp.Simu A' C' A C}
  {I : Comp.Res H B A C} (Q : Comp.Res H₂ B₂ A₂ C₂) {D : Skel.Prog ((H ⊕ H₂) ⊕ A' ⊕ A₂) ((B ⊕ B₂) ⊕ C' ⊕ C₂) Bool}
  (h : Comp.RealizesAt (Comp.absorbRes Q D) δ R S I) : Comp.RealizesAt D δ (R.par Q) (S.left A₂ C₂) (I.par Q)
-/
#guard_msgs in #check Comp.RealizesAt.parL
/-- info: 'Comp.RealizesAt.parL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.RealizesAt.parL

-- For one distinguisher D and extra resource Q on the left: if R realizes I with error δ and simulator S for D with Q run
-- inside, then Q∥R realizes Q∥I for D with error δ. The simulator passes Q's adversary queries on unchanged and applies S to
-- R's.
/--
info: Comp.RealizesAt.parR {H B A C A' C' H₂ B₂ A₂ C₂ : Type} {δ : Rat} {R : Comp.Res H B A' C'} {S : Comp.Simu A' C' A C}
  {I : Comp.Res H B A C} (Q : Comp.Res H₂ B₂ A₂ C₂) {D : Skel.Prog ((H₂ ⊕ H) ⊕ A₂ ⊕ A') ((B₂ ⊕ B) ⊕ C₂ ⊕ C') Bool}
  (h : Comp.RealizesAt (Comp.absorbRes' Q D) δ R S I) : Comp.RealizesAt D δ (Q.par R) (S.right A₂ C₂) (Q.par I)
-/
#guard_msgs in #check Comp.RealizesAt.parR
/-- info: 'Comp.RealizesAt.parR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Comp.RealizesAt.parR

/-! ## Error against one distinguisher (Section 2) -/

-- Let an MPC layer R be within δ of σ I against every distinguisher whose calls to R's adversary interface cost at most n. Then
-- for any online program, corrupt set and distinguisher D of πₚ(R ∥ H) within that budget, Pr[D outputs true] is at most its
-- value with σ I plus δ; network, H and honest calls are free.
/--
info: Frm.at_of_leB {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  (uY : List HY) {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'} {σ : Comp.Simu A' C' A C}
  {I : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C} {c : A' → Nat} {n : Nat}
  (h : Comp.LeB c n δ R (σ.on I))
  {D : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A' ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C' ⊕ HY) Bool}
  (b : Skel.Prog.Budget (Comp.advCost (Frm.SH Pt In HX) (Sum.elim (fun x => 0) (Sum.elim c fun x => 0))) D n) :
  Comp.RealizesAt (Frm.toLayer Γ P uY D) δ R σ I
-/
#guard_msgs in #check Frm.at_of_leB
/-- info: 'Frm.at_of_leB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.at_of_leB

-- Let an MPC layer R be within δ of σ I against every distinguisher whose honest requests to open, at cost 1 each, and calls to
-- R's adversary interface cost at most n together. Then for a program with a bound on its calls of H per step, R has error δ
-- against each distinguisher D of πₚ(R ∥ H) whose activations of parties, at cost 1 each, and such calls cost at most n.
/--
info: Frm.at_of_requests {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {L : Nat}
  (hL : Γ.Calls L) (P : Frm.Pol Pt) (uY : List HY) {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {σ : Comp.Simu A' C' A C} {I : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C} {c : A' → Nat} {n : Nat}
  (h :
    ∀ (T : Skel.Prog (Frm.BH Pt (Frm.Lab Sl In) X O ⊕ A') (Frm.BB Pb O ⊕ C') Bool),
      Skel.Prog.Budget (Frm.reqCost c) T n → Comp.RealizesAt T δ R σ I)
  {D : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A' ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C' ⊕ HY) Bool}
  (b : Skel.Prog.Budget (Frm.actCost c) D n) : Comp.RealizesAt (Frm.toLayer Γ P uY D) δ R σ I
-/
#guard_msgs in #check Frm.at_of_requests
/-- info: 'Frm.at_of_requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.at_of_requests

/-! ## Allowed sets and approvals (Section 2) -/

-- If every allowed set contains an honest party, no input is accepted on the empty approval log. This holds under both
-- acceptance rules: one-time slots, where all honest members approve, and reusable slots, where one honest member approves.
/--
info: Frm.Ev.not_signed {Pt In : Type} (P : Frm.Pol Pt) (once : Bool)
  (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false) (m : In) : ¬P.Signed once [] m
-/
#guard_msgs in #check Frm.Ev.not_signed
/-- info: 'Frm.Ev.not_signed' does not depend on any axioms -/
#guard_msgs in #print axioms Frm.Ev.not_signed

/-! ## Levels of unforgeability (Section 2) -/

-- Fix any resource, adversary and verifier, corrupt list Cs and threshold T, with allowed sets the duplicate-free sets of at
-- least T parties and signers counted at approval. The TS-UF-0 win probability is at most the forgery probability on
-- non-accepted inputs with reusable slots. TS-UF-1 and TS-UF-4 are bounded likewise with one-time slots; TS-UF-4 loses on any
-- approval for all sets.
/--
info: Frm.Ev.levels {Pt Pb In Out HX HY A C : Type} (Cs : List Pt) (T : Nat) (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (R : Comp.Res (Frm.SH Pt In HX) (Frm.SB Pb HY) A C)
  (Z : Skel.Prog (Frm.SH Pt In HX ⊕ A) (Frm.SB Pb HY ⊕ C) (Pt × In × Out)) :
  Frm.Ev.forgeTf (Frm.Ev.tf0 Cs) vf R Z ≤ Frm.forge (Frm.Ev.thr Cs T) false vf R Z ∧
    Frm.Ev.forgeTf (Frm.Ev.tf1 Cs T) vf R Z ≤ Frm.forge (Frm.Ev.thr Cs T) true vf R Z ∧
      Frm.Ev.forgeTf (fun l m => Frm.Ev.Named l → Frm.Ev.tf4 Cs T l m) vf R Z ≤ Frm.forge (Frm.Ev.thr Cs T) true vf R Z
-/
#guard_msgs in #check Frm.Ev.levels
/-- info: 'Frm.Ev.levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.levels

-- With allowed sets the lists of at least T distinct parties and corrupt set Cs, suppose every approval is for all sets and
-- every party belongs to some allowed set. Then an input is accepted under the reusable-slot rule exactly if some party outside
-- Cs approved it; T plays no further role.
/--
info: Frm.Ev.level0 {Pt In : Type} {Cs : List Pt} {T : Nat} {l : List (Frm.Appr Pt In)} {m : In} (f : Frm.Ev.Free l)
  (hN : ∀ (i : Pt), ∃ W, (Frm.Ev.thr Cs T).ok W ∧ i ∈ W) : (Frm.Ev.thr Cs T).Signed false l m ↔ Frm.Ev.tf0 Cs l m
-/
#guard_msgs in #check Frm.Ev.level0
/-- info: 'Frm.Ev.level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.level0

-- With allowed sets the lists of at least T distinct parties and a duplicate-free corrupt set Cs, suppose every approval is for
-- all sets. Then an input is accepted under the one-time-slot rule exactly if at least T − |Cs| (truncated at 0) distinct
-- parties outside Cs approved it. If |Cs| ≥ T, every input is accepted.
/--
info: Frm.Ev.level1 {Pt In : Type} {Cs : List Pt} {T : Nat} {l : List (Frm.Appr Pt In)} {m : In} (f : Frm.Ev.Free l)
  (hC : Cs.Nodup) : (Frm.Ev.thr Cs T).Signed true l m ↔ Frm.Ev.tf1 Cs T l m
-/
#guard_msgs in #check Frm.Ev.level1
/-- info: 'Frm.Ev.level1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.level1

-- With allowed sets the lists of at least T distinct parties and corrupt set Cs with |Cs| < T, suppose every approval names a
-- set of at least T parties. Then an input is accepted under the one-time-slot rule exactly if some duplicate-free set W has at
-- least T − |Cs| honest members, each of whom approved the input naming W.
/--
info: Frm.Ev.level4 {Pt In : Type} {Cs : List Pt} {T : Nat} {l : List (Frm.Appr Pt In)} {m : In} (n : Frm.Ev.Named l)
  (hW : ∀ (i : Pt) (m : In) (W : List Pt), (i, m, some W) ∈ l → T ≤ W.length) (hT : Cs.length < T) :
  (Frm.Ev.thr Cs T).Signed true l m ↔ Frm.Ev.tf4 Cs T l m
-/
#guard_msgs in #check Frm.Ev.level4
/-- info: 'Frm.Ev.level4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.level4

-- Assume one-time slots, threshold T, corrupt list Cs, an MPC layer with error δ over a standard source with n records, and
-- ε-simulatability from the output. Approvals are of requests, seen by the protocol only through their input. A forgery counts
-- only if every approval names a set and no request with the forged input is approved by all honest members of a duplicate-free
-- set having at least T − |Cs| of them. Its probability is at most an explicit EUF-CMA advantage + δ + nε.
/--
info: Frm.Ev.level4_requests {Pt Pb In Rq Sl X O Out HX HY A C : Type} {δ ε : Rat} (π : Rq → In)
  (vf : Pb → In → Out → Skel.Prog HX HY Bool) {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY}
  {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat} {uY : List HY}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (Cs : List Pt) (T : Nat) (B : Frm.BoxPar Pt X O)
  (hc : B.cor = (Frm.Ev.thr Cs T).cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (ho : Γ.once = true)
  (hs : Frm.Std.Shape Γ idx d) (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl Rq) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl Rq) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl Rq) X O ⊕ Pb ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Std.stdSrc F.gen F.pub D mk n)))
  (Z : Skel.Prog (Frm.SH Pt Rq HX ⊕ Pt × Frm.Act Sl Rq ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × Rq × Out)) :
  Frm.Ev.forgeTf (fun l x => Frm.Ev.Named l → ∃ y, π y = π x ∧ Frm.Ev.tf4 Cs T l y) (fun k x => vf k (π x))
      (Frm.scheme (Γ.on π) (Frm.Ev.thr Cs T) uY R) Z ≤
    Frm.cma F vf uY
        (Frm.Ev.onCma π
          (((((σ.left HX HY).right (Pt × Frm.Act Sl Rq) Unit).comp
                    (Frm.simRun (Γ.on π) (Frm.Ev.thr Cs T) B (Frm.Std.SA Pt) (Pb ⊕ Bool))).comp
                (Frm.Std.simStd (Γ.on π) (Frm.Ev.thr Cs T) mk idx n fun a p x => sim a p (π x))).absorb
            Z)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Ev.level4_requests
/-- info: 'Frm.Ev.level4_requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.level4_requests

-- The same bound, if δ is the error of the MPC layer against one distinguisher: this game of the adversary, with the parties
-- and H inside.
/--
info: Frm.Ev.level4_requests_at {Pt Pb In Rq Sl X O Out HX HY A C : Type} {δ ε : Rat} {uY : List HY} (π : Rq → In)
  (vf : Pb → In → Out → Skel.Prog HX HY Bool) {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY}
  {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (Cs : List Pt) (T : Nat) (B : Frm.BoxPar Pt X O)
  (hc : B.cor = (Frm.Ev.thr Cs T).cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (ho : Γ.once = true)
  (hs : Frm.Std.Shape Γ idx d) (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl Rq) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl Rq) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl Rq) X O ⊕ Pb ⊕ Bool)}
  (Z : Skel.Prog (Frm.SH Pt Rq HX ⊕ Pt × Frm.Act Sl Rq ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × Rq × Out)) :
  have tf := fun l x => Frm.Ev.Named l → ∃ y, π y = π x ∧ Frm.Ev.tf4 Cs T l y;
  Comp.RealizesAt
      (Frm.toLayer (Γ.on π) (Frm.Ev.thr Cs T) uY
        ((Skel.Prog.via Frm.note Z []).bind (Frm.Ev.lastTf tf fun k x => vf k (π x))))
      δ R σ ((Frm.box B).on (Frm.Std.stdSrc F.gen F.pub D mk n)) →
    Frm.Ev.forgeTf tf (fun k x => vf k (π x)) (Frm.scheme (Γ.on π) (Frm.Ev.thr Cs T) uY R) Z ≤
      Frm.cma F vf uY
          (Frm.Ev.onCma π
            (((((σ.left HX HY).right (Pt × Frm.Act Sl Rq) Unit).comp
                      (Frm.simRun (Γ.on π) (Frm.Ev.thr Cs T) B (Frm.Std.SA Pt) (Pb ⊕ Bool))).comp
                  (Frm.Std.simStd (Γ.on π) (Frm.Ev.thr Cs T) mk idx n fun a p x => sim a p (π x))).absorb
              Z)) +
        (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Ev.level4_requests_at
/-- info: 'Frm.Ev.level4_requests_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.level4_requests_at

/-! ## The realization theorem (Section 3) -/

-- For every online program, corrupt set with allowed sets, and source S, the parties' protocol π over F_open[S] ∥ H realizes
-- Exec(program, S) with error 0, one-sided with a fixed simulator. This holds if F_open and the protocol share the corrupt set
-- and every allowed map depends only on the records named in its request.
/--
info: Frm.run_realizes {Pt Pb In Sl X O HX HY A C : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (uY : List HY) (S : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 (Frm.scheme Γ P uY ((Frm.box B).on S)) (Frm.simRun Γ P B A C) (Frm.ideal Γ P B.x0 uY S)
-/
#guard_msgs in #check Frm.run_realizes
/-- info: 'Frm.run_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.run_realizes

-- Suppose F_open and the protocol share the corrupt set and allowed maps read only their request's records. If a resource R
-- realizes F_open[S] with error δ and Exec(program, S) realizes a resource F with error ε, then the protocol π over R ∥ H
-- realizes F with error δ + ε, using the composed simulators.
/--
info: Frm.master {Pt Pb In Sl X O HX HY A C A' C' A₂ C₂ : Type} {δ ε : Rat} (Γ : Frm.Prg Pt Pb In Sl X O HX HY)
  (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (uY : List HY) {S : Frm.Src Pt Pb X A C}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {σ : Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C)}
  (h : Comp.Realizes δ R σ ((Frm.box B).on S)) {F : Comp.Res (Frm.SH Pt In HX) (Frm.SB Pb HY) A₂ C₂}
  {τ : Comp.Simu (Frm.EA Pt In Sl ⊕ A ⊕ HX) (Frm.EC Pt Pb In O ⊕ C ⊕ HY) A₂ C₂}
  (h' : Comp.Realizes ε (Frm.ideal Γ P B.x0 uY S) τ F) :
  Comp.Realizes (δ + ε) (Frm.scheme Γ P uY R)
    ((((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.simRun Γ P B A C)).comp τ) F
-/
#guard_msgs in #check Frm.master
/-- info: 'Frm.master' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.master

-- Fix one distinguisher D, with the resource's corrupt set equal to the protocol's and allowed maps reading only named records.
-- If the MPC layer realizes F_open[the source] with error δ against D combined with the parties and H, and Exec realizes F with
-- error ε against D combined with the simulators, then π over the MPC layer ∥ H realizes F against D with error δ+ε.
/--
info: Frm.master_at {Pt Pb In Sl X O HX HY A C A' C' A₂ C₂ : Type} {δ ε : Rat} (Γ : Frm.Prg Pt Pb In Sl X O HX HY)
  (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (uY : List HY) {S : Frm.Src Pt Pb X A C}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {σ : Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C)}
  (D : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A' ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C' ⊕ HY) Bool)
  (h : Comp.RealizesAt (Frm.toLayer Γ P uY D) δ R σ ((Frm.box B).on S))
  {F : Comp.Res (Frm.SH Pt In HX) (Frm.SB Pb HY) A₂ C₂}
  {τ : Comp.Simu (Frm.IA Pt In Sl HX A) (Frm.IC Pt Pb In O HY C) A₂ C₂}
  (h' :
    Comp.RealizesAt ((((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.simRun Γ P B A C)).absorb D) ε
      (Frm.ideal Γ P B.x0 uY S) τ F) :
  Comp.RealizesAt D (δ + ε) (Frm.scheme Γ P uY R)
    ((((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.simRun Γ P B A C)).comp τ) F
-/
#guard_msgs in #check Frm.master_at
/-- info: 'Frm.master_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.master_at

-- If the layer R has error δ, with the simulator σ and the resource I, against D combined with the parties and H, then D
-- outputs true against π over R ∥ H with probability at most δ more than against π over σI ∥ H, and σI realizes I with error 0.
-- So an upper bound on the probability of true that asks of the layer only a statistical error holds for R against D.
/--
info: Frm.layer_at {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  (uY : List HY) {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'} {σ : Comp.Simu A' C' A C}
  {I : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {D : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A' ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C' ⊕ HY) Bool}
  (h : Comp.RealizesAt (Frm.toLayer Γ P uY D) δ R σ I) :
  Frm.Ev.pr (Frm.scheme Γ P uY R) D ≤ Frm.Ev.pr (Frm.scheme Γ P uY (σ.on I)) D + δ ∧ Comp.Realizes 0 (σ.on I) σ I
-/
#guard_msgs in #check Frm.layer_at
/-- info: 'Frm.layer_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.layer_at

-- Suppose an MPC layer R realizes F_open[the source] with error δ via a simulator σ for distinguishers whose adversary calls
-- cost at most q, that F_open and the program share the corrupt set, and that allowed maps read only named records. Then π over
-- R ∥ H realizes Exec(the program, the source) with error δ under the same budget, activations and H calls being free.
/--
info: Frm.engine_ideal_leB {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat} {c : A' → Nat} {q : Nat}
  (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads)
  (uY : List HY) {S : Frm.Src Pt Pb X A C} {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {σ : Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C)}
  (h : Comp.LeB c q δ R (σ.on ((Frm.box B).on S))) :
  Comp.LeB (Frm.upCost Pt Sl In HX c) q δ (Frm.scheme Γ P uY R)
    ((((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.simRun Γ P B A C)).on (Frm.ideal Γ P B.x0 uY S))
-/
#guard_msgs in #check Frm.engine_ideal_leB
/-- info: 'Frm.engine_ideal_leB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.engine_ideal_leB

/-! ## Completeness and rounds (Section 3) -/

-- Let the resource for verified openings on S realize the MPC layer R with error δ through ρ. Suppose the adversary acts only
-- in a prelude, records read deterministically, the honest members of an allowed quorum W approve m for W or for all sets, and
-- the program stops after d maps. Then every event under honest delivery is at least as likely as under Γ's trace on the
-- records, minus δ.
/--
info: Frm.Live.complete {Pt Pb In Sl X O HX HY A C A' C' α β γ : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {P : Frm.Pol Pt}
  {B : Frm.BoxPar Pt X O} {uY : List HY} {S : Frm.Src Pt Pb X A C} {a : Sl} {m : In} {W V : List Pt} {δ : Rat}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {ρ : Comp.Simu (Frm.Ad.VN Pt (Frm.Lab Sl In) X O ⊕ A) (Frm.Ad.VD Pt (Frm.Lab Sl In) X O ⊕ C) A' C'}
  (c : Frm.Live.Complete δ B S R ρ) {U : Skel.Prog A C α} {D : Skel.Dist β} {out : β → α} {rec : β → Nat → Pb × X}
  (h : Frm.Live.Ready Γ P B S U a m D out rec W V) {d : Nat}
  (hd : ∀ (p : List Pb) (vs : List O), d ≤ vs.length → Γ.next a p m vs = Frm.HP.ret none) {o : Option (List Pt)}
  (ho : o = none ∨ o = some W) (K : α → List (List (Option O)) → Skel.Prog HX HY γ) :
  Skel.Close δ (Frm.Live.law Γ uY D rec V a m d fun y => K (out y))
    ((((ρ.left HX HY).right (Pt × Frm.Act Sl In) Unit).absorb (Frm.Live.honestRun U Γ.once V o a m d K)).out
      (Frm.scheme Γ P uY R).sys)
-/
#guard_msgs in #check Frm.Live.complete
/-- info: 'Frm.Live.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Live.complete

-- Consider π_Γ over F_open on the source S with honest delivery after an adversarial prelude. Suppose admissible maps read only
-- their listed records, records read deterministically, the honest members of an allowed quorum W approve m for W or for all
-- sets, and the program stops after d maps. Then, with error 0, each event is at least as likely as under Γ's trace on the
-- records.
/--
info: Frm.Live.complete_box {Pt Pb In Sl X O HX HY A C α β γ : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {P : Frm.Pol Pt}
  {B : Frm.BoxPar Pt X O} {uY : List HY} {S : Frm.Src Pt Pb X A C} {a : Sl} {m : In} {W V : List Pt}
  {U : Skel.Prog A C α} {D : Skel.Dist β} {out : β → α} {rec : β → Nat → Pb × X} (hB : B.Reads)
  (h : Frm.Live.Ready Γ P B S U a m D out rec W V) {d : Nat}
  (hd : ∀ (p : List Pb) (vs : List O), d ≤ vs.length → Γ.next a p m vs = Frm.HP.ret none) {o : Option (List Pt)}
  (ho : o = none ∨ o = some W) (K : α → List (List (Option O)) → Skel.Prog HX HY γ) :
  Skel.Close 0 (Frm.Live.law Γ uY D rec V a m d fun y => K (out y))
    (((((Frm.Live.relay B.cor (Frm.Lab Sl In) X O A C).left HX HY).right (Pt × Frm.Act Sl In) Unit).absorb
          (Frm.Live.honestRun U Γ.once V o a m d K)).out
      (Frm.scheme Γ P uY ((Frm.box B).on S)).sys)
-/
#guard_msgs in #check Frm.Live.complete_box
/-- info: 'Frm.Live.complete_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Live.complete_box

-- In every reachable state of π_Γ over F_open, for any source and adversary, a party that requested a given step has, for each
-- earlier step t (t ≥ 1, or t ≥ 0 on one-time slots), received a delivery of some request with the same slot, input and step t.
-- Every delivery of a request follows a request for it by all honest members of its set.
/--
info: Frm.Live.rounds_needed {Pt Pb In Sl X O HX HY A C α : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {P : Frm.Pol Pt}
  {B : Frm.BoxPar Pt X O} {uY : List HY} {S : Frm.Src Pt Pb X A C}
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) ⊕ HX)
      (Frm.SB Pb HY ⊕ Unit ⊕ (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C) ⊕ HY) α)
  {y : α × (Frm.scheme Γ P uY ((Frm.box B).on S)).σ}
  (u :
    ((Frm.scheme Γ P uY ((Frm.box B).on S)).init.bind
          (Skel.Prog.run (Frm.scheme Γ P uY ((Frm.box B).on S)).sys.step T)).Supp
      y) :
  have b := y.snd.snd.fst.fst;
  (∀ (i : Pt) (r : Frm.Req Pt (Frm.Lab Sl In) X O), b.Asked i r → Frm.Live.Earlier Γ.once b i r) ∧
    ∀ (i : Pt) (r : Frm.Req Pt (Frm.Lab Sl In) X O),
      (i, r) ∈ b.allowed → ∀ (j : Pt), j ∈ r.W → B.cor j = false → b.Asked j r
-/
#guard_msgs in #check Frm.Live.rounds_needed
/-- info: 'Frm.Live.rounds_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Live.rounds_needed

/-! ## Last opening (Section 3) -/

-- For any source, a linear secret-sharing MPC layer realizes F_open with error 0, even when the adversary fixes the dealing
-- randomness. Honest parties accept delivered share lists only for requests passing a test V; other requests are sent but never
-- delivered. It assumes corrupt rows hide the secret, honest rows recover it for every request passing V, and admissible maps
-- are linear.
/--
info: Frm.Lss.mixed_realizes {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (S : Frm.Lss.Par Pt R K) (B : Frm.BoxPar Pt X O) (V : Frm.Req Pt L X O → Prop) (hS : S.Hides B.cor)
  (hQ : ∀ (r : Frm.Req Pt L X O), V r → S.Quorum B.cor fun x => x = r.W) (hL : Frm.Lss.Linear K B)
  (Z : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 (Frm.Lss.engineV S B V ((Frm.Lss.deal S B.cor B.x0).on Z)) (Frm.Lss.simV S B.cor V A C)
    ((Frm.box B).on Z)
-/
#guard_msgs in #check Frm.Lss.mixed_realizes
/-- info: 'Frm.Lss.mixed_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Lss.mixed_realizes

-- MAC openings that check and deliver only requests in V, while sending MACs for all, realize F_open on the source with error
-- nε for n deliveries. This holds if corrupt rows hide the secret, each set of a request in V reconstructs, opened maps are
-- linear, nonzero scalars annihilate no nonzero value, and each λ-prefix of an honest MAC key is guessed with probability at
-- most ε.
/--
info: Frm.Mac.mixed_realizes {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (S : Frm.Lss.Par Pt R K) (B : Frm.BoxPar Pt X O) (V : Frm.Req Pt L X O → Prop) (hS : S.Hides B.cor)
  (hQ : ∀ (r : Frm.Req Pt L X O), V r → S.Quorum (fun x => false) fun x => x = r.W) (hL : Frm.Lss.Linear K B)
  (hF : Frm.Mac.Free K O) {Ω : Skel.Dist (Frm.Mac.Keys Pt K)} {lam : Nat} {ε : Rat} (hG : Frm.Mac.Guess Ω lam ε)
  (hε : 0 ≤ ε) (n : Nat) (v0 : Frm.Mac.Fix Pt R K X) (Z : Frm.Src Pt Pb X A C) :
  Comp.Realizes (↑n * ε) (Frm.Mac.engineV S B lam n V (Frm.Mac.dealM S B.cor B.x0 Ω v0 Z))
    (Frm.Mac.simV S B.cor lam n V v0 A C) ((Frm.box B).on Z)
-/
#guard_msgs in #check Frm.Mac.mixed_realizes
/-- info: 'Frm.Mac.mixed_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.mixed_realizes

-- With linear shares whose randomness the adversary may name, the parties' protocol over a source Z and authenticated tags
-- realizes F_open on Z with error 0. It assumes corrupt rows carry no multiple of the value, each set in Q₂ has honest rows
-- recovering it, and opened maps are linear. Requests marked last or outside Q₂ are never delivered.
/--
info: Frm.Lss.last_bare {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (S : Frm.Lss.Par Pt R K) (B : Frm.BoxPar Pt X O) (last : L → Prop) (Q₂ : List Pt → Prop) (hS : S.Hides B.cor)
  (hQ : S.Quorum B.cor Q₂) (hL : Frm.Lss.Linear K B) (Z : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 (Frm.Lss.engineV S B (fun r => ¬last r.lab ∧ Q₂ r.W) ((Frm.Lss.deal S B.cor B.x0).on Z))
    (Frm.Lss.simV S B.cor (fun r => ¬last r.lab ∧ Q₂ r.W) A C) ((Frm.box B).on Z)
-/
#guard_msgs in #check Frm.Lss.last_bare
/-- info: 'Frm.Lss.last_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Lss.last_bare

-- For a dealable source, Shamir sharing of degree f over a finite field F at distinct nonzero points, with λ pairwise linear
-- MACs and uniform dealing, realizes F_open with error n·|F|^{−λ}. This holds for at most f corrupt parties, linear maps,
-- requests marked last never delivered, at most n deliveries, and duplicate-free delivered sets of at least f+1 parties.
/--
info: Frm.Mac.last_dealer_field {Pt Pb L X O A C F : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] (f lam n : Nat)
  {pt : Pt → F} (h0 : ∀ (i : Pt), pt i ≠ 0) (h1 : ∀ (i j : Pt), i ≠ j → pt i ≠ pt j) (B : Frm.BoxPar Pt X O)
  (last : L → Prop) {all : List Pt} (ha : all.Nodup) (hm : ∀ (i : Pt), i ∈ all)
  (few : (List.filter B.cor all).length ≤ f) (hL : Frm.Lss.Linear F B) {uK : List F} (hn : uK.Nodup)
  (hK : ∀ (a : F), a ∈ uK) {u : List X} (hu : u.Nodup) (hx : ∀ (x : X), x ∈ u) {Y : Frm.Src Pt Pb X A C}
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) :
  have S := Frm.Lss.shamir (fun x => 0) (fun x => f) pt (fun i => (pt i)⁻¹) fun x => List.filter B.cor all;
  have P := fun r => ¬last r.lab ∧ r.W.Nodup ∧ f + 1 ≤ r.W.length;
  Comp.Realizes (↑n * (↑uK.length)⁻¹ ^ lam)
    (Frm.Mac.engineV (Frm.Lss.shamir (fun x => 0) (fun x => f) pt (fun i => (pt i)⁻¹) fun x => []) B lam n P
      (Frm.Mac.shamirDealer f lam pt B.cor all uK u Z))
    ((((Frm.Mac.dealSim S B.cor (Frm.Mac.keyLaw all uK lam)
                  (Frm.Mac.dealLaw (Frm.Lss.coins F (Skel.Dist.unif u) f) (Frm.Mac.betaLaw F all all u lam))
                  Z.born).left
              Unit (List (Pt × Frm.Mac.Msg Pt Pt L X O))).right
          (Frm.Mac.Dlv Pt Pt L X O) Bool).comp
      (Frm.Mac.simV S B.cor lam n P (fun x => none, none) A C))
    ((Frm.box B).on Y)
-/
#guard_msgs in #check Frm.Mac.last_dealer_field
/-- info: 'Frm.Mac.last_dealer_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.last_dealer_field

/-! ## Simulation from the output (Section 3) -/

-- Let a standard program run on the standard source with n records besides the key, each record drawn from the key alone with
-- public data only its set. If the opened values are simulatable from the output (distance 0 on key-only slots, ε averaged over
-- a record's draw) and ε ≥ 0, then Exec realizes F_alg with error nε under a fixed simulator.
/--
info: Frm.Std.sim_realizes {Pt Pb In Sl X O Out HX HY : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε : Rat} (P : Frm.Pol Pt) (x0 : X)
  (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Std.Shape Γ idx d) (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε) :
  Comp.Realizes (↑n * ε) (Frm.ideal Γ P x0 uY (Frm.Std.stdSrc F.gen F.pub D mk n)) (Frm.Std.simStd Γ P mk idx n sim)
    (F.res P Γ.once uY)
-/
#guard_msgs in #check Frm.Std.sim_realizes
/-- info: 'Frm.Std.sim_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.sim_realizes

-- Take a one-time program of depth d whose slot j names the key and presignature record j and whose maps read only these. If,
-- for every key, presignature, set, input and hash table, its opened values are ε-close to Sim on Fin's output, with ε ≥ 0,
-- then Exec on the standard source with n presignatures realizes F_alg with presignatures with error nε.
/--
info: Frm.Pre.pre_realizes {Pt Pb Pp In X O Out HX HY : Type} {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat} {uY : List HY}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε : Rat} (P : Frm.Pol Pt) (x0 : X) (n : Nat)
  (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Pre.Shape Γ d) (h : Frm.Pre.FinSim Γ F mk d uY sim ε) :
  Comp.Realizes (↑n * ε) (Frm.ideal Γ P x0 uY (Frm.Pre.preSrc F mk n)) (Frm.Pre.simPre Γ P mk n sim)
    (Frm.Pre.preRes F P uY)
-/
#guard_msgs in #check Frm.Pre.pre_realizes
/-- info: 'Frm.Pre.pre_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.pre_realizes

-- Let the presignature have no public part and let Pre ignore the record number. Then F_alg with presignatures realizes F_alg
-- in form (a) of Definition 4, with Eval running Pre then Fin, under acceptance for one-time slots, with error 0.
/--
info: Frm.Pre.pre_alg {Pt Pb In X Out HX HY : Type} (F : Frm.Pre.Two X Pb Unit In Out HX HY) (P : Frm.Pol Pt) (uY : List HY)
  (hl : ∀ (j : Nat) (k : X), F.leaf j k = k) :
  Comp.Realizes 0 (Frm.Pre.preRes F P uY) (Frm.Pre.simAlg Pt Pb In Out HX HY) (F.alg.res P true uY)
-/
#guard_msgs in #check Frm.Pre.pre_alg
/-- info: 'Frm.Pre.pre_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.pre_alg

-- Let a standard program be ε-simulatable from the output with ε ≥ 0, let H be a random oracle, and let k lie in the support of
-- Gen. Then the ideal execution on the standard source with n records and key fixed to k realizes F_alg with key k with error
-- nε, through a fixed simulator independent of k.
/--
info: Frm.Std.sim_realizes_key {Pt Pb In Sl X O Out HX HY : Type} {ε : Rat} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {k : X} (P : Frm.Pol Pt) (x0 : X) (n : Nat)
  (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Std.Shape Γ idx d) (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε)
  (hk : F.gen.Supp k) :
  Comp.Realizes (↑n * ε) (Frm.ideal Γ P x0 uY (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n))
    (Frm.Std.simStd Γ P mk idx n sim) ((F.at k).res P Γ.once uY)
-/
#guard_msgs in #check Frm.Std.sim_realizes_key
/-- info: 'Frm.Std.sim_realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.sim_realizes_key

-- For a key k in the support of Gen, the ideal execution of a standard one-time-slot program of depth d, on the standard source
-- with key fixed to k and n presignatures, realizes F_alg with presignatures and key k with error nε via a fixed simulator,
-- provided the program is ε-simulatable from the output and ε ≥ 0.
/--
info: Frm.Pre.pre_realizes_key {Pt Pb Pp In X O Out HX HY : Type} {ε : Rat} {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat} {uY : List HY}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {k : X} (P : Frm.Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ [])
  (hε : 0 ≤ ε) (hs : Frm.Pre.Shape Γ d) (h : Frm.Pre.FinSim Γ F mk d uY sim ε) (hk : F.gen.Supp k) :
  Comp.Realizes (↑n * ε) (Frm.ideal Γ P x0 uY (Frm.Pre.preSrc (F.at k) mk n)) (Frm.Pre.simPre Γ P mk n sim)
    (Frm.Pre.preRes (F.at k) P uY)
-/
#guard_msgs in #check Frm.Pre.pre_realizes_key
/-- info: 'Frm.Pre.pre_realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.pre_realizes_key

-- Let d be a subprobability distribution on keys, and let R and I be d-mixtures of R_k and I_k, so every distinguisher's
-- expected payoff equals the d-weighted average over keys. If one key-independent simulator gives R_k →_δ I_k for every k in
-- the support of d, with δ ≥ 0, then R →_δ I with that simulator.
/--
info: Frm.Mix.realizes {K H B A C A' C' : Type} {δ : Rat} {d : Skel.Dist K} {R : Comp.Res H B A C} {Rk : K → Comp.Res H B A C}
  {I : Comp.Res H B A' C'} {Ik : K → Comp.Res H B A' C'} (hR : Frm.Mix d R Rk) (hI : Frm.Mix d I Ik)
  {S : Comp.Simu A C A' C'} (hδ : 0 ≤ δ) (h : ∀ (k : K), d.Supp k → Comp.Realizes δ (Rk k) S (Ik k)) :
  Comp.Realizes δ R S I
-/
#guard_msgs in #check Frm.Mix.realizes
/-- info: 'Frm.Mix.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mix.realizes

-- Let the program's next step, on d or more opened values, possibly call H but always stop. Suppose the program cut at depth d
-- has the standard shape and the program is ε-simulatable from the output, with ε ≥ 0. Then Exec of the program on the standard
-- source with n records realizes F_alg with error nε, using the simulator built from Sim.
/--
info: Frm.Std.sim_realizes_stop {Pt Pb In Sl X O Out HX HY : Type} {ε : Rat} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (P : Frm.Pol Pt) (x0 : X) (n : Nat)
  (hY : uY ≠ []) (hε : 0 ≤ ε) (hd : Γ.Stops d) (hs : Frm.Std.Shape (Γ.cut d) idx d)
  (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε) :
  Comp.Realizes (↑n * ε) (Frm.ideal Γ P x0 uY (Frm.Std.stdSrc F.gen F.pub D mk n)) (Frm.Std.simStd Γ P mk idx n sim)
    (F.res P Γ.once uY)
-/
#guard_msgs in #check Frm.Std.sim_realizes_stop
/-- info: 'Frm.Std.sim_realizes_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.sim_realizes_stop

-- Fix a key k in the support of Gen. If an MPC layer realizes with error δ F_open over the standard source with key k and n
-- records, with maps reading only their named records and the same corrupt set, and a standard Γ is ε-simulatable from the
-- output, then π_Γ over it and H realizes F_alg with key k with error δ+nε.
/--
info: Frm.Ev.engine_alg_key {Pt Pb In Sl X O Out HX HY A C : Type} {δ ε : Rat} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {k : X} (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  (hs : Frm.Std.Shape Γ idx d) (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε) (hk : F.gen.Supp k)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n))) :
  Comp.Realizes (δ + ↑n * ε) (Frm.scheme Γ P uY R)
    ((((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.simRun Γ P B (Frm.Std.SA Pt) (Pb ⊕ Bool))).comp
      (Frm.Std.simStd Γ P mk idx n sim))
    ((F.at k).res P Γ.once uY)
-/
#guard_msgs in #check Frm.Ev.engine_alg_key
/-- info: 'Frm.Ev.engine_alg_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.engine_alg_key

-- Fix a key k in the support of Gen. If an MPC layer realizes with error δ F_open over the standard source with n presignature
-- records and key k, sharing the corrupt set and reading only named records, and the program is standard and ε-simulatable from
-- the output, then π over it and H realizes F_alg with presignatures and key k with error δ+nε.
/--
info: Frm.Pre.engine_pre_key {Pt Pb Pp In X O Out HX HY A C : Type} {δ ε : Rat} {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat} {uY : List HY}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {k : X} (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O)
  (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Pre.Shape Γ d)
  (h : Frm.Pre.FinSim Γ F mk d uY sim ε) (hk : F.gen.Supp k)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Frm.Pre.SC Pb Pp)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Pre.preSrc (F.at k) mk n))) :
  Comp.Realizes (δ + ↑n * ε) (Frm.scheme Γ P uY R)
    ((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp (Frm.simRun Γ P B (Frm.Std.SA Pt) (Frm.Pre.SC Pb Pp))).comp
      (Frm.Pre.simPre Γ P mk n sim))
    (Frm.Pre.preRes (F.at k) P uY)
-/
#guard_msgs in #check Frm.Pre.engine_pre_key
/-- info: 'Frm.Pre.engine_pre_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.engine_pre_key

-- Let Pre draw the public part from A and then the state from C. Suppose that for each key, slot, public part in the support,
-- input and table, the opened values with the table are ε-close, over the draw of the state, to the simulator's list on the
-- output of Fin. Then the ideal execution of a standard one-time-slot program with n presignatures realizes F_alg with
-- presignatures with error nε.
/--
info: Frm.Pre.avg_realizes {Pt Pb Pp In X O Out HX HY : Type} {F : Frm.Pre.Two X Pb Pp In Out HX HY} {A : X → Skel.Dist Pp}
  {C : X → Pp → Skel.Dist X} {uY : List HY} (P : Frm.Pol Pt) {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {mk : List Pt → Pp → Pb} {d : Nat} {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε : Rat} (x0 : X)
  (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Pre.Shape Γ d) (hp : Frm.Pre.Split F A C)
  (h : Frm.Pre.FinAvg Γ F A C mk d uY sim ε) :
  Comp.Realizes (↑n * ε) (Frm.ideal Γ P x0 uY (Frm.Pre.preSrc F mk n)) (Frm.Pre.simPre Γ P mk n sim)
    (Frm.Pre.preRes F P uY)
-/
#guard_msgs in #check Frm.Pre.avg_realizes
/-- info: 'Frm.Pre.avg_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.avg_realizes

-- Under the same condition on average over the state, for a key k in the support of Gen, the ideal execution on the standard
-- source with key k and n presignatures realizes F_alg with presignatures and key k with error nε, with one simulator for all
-- keys.
/--
info: Frm.Pre.avg_realizes_key {Pt Pb Pp In X O Out HX HY : Type} {F : Frm.Pre.Two X Pb Pp In Out HX HY}
  {A : X → Skel.Dist Pp} {C : X → Pp → Skel.Dist X} {uY : List HY} (P : Frm.Pol Pt) {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {mk : List Pt → Pp → Pb} {d : Nat} {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε : Rat} {k : X}
  (x0 : X) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Pre.Shape Γ d) (hp : Frm.Pre.Split F A C)
  (h : Frm.Pre.FinAvg Γ F A C mk d uY sim ε) (hk : F.gen.Supp k) :
  Comp.Realizes (↑n * ε) (Frm.ideal Γ P x0 uY (Frm.Pre.preSrc (F.at k) mk n)) (Frm.Pre.simPre Γ P mk n sim)
    (Frm.Pre.preRes (F.at k) P uY)
-/
#guard_msgs in #check Frm.Pre.avg_realizes_key
/-- info: 'Frm.Pre.avg_realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.avg_realizes_key

-- Under the same condition, for a key k in the support of Gen, if an MPC layer realizes F_open over the standard source with
-- key k with error δ, sharing the corrupt set and reading only named records, then π over it and H realizes F_alg with
-- presignatures and key k with error δ+nε.
/--
info: Frm.Pre.engine_avg_key {Pt Pb Pp In X O Out HX HY A' C' : Type} {F : Frm.Pre.Two X Pb Pp In Out HX HY}
  {A : X → Skel.Dist Pp} {C : X → Pp → Skel.Dist X} {uY : List HY} (P : Frm.Pol Pt) {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {mk : List Pt → Pp → Pb} {d : Nat} {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε : Rat} {k : X}
  {δ : Rat} (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  (hs : Frm.Pre.Shape Γ d) (hp : Frm.Pre.Split F A C) (h : Frm.Pre.FinAvg Γ F A C mk d uY sim ε) (hk : F.gen.Supp k)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A' C'}
  {σ :
    Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Frm.Pre.SC Pb Pp)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Pre.preSrc (F.at k) mk n))) :
  Comp.Realizes (δ + ↑n * ε) (Frm.scheme Γ P uY R)
    ((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp (Frm.simRun Γ P B (Frm.Std.SA Pt) (Frm.Pre.SC Pb Pp))).comp
      (Frm.Pre.simPre Γ P mk n sim))
    (Frm.Pre.preRes (F.at k) P uY)
-/
#guard_msgs in #check Frm.Pre.engine_avg_key
/-- info: 'Frm.Pre.engine_avg_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.engine_avg_key

-- Under the same condition, on an MPC layer that realizes F_open over the standard source with error δ, a forgery has
-- probability at most δ+nε plus the advantage in the game with presignatures of the adversary with the simulators inside.
/--
info: Frm.Pre.engine_avg {Pt Pb Pp In X O Out Sg HX HY A' C' : Type} {F : Frm.Pre.Two X Pb Pp In Out HX HY}
  {A : X → Skel.Dist Pp} {C : X → Pp → Skel.Dist X} {uY : List HY} (P : Frm.Pol Pt) {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {mk : List Pt → Pp → Pb} {d : Nat} {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε δ : Rat}
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  (hs : Frm.Pre.Shape Γ d) (hp : Frm.Pre.Split F A C) (h : Frm.Pre.FinAvg Γ F A C mk d uY sim ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A' C'}
  {σ :
    Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Frm.Pre.SC Pb Pp)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Pre.preSrc F mk n))) (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A' ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C' ⊕ HY) (Pt × In × Sg)) :
  Frm.forge P true vf (Frm.scheme Γ P uY R) T ≤
    Frm.Pre.preEuf F vf uY
        (Frm.Pre.toPre
          (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun Γ P B (Frm.Std.SA Pt) (Frm.Pre.SC Pb Pp))).comp
                (Frm.Pre.simPre Γ P mk n sim)).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Pre.engine_avg
/-- info: 'Frm.Pre.engine_avg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.engine_avg

-- The same bound on forgery if the MPC layer has error δ only against the distinguisher made of the adversary, the game, the
-- honest parties and H.
/--
info: Frm.Pre.engine_avg_at {Pt Pb Pp In X O Out Sg HX HY A' C' : Type} {F : Frm.Pre.Two X Pb Pp In Out HX HY}
  {A : X → Skel.Dist Pp} {C : X → Pp → Skel.Dist X} {uY : List HY} (P : Frm.Pol Pt) {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {mk : List Pt → Pp → Pb} {d : Nat} {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε δ : Rat}
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  (hs : Frm.Pre.Shape Γ d) (hp : Frm.Pre.Split F A C) (h : Frm.Pre.FinAvg Γ F A C mk d uY sim ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A' C'}
  {σ :
    Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Frm.Pre.SC Pb Pp)}
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A' ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C' ⊕ HY) (Pt × In × Sg))
  (hR : Comp.RealizesAt (Frm.toLayer Γ P uY (Frm.game P true vf T)) δ R σ ((Frm.box B).on (Frm.Pre.preSrc F mk n))) :
  Frm.forge P true vf (Frm.scheme Γ P uY R) T ≤
    Frm.Pre.preEuf F vf uY
        (Frm.Pre.toPre
          (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun Γ P B (Frm.Std.SA Pt) (Frm.Pre.SC Pb Pp))).comp
                (Frm.Pre.simPre Γ P mk n sim)).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Pre.engine_avg_at
/-- info: 'Frm.Pre.engine_avg_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.engine_avg_at

-- Take a key k in the support of Gen, a standard program ε-simulatable from the output with ε ≥ 0, and allowed maps reading
-- only their records. If R realizes F_open over the standard source with key k and n records with error δ against T with the
-- protocol and H absorbed, then π(R∥H) realizes F_alg with key k against T with error δ+nε.
/--
info: Frm.Ev.engine_alg_key_at {Pt Pb In Sl X O Out HX HY A C : Type} {δ ε : Rat} {uY : List HY}
  {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d : Nat} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {k : X} (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  (hs : Frm.Std.Shape Γ idx d) (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε) (hk : F.gen.Supp k)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) Bool)
  (hR :
    Comp.RealizesAt (Frm.toLayer Γ P uY T) δ R σ ((Frm.box B).on (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n))) :
  Comp.RealizesAt T (δ + ↑n * ε) (Frm.scheme Γ P uY R)
    ((((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.simRun Γ P B (Frm.Std.SA Pt) (Pb ⊕ Bool))).comp
      (Frm.Std.simStd Γ P mk idx n sim))
    ((F.at k).res P Γ.once uY)
-/
#guard_msgs in #check Frm.Ev.engine_alg_key_at
/-- info: 'Frm.Ev.engine_alg_key_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.engine_alg_key_at

-- The same with presignatures: for a key k in the support of Gen, if the MPC layer for the source with key k has error δ
-- against T combined with the parties and H, the protocol realizes the scheme with presignatures at k against T with error δ +
-- nε.
/--
info: Frm.Pre.engine_pre_key_at {Pt Pb Pp In X O Out HX HY A C : Type} {δ ε : Rat} {uY : List HY}
  {Γ : Frm.Prg Pt Pb In Nat X O HX HY} {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {k : X} (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O)
  (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Frm.Pre.SC Pb Pp)}
  (hs : Frm.Pre.Shape Γ d) (h : Frm.Pre.FinSim Γ F mk d uY sim ε) (hk : F.gen.Supp k)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) Bool)
  (hR : Comp.RealizesAt (Frm.toLayer Γ P uY T) δ R σ ((Frm.box B).on (Frm.Pre.preSrc (F.at k) mk n))) :
  Comp.RealizesAt T (δ + ↑n * ε) (Frm.scheme Γ P uY R)
    ((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp (Frm.simRun Γ P B (Frm.Std.SA Pt) (Frm.Pre.SC Pb Pp))).comp
      (Frm.Pre.simPre Γ P mk n sim))
    (Frm.Pre.preRes (F.at k) P uY)
-/
#guard_msgs in #check Frm.Pre.engine_pre_key_at
/-- info: 'Frm.Pre.engine_pre_key_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.engine_pre_key_at

/-! ## Guards and restricted approvals (Section 3) -/

-- Over an MPC layer with error δ for the presignature source with n records, take a one-time program guarded by a public test
-- t(pk, m) that may call H, ε-simulatable on inputs in V, with Fin total on generated keys and presignatures. Forgery ≤ an
-- explicit reduction's presignature-game advantage against the guarded scheme + δ + nε + the probability that the reduction
-- obtains a Fin output on an input outside V.
/--
info: Frm.Pre.forge_guard {Pt Pb Pp In X O Out Sg HX HY A C : Type} {uY : List HY} {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε δ : Rat} {V : X → In → Prop} (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Frm.Pre.SC Pb Pp)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Pre.preSrc F mk n))) (t : Pb → In → Frm.HP HX HY Bool)
  (hF : Frm.Pre.Total F uY) (hs : Frm.Pre.Shape Γ (d + 1)) (h : Frm.Pre.FinSimOn Γ F V mk (d + 1) uY sim ε)
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Sg)) :
  have T' := Frm.Pre.inside (Frm.Std.guardPrg t Γ) P B mk n (Frm.Std.guardSim sim) σ T;
  Frm.forge P true vf (Frm.scheme (Frm.Std.guardPrg t Γ) P uY R) T ≤
    Frm.Pre.preEuf (Frm.Pre.guardTwo t F) vf uY (Frm.Pre.toPre T') +
      (δ + ↑n * ε + Frm.Pre.strays (Frm.Pre.guardTwo t F) P uY (Frm.Std.Passes V) T')
-/
#guard_msgs in #check Frm.Pre.forge_guard
/-- info: 'Frm.Pre.forge_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.forge_guard

-- Over an MPC layer with error δ for the presignature source with n records, assume every allowed set has an honest member and
-- take a one-time program ε-simulatable on inputs in V, with Fin total on generated keys and presignatures. Forgery ≤ an
-- explicit reduction's presignature-game advantage + δ + nε + the probability that the reduction makes an honest party approve
-- an input outside V.
/--
info: Frm.Pre.forge_approved {Pt Pb Pp In X O Out Sg HX HY A C : Type} {uY : List HY} {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε δ : Rat} {V : X → In → Prop} (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Frm.Pre.SC Pb Pp)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Pre.preSrc F mk n)))
  (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false) (hF : Frm.Pre.Total F uY) (hs : Frm.Pre.Shape Γ d)
  (h : Frm.Pre.FinSimOn Γ F V mk d uY sim ε) (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Sg)) :
  Frm.forge P true vf (Frm.scheme Γ P uY R) T ≤
    Frm.Pre.preEuf F vf uY (Frm.Pre.toPre (Frm.Pre.inside Γ P B mk n sim σ T)) +
      (δ + ↑n * ε + Frm.Pre.offside F P uY V (Frm.Pre.inside Γ P B mk n sim σ T))
-/
#guard_msgs in #check Frm.Pre.forge_approved
/-- info: 'Frm.Pre.forge_approved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.forge_approved

-- For a key k in the support of Gen, if an MPC layer δ-realizes F_open on the standard source with key k, the protocol of the
-- guarded standard program (test t on pk and m first) is the guarded F_alg with key k, for each distinguisher and one-sidedly,
-- up to δ + nε + Pr[a guarded evaluation in its simulated run succeeds on m with ¬V(k,m)], given ε-simulatability on inputs
-- satisfying V, Eval total under k, and maps reading only their records.
/--
info: Frm.Std.engine_guard_key {Pt Pb In Sl X O Out HX HY A C α : Type} {δ ε : Rat} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {V : X → In → Prop} {k : X} (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  (hk : F.gen.Supp k) (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n)))
  (t : Pb → In → Frm.HP HX HY Bool) (hF : Frm.Std.Total (F.at k) uY) (hs : Frm.Std.Shape Γ idx (d + 1))
  (h : Frm.Std.OutSimOn Γ F V D mk idx (d + 1) uY sim ε)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) α) :
  have T' := Frm.Std.inside (Frm.Std.guardPrg t Γ) P B mk idx n (Frm.Std.guardSim sim) σ T;
  Skel.Close (δ + ↑n * ε + Frm.Std.unsound ((Frm.Std.guardAlg t F).at k) uY (Frm.Std.Passes V) (Frm.Std.toAsk T'))
    (T.out (Frm.scheme (Frm.Std.guardPrg t Γ) P uY R).sys) (T'.out (((Frm.Std.guardAlg t F).at k).res P Γ.once uY).sys)
-/
#guard_msgs in #check Frm.Std.engine_guard_key
/-- info: 'Frm.Std.engine_guard_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.engine_guard_key

-- For a key k in the support of Gen, if an MPC layer δ-realizes F_open on the standard source with key k, the protocol of a
-- standard program is F_alg with key k, for each distinguisher and one-sidedly, up to δ + nε + Pr[an honest party approves m
-- with ¬V(k,m)], given ε-simulatability on inputs satisfying V, Eval total under k, maps reading only their records, and an
-- honest member in every allowed set.
/--
info: Frm.Std.engine_approved_key {Pt Pb In Sl X O Out HX HY A C α : Type} {δ ε : Rat} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {V : X → In → Prop} {k : X} (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  (hk : F.gen.Supp k) (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n)))
  (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false) (hF : Frm.Std.Total (F.at k) uY)
  (hs : Frm.Std.Shape Γ idx d) (h : Frm.Std.OutSimOn Γ F V D mk idx d uY sim ε)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) α) :
  Skel.Close (δ + ↑n * ε + Frm.Std.offside (F.at k) P Γ.once uY V (Frm.Std.inside Γ P B mk idx n sim σ T))
    (T.out (Frm.scheme Γ P uY R).sys) ((Frm.Std.inside Γ P B mk idx n sim σ T).out ((F.at k).res P Γ.once uY).sys)
-/
#guard_msgs in #check Frm.Std.engine_approved_key
/-- info: 'Frm.Std.engine_approved_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.engine_approved_key

-- If an MPC layer δ-realizes F_open on the standard source, ε-simulatability holds on inputs satisfying V and Eval is total on
-- generated keys, then a forgery on an unaccepted input against the guarded standard program's protocol has probability at most
-- the EUF-CMA advantage against the guarded scheme plus δ + nε + Pr[a guarded evaluation succeeds on m with ¬V(k,m)], averaged
-- over keys.
/--
info: Frm.Std.forge_guard {Pt Pb In Sl X O Out HX HY A C : Type} {δ ε : Rat} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {V : X → In → Prop} (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Std.stdSrc F.gen F.pub D mk n))) (t : Pb → In → Frm.HP HX HY Bool)
  (hF : Frm.Std.Total F uY) (hs : Frm.Std.Shape Γ idx (d + 1)) (h : Frm.Std.OutSimOn Γ F V D mk idx (d + 1) uY sim ε)
  (vf : Pb → In → Option Out → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Option Out)) :
  have T' := Frm.Std.inside (Frm.Std.guardPrg t Γ) P B mk idx n (Frm.Std.guardSim sim) σ T;
  Frm.forge P Γ.once vf (Frm.scheme (Frm.Std.guardPrg t Γ) P uY R) T ≤
    Frm.cma (Frm.Std.guardAlg t F) vf uY (Frm.Ev.toCma T') +
      (δ + ↑n * ε + Frm.Std.unsound (Frm.Std.guardAlg t F) uY (Frm.Std.Passes V) (Frm.Std.toAsk T'))
-/
#guard_msgs in #check Frm.Std.forge_guard
/-- info: 'Frm.Std.forge_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.forge_guard

-- Assume a standard program ε-simulatable from the output on inputs m with V(x,m), Eval total on generated keys, an honest
-- member in every allowed set, and an MPC layer that δ-realizes F_open over the standard source with n records. Then forgery
-- against π_Prg ≤ the reduction's EUF-CMA advantage + δ + nε + Pr[an honest party approves some m with ¬V(x,m) against F_alg].
/--
info: Frm.Std.forge_approved {Pt Pb In Sl X O Out HX HY A C : Type} {δ ε : Rat} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {V : X → In → Prop} (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Std.stdSrc F.gen F.pub D mk n)))
  (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false) (hF : Frm.Std.Total F uY) (hs : Frm.Std.Shape Γ idx d)
  (h : Frm.Std.OutSimOn Γ F V D mk idx d uY sim ε) (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Out)) :
  Frm.forge P Γ.once vf (Frm.scheme Γ P uY R) T ≤
    Frm.cma F vf uY (Frm.Ev.toCma (Frm.Std.inside Γ P B mk idx n sim σ T)) +
      (δ + ↑n * ε + Frm.Std.offside F P Γ.once uY V (Frm.Std.inside Γ P B mk idx n sim σ T))
-/
#guard_msgs in #check Frm.Std.forge_approved
/-- info: 'Frm.Std.forge_approved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.forge_approved

-- The bound of Pre.forge_guard, if δ is the error of the MPC layer against one distinguisher: the forgery game of T, with the
-- parties and H inside.
/--
info: Frm.Pre.forge_guard_at {Pt Pb Pp In X O Out Sg HX HY A C : Type} {δ ε : Rat} {uY : List HY}
  {Γ : Frm.Prg Pt Pb In Nat X O HX HY} {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {V : X → In → Prop} (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Frm.Pre.SC Pb Pp)}
  (t : Pb → In → Frm.HP HX HY Bool) (hF : Frm.Pre.Total F uY) (hs : Frm.Pre.Shape Γ (d + 1))
  (h : Frm.Pre.FinSimOn Γ F V mk (d + 1) uY sim ε) (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Sg))
  (hR :
    Comp.RealizesAt (Frm.toLayer (Frm.Std.guardPrg t Γ) P uY (Frm.game P true vf T)) δ R σ
      ((Frm.box B).on (Frm.Pre.preSrc F mk n))) :
  have T' := Frm.Pre.inside (Frm.Std.guardPrg t Γ) P B mk n (Frm.Std.guardSim sim) σ T;
  Frm.forge P true vf (Frm.scheme (Frm.Std.guardPrg t Γ) P uY R) T ≤
    Frm.Pre.preEuf (Frm.Pre.guardTwo t F) vf uY (Frm.Pre.toPre T') +
      (δ + ↑n * ε + Frm.Pre.strays (Frm.Pre.guardTwo t F) P uY (Frm.Std.Passes V) T')
-/
#guard_msgs in #check Frm.Pre.forge_guard_at
/-- info: 'Frm.Pre.forge_guard_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.forge_guard_at

-- The bound of Pre.forge_approved, if δ is the error of the MPC layer against one distinguisher: the forgery game of T, with
-- the parties and H inside.
/--
info: Frm.Pre.forge_approved_at {Pt Pb Pp In X O Out Sg HX HY A C : Type} {δ ε : Rat} {uY : List HY}
  {Γ : Frm.Prg Pt Pb In Nat X O HX HY} {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {V : X → In → Prop} (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Frm.Pre.SC Pb Pp)}
  (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false) (hF : Frm.Pre.Total F uY) (hs : Frm.Pre.Shape Γ d)
  (h : Frm.Pre.FinSimOn Γ F V mk d uY sim ε) (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Sg))
  (hR : Comp.RealizesAt (Frm.toLayer Γ P uY (Frm.game P true vf T)) δ R σ ((Frm.box B).on (Frm.Pre.preSrc F mk n))) :
  have T' := Frm.Pre.inside Γ P B mk n sim σ T;
  Frm.forge P true vf (Frm.scheme Γ P uY R) T ≤
    Frm.Pre.preEuf F vf uY (Frm.Pre.toPre T') + (δ + ↑n * ε + Frm.Pre.offside F P uY V T')
-/
#guard_msgs in #check Frm.Pre.forge_approved_at
/-- info: 'Frm.Pre.forge_approved_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.forge_approved_at

-- The bound of Std.engine_guard_key for a T that outputs a bit, if δ is the error of the MPC layer against one distinguisher: T
-- with the parties and H inside.
/--
info: Frm.Std.engine_guard_key_at {Pt Pb In Sl X O Out HX HY A C : Type} {δ ε : Rat} {uY : List HY}
  {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d : Nat} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {V : X → In → Prop}
  {k : X} (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ [])
  (hε : 0 ≤ ε) {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  (hk : F.gen.Supp k) (t : Pb → In → Frm.HP HX HY Bool) (hF : Frm.Std.Total (F.at k) uY)
  (hs : Frm.Std.Shape Γ idx (d + 1)) (h : Frm.Std.OutSimOn Γ F V D mk idx (d + 1) uY sim ε)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) Bool)
  (hR :
    Comp.RealizesAt (Frm.toLayer (Frm.Std.guardPrg t Γ) P uY T) δ R σ
      ((Frm.box B).on (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n))) :
  have T' := Frm.Std.inside (Frm.Std.guardPrg t Γ) P B mk idx n (Frm.Std.guardSim sim) σ T;
  Frm.Ev.pr (Frm.scheme (Frm.Std.guardPrg t Γ) P uY R) T ≤
    Frm.Ev.pr (((Frm.Std.guardAlg t F).at k).res P Γ.once uY) T' +
      (δ + ↑n * ε + Frm.Std.unsound ((Frm.Std.guardAlg t F).at k) uY (Frm.Std.Passes V) (Frm.Std.toAsk T'))
-/
#guard_msgs in #check Frm.Std.engine_guard_key_at
/-- info: 'Frm.Std.engine_guard_key_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.engine_guard_key_at

-- The bound of Std.engine_approved_key for a T that outputs a bit, if δ is the error of the MPC layer against one
-- distinguisher: T with the parties and H inside.
/--
info: Frm.Std.engine_approved_key_at {Pt Pb In Sl X O Out HX HY A C : Type} {δ ε : Rat} {uY : List HY}
  {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d : Nat} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {V : X → In → Prop}
  {k : X} (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ [])
  (hε : 0 ≤ ε) {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  (hk : F.gen.Supp k) (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false) (hF : Frm.Std.Total (F.at k) uY)
  (hs : Frm.Std.Shape Γ idx d) (h : Frm.Std.OutSimOn Γ F V D mk idx d uY sim ε)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) Bool)
  (hR :
    Comp.RealizesAt (Frm.toLayer Γ P uY T) δ R σ ((Frm.box B).on (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n))) :
  have T' := Frm.Std.inside Γ P B mk idx n sim σ T;
  Frm.Ev.pr (Frm.scheme Γ P uY R) T ≤
    Frm.Ev.pr ((F.at k).res P Γ.once uY) T' + (δ + ↑n * ε + Frm.Std.offside (F.at k) P Γ.once uY V T')
-/
#guard_msgs in #check Frm.Std.engine_approved_key_at
/-- info: 'Frm.Std.engine_approved_key_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.engine_approved_key_at

-- The bound of Std.forge_guard, if δ is the error of the MPC layer against one distinguisher: the forgery game of T, with the
-- parties and H inside.
/--
info: Frm.Std.forge_guard_at {Pt Pb In Sl X O Out HX HY A C : Type} {δ ε : Rat} {uY : List HY}
  {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d : Nat} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {V : X → In → Prop}
  (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  (t : Pb → In → Frm.HP HX HY Bool) (hF : Frm.Std.Total F uY) (hs : Frm.Std.Shape Γ idx (d + 1))
  (h : Frm.Std.OutSimOn Γ F V D mk idx (d + 1) uY sim ε) (vf : Pb → In → Option Out → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Option Out))
  (hR :
    Comp.RealizesAt (Frm.toLayer (Frm.Std.guardPrg t Γ) P uY (Frm.game P Γ.once vf T)) δ R σ
      ((Frm.box B).on (Frm.Std.stdSrc F.gen F.pub D mk n))) :
  have T' := Frm.Std.inside (Frm.Std.guardPrg t Γ) P B mk idx n (Frm.Std.guardSim sim) σ T;
  Frm.forge P Γ.once vf (Frm.scheme (Frm.Std.guardPrg t Γ) P uY R) T ≤
    Frm.cma (Frm.Std.guardAlg t F) vf uY (Frm.Ev.toCma T') +
      (δ + ↑n * ε + Frm.Std.unsound (Frm.Std.guardAlg t F) uY (Frm.Std.Passes V) (Frm.Std.toAsk T'))
-/
#guard_msgs in #check Frm.Std.forge_guard_at
/-- info: 'Frm.Std.forge_guard_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.forge_guard_at

-- The bound of Std.forge_approved, if δ is the error of the MPC layer against one distinguisher: the forgery game of T, with
-- the parties and H inside.
/--
info: Frm.Std.forge_approved_at {Pt Pb In Sl X O Out HX HY A C : Type} {δ ε : Rat} {uY : List HY}
  {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d : Nat} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {V : X → In → Prop}
  (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false) (hF : Frm.Std.Total F uY) (hs : Frm.Std.Shape Γ idx d)
  (h : Frm.Std.OutSimOn Γ F V D mk idx d uY sim ε) (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Out))
  (hR :
    Comp.RealizesAt (Frm.toLayer Γ P uY (Frm.game P Γ.once vf T)) δ R σ
      ((Frm.box B).on (Frm.Std.stdSrc F.gen F.pub D mk n))) :
  have T' := Frm.Std.inside Γ P B mk idx n sim σ T;
  Frm.forge P Γ.once vf (Frm.scheme Γ P uY R) T ≤
    Frm.cma F vf uY (Frm.Ev.toCma T') + (δ + ↑n * ε + Frm.Std.offside F P Γ.once uY V T')
-/
#guard_msgs in #check Frm.Std.forge_approved_at
/-- info: 'Frm.Std.forge_approved_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Std.forge_approved_at

/-! ## Unforgeability (Section 3) -/

-- Let the program be standard and ε-simulatable from the output, with ε ≥ 0. Let an MPC layer realize F_open over the standard
-- source with n records, with error δ, the program's corrupt set and allowed maps reading only their records. Then forgery
-- against π on a non-accepted input has probability ≤ δ + nε plus one reduction's EUF-CMA advantage.
/--
info: Frm.Ev.engine_cma {Pt Pb In Sl X O Out HX HY A C : Type} {δ ε : Rat} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O)
  (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Std.Shape Γ idx d)
  (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε) {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Std.stdSrc F.gen F.pub D mk n)))
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Out)) :
  Frm.forge P Γ.once vf (Frm.scheme Γ P uY R) T ≤
    Frm.cma F vf uY
        (Frm.Ev.toCma
          (((((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.simRun Γ P B (Frm.Std.SA Pt) (Pb ⊕ Bool))).comp
                (Frm.Std.simStd Γ P mk idx n sim)).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Ev.engine_cma
/-- info: 'Frm.Ev.engine_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.engine_cma

-- Take a standard program with one-time slots, where slot j names the key and record j+1, that is ε-simulatable from the
-- output. Let an MPC layer δ-realize F_open on the standard source with n presignatures, with the same corrupt set and maps
-- reading only their records. Then forgery against π on an unaccepted input has probability ≤ δ + nε plus the presignature-game
-- advantage of the simulator-built reduction.
/--
info: Frm.Pre.engine_pre {Pt Pb Pp In X O Out Sg HX HY A C : Type} {δ ε : Rat} {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat} {uY : List HY}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O)
  (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Pre.Shape Γ d)
  (h : Frm.Pre.FinSim Γ F mk d uY sim ε) {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Frm.Pre.SC Pb Pp)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Pre.preSrc F mk n))) (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Sg)) :
  Frm.forge P true vf (Frm.scheme Γ P uY R) T ≤
    Frm.Pre.preEuf F vf uY
        (Frm.Pre.toPre
          (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun Γ P B (Frm.Std.SA Pt) (Frm.Pre.SC Pb Pp))).comp
                (Frm.Pre.simPre Γ P mk n sim)).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Pre.engine_pre
/-- info: 'Frm.Pre.engine_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.engine_pre

-- For a standard program that is ε-simulatable from the output, and an MPC layer realizing F_open on the standard source with n
-- records with error δ against the single distinguisher formed by the forgery game, the parties and H, forgery on an unaccepted
-- input has probability at most δ + nε plus the EUF-CMA advantage for Eval of the explicit reduction.
/--
info: Frm.Ev.engine_cma_at {Pt Pb In Sl X O Out HX HY A C : Type} {δ ε : Rat} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O)
  (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Std.Shape Γ idx d)
  (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε) {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Out))
  (hR :
    Comp.RealizesAt (Frm.toLayer Γ P uY (Frm.game P Γ.once vf T)) δ R σ
      ((Frm.box B).on (Frm.Std.stdSrc F.gen F.pub D mk n))) :
  Frm.forge P Γ.once vf (Frm.scheme Γ P uY R) T ≤
    Frm.cma F vf uY
        (Frm.Ev.toCma
          (((((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.simRun Γ P B (Frm.Std.SA Pt) (Pb ⊕ Bool))).comp
                (Frm.Std.simStd Γ P mk idx n sim)).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Ev.engine_cma_at
/-- info: 'Frm.Ev.engine_cma_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.engine_cma_at

-- Consider a program with one-time slots, where slot j names the key and record j+1, with depth at most d, maps reading only
-- named records, and ε-simulatable from the output. If an MPC layer realizes F_open over the standard source with n records,
-- with error δ against this adversary's distinguisher, forgery on an unaccepted input has probability ≤ δ+nε plus the
-- presignature-game advantage of the explicit reduction.
/--
info: Frm.Pre.engine_pre_at {Pt Pb Pp In X O Out Sg HX HY A C : Type} {δ ε : Rat} {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat} {uY : List HY}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O)
  (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Pre.Shape Γ d)
  (h : Frm.Pre.FinSim Γ F mk d uY sim ε) {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Frm.Pre.SC Pb Pp)}
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Sg))
  (hR : Comp.RealizesAt (Frm.toLayer Γ P uY (Frm.game P true vf T)) δ R σ ((Frm.box B).on (Frm.Pre.preSrc F mk n))) :
  Frm.forge P true vf (Frm.scheme Γ P uY R) T ≤
    Frm.Pre.preEuf F vf uY
        (Frm.Pre.toPre
          (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun Γ P B (Frm.Std.SA Pt) (Frm.Pre.SC Pb Pp))).comp
                (Frm.Pre.simPre Γ P mk n sim)).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Pre.engine_pre_at
/-- info: 'Frm.Pre.engine_pre_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.engine_pre_at

-- Suppose an MPC layer realizes F_open[Src] with error δ against the single distinguisher built from the forgery game and
-- adversary T, the corrupt sets agree, and allowed maps read only their named records. Then T forges against π over the layer
-- and H with probability at most δ plus the probability that T, run with the layer's and protocol simulators, forges against
-- Exec(the program, the source).
/--
info: Frm.engine_forge_at {Pt Pb In Sl X O Out HX HY A C A' C' : Type} {δ : Rat} (Γ : Frm.Prg Pt Pb In Sl X O HX HY)
  (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (uY : List HY) {S : Frm.Src Pt Pb X A C}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {σ : Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C)} (once : Bool)
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A' ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C' ⊕ HY) (Pt × In × Out))
  (h : Comp.RealizesAt (Frm.toLayer Γ P uY (Frm.game P once vf T)) δ R σ ((Frm.box B).on S)) :
  Frm.forge P once vf (Frm.scheme Γ P uY R) T ≤
    Frm.forge P once vf (Frm.ideal Γ P B.x0 uY S)
        ((((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.simRun Γ P B A C)).absorb T) +
      δ
-/
#guard_msgs in #check Frm.engine_forge_at
/-- info: 'Frm.engine_forge_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.engine_forge_at

-- For a standard program ε-simulatable from the output, let an MPC layer realize F_open over the standard source with n
-- records, with error δ against adversaries of cost ≤ q, F_open's corrupt set that of the protocol, and maps reading only named
-- records. An adversary of cost ≤ q forges on an unaccepted input with probability ≤ δ + nε plus the EUF-CMA advantage of the
-- reduction running it with the simulators.
/--
info: Frm.Ev.engine_cma_leB {Pt Pb In Sl X O Out HX HY A' C' : Type} {δ ε : Rat} {c : A' → Nat} {q : Nat}
  {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d : Nat} {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)}
  (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  (hs : Frm.Std.Shape Γ idx d) (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {σ : Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  (hR : Comp.LeB c q δ R (σ.on ((Frm.box B).on (Frm.Std.stdSrc F.gen F.pub D mk n))))
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  {T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ A' ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C' ⊕ HY) (Pt × In × Out)}
  (hT : Skel.Prog.Budget (Comp.advCost (Frm.SH Pt In HX) (Frm.upCost Pt Sl In HX c)) T q) :
  Frm.forge P Γ.once vf (Frm.scheme Γ P uY R) T ≤
    Frm.cma F vf uY
        (Frm.Ev.toCma
          (((((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.simRun Γ P B (Frm.Std.SA Pt) (Pb ⊕ Bool))).comp
                (Frm.Std.simStd Γ P mk idx n sim)).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Ev.engine_cma_leB
/-- info: 'Frm.Ev.engine_cma_leB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.engine_cma_leB

/-! ## Secrecy games (Section 3) -/

-- For a standard program ε-simulatable from the output and a game whose challenge algorithm never stops, suppose each key's MPC
-- layer realizes F_open (reading only named records) over the standard source with n records via one simulator with error δ ≥
-- 0, never stopping within a budget. A total adversary within that budget gains at most a single-party adversary's gap plus
-- 2(δ+nε).
/--
info: Frm.Sec.engine_secret {Pt Pb In HX HY Out Q Y A C Sl X O : Type} {δ ε : Rat} (P : Frm.Pol Pt)
  {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d : Nat} {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)}
  (G : Frm.Sec X In Q Y HX HY) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ [])
  (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hs : Frm.Std.Shape Γ idx d) (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε)
  {E : X → Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  {okA : A → Prop} {c : A → Nat} {u : Nat}
  (hE :
    ∀ (k : X),
      F.gen.Supp k →
        Comp.Realizes δ (E k) σ ((Frm.box B).on (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n)) ∧
          Comp.Live (E k) Frm.any Frm.anyA okA c u)
  (hG : ∀ (k : X) (b : Bool) (q : Q), Comp.Tot Frm.any Frm.anyA (G.chal k b q) fun x => True)
  {T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Frm.CN Q ⊕ Pt × Frm.Act Sl In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ (Y ⊕ Bool) ⊕ Unit ⊕ C ⊕ HY)
      Bool}
  (t :
    Comp.Tot (Sum.elim Frm.any (Sum.elim Frm.any (Sum.elim Frm.any (Sum.elim okA Frm.any)))) Frm.anyA T fun x => True)
  (v :
    Skel.Prog.Budget (Sum.elim (fun x => 0) (Sum.elim (fun x => 0) (Sum.elim (fun x => 0) (Sum.elim c fun x => 0)))) T
      u)
  (b b' : Bool) :
  have S :=
    (((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.simRun Γ P B (Frm.Std.SA Pt) (Pb ⊕ Bool))).comp
      (Frm.Std.simStd Γ P mk idx n sim);
  have Z := G.toSingle P Γ.once ((S.right (Frm.CN Q) (Y ⊕ Bool)).absorb T);
  G.real P Γ.once F.gen (fun k => Frm.scheme Γ P uY (E k)) T b -
      G.real P Γ.once F.gen (fun k => Frm.scheme Γ P uY (E k)) T b' ≤
    G.single F uY Z b - G.single F uY Z b' + 2 * (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Sec.engine_secret
/-- info: 'Frm.Sec.engine_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.engine_secret

-- Consider threshold ElGamal decryption with a public validity test and proofs whose generation does not stop. The key is
-- shared in one committee by a linear scheme with uniform coins from a finite K that hides corrupt shares, and every allowed
-- set has honest rows recovering the key. A non-stopping adversary's IND-CCA or IND-CPA gap is then at most an explicit
-- single-party adversary's gap.
/--
info: Frm.Sec.elgamal_secret {Pt Rw HX HY K G Pr : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (once : Bool) (P : Frm.Pol Pt)
  (S : Frm.Lss.Par Pt Rw K) (Qs : List Pt → Prop) (hc : ∀ (i : Pt), S.com i = 0) (hS : S.Hides P.cor)
  (hQ : S.Quorum P.cor Qs) {u : List K} (hn : u.Nodup) (hm : ∀ (x : K), x ∈ u) (mk : List Pt → G) (gen : Skel.Dist K)
  (g : G) (Nm : Type) (valid : G → G × G × Pr → Frm.HP HX HY Bool) (pf : G → K → G → Skel.Prog HX HY Pr)
  (hp : ∀ (p : G) (r : K) (μ : G), Comp.Tot Frm.any Frm.anyA (pf p r μ) fun x => True) {uY : List HY} (hY : uY ≠ [])
  (Z : Frm.Sec K (G × G × Pr) (G × G) (G × G × Pr) HX HY)
  (hZ :
    Z = Frm.Sec.cca (fun x => Frm.Mod.smul x g) (Frm.Sec.egEnc u g pf) ∨
      Z = Frm.Sec.cpa (fun x => Frm.Mod.smul x g) (Frm.Sec.egEnc u g pf))
  {T :
    Skel.Prog
      (Frm.SH Pt (G × G × Pr) HX ⊕
        Frm.CN (G × G) ⊕
          Pt × Frm.Act (Nm × List Pt) (G × G × Pr) ⊕
            (Frm.Lss.Dlv Pt Rw (Frm.Lab (Nm × List Pt) (G × G × Pr)) K G ⊕ (Nat × Pt ⊕ Frm.Std.SA Pt) ⊕ Unit) ⊕ HX)
      (Frm.SB G HY ⊕
        (G × G × Pr ⊕ Bool) ⊕
          Unit ⊕
            (Bool ⊕
                (Option (Rw → K) ⊕ G ⊕ Bool) ⊕
                  List (Pt × Frm.Lss.Msg Pt Rw (Frm.Lab (Nm × List Pt) (G × G × Pr)) K G)) ⊕
              HY)
      Bool}
  (t : Comp.Tot Frm.any Frm.anyA T fun x => True) (b b' : Bool) :
  have E := Frm.Ev.elgamal gen g valid;
  have R := Frm.Sec.dealtEval Nm E once P uY S Qs u mk;
  have B :=
    Z.toSingle P once (((Frm.Sec.dealtSim Nm E once P S Qs u mk).right (Frm.CN (G × G)) (G × G × Pr ⊕ Bool)).absorb T);
  Z.real P once gen R T b - Z.real P once gen R T b' ≤ Z.single E.alg uY B b - Z.single E.alg uY B b'
-/
#guard_msgs in #check Frm.Sec.elgamal_secret
/-- info: 'Frm.Sec.elgamal_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.elgamal_secret

-- For threshold evaluation of the key times H(pk,m) with the key dealt over a linear sharing, where the ordinary dealer shares
-- it with uniform coefficients in one committee, corrupt rows hide it and honest rows of each allowed set recover it, the
-- real-or-random advantage is at most that of one explicit adversary against the single-party function. The random value is
-- uniform on the hash range uY, and a challenge is void on an accepted or evaluated input.
/--
info: Frm.Sec.prf_secret {Pt Rw In HX K G : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (once : Bool) (P : Frm.Pol Pt)
  (S : Frm.Lss.Par Pt Rw K) (Qs : List Pt → Prop) (hc : ∀ (i : Pt), S.com i = 0) (hS : S.Hides P.cor)
  (hQ : S.Quorum P.cor Qs) {u : List K} (hn : u.Nodup) (hm : ∀ (x : K), x ∈ u) (mk : List Pt → G) (gen : Skel.Dist K)
  (g : G) (Nm : Type) (enc : G → In → HX) {uY : List G} (hY : uY ≠ [])
  {T :
    Skel.Prog
      (Frm.SH Pt In HX ⊕
        Frm.CN In ⊕
          Pt × Frm.Act (Nm × List Pt) In ⊕
            (Frm.Lss.Dlv Pt Rw (Frm.Lab (Nm × List Pt) In) K G ⊕ (Nat × Pt ⊕ Frm.Std.SA Pt) ⊕ Unit) ⊕ HX)
      (Frm.SB G G ⊕
        (Option G ⊕ Bool) ⊕
          Unit ⊕
            (Bool ⊕ (Option (Rw → K) ⊕ G ⊕ Bool) ⊕ List (Pt × Frm.Lss.Msg Pt Rw (Frm.Lab (Nm × List Pt) In) K G)) ⊕ G)
      Bool}
  (t : Comp.Tot Frm.any Frm.anyA T fun x => True) (b b' : Bool) :
  have E := Frm.Ev.bls gen g enc;
  have Z := Frm.Sec.prf E.alg (Skel.Dist.map some (Skel.Dist.unif uY));
  have R := Frm.Sec.dealtEval Nm E once P uY S Qs u mk;
  have B := Z.toSingle P once (((Frm.Sec.dealtSim Nm E once P S Qs u mk).right (Frm.CN In) (Option G ⊕ Bool)).absorb T);
  Z.real P once gen R T b - Z.real P once gen R T b' ≤ Z.single E.alg uY B b - Z.single E.alg uY B b'
-/
#guard_msgs in #check Frm.Sec.prf_secret
/-- info: 'Frm.Sec.prf_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.prf_secret

-- Threshold key-linear evaluation, ordinary dealer sharing the key with uniform coefficients in one committee; corrupt rows
-- hide it, honest rows of each allowed set recover it, challenges total, hash range nonempty. For every never-stopping
-- adversary, its gap between bits b and b′ is at most that of an explicit adversary built from it against the single-party
-- scheme.
/--
info: Frm.Sec.dealt_secret {Pt Rw Pb In HX HY K Out Q Y Nm X O : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (E : Frm.Ev.Lev X Pb In O Out HX HY) (Z : Frm.Sec X In Q Y HX HY)
  (hZ : ∀ (k : X) (b : Bool) (q : Q), Comp.Tot Frm.any Frm.anyA (Z.chal k b q) fun x => True) (once : Bool)
  (P : Frm.Pol Pt) {uY : List HY} (hY : uY ≠ []) (S : Frm.Lss.Par Pt Rw K) (Qs : List Pt → Prop)
  (hc : ∀ (i : Pt), S.com i = 0) (hS : S.Hides P.cor) (hQ : S.Quorum P.cor Qs) {u : List X} (hn : u.Nodup)
  (hm : ∀ (x : X), x ∈ u) (mk : List Pt → Pb)
  {T :
    Skel.Prog
      (Frm.SH Pt In HX ⊕
        Frm.CN Q ⊕
          Pt × Frm.Act (Nm × List Pt) In ⊕
            (Frm.Lss.Dlv Pt Rw (Frm.Lab (Nm × List Pt) In) X O ⊕ (Nat × Pt ⊕ Frm.Std.SA Pt) ⊕ Unit) ⊕ HX)
      (Frm.SB Pb HY ⊕
        (Y ⊕ Bool) ⊕
          Unit ⊕
            (Bool ⊕ (Option (Rw → X) ⊕ Pb ⊕ Bool) ⊕ List (Pt × Frm.Lss.Msg Pt Rw (Frm.Lab (Nm × List Pt) In) X O)) ⊕ HY)
      Bool}
  (t : Comp.Tot Frm.any Frm.anyA T fun x => True) (b b' : Bool) :
  have R := Frm.Sec.dealtEval Nm E once P uY S Qs u mk;
  have B := Z.toSingle P once (((Frm.Sec.dealtSim Nm E once P S Qs u mk).right (Frm.CN Q) (Y ⊕ Bool)).absorb T);
  Z.real P once E.gen R T b - Z.real P once E.gen R T b' ≤ Z.single E.alg uY B b - Z.single E.alg uY B b'
-/
#guard_msgs in #check Frm.Sec.dealt_secret
/-- info: 'Frm.Sec.dealt_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.dealt_secret

-- For a game hiding a bit, suppose for each key k of Gen the resource R k realizes F_alg with key fixed to k through one
-- simulator, with error δ(k) against the game with bit b and δ'(k) against the negated game with bit b′, and the real game with
-- b′ does not stop. Then the real advantage is at most the explicit reduction's advantage plus E[δ]+E[δ′].
/--
info: Frm.Sec.transfer_at {Pt Pb In HX HY K Out Q Y A C : Type} (Z : Frm.Sec K In Q Y HX HY) (P : Frm.Pol Pt) (once : Bool)
  (F : Frm.Alg K Pb In Out HX HY) (uY : List HY) {R : K → Comp.Res (Frm.SH Pt In HX) (Frm.SB Pb HY) A C}
  {σ : Comp.Simu A C (Frm.FA Pt In HX) (Frm.FC Pt Pb In Out HY)} {δ δ' : K → Rat} {T : Frm.Guess Pt Pb In HX HY Q Y A C}
  {b b' : Bool}
  (h : ∀ (k : K), F.gen.Supp k → Comp.RealizesAt (Z.played P once k b false T) (δ k) (R k) σ ((F.at k).res P once uY))
  (h' : ∀ (k : K), F.gen.Supp k → Comp.RealizesAt (Z.played P once k b' true T) (δ' k) (R k) σ ((F.at k).res P once uY))
  (r : Z.Runs P once F.gen R T b') :
  Z.real P once F.gen R T b - Z.real P once F.gen R T b' ≤
    Z.single F uY (Z.toSingle P once ((σ.right (Frm.CN Q) (Y ⊕ Bool)).absorb T)) b -
        Z.single F uY (Z.toSingle P once ((σ.right (Frm.CN Q) (Y ⊕ Bool)).absorb T)) b' +
      (F.gen.E δ + F.gen.E δ')
-/
#guard_msgs in #check Frm.Sec.transfer_at
/-- info: 'Frm.Sec.transfer_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.transfer_at

-- Take a standard program of depth d, ε-simulatable from the output (ε≥0), whose openings read only named records. Suppose the
-- MPC layer realizes F_open on the standard source (key k, n records) with errors δ(k), δ′(k) against the two game
-- distinguishers, and the game with b′ does not stop. Then the advantage is at most the explicit single-game advantage plus the
-- expectation over key generation of δ+nε plus the expectation over key generation of δ′+nε.
/--
info: Frm.Sec.engine_secret_at {Pt Pb In HX HY Out Q Y A C Sl X O : Type} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε : Rat} (Z : Frm.Sec X In Q Y HX HY)
  (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  (hs : Frm.Std.Shape Γ idx d) (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε)
  {E : X → Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool)}
  {δ δ' : X → Rat} {T : Frm.Guess Pt Pb In HX HY Q Y (Pt × Frm.Act Sl In ⊕ A ⊕ HX) (Unit ⊕ C ⊕ HY)} {b b' : Bool}
  (hE :
    ∀ (k : X),
      F.gen.Supp k →
        Comp.RealizesAt (Frm.toLayer Γ P uY (Z.played P Γ.once k b false T)) (δ k) (E k) σ
          ((Frm.box B).on (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n)))
  (hE' :
    ∀ (k : X),
      F.gen.Supp k →
        Comp.RealizesAt (Frm.toLayer Γ P uY (Z.played P Γ.once k b' true T)) (δ' k) (E k) σ
          ((Frm.box B).on (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n)))
  (r : Z.Runs P Γ.once F.gen (fun k => Frm.scheme Γ P uY (E k)) T b') :
  have S :=
    (((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.simRun Γ P B (Frm.Std.SA Pt) (Pb ⊕ Bool))).comp
      (Frm.Std.simStd Γ P mk idx n sim);
  have T' := Z.toSingle P Γ.once ((S.right (Frm.CN Q) (Y ⊕ Bool)).absorb T);
  Z.real P Γ.once F.gen (fun k => Frm.scheme Γ P uY (E k)) T b -
      Z.real P Γ.once F.gen (fun k => Frm.scheme Γ P uY (E k)) T b' ≤
    Z.single F uY T' b - Z.single F uY T' b' + ((F.gen.E fun k => δ k + ↑n * ε) + F.gen.E fun k => δ' k + ↑n * ε)
-/
#guard_msgs in #check Frm.Sec.engine_secret_at
/-- info: 'Frm.Sec.engine_secret_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.engine_secret_at

-- For the single-opening evaluation program on reusable slots, on an MPC layer that accepts no delivery, over the ordinary
-- dealer with one committee and only the key record, assume: corrupt rows carry no weight of the secret, the value module is
-- finite (dealer coins uniform on it), and challenge and adversary halt. Then every bit-hiding game transfers to the single
-- game with no loss.
/--
info: Frm.Sec.bare_secret {Pt Rw Pb In HX HY K Out Q Y X O : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (E : Frm.Ev.Lev X Pb In O Out HX HY) (Z : Frm.Sec X In Q Y HX HY)
  (hZ : ∀ (k : X) (b : Bool) (q : Q), Comp.Tot Frm.any Frm.anyA (Z.chal k b q) fun x => True) (P : Frm.Pol Pt)
  {uY : List HY} (hY : uY ≠ []) (S : Frm.Lss.Par Pt Rw K) (hc : ∀ (i : Pt), S.com i = 0) (hS : S.Hides P.cor)
  {u : List X} (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u) (mk : List Pt → Pb)
  {T :
    Skel.Prog
      (Frm.SH Pt In HX ⊕
        Frm.CN Q ⊕
          Pt × Frm.Act (Unit × List Pt) In ⊕
            (Frm.Lss.Dlv Pt Rw (Frm.Lab (Unit × List Pt) In) X O ⊕ (Nat × Pt ⊕ Frm.Std.SA Pt) ⊕ Unit) ⊕ HX)
      (Frm.SB Pb HY ⊕
        (Y ⊕ Bool) ⊕
          Unit ⊕
            (Bool ⊕ (Option (Rw → X) ⊕ Pb ⊕ Bool) ⊕ List (Pt × Frm.Lss.Msg Pt Rw (Frm.Lab (Unit × List Pt) In) X O)) ⊕
              HY)
      Bool}
  (t : Comp.Tot Frm.any Frm.anyA T fun x => True) (b b' : Bool) :
  have R := Frm.Sec.bareEval E P uY S u mk;
  have B := Z.toSingle P false (((Frm.Sec.bareSim E P S u mk).right (Frm.CN Q) (Y ⊕ Bool)).absorb T);
  Z.real P false E.gen R T b - Z.real P false E.gen R T b' ≤ Z.single E.alg uY B b - Z.single E.alg uY B b'
-/
#guard_msgs in #check Frm.Sec.bare_secret
/-- info: 'Frm.Sec.bare_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.bare_secret

-- For ElGamal decryption shared linearly with uniform coefficients, all parties in committee 0 and corrupt rows hiding the key,
-- where honest parties send partial decryptions on accepted valid ciphertexts but nothing is delivered, any total adversary's
-- IND-CCA or IND-CPA advantage, with r uniform over K and a total proof algorithm, is at most an explicit single-party
-- reduction's, with no loss.
/--
info: Frm.Sec.elgamal_bare {Pt Rw HX HY K G Pr : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (P : Frm.Pol Pt)
  (S : Frm.Lss.Par Pt Rw K) (hc : ∀ (i : Pt), S.com i = 0) (hS : S.Hides P.cor) {u : List K} (hn : u.Nodup)
  (hm : ∀ (x : K), x ∈ u) (mk : List Pt → G) (gen : Skel.Dist K) (g : G) (valid : G → G × G × Pr → Frm.HP HX HY Bool)
  (pf : G → K → G → Skel.Prog HX HY Pr)
  (hp : ∀ (p : G) (r : K) (μ : G), Comp.Tot Frm.any Frm.anyA (pf p r μ) fun x => True) {uY : List HY} (hY : uY ≠ [])
  (Z : Frm.Sec K (G × G × Pr) (G × G) (G × G × Pr) HX HY)
  (hZ :
    Z = Frm.Sec.cca (fun x => Frm.Mod.smul x g) (Frm.Sec.egEnc u g pf) ∨
      Z = Frm.Sec.cpa (fun x => Frm.Mod.smul x g) (Frm.Sec.egEnc u g pf))
  {T :
    Skel.Prog
      (Frm.SH Pt (G × G × Pr) HX ⊕
        Frm.CN (G × G) ⊕
          Pt × Frm.Act (Unit × List Pt) (G × G × Pr) ⊕
            (Frm.Lss.Dlv Pt Rw (Frm.Lab (Unit × List Pt) (G × G × Pr)) K G ⊕ (Nat × Pt ⊕ Frm.Std.SA Pt) ⊕ Unit) ⊕ HX)
      (Frm.SB G HY ⊕
        (G × G × Pr ⊕ Bool) ⊕
          Unit ⊕
            (Bool ⊕
                (Option (Rw → K) ⊕ G ⊕ Bool) ⊕
                  List (Pt × Frm.Lss.Msg Pt Rw (Frm.Lab (Unit × List Pt) (G × G × Pr)) K G)) ⊕
              HY)
      Bool}
  (t : Comp.Tot Frm.any Frm.anyA T fun x => True) (b b' : Bool) :
  have E := Frm.Ev.elgamal gen g valid;
  have R := Frm.Sec.bareEval E P uY S u mk;
  have B := Z.toSingle P false (((Frm.Sec.bareSim E P S u mk).right (Frm.CN (G × G)) (G × G × Pr ⊕ Bool)).absorb T);
  Z.real P false gen R T b - Z.real P false gen R T b' ≤ Z.single E.alg uY B b - Z.single E.alg uY B b'
-/
#guard_msgs in #check Frm.Sec.elgamal_bare
/-- info: 'Frm.Sec.elgamal_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.elgamal_bare

-- For x·H(m) shared linearly with uniform coefficients, all parties in committee 0 and corrupt rows hiding x, where honest
-- parties send shares x_i·H(m) on accepted inputs but nothing is delivered, any total adversary's PRF advantage, with random
-- values uniform over H's range, is at most an explicit single-party reduction's, with no loss.
/--
info: Frm.Sec.prf_bare {Pt Rw In HX K G : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (P : Frm.Pol Pt)
  (S : Frm.Lss.Par Pt Rw K) (hc : ∀ (i : Pt), S.com i = 0) (hS : S.Hides P.cor) {u : List K} (hn : u.Nodup)
  (hm : ∀ (x : K), x ∈ u) (mk : List Pt → G) (gen : Skel.Dist K) (g : G) (enc : G → In → HX) {uY : List G}
  (hY : uY ≠ [])
  {T :
    Skel.Prog
      (Frm.SH Pt In HX ⊕
        Frm.CN In ⊕
          Pt × Frm.Act (Unit × List Pt) In ⊕
            (Frm.Lss.Dlv Pt Rw (Frm.Lab (Unit × List Pt) In) K G ⊕ (Nat × Pt ⊕ Frm.Std.SA Pt) ⊕ Unit) ⊕ HX)
      (Frm.SB G G ⊕
        (Option G ⊕ Bool) ⊕
          Unit ⊕
            (Bool ⊕ (Option (Rw → K) ⊕ G ⊕ Bool) ⊕ List (Pt × Frm.Lss.Msg Pt Rw (Frm.Lab (Unit × List Pt) In) K G)) ⊕ G)
      Bool}
  (t : Comp.Tot Frm.any Frm.anyA T fun x => True) (b b' : Bool) :
  have E := Frm.Ev.bls gen g enc;
  have Z := Frm.Sec.prf E.alg (Skel.Dist.map some (Skel.Dist.unif uY));
  have R := Frm.Sec.bareEval E P uY S u mk;
  have B := Z.toSingle P false (((Frm.Sec.bareSim E P S u mk).right (Frm.CN In) (Option G ⊕ Bool)).absorb T);
  Z.real P false gen R T b - Z.real P false gen R T b' ≤ Z.single E.alg uY B b - Z.single E.alg uY B b'
-/
#guard_msgs in #check Frm.Sec.prf_bare
/-- info: 'Frm.Sec.prf_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sec.prf_bare

/-! ## Evaluation (Section 4) -/

-- For ElGamal decryption over any commutative ring K and K-module G, the ideal execution of the program opening x·c₁ after a
-- public validity test (using H) on a standard source holding only the key realizes, with error 0, the oracle returning c₂ −
-- x·c₁ on accepted ciphertexts passing the test. This holds for any corrupt set and either kind of slot.
/--
info: Frm.Ev.elgamal_realizes {Pt Nm Pr K G HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (gen : Skel.Dist K) (g : G)
  (valid : G → G × G × Pr → Frm.HP HX HY Bool) (once : Bool) (P : Frm.Pol Pt) (mk : List Pt → G) {uY : List HY}
  (hY : uY ≠ []) :
  Comp.Realizes 0
    (Frm.ideal ((Frm.Ev.elgamal gen g valid).prg once 0) P 0 uY
      (Frm.Std.stdSrc gen (Frm.Ev.elgamal gen g valid).pub (fun x => Skel.Dist.pure 0) mk 0))
    (Frm.Std.simStd ((Frm.Ev.elgamal gen g valid).prg once 0) P mk (fun x => none) 0 (Frm.Ev.elgamal gen g valid).sim)
    ((Frm.Ev.elgamal gen g valid).alg.res P once uY)
-/
#guard_msgs in #check Frm.Ev.elgamal_realizes
/-- info: 'Frm.Ev.elgamal_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.elgamal_realizes

-- For BLS on a standard source holding only the key, the protocol over any MPC layer with error δ (one-time or reusable slots)
-- is forged with probability at most δ plus an explicit reduction's EUF-CMA advantage in the ROM. Forgery means a pairing-valid
-- signature on an unaccepted input. This assumes the layer's corrupt set matches the given corrupt set.
/--
info: Frm.Ev.bls_engine {Pt Nm In K G₁ G₂ Gt HX A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K G₁] [Frm.Mod K G₂]
  [Frm.Mod K Gt] (E : Frm.Pairing K G₁ G₂ Gt) (gen : Skel.Dist K) (g₂ : G₂) (enc : G₂ → In → HX) (once : Bool)
  (P : Frm.Pol Pt) (mk : List Pt → G₂) {uY : List G₁} (hY : uY ≠ []) (B : Frm.BoxPar Pt K G₁) (hc : B.cor = P.cor)
  (hB : B.Reads) {δ : Rat} {R : Comp.Res (Frm.BH Pt (Frm.Lab (Nm × List Pt) In) K G₁) (Frm.BB G₂ G₁) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab (Nm × List Pt) In) K G₁ ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab (Nm × List Pt) In) K G₁ ⊕ G₂ ⊕ Bool)}
  (hR :
    Comp.Realizes δ R σ
      ((Frm.box B).on (Frm.Std.stdSrc gen (Frm.Ev.bls gen g₂ enc).pub (fun x => Skel.Dist.pure 0) mk 0)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act (Nm × List Pt) In ⊕ A ⊕ HX) (Frm.SB G₂ G₁ ⊕ Unit ⊕ C ⊕ G₁)
      (Pt × In × Option G₁)) :
  Frm.forge P once (Frm.Ev.blsVf₂ E g₂ enc) (Frm.scheme ((Frm.Ev.bls gen g₂ enc).prg once 0) P uY R) T ≤
    Frm.cma (Frm.Ev.bls gen g₂ enc).alg (Frm.Ev.blsVf₂ E g₂ enc) uY
        (Frm.Ev.toCma
          (((((σ.left HX G₁).right (Pt × Frm.Act (Nm × List Pt) In) Unit).comp
                    (Frm.simRun ((Frm.Ev.bls gen g₂ enc).prg once 0) P B (Frm.Std.SA Pt) (G₂ ⊕ Bool))).comp
                (Frm.Std.simStd ((Frm.Ev.bls gen g₂ enc).prg once 0) P mk (fun x => none) 0
                  (Frm.Ev.bls gen g₂ enc).sim)).absorb
            T)) +
      δ
-/
#guard_msgs in #check Frm.Ev.bls_engine
/-- info: 'Frm.Ev.bls_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.bls_engine

-- For parties running RSA-FDH over an MPC layer that δ-realizes the resource for openings on a single-key standard source, with
-- RSA keys, agreeing corrupt sets and maps reading only their records: forgeries (a signature below N whose e-th power ≡ H(m)
-- mod N, m not accepted) occur with probability ≤ δ plus the EUF-CMA advantage against RSA-FDH of a reduction running the
-- adversary with the simulators.
/--
info: Frm.Ev.rsa_cma {Pt Nm In HX A C : Type} {gen : Skel.Dist (Int × Int × Int)} (enc : Nat × Nat → In → HX)
  (hg : ∀ (k : Int × Int × Int), gen.Supp k → Frm.Ev.RsaKey k) (once : Bool) (P : Frm.Pol Pt) (mk : List Pt → Nat × Nat)
  {uY : List Nat} (hY : uY ≠ []) (B : Frm.BoxPar Pt (Int × Int × Int) Frm.Ev.Units) (hc : B.cor = P.cor) (hB : B.Reads)
  {δ : Rat}
  {R :
    Comp.Res (Frm.BH Pt (Frm.Lab (Nm × List Pt) In) (Int × Int × Int) Frm.Ev.Units) (Frm.BB (Nat × Nat) Frm.Ev.Units) A
      C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab (Nm × List Pt) In) (Int × Int × Int) Frm.Ev.Units ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab (Nm × List Pt) In) (Int × Int × Int) Frm.Ev.Units ⊕ Nat × Nat ⊕ Bool)}
  (hR :
    Comp.Realizes δ R σ
      ((Frm.box B).on (Frm.Std.stdSrc gen (Frm.Ev.fdh gen enc).pub (fun x => Skel.Dist.pure (0, 0, 0)) mk 0)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act (Nm × List Pt) In ⊕ A ⊕ HX) (Frm.SB (Nat × Nat) Nat ⊕ Unit ⊕ C ⊕ Nat)
      (Pt × In × Nat)) :
  Frm.forge P once (Frm.Ev.rsaVf enc) (Frm.scheme ((Frm.Ev.rsa gen enc).prg once 0) P uY R) T ≤
    Frm.cma (Frm.Ev.fdh gen enc) (Frm.Ev.rsaVf enc) uY
        (Frm.Ev.toCma
          (((((σ.left HX Nat).right (Pt × Frm.Act (Nm × List Pt) In) Unit).comp
                    (Frm.simRun ((Frm.Ev.rsa gen enc).prg once 0) P B (Frm.Std.SA Pt) (Nat × Nat ⊕ Bool))).comp
                (Frm.Std.simStd ((Frm.Ev.rsa gen enc).prg once 0) P mk (fun x => none) 0 (Frm.Ev.rsaSim enc))).absorb
            T)) +
      δ
-/
#guard_msgs in #check Frm.Ev.rsa_cma
/-- info: 'Frm.Ev.rsa_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.rsa_cma

-- For an evaluation scheme whose output determines its single opened value φ(x), and each fixed key k in the support of Gen,
-- Exec of its one-map program over the standard source with key k and no records besides the key realizes F_alg with key fixed
-- to k, with error 0, by the standard simulator.
/--
info: Frm.Ev.Lev.realizes_key {Pt Pb In Nm X O Out HX HY : Type} (once : Bool) (P : Frm.Pol Pt) {uY : List HY} (hY : uY ≠ [])
  (L : Frm.Ev.Lev X Pb In O Out HX HY) (o0 : O) (x0 : X) (D : X → Skel.Dist X) (mk : List Pt → Pb) {k : X}
  (hk : L.gen.Supp k) :
  Comp.Realizes 0 (Frm.ideal (L.prg once o0) P x0 uY (Frm.Std.stdSrc (Skel.Dist.pure k) L.pub D mk 0))
    (Frm.Std.simStd (L.prg once o0) P mk (fun x => none) 0 L.sim) ((L.alg.at k).res P once uY)
-/
#guard_msgs in #check Frm.Ev.Lev.realizes_key
/-- info: 'Frm.Ev.Lev.realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Lev.realizes_key

-- Suppose an evaluation scheme satisfies back(pk,m,ev(k,t)) = opn(pk,t,k) for every key k in Gen's support and every outcome t
-- the test can return, and the hash range is nonempty. Fix k in that support. Exec of its one-map program, on the standard
-- source holding k with no records, realizes F_alg with key fixed to k, with error 0, for either kind of slot.
/--
info: Frm.Ev.Fev.realizes_key {Pt Pb In Nm X T O Out HX HY : Type} (once : Bool) (P : Frm.Pol Pt) {uY : List HY}
  (hY : uY ≠ []) (L : Frm.Ev.Fev X Pb In T O Out HX HY) (h : L.Back) (o0 : O) (x0 : X) (D : X → Skel.Dist X)
  (mk : List Pt → Pb) {k : X} (hk : L.gen.Supp k) :
  Comp.Realizes 0 (Frm.ideal (L.prg once o0) P x0 uY (Frm.Std.stdSrc (Skel.Dist.pure k) L.pub D mk 0))
    (Frm.Std.simStd (L.prg once o0) P mk (fun x => none) 0 L.sim) ((L.alg.at k).res P once uY)
-/
#guard_msgs in #check Frm.Ev.Fev.realizes_key
/-- info: 'Frm.Ev.Fev.realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Fev.realizes_key

-- For each key k=(d,N,e) in the support of Gen, where every such key satisfies 0<N and ed≡1 modulo an l killing (ℤ/N)^*, Exec
-- of the RSA‑FDH program (opening H(enc(pk,m))^d as a unit mod N when coprime to N) on the standard source fixed at k with no
-- further records realizes F_alg for FDH with key fixed at k, with error 0.
/--
info: Frm.Ev.rsa_realizes_key {Pt In Nm HX : Type} {gen : Skel.Dist (Int × Int × Int)} (enc : Nat × Nat → In → HX)
  (hg : ∀ (k : Int × Int × Int), gen.Supp k → Frm.Ev.RsaKey k) (once : Bool) (P : Frm.Pol Pt) (mk : List Pt → Nat × Nat)
  {uY : List Nat} (hY : uY ≠ []) {k : Int × Int × Int} (hk : gen.Supp k) :
  Comp.Realizes 0
    (Frm.ideal ((Frm.Ev.rsa gen enc).prg once 0) P (0, 0, 0) uY
      (Frm.Std.stdSrc (Skel.Dist.pure k) (Frm.Ev.fdh gen enc).pub (fun x => Skel.Dist.pure (0, 0, 0)) mk 0))
    (Frm.Std.simStd ((Frm.Ev.rsa gen enc).prg once 0) P mk (fun x => none) 0 (Frm.Ev.rsaSim enc))
    (((Frm.Ev.fdh gen enc).at k).res P once uY)
-/
#guard_msgs in #check Frm.Ev.rsa_realizes_key
/-- info: 'Frm.Ev.rsa_realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.rsa_realizes_key

-- For each Paillier key k=(x,n,l,μ) in the support of Gen, where every such key has 1<n, l killing (ℤ/n)^*, lμ≡1 and x≡1 mod n,
-- and l∣x: Exec of the decryption program (opening c^x in (ℤ/n²)^* for c coprime to n), on the standard source fixed at k with
-- no further records, realizes with error 0 the decryption oracle fixed at k.
/--
info: Frm.Ev.pai_realizes_key {Pt Nm HX HY : Type} (once : Bool) (P : Frm.Pol Pt) {uY : List HY} (hY : uY ≠ [])
  {gen : Skel.Dist (Int × Int × Int × Int)} (hg : ∀ (k : Int × Int × Int × Int), gen.Supp k → Frm.Ev.PaiKey k)
  (mk : List Pt → Nat) {k : Int × Int × Int × Int} (hk : gen.Supp k) :
  have L := Frm.Ev.paillier gen;
  Comp.Realizes 0
    (Frm.ideal (L.prg once 0) P (0, 0, 0, 0) uY
      (Frm.Std.stdSrc (Skel.Dist.pure k) L.pub (fun x => Skel.Dist.pure (0, 0, 0, 0)) mk 0))
    (Frm.Std.simStd (L.prg once 0) P mk (fun x => none) 0 L.sim) ((L.alg.at k).res P once uY)
-/
#guard_msgs in #check Frm.Ev.pai_realizes_key
/-- info: 'Frm.Ev.pai_realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.pai_realizes_key

-- Threshold RSA-FDH on replicated integer shares of the RSA key (private exponent, N, e) in n parts, with masks uniform in
-- [0,c). Assume valid RSA keys with entries of absolute value ≤ b, share sets of ≤ f parties, one share set containing every
-- corrupt party, and allowed sets of ≥ 2f+1 distinct parties. Then forgery on an unaccepted input is at most an explicit
-- reduction's EUF-CMA advantage plus 3(n−1)b/c.
/--
info: Frm.Dl.rsa_dealt {Pt Nm In HX : Type} {n f t : Nat} {sets : Nat → List Pt} {P : Frm.Pol Pt}
  (h : Frm.Dl.Covers n f sets t P.cor P.ok) (once : Bool) (b c : Nat) (enc : Nat × Nat → In → HX)
  {gen : Skel.Dist (Int × Int × Int)} (hg : ∀ (k : Int × Int × Int), gen.Supp k → Frm.Ev.RsaKey k)
  (hb : ∀ (k : Int × Int × Int), gen.Supp k → k.fst.natAbs ≤ b ∧ k.snd.fst.natAbs ≤ b ∧ k.snd.snd.natAbs ≤ b)
  (mk : List Pt → Nat × Nat) {uY : List Nat} (hY : uY ≠ [])
  (T :
    Skel.Prog
      (Frm.SH Pt In HX ⊕
        Pt × Frm.Act (Nm × List Pt) In ⊕
          Frm.Lss.EA Pt Nat (Frm.Lab (Nm × List Pt) In) (Int × Int × Int) Frm.Ev.Units (Nat × Pt ⊕ Frm.Std.SA Pt) ⊕ HX)
      (Frm.SB (Nat × Nat) Nat ⊕
        Unit ⊕
          Frm.Lss.EC Pt Nat (Frm.Lab (Nm × List Pt) In) (Int × Int × Int) Frm.Ev.Units
              (Option (Nat → Int × Int × Int) ⊕ Nat × Nat ⊕ Bool) ⊕
            Nat)
      (Pt × In × Nat)) :
  have B := Frm.Ev.linBox Int P.cor P.ok (0, 0, 0);
  have d := Frm.Dl.both (Frm.Ev.ival 0 c) (Frm.Dl.both (Frm.Ev.ival 0 c) (Frm.Ev.ival 0 c));
  have Γ := (Frm.Ev.rsa gen enc).prg once 0;
  Frm.forge P once (Frm.Ev.rsaVf enc)
      (Frm.scheme Γ P uY (Frm.Dl.repLayer Int (Frm.Lab (Nm × List Pt) In) n sets B d gen (Frm.Ev.fdh gen enc).pub mk))
      T ≤
    Frm.cma (Frm.Ev.fdh gen enc) (Frm.Ev.rsaVf enc) uY
        (Frm.Ev.toCma
          ((((((Frm.Dl.repSim Int (Frm.Lab (Nm × List Pt) In) Frm.Ev.Units n sets t P.cor d (Frm.Ev.fdh gen enc).pub
                                mk).left
                            HX Nat).right
                        (Pt × Frm.Act (Nm × List Pt) In) Unit).comp
                    (Frm.simRun Γ P B (Frm.Std.SA Pt) (Nat × Nat ⊕ Bool))).comp
                (Frm.Std.simStd Γ P mk (fun x => none) 0 (Frm.Ev.rsaSim enc))).absorb
            T)) +
      ↑(n - 1) * (3 * (↑b / ↑c))
-/
#guard_msgs in #check Frm.Dl.rsa_dealt
/-- info: 'Frm.Dl.rsa_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.rsa_dealt

-- Threshold Paillier decryption on replicated integer shares of the key (x,N,λ,μ) in n parts, with masks uniform in [0,c).
-- Assume valid Paillier keys with entries of absolute value ≤ b, share sets of ≤ f parties, one share set containing every
-- corrupt party, and allowed sets of ≥ 2f+1 distinct parties. Then it realizes F_alg (decryption of units modulo N on accepted
-- inputs) with error 4(n−1)b/c and an explicit simulator.
/--
info: Frm.Dl.pai_dealt {Pt Nm HX HY : Type} {n f t : Nat} {sets : Nat → List Pt} {P : Frm.Pol Pt}
  (h : Frm.Dl.Covers n f sets t P.cor P.ok) (once : Bool) (b c : Nat) {gen : Skel.Dist (Int × Int × Int × Int)}
  (hg : ∀ (k : Int × Int × Int × Int), gen.Supp k → Frm.Ev.PaiKey k)
  (hb :
    ∀ (k : Int × Int × Int × Int),
      gen.Supp k → k.fst.natAbs ≤ b ∧ k.snd.fst.natAbs ≤ b ∧ k.snd.snd.fst.natAbs ≤ b ∧ k.snd.snd.snd.natAbs ≤ b)
  (mk : List Pt → Nat) {uY : List HY} (hY : uY ≠ []) :
  have B := Frm.Ev.linBox Int P.cor P.ok (0, 0, 0, 0);
  have d :=
    Frm.Dl.both (Frm.Ev.ival 0 c) (Frm.Dl.both (Frm.Ev.ival 0 c) (Frm.Dl.both (Frm.Ev.ival 0 c) (Frm.Ev.ival 0 c)));
  have Γ := (Frm.Ev.paillier gen).prg once 0;
  have pub := fun k => k.snd.fst.toNat;
  Comp.Realizes (↑(n - 1) * (4 * (↑b / ↑c)))
    (Frm.scheme Γ P uY (Frm.Dl.repLayer Int (Frm.Lab (Nm × List Pt) Nat) n sets B d gen pub mk))
    (((((Frm.Dl.repSim Int (Frm.Lab (Nm × List Pt) Nat) Frm.Ev.Units n sets t P.cor d pub mk).left HX HY).right
              (Pt × Frm.Act (Nm × List Pt) Nat) Unit).comp
          (Frm.simRun Γ P B (Frm.Std.SA Pt) (Nat ⊕ Bool))).comp
      (Frm.Std.simStd Γ P mk (fun x => none) 0 (Frm.Ev.paillier gen).sim))
    ((Frm.Ev.paillier gen).alg.res P once uY)
-/
#guard_msgs in #check Frm.Dl.pai_dealt
/-- info: 'Frm.Dl.pai_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.pai_dealt

-- Under the premises of Dl.rsa_dealt, with J shares, tags that are uniform values among m+1 for each sender, receiver, whole
-- message and message number, and a layer that stops after n deliveries, forgery on an unaccepted input is at most an explicit
-- reduction's EUF-CMA advantage plus n/(m+1) + 3(J−1)b/c.
/--
info: Frm.Tag.rsa_tags {Pt Nm In HX : Type} {J f t : Nat} {sets : Nat → List Pt} {P : Frm.Pol Pt}
  (h : Frm.Dl.Covers J f sets t P.cor P.ok) (once : Bool) (b c m n : Nat) (enc : Nat × Nat → In → HX)
  {gen : Skel.Dist (Int × Int × Int)} (hg : ∀ (k : Int × Int × Int), gen.Supp k → Frm.Ev.RsaKey k)
  (hb : ∀ (k : Int × Int × Int), gen.Supp k → k.fst.natAbs ≤ b ∧ k.snd.fst.natAbs ≤ b ∧ k.snd.snd.natAbs ≤ b)
  (mk : List Pt → Nat × Nat) {uY : List Nat} (hY : uY ≠ [])
  (T :
    Skel.Prog
      (Frm.SH Pt In HX ⊕
        Pt × Frm.Act (Nm × List Pt) In ⊕
          (Frm.Lss.Dlv Pt Nat (Frm.Lab (Nm × List Pt) In) (Int × Int × Int) Frm.Ev.Units × (Pt → Nat × Fin (m + 1)) ⊕
              (Nat × Pt ⊕ Frm.Std.SA Pt) ⊕
                Frm.Tag.MA Pt (Frm.Lss.Msg Pt Nat (Frm.Lab (Nm × List Pt) In) (Int × Int × Int) Frm.Ev.Units)) ⊕
            HX)
      (Frm.SB (Nat × Nat) Nat ⊕
        Unit ⊕
          (Bool ⊕
              (Option (Nat → Int × Int × Int) ⊕ Nat × Nat ⊕ Bool) ⊕
                Frm.Tag.MC Pt (Frm.Lss.Msg Pt Nat (Frm.Lab (Nm × List Pt) In) (Int × Int × Int) Frm.Ev.Units) Unit
                  (Fin (m + 1))) ⊕
            Nat)
      (Pt × In × Nat)) :
  have B := Frm.Ev.linBox Int P.cor P.ok (0, 0, 0);
  have d := Frm.Dl.both (Frm.Ev.ival 0 c) (Frm.Dl.both (Frm.Ev.ival 0 c) (Frm.Ev.ival 0 c));
  have Γ := (Frm.Ev.rsa gen enc).prg once 0;
  have s := Frm.Tag.openShape Pt Nat (Frm.Lab (Nm × List Pt) In) (Int × Int × Int) Frm.Ev.Units;
  Frm.forge P once (Frm.Ev.rsaVf enc)
      (Frm.scheme Γ P uY
        (Comp.capped
          (s.cost
            ((Nat × Pt ⊕ Frm.Std.SA Pt) ⊕
              Frm.Tag.MA Pt (Frm.Lss.Msg Pt Nat (Frm.Lab (Nm × List Pt) In) (Int × Int × Int) Frm.Ev.Units)))
          n (Frm.Tag.repOpens Int (Frm.Lab (Nm × List Pt) In) m J sets B d gen (Frm.Ev.fdh gen enc).pub mk)))
      T ≤
    Frm.cma (Frm.Ev.fdh gen enc) (Frm.Ev.rsaVf enc) uY
        (Frm.Ev.toCma
          (((((((Frm.Tag.simValues m P.cor s (Nat × Pt ⊕ Frm.Std.SA Pt)
                                    (Option (Nat → Int × Int × Int) ⊕ Nat × Nat ⊕ Bool)).comp
                                (Frm.Dl.repSim Int (Frm.Lab (Nm × List Pt) In) Frm.Ev.Units J sets t P.cor d
                                  (Frm.Ev.fdh gen enc).pub mk)).left
                            HX Nat).right
                        (Pt × Frm.Act (Nm × List Pt) In) Unit).comp
                    (Frm.simRun Γ P B (Frm.Std.SA Pt) (Nat × Nat ⊕ Bool))).comp
                (Frm.Std.simStd Γ P mk (fun x => none) 0 (Frm.Ev.rsaSim enc))).absorb
            T)) +
      (↑n * (↑(m + 1))⁻¹ + ↑(J - 1) * (3 * (↑b / ↑c)))
-/
#guard_msgs in #check Frm.Tag.rsa_tags
/-- info: 'Frm.Tag.rsa_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Tag.rsa_tags

-- Under the premises of Dl.pai_dealt, on the same layer as Tag.rsa_tags, threshold Paillier decryption realizes F_alg with
-- error n/(m+1) + 4(J−1)b/c and an explicit simulator.
/--
info: Frm.Tag.pai_tags {Pt Nm HX : Type} {J f t : Nat} {sets : Nat → List Pt} {P : Frm.Pol Pt} {HY : Type}
  (h : Frm.Dl.Covers J f sets t P.cor P.ok) (once : Bool) (b c m n : Nat) {gen : Skel.Dist (Int × Int × Int × Int)}
  (hg : ∀ (k : Int × Int × Int × Int), gen.Supp k → Frm.Ev.PaiKey k)
  (hb :
    ∀ (k : Int × Int × Int × Int),
      gen.Supp k → k.fst.natAbs ≤ b ∧ k.snd.fst.natAbs ≤ b ∧ k.snd.snd.fst.natAbs ≤ b ∧ k.snd.snd.snd.natAbs ≤ b)
  (mk : List Pt → Nat) {uY : List HY} (hY : uY ≠ []) :
  have B := Frm.Ev.linBox Int P.cor P.ok (0, 0, 0, 0);
  have d :=
    Frm.Dl.both (Frm.Ev.ival 0 c) (Frm.Dl.both (Frm.Ev.ival 0 c) (Frm.Dl.both (Frm.Ev.ival 0 c) (Frm.Ev.ival 0 c)));
  have Γ := (Frm.Ev.paillier gen).prg once 0;
  have pub := fun k => k.snd.fst.toNat;
  have s := Frm.Tag.openShape Pt Nat (Frm.Lab (Nm × List Pt) Nat) (Int × Int × Int × Int) Frm.Ev.Units;
  Comp.Realizes (↑n * (↑(m + 1))⁻¹ + ↑(J - 1) * (4 * (↑b / ↑c)))
    (Frm.scheme Γ P uY
      (Comp.capped
        (s.cost
          ((Nat × Pt ⊕ Frm.Std.SA Pt) ⊕
            Frm.Tag.MA Pt (Frm.Lss.Msg Pt Nat (Frm.Lab (Nm × List Pt) Nat) (Int × Int × Int × Int) Frm.Ev.Units)))
        n (Frm.Tag.repOpens Int (Frm.Lab (Nm × List Pt) Nat) m J sets B d gen pub mk)))
    ((((((Frm.Tag.simValues m P.cor s (Nat × Pt ⊕ Frm.Std.SA Pt)
                          (Option (Nat → Int × Int × Int × Int) ⊕ Nat ⊕ Bool)).comp
                      (Frm.Dl.repSim Int (Frm.Lab (Nm × List Pt) Nat) Frm.Ev.Units J sets t P.cor d pub mk)).left
                  HX HY).right
              (Pt × Frm.Act (Nm × List Pt) Nat) Unit).comp
          (Frm.simRun Γ P B (Frm.Std.SA Pt) (Nat ⊕ Bool))).comp
      (Frm.Std.simStd Γ P mk (fun x => none) 0 (Frm.Ev.paillier gen).sim))
    ((Frm.Ev.paillier gen).alg.res P once uY)
-/
#guard_msgs in #check Frm.Tag.pai_tags
/-- info: 'Frm.Tag.pai_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Tag.pai_tags

/-! ## Fiat–Shamir signatures (Section 4) -/

-- Let an MPC layer realize F_open with error δ over the standard source with n uniform Fiat–Shamir nonces, share the program's
-- corrupt set, read only the named records in its maps, and have default value 0. Then any forgery (nonce commitment, response)
-- on an unaccepted input succeeds with probability at most δ plus an explicit reduction's EUF-CMA advantage.
/--
info: Frm.Sig.late_engine {K X Y In HX HY Pt A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X (Y × X)) (hc : B.cor = P.cor) (hB : B.Reads)
  (h0 : B.x0 = 0) (n : Nat) {uY : List HY} (hY : uY ≠ []) {δ : Rat}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X (Y × X)) (Frm.BB (Frm.Sig.Pub Pt Y) (Y × X)) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Sig.Pub Pt Y ⊕ Bool)}
  (h :
    Comp.Realizes δ R σ
      ((Frm.box B).on (Frm.Std.stdSrc S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Unit ⊕ C ⊕ HY)
      (Pt × In × Y × X)) :
  Frm.forge P true S.vf (Frm.scheme (Frm.Sig.late S) P uY R) T ≤
    Frm.cma S.alg S.vf uY
        (Frm.Ev.toCma
          (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun (Frm.Sig.late S) P B (Frm.Std.SA Pt) (Frm.Sig.Pub Pt Y ⊕ Bool))).comp
                (Frm.Std.simStd (Frm.Sig.late S) P Frm.Sig.mkSlot some n Frm.Sig.simLate)).absorb
            T)) +
      δ
-/
#guard_msgs in #check Frm.Sig.late_engine
/-- info: 'Frm.Sig.late_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.late_engine

-- Consider the threshold Fiat–Shamir program (echo, φ(k), k + c·x) on an MPC layer realizing F_open with error δ over the
-- standard source with n uniform nonces, sharing the corrupt set and reading only named records in its maps. Then a short-form
-- forgery (c, z) on an unaccepted input succeeds with probability at most δ plus an explicit reduction's EUF-CMA advantage.
/--
info: Frm.Sig.short_engine {K X Y In HX HY Pt A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X (Y × X)) (hc : B.cor = P.cor) (hB : B.Reads)
  (n : Nat) {uY : List HY} (hY : uY ≠ []) {δ : Rat}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X (Y × X)) (Frm.BB (Frm.Sig.Pub Pt Y) (Y × X)) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Sig.Pub Pt Y ⊕ Bool)}
  (h :
    Comp.Realizes δ R σ
      ((Frm.box B).on (Frm.Std.stdSrc S.gen S.short.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Unit ⊕ C ⊕ HY)
      (Pt × In × K × X)) :
  Frm.forge P true S.vfShort (Frm.scheme (Frm.Sig.late S) P uY R) T ≤
    Frm.cma S.short S.vfShort uY
        (Frm.Ev.toCma
          (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun (Frm.Sig.late S) P B (Frm.Std.SA Pt) (Frm.Sig.Pub Pt Y ⊕ Bool))).comp
                (Frm.Std.simStd (Frm.Sig.late S) P Frm.Sig.mkSlot some n (Frm.Sig.simShort S))).absorb
            T)) +
      δ
-/
#guard_msgs in #check Frm.Sig.short_engine
/-- info: 'Frm.Sig.short_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.short_engine

-- Run the threshold BIP 340 program on an MPC layer realizing F_open over the standard source with error δ. If the sign map ε
-- takes values ±1 and flips under negation on nonces, and the nonce distribution is symmetric, a valid forgery with ε(nonce
-- commitment)=1 on an unaccepted input has probability at most δ plus an explicit reduction's EUF-CMA success against the
-- single-party BIP 340 signer.
/--
info: Frm.Sig.bip_engine {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (ε : Y → K) {A C : Type} {δ : Rat} (h : Frm.Sig.Signs S ε) (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X (Y × X)) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) {uY : List HY} (hY : uY ≠ [])
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X (Y × X)) (Frm.BB (Frm.Sig.Pub Pt Y) (Y × X)) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Sig.Pub Pt Y ⊕ Bool)}
  (hR :
    Comp.Realizes δ R σ
      ((Frm.box B).on (Frm.Std.stdSrc S.gen (Frm.Sig.bipAlg S ε).pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Unit ⊕ C ⊕ HY)
      (Pt × In × Y × X)) :
  Frm.forge P true (Frm.Sig.bipVf S ε) (Frm.scheme (Frm.Sig.bip S ε) P uY R) T ≤
    Frm.cma (Frm.Sig.bipAlg S ε) (Frm.Sig.bipVf S ε) uY
        (Frm.Ev.toCma
          (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun (Frm.Sig.bip S ε) P B (Frm.Std.SA Pt) (Frm.Sig.Pub Pt Y ⊕ Bool))).comp
                (Frm.Std.simStd (Frm.Sig.bip S ε) P Frm.Sig.mkSlot some n Frm.Sig.simBip)).absorb
            T)) +
      δ
-/
#guard_msgs in #check Frm.Sig.bip_engine
/-- info: 'Frm.Sig.bip_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.bip_engine

-- Run the threshold ECVRF program on an MPC layer realizing F_open over the standard source with error δ, with agreeing corrupt
-- sets and maps reading only named records. A valid proof (Γ,c,s) for an unaccepted input has probability at most δ plus an
-- explicit reduction's forging success against the single-party prover. Uniqueness and pseudorandomness are not covered.
/--
info: Frm.Sig.vrf_engine {K G In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (V : Frm.Sig.Vrf K G In HX HY)
  {A C : Type} {δ : Rat} (P : Frm.Pol Pt) (B : Frm.BoxPar Pt K ((G × G × G) × K)) (hc : B.cor = P.cor) (hB : B.Reads)
  (n : Nat) {uY : List HY} (hY : uY ≠ [])
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) K ((G × G × G) × K)) (Frm.BB (Frm.Sig.Pub Pt G) ((G × G × G) × K)) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) K ((G × G × G) × K) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) K ((G × G × G) × K) ⊕ Frm.Sig.Pub Pt G ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (V.src n)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB (Frm.Sig.Pub Pt G) HY ⊕ Unit ⊕ C ⊕ HY)
      (Pt × In × G × K × K)) :
  Frm.forge P true V.vf (Frm.scheme V.prg P uY R) T ≤
    Frm.cma V.alg V.vf uY
        (Frm.Ev.toCma
          (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun V.prg P B (Frm.Std.SA Pt) (Frm.Sig.Pub Pt G ⊕ Bool))).comp
                (Frm.Std.simStd V.prg P Frm.Sig.mkSlot some n V.sim)).absorb
            T)) +
      δ
-/
#guard_msgs in #check Frm.Sig.vrf_engine
/-- info: 'Frm.Sig.vrf_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.vrf_engine

-- For every corrupt set and allowed sets and every n, the ideal execution of the ECVRF program realizes the ECVRF oracle with
-- error 0, through an explicit simulator seeing only the public key and outputs. It runs on the standard source with key from
-- Gen and n uniform nonce records, with H lazily sampled. The program opens (x·h, kP, kh), then k + c·x.
/--
info: Frm.Sig.vrf_realizes {K G In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (V : Frm.Sig.Vrf K G In HX HY)
  (P : Frm.Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) :
  Comp.Realizes 0 (Frm.ideal V.prg P 0 uY (V.src n)) (Frm.Std.simStd V.prg P Frm.Sig.mkSlot some n V.sim)
    (V.alg.res P true uY)
-/
#guard_msgs in #check Frm.Sig.vrf_realizes
/-- info: 'Frm.Sig.vrf_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.vrf_realizes

-- For each key k in the support of Gen, every corrupt set and allowed sets and every n, the ideal execution of the ECVRF
-- program realizes the ECVRF oracle with key fixed to k, with error 0. It runs on the standard source with key k and n uniform
-- nonce records, with H lazily sampled. The explicit simulator does not depend on k.
/--
info: Frm.Sig.vrf_realizes_key {K G In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (V : Frm.Sig.Vrf K G In HX HY)
  (P : Frm.Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) {k : K} (hk : V.gen.Supp k) :
  Comp.Realizes 0
    (Frm.ideal V.prg P 0 uY
      (Frm.Std.stdSrc (Skel.Dist.pure k) V.alg.pub (fun x => Skel.Dist.unif V.uK) Frm.Sig.mkSlot n))
    (Frm.Std.simStd V.prg P Frm.Sig.mkSlot some n V.sim) ((V.alg.at k).res P true uY)
-/
#guard_msgs in #check Frm.Sig.vrf_realizes_key
/-- info: 'Frm.Sig.vrf_realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.vrf_realizes_key

-- Fix a key x and a standard source with n one-time slots, each holding a uniform nonce from uX. The ideal execution of the
-- two-round Schnorr program realizes, with error 0, the single-party oracle for signatures (R, z) and for (c, z). When ε
-- satisfies Signs, the BIP 340 program realizes the normalised-R oracle. Explicit simulators never read x.
/--
info: Frm.Sig.late_key {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) (x : X) (ε : Y → K) :
  have src := Frm.Std.stdSrc (Skel.Dist.pure x) S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n;
  Comp.Realizes 0 (Frm.ideal (Frm.Sig.late S) P 0 uY src)
      (Frm.Std.simStd (Frm.Sig.late S) P Frm.Sig.mkSlot some n Frm.Sig.simLate) ((S.alg.at x).res P true uY) ∧
    Comp.Realizes 0 (Frm.ideal (Frm.Sig.late S) P 0 uY src)
        (Frm.Std.simStd (Frm.Sig.late S) P Frm.Sig.mkSlot some n (Frm.Sig.simShort S)) ((S.short.at x).res P true uY) ∧
      (Frm.Sig.Signs S ε →
        Comp.Realizes 0 (Frm.ideal (Frm.Sig.bip S ε) P 0 uY src)
          (Frm.Std.simStd (Frm.Sig.bip S ε) P Frm.Sig.mkSlot some n Frm.Sig.simBip)
          (((Frm.Sig.bipAlg S ε).at x).res P true uY))
-/
#guard_msgs in #check Frm.Sig.late_key
/-- info: 'Frm.Sig.late_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.late_key

-- Consider the threshold DDH-based VRF on MPC layers that realize F_open over the standard source key by key, through one
-- simulator with error δ, and do not stop within a budget the adversary respects. Its advantage in telling H(k·H(m)) from
-- uniform, for unaccepted m, is at most that of an explicit single-party adversary plus 2δ.
/--
info: Frm.Sig.vrf_secret {K G In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (V : Frm.Sig.Vrf K G In HX HY)
  {A C : Type} {δ : Rat} (encB : G → HX) (P : Frm.Pol Pt) (B : Frm.BoxPar Pt K ((G × G × G) × K)) (hc : B.cor = P.cor)
  (hB : B.Reads) (n : Nat) {uY : List HY} (hY : uY ≠ []) (hδ : 0 ≤ δ)
  {E : K → Comp.Res (Frm.BH Pt (Frm.Lab Nat In) K ((G × G × G) × K)) (Frm.BB (Frm.Sig.Pub Pt G) ((G × G × G) × K)) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) K ((G × G × G) × K) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) K ((G × G × G) × K) ⊕ Frm.Sig.Pub Pt G ⊕ Bool)}
  {okA : A → Prop} {c : A → Nat} {u : Nat}
  (hE :
    ∀ (k : K),
      V.gen.Supp k →
        Comp.Realizes δ (E k) σ
            ((Frm.box B).on
              (Frm.Std.stdSrc (Skel.Dist.pure k) V.alg.pub (fun x => Skel.Dist.unif V.uK) Frm.Sig.mkSlot n)) ∧
          Comp.Live (E k) Frm.any Frm.anyA okA c u)
  {T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Frm.CN In ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX)
      (Frm.SB (Frm.Sig.Pub Pt G) HY ⊕ (HY ⊕ Bool) ⊕ Unit ⊕ C ⊕ HY) Bool}
  (t :
    Comp.Tot (Sum.elim Frm.any (Sum.elim Frm.any (Sum.elim Frm.any (Sum.elim okA Frm.any)))) Frm.anyA T fun x => True)
  (v :
    Skel.Prog.Budget (Sum.elim (fun x => 0) (Sum.elim (fun x => 0) (Sum.elim (fun x => 0) (Sum.elim c fun x => 0)))) T
      u)
  (b b' : Bool) :
  have S :=
    (((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
          (Frm.simRun V.prg P B (Frm.Std.SA Pt) (Frm.Sig.Pub Pt G ⊕ Bool))).comp
      (Frm.Std.simStd V.prg P Frm.Sig.mkSlot some n V.sim);
  have Z := (V.game encB uY).toSingle P true ((S.right (Frm.CN In) (HY ⊕ Bool)).absorb T);
  (V.game encB uY).real P true V.gen (fun k => Frm.scheme V.prg P uY (E k)) T b -
      (V.game encB uY).real P true V.gen (fun k => Frm.scheme V.prg P uY (E k)) T b' ≤
    (V.game encB uY).single V.alg uY Z b - (V.game encB uY).single V.alg uY Z b' + 2 * δ
-/
#guard_msgs in #check Frm.Sig.vrf_secret
/-- info: 'Frm.Sig.vrf_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.vrf_secret

/-! ## Inversion (Section 4) -/

-- Take a program on one-time slots naming the key and one presignature with empty public part, ε-simulatable from the output,
-- and any MPC layer realizing F_open on the standard source with n presignatures with error δ, same corrupt set, maps reading
-- only named records. Forgery is at most δ + nε plus the EUF-CMA advantage of an explicit reduction using the layer's
-- simulator.
/--
info: Frm.Inv.std_cma {Pt Ky Pk In X O Out HX HY A C : Type} {D : Frm.Inv.Cls Ky Pk Unit In X O HX HY}
  (L : Frm.Inv.Plain D Out) {key : X → Ky} (hk : ∀ (k : Ky), key (D.kval k) = k) (hd : 0 < D.d) {ε : Rat} (hε : 0 ≤ ε)
  (h : L.Hides ε) (P : Frm.Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) {δ : Rat} (Q : Frm.BoxPar Pt X O)
  (hc : Q.cor = P.cor) (hr : Q.Reads)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB (Frm.Inv.Pub Pt Pk Unit) O) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Frm.Inv.Pub Pt Pk Unit ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box Q).on (D.stdSrc key n)))
  (vf : Frm.Inv.Pub Pt Pk Unit → In → Out → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB (Frm.Inv.Pub Pt Pk Unit) HY ⊕ Unit ⊕ C ⊕ HY)
      (Pt × In × Out)) :
  Frm.forge P true vf (Frm.scheme D.std P uY R) T ≤
    Frm.cma L.alg vf uY
        (Frm.Ev.toCma
          (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun D.std P Q (Frm.Std.SA Pt) (Frm.Inv.Pub Pt Pk Unit ⊕ Bool))).comp
                (Frm.Std.simStd D.std P Frm.Inv.mkSlot some n L.sim)).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Inv.std_cma
/-- info: 'Frm.Inv.std_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.std_cma

-- For threshold ECDSA with presignatures over the scalar field 𝔽_p, base point g ≠ 0 and x-coordinates encoded below q, and any
-- MPC layer realizing F_open on the standard source with n presignatures with error δ, forgery under the standard verifier is
-- at most δ + 4n⌈q/p⌉/(p − 1) plus an explicit reduction's EUF-CMA advantage against standard ECDSA signing.
/--
info: Frm.Inv.ecdsa_std_cma {Pt K F G In HX HY A C : Type} [Lean.Grind.Field K] [Lean.Grind.Field F] [Frm.Mod K G]
  {u : List K} (hu : Frm.Inv.All u) (pt : In → HX) {p q : Nat} [Lean.Grind.IsCharP K p] (E : Frm.Inv.Curve F G q)
  (hl : u.length = p) {g : G} (hg : g ≠ 0) (hs : HY → K) (P : Frm.Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ [])
  (B : Frm.BoxPar Pt (Frm.Inv.V K) (Frm.Inv.W K G)) (hc : B.cor = P.cor) (hB : B.Reads) {δ : Rat}
  {R :
    Comp.Res (Frm.BH Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G)) (Frm.BB (Frm.Inv.Pub Pt G Unit) (Frm.Inv.W K G))
      A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕ Frm.Inv.Pub Pt G Unit ⊕ Bool)} :
  have D := Frm.Inv.ecdsaLate u g (E.conv K) pt hs;
  have L := Frm.Inv.ecdsaStd u g (E.conv K) pt hs;
  Comp.Realizes δ R σ ((Frm.box B).on (D.stdSrc (fun x => x.fst) n)) →
    ∀
      (T :
        Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB (Frm.Inv.Pub Pt G Unit) HY ⊕ Unit ⊕ C ⊕ HY)
          (Pt × In × K × K)),
      Frm.forge P true (Frm.Inv.ecdsaVf g (E.conv K) pt hs) (Frm.scheme D.std P uY R) T ≤
        Frm.cma L.alg (Frm.Inv.ecdsaVf g (E.conv K) pt hs) uY
            (Frm.Ev.toCma
              (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                        (Frm.simRun D.std P B (Frm.Std.SA Pt) (Frm.Inv.Pub Pt G Unit ⊕ Bool))).comp
                    (Frm.Std.simStd D.std P Frm.Inv.mkSlot some n L.sim)).absorb
                T)) +
          (δ + ↑n * (2 * ((↑(p - 1))⁻¹ * ↑(2 * Frm.Inv.ceilDiv q p))))
-/
#guard_msgs in #check Frm.Inv.ecdsa_std_cma
/-- info: 'Frm.Inv.ecdsa_std_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_std_cma

-- Let K have characteristic p > 0 and g ≠ 0. Suppose the nonzero points lie on y² = x³ + ax + b, are determined by (x, y), and
-- have x-coordinates encoded injectively below q. Then in any duplicate-free list of scalars, at most 2⌈q/p⌉ nonzero k give the
-- encoded x-coordinate of k·g any fixed value modulo p.
/--
info: Frm.Inv.curve_fibres {K F G : Type} [Lean.Grind.Field K] [Lean.Grind.Field F] [Frm.Mod K G] {p q : Nat}
  [Lean.Grind.IsCharP K p] (hp : 0 < p) (E : Frm.Inv.Curve F G q) {u : List K} (hu : u.Nodup) {g : G} (hg : g ≠ 0) :
  Frm.Inv.Fibres u g (E.conv K) (2 * Frm.Inv.ceilDiv q p)
-/
#guard_msgs in #check Frm.Inv.curve_fibres
/-- info: 'Frm.Inv.curve_fibres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.curve_fibres

-- For threshold ECDSA that opens R = kg and then s = k⁻¹(h + r x), with the group and field orders of P-256 or secp256k1, g ≠
-- 0, n ≤ 2^64 presignatures and an MPC layer with error δ, forgery on an input that is not accepted has probability at most δ +
-- 2^-188 plus a reduction's EUF-CMA advantage against standard ECDSA.
/--
info: Frm.Inv.ecdsa_256 {Pt K F G In HX HY A C : Type} [Lean.Grind.Field K] [Lean.Grind.Field F] [Frm.Mod K G] {p q : Nat}
  (P : Frm.Pol Pt) (n : Nat) (uY : List HY) (pt : In → HX) (hs : HY → K) {u : List K} {g : G} [Lean.Grind.IsCharP K p]
  (hc : (p, q) ∈ [Frm.Inv.p256, Frm.Inv.secp256k1]) (E : Frm.Inv.Curve F G q) (hu : Frm.Inv.All u) (hl : u.length = p)
  (hg : g ≠ 0) (hn : n ≤ 2 ^ 64) (B : Frm.BoxPar Pt (Frm.Inv.V K) (Frm.Inv.W K G)) (hP : B.cor = P.cor) (hB : B.Reads)
  (h0 : B.x0 = Frm.Inv.z4) {δ : Rat}
  {R :
    Comp.Res (Frm.BH Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G)) (Frm.BB (Frm.Inv.Pub Pt G Unit) (Frm.Inv.W K G))
      A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕ Frm.Inv.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕ Frm.Inv.SC G Unit)}
  (h : Comp.Realizes δ R σ ((Frm.box B).on ((Frm.Inv.ecdsaLate u g (E.conv K) pt hs).src n)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB (Frm.Inv.Pub Pt G Unit) HY ⊕ Unit ⊕ C ⊕ HY)
      (Pt × In × K × K)) :
  Frm.forge P true (Frm.Inv.ecdsaVf g (E.conv K) pt hs) (Frm.scheme (Frm.Inv.ecdsaLate u g (E.conv K) pt hs).prg P uY R)
      T ≤
    Frm.cma (Frm.Inv.ecdsaStd u g (E.conv K) pt hs).alg (Frm.Inv.ecdsaVf g (E.conv K) pt hs) uY
        (Frm.Ev.toCma
          (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun (Frm.Inv.ecdsaLate u g (E.conv K) pt hs).prg P B (Frm.Inv.SA Pt)
                      (Frm.Inv.SC G Unit))).comp
                ((Frm.Inv.simA P n).comp ((Frm.Inv.ecdsaStd u g (E.conv K) pt hs).simB n))).absorb
            T)) +
      (δ + 1 / 2 ^ 188)
-/
#guard_msgs in #check Frm.Inv.ecdsa_256
/-- info: 'Frm.Inv.ecdsa_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_256

-- Consider threshold ECDSA with public R = rg and presignature (r⁻¹, r⁻¹x), opening only s = h r⁻¹ + conv(R) r⁻¹x after an
-- echo, on an MPC layer with error δ. Forgery under the standard verifier on an input not accepted has probability at most δ
-- plus a reduction's advantage in the ECDSA game with presignatures.
/--
info: Frm.Inv.ecdsa_pre_engine {Pt K G In HX HY A C : Type} [Lean.Grind.Field K] [Frm.Mod K G] (u : List K) (g : G)
  (conv : G → K) (pt : In → HX) (hs : HY → K) (uY : List HY) (P : Frm.Pol Pt) (n : Nat) (hY : uY ≠ [])
  (B : Frm.BoxPar Pt (K × K) K) (hc : B.cor = P.cor) (hB : B.Reads) {δ : Rat}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) (K × K) K) (Frm.BB (Frm.Inv.Pub Pt G G) K) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) (K × K) K ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) (K × K) K ⊕ Frm.Pre.SC (Frm.Inv.Pub Pt G G) G)}
  (h : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Pre.preSrc (Frm.Inv.ecdsaTwo u g conv pt hs) Frm.Inv.Pub.slot n)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB (Frm.Inv.Pub Pt G G) HY ⊕ Unit ⊕ C ⊕ HY)
      (Pt × In × K × K)) :
  Frm.forge P true (Frm.Inv.ecdsaVf g conv pt hs) (Frm.scheme (Frm.Inv.ecdsaP conv pt hs) P uY R) T ≤
    Frm.Pre.preEuf (Frm.Inv.ecdsaTwo u g conv pt hs) (Frm.Inv.ecdsaVf g conv pt hs) uY
        (Frm.Pre.toPre
          (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun (Frm.Inv.ecdsaP conv pt hs) P B (Frm.Std.SA Pt)
                      (Frm.Pre.SC (Frm.Inv.Pub Pt G G) G))).comp
                (Frm.Pre.simPre (Frm.Inv.ecdsaP conv pt hs) P Frm.Inv.Pub.slot n Frm.Inv.simS)).absorb
            T)) +
      δ
-/
#guard_msgs in #check Frm.Inv.ecdsa_pre_engine
/-- info: 'Frm.Inv.ecdsa_pre_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_pre_engine

-- Consider threshold weak Boneh–Boyen over a finite field K with g₂ ≠ 0, presignatures (ρ, ρx) and one opening (ρ(x+c), ρg),
-- where c = sc(m, H(m)). On any MPC layer with error δ, forgery on an input not accepted is at most δ plus a reduction's
-- EUF-CMA advantage against single-party weak Boneh–Boyen; both verify E(σ, pk+c·g₂) = E(g, g₂) or σ = 0 = pk+c·g₂.
/--
info: Frm.Inv.bb_secure {K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) (u : List K) (g₂ : G₂) (pt : In → HX) (g : G) (sc : In → HY → K) (hu : Frm.Inv.All u)
  (hg : g₂ ≠ 0) : (Frm.Inv.bb u g₂ pt g sc).Secure (Frm.Inv.bbVf E g₂ pt g sc) 0
-/
#guard_msgs in #check Frm.Inv.bb_secure
/-- info: 'Frm.Inv.bb_secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bb_secure

-- Threshold BBS over a finite field K with g₂ ≠ 0 has two programs: presignatures (ρ, ρx, e) opening e, then (ρ(x+e), ρB); or a
-- stored (e, (x+e)⁻¹) opening (e, (x+e)⁻¹B). For each, on any MPC layer with error δ, forgery on an input not accepted is at
-- most δ plus a reduction's EUF-CMA advantage against single-party BBS, both verifying e(A, pk+e·g₂) = e(B, g₂).
/--
info: Frm.Inv.bbs_secure {K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) (u : List K) (g₂ : G₂) (pt : In → HX) (B : In → HY → G) (hu : Frm.Inv.All u)
  (hg : g₂ ≠ 0) :
  (Frm.Inv.bbsTwo u g₂ pt B).Secure (Frm.Inv.bbsVf E g₂ pt B) 0 ∧
    (Frm.Inv.bbsStored u g₂ pt B).Secure (Frm.Inv.bbsVf E g₂ pt B) 0
-/
#guard_msgs in #check Frm.Inv.bbs_secure
/-- info: 'Frm.Inv.bbs_secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbs_secure

-- Threshold BBS+ over a finite field K with g₂ ≠ 0 has two programs: presignatures (ρ, ρx, e, s) opening (e, s), then (ρ(x+e),
-- ρ(B+sP₀)); or stored (e, s, (x+e)⁻¹, (x+e)⁻¹s) opening (e, s, A). For each, on any MPC layer with error δ, forgery on an
-- input not accepted is at most δ plus a reduction's EUF-CMA advantage against single-party BBS+, verifying e(A, pk+e·g₂) =
-- e(B+sP₀, g₂).
/--
info: Frm.Inv.bbsPlus_secure {K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) (u : List K) (g₂ : G₂) (pt : In → HX) (B : In → HY → G) (P₀ : G) (hu : Frm.Inv.All u)
  (hg : g₂ ≠ 0) :
  (Frm.Inv.bbs u g₂ pt fun m h s => B m h + Frm.Mod.smul s P₀).Secure (Frm.Inv.bbsPlusVf E g₂ pt B P₀) 0 ∧
    (Frm.Inv.bbsPlus u g₂ pt B P₀).Secure (Frm.Inv.bbsPlusVf E g₂ pt B P₀) 0
-/
#guard_msgs in #check Frm.Inv.bbsPlus_secure
/-- info: 'Frm.Inv.bbsPlus_secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbsPlus_secure

-- BBS with the exponent θ public before the message and the slot (ω, ωx), over a finite field with g₂ ≠ 0: on an MPC layer with
-- error δ, a forgery has probability at most δ plus the advantage in the game with presignatures, in which Pre shows θ and Fin
-- returns ((x+θ)⁻¹P_m, θ).
/--
info: Frm.Inv.bbs_pre_engine {Pt K G G₂ Gt In HX HY A C : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂]
  [Frm.Mod K Gt] (u : List K) (g₂ : G₂) (pt : In → HX) (B : In → HY → G) (E : Frm.Pairing K G G₂ Gt)
  (hu : Frm.Inv.All u) (hg : g₂ ≠ 0) (P : Frm.Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ [])
  (Bx : Frm.BoxPar Pt (Frm.Inv.V K) (Frm.Inv.W K G)) (hc : Bx.cor = P.cor) (hB : Bx.Reads) {δ : Rat}
  {R :
    Comp.Res (Frm.BH Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G)) (Frm.BB (Frm.Inv.Pub Pt G₂ K) (Frm.Inv.W K G)) A
      C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕ Frm.Pre.SC (Frm.Inv.Pub Pt G₂ K) K)}
  (h : Comp.Realizes δ R σ ((Frm.box Bx).on (Frm.Pre.preSrc (Frm.Inv.bbsPre u g₂ pt B) Frm.Inv.Pub.slot n)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB (Frm.Inv.Pub Pt G₂ K) HY ⊕ Unit ⊕ C ⊕ HY)
      (Pt × In × G × K)) :
  Frm.forge P true (Frm.Inv.bbsPVf g₂ pt B E) (Frm.scheme (Frm.Inv.bbsP pt B) P uY R) T ≤
    Frm.Pre.preEuf (Frm.Inv.bbsPre u g₂ pt B) (Frm.Inv.bbsPVf g₂ pt B E) uY
        (Frm.Pre.toPre
          (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun (Frm.Inv.bbsP pt B) P Bx (Frm.Std.SA Pt) (Frm.Pre.SC (Frm.Inv.Pub Pt G₂ K) K))).comp
                (Frm.Pre.simPre (Frm.Inv.bbsP pt B) P Frm.Inv.Pub.slot n (Frm.Inv.bbsSim u g₂ pt B))).absorb
            T)) +
      δ
-/
#guard_msgs in #check Frm.Inv.bbs_pre_engine
/-- info: 'Frm.Inv.bbs_pre_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbs_pre_engine

-- For BBS signatures ((x+e)⁻¹B(m,H(m)), e) with e uniform among values where x+e ≠ 0, over a finite field K with g₂ ≠ 0, a
-- forger against the two-round threshold protocol on n presignatures, over any MPC layer with error δ, wins on an input not
-- accepted with probability at most δ + n/|K| plus an explicit reduction's EUF-CMA advantage.
/--
info: Frm.Inv.bbsAgain_secure {K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) (u : List K) (g₂ : G₂) (pt : In → HX) (B : In → HY → G) (hu : Frm.Inv.All u)
  (hg : g₂ ≠ 0) : (Frm.Inv.bbsAgain u g₂ pt B).Secure (Frm.Inv.bbsVf E g₂ pt B) (↑u.length)⁻¹
-/
#guard_msgs in #check Frm.Inv.bbsAgain_secure
/-- info: 'Frm.Inv.bbsAgain_secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbsAgain_secure

-- For Boneh–Boyen signatures ((x+ty+H(m))⁻¹g, t) with nonzero keys x, y and t uniform among values with nonzero denominator,
-- over a finite field K with g₂ ≠ 0, a forger against the one-round threshold protocol on n presignatures, over any MPC layer
-- with error δ, wins on an unaccepted input with probability at most δ + n/|K| plus an explicit reduction's EUF-CMA advantage.
/--
info: Frm.Inv.bbStd_secure {K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) (u : List K) (g₂ : G₂) (pt : In → HX) (g : G) (sc : In → HY → K) (hu : Frm.Inv.All u)
  (hg : g₂ ≠ 0) : (Frm.Inv.bbStd u g₂ pt g sc).Secure (Frm.Inv.bbFullVf E g₂ pt g sc) (↑u.length)⁻¹
-/
#guard_msgs in #check Frm.Inv.bbStd_secure
/-- info: 'Frm.Inv.bbStd_secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbStd_secure

-- For ECDSA over a field K of characteristic p with p elements, g ≠ 0, and curve x-coordinates encoded as integers below q, the
-- ideal execution of the two-round program on n presignatures realizes the ECDSA signing oracle with error n·2⌈q/p⌉/(p−1) when
-- k is uniform nonzero. The error doubles when k is redrawn until r ≠ 0 and s ≠ 0.
/--
info: Frm.Inv.ecdsa_curve {Pt K F G In HX HY : Type} [Lean.Grind.Field K] [Lean.Grind.Field F] [Frm.Mod K G] {p q : Nat}
  (P : Frm.Pol Pt) (n : Nat) (uY : List HY) (pt : In → HX) (hs : HY → K) {u : List K} {g : G} [Lean.Grind.IsCharP K p]
  (E : Frm.Inv.Curve F G q) (hu : Frm.Inv.All u) (hl : u.length = p) (hg : g ≠ 0) :
  have D := Frm.Inv.ecdsaLate u g (E.conv K) pt hs;
  have ε := (↑(p - 1))⁻¹ * ↑(2 * Frm.Inv.ceilDiv q p);
  Comp.Realizes (↑n * ε) (Frm.ideal D.prg P Frm.Inv.z4 uY (D.src n))
      ((Frm.Inv.simA P n).comp ((Frm.Inv.ecdsa u g (E.conv K) pt hs).simB n))
      ((Frm.Inv.ecdsa u g (E.conv K) pt hs).alg.res P true uY) ∧
    Comp.Realizes (↑n * (2 * ε)) (Frm.ideal D.prg P Frm.Inv.z4 uY (D.src n))
      ((Frm.Inv.simA P n).comp ((Frm.Inv.ecdsaStd u g (E.conv K) pt hs).simB n))
      ((Frm.Inv.ecdsaStd u g (E.conv K) pt hs).alg.res P true uY)
-/
#guard_msgs in #check Frm.Inv.ecdsa_curve
/-- info: 'Frm.Inv.ecdsa_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_curve

-- If every value of conv is taken by at most t nonzero nonces, the ideal execution of ECDSA has a standard source with n
-- presignatures and opens kg in a session and then s. It realizes the signing oracle, which draws k uniformly among nonces with
-- r ≠ 0 and s ≠ 0, with error n·2t/|nonzero elements of u|.
/--
info: Frm.Inv.ecdsa_standard {Pt K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] (u : List K) (g : G) (conv : G → K)
  (pt : In → HX) (hs : HY → K) (uY : List HY) (P : Frm.Pol Pt) (n : Nat) {t : Nat} (ht : Frm.Inv.Fibres u g conv t) :
  Comp.Realizes (↑n * (2 * Frm.Inv.slotErr u t))
    (Frm.ideal (Frm.Inv.ecdsaLate u g conv pt hs).prg P Frm.Inv.z4 uY ((Frm.Inv.ecdsaLate u g conv pt hs).src n))
    ((Frm.Inv.simA P n).comp ((Frm.Inv.ecdsaStd u g conv pt hs).simB n))
    ((Frm.Inv.ecdsaStd u g conv pt hs).alg.res P true uY)
-/
#guard_msgs in #check Frm.Inv.ecdsa_standard
/-- info: 'Frm.Inv.ecdsa_standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_standard

-- The ideal execution of the two-step ECDSA program, which opens kg after binding the message and then s, realizes the ECDSA
-- signing oracle, drawing a fresh nonce per signature, with error n·t/|nz u| and a fixed simulator. The source draws the key
-- and n nonces uniformly from the nonzero entries of u, and each value of conv(kg) arises from at most t nonces.
/--
info: Frm.Inv.ecdsa_late {Pt K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] (P : Frm.Pol Pt) (n : Nat) (uY : List HY)
  (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) {t : Nat}
  (ht : ∀ (c : K), (List.filter (fun k => decide (conv (Frm.Mod.smul k g) = c)) (Frm.Inv.nz u)).length ≤ t) :
  Comp.Realizes (↑n * ((↑(Frm.Inv.nz u).length)⁻¹ * ↑t))
    (Frm.ideal (Frm.Inv.ecdsaLate u g conv pt hs).prg P Frm.Inv.z4 uY ((Frm.Inv.ecdsaLate u g conv pt hs).src n))
    ((Frm.Inv.simA P n).comp ((Frm.Inv.ecdsa u g conv pt hs).simB n)) ((Frm.Inv.ecdsa u g conv pt hs).alg.res P true uY)
-/
#guard_msgs in #check Frm.Inv.ecdsa_late
/-- info: 'Frm.Inv.ecdsa_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_late

-- Let u list every element of K exactly once, and let each value of conv(kg) arise from at most t nonzero nonces. Then for
-- every fixed key x ≠ 0, the ideal execution of two-step ECDSA with x fixed realizes the ECDSA signing oracle with key x, with
-- error n·t/(|K|−1), and one simulator independent of x serves all keys.
/--
info: Frm.Inv.ecdsa_late_key {Pt K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} {g : G} (conv : G → K)
  (pt : In → HX) (hs : HY → K) (hu : Frm.Inv.All u) {t : Nat} (ht : Frm.Inv.Fibres u g conv t) (P : Frm.Pol Pt)
  (n : Nat) (uY : List HY) {x : K} (hx : x ≠ 0) :
  Comp.Realizes (↑n * Frm.Inv.slotErr u t)
    (Frm.ideal (Frm.Inv.ecdsaLate u g conv pt hs).prg P Frm.Inv.z4 uY (((Frm.Inv.ecdsaLate u g conv pt hs).at x).src n))
    ((Frm.Inv.simA P n).comp ((Frm.Inv.ecdsa u g conv pt hs).simB n))
    (((Frm.Inv.ecdsa u g conv pt hs).alg.at x).res P true uY)
-/
#guard_msgs in #check Frm.Inv.ecdsa_late_key
/-- info: 'Frm.Inv.ecdsa_late_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_late_key

-- Let each value of conv(kg) arise from at most t nonzero nonces in u, and set ε = t/|nz u|. On the standard source, which
-- draws each nonce when its slot is created, two-step ECDSA is ε-simulatable from the output for every corrupt set and allowed
-- sets and every n. Its ideal execution realizes the ECDSA signing oracle with error nε through the generic simulator.
/--
info: Frm.Inv.ecdsa_std {In HX HY K G : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} (pt : In → HX) (g : G)
  (conv : G → K) (hs : HY → K) {t : Nat}
  (ht : ∀ (c : K), (List.filter (fun k => decide (conv (Frm.Mod.smul k g) = c)) (Frm.Inv.nz u)).length ≤ t) :
  Frm.Inv.OnStd (Frm.Inv.ecdsa u g conv pt hs) (fun x => x.fst) ((↑(Frm.Inv.nz u).length)⁻¹ * ↑t)
-/
#guard_msgs in #check Frm.Inv.ecdsa_std
/-- info: 'Frm.Inv.ecdsa_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_std

-- For BBS+ with key x and presignatures (e, s, (x+e)⁻¹, (x+e)⁻¹s), where x, e and s are uniform from u, the single opening of
-- (e, s, A) is 0-simulatable from the output. For every corrupt set and allowed sets and every n, the ideal execution on the
-- standard source with n presignatures realizes the BBS+ signing oracle with error 0.
/--
info: Frm.Inv.bbsOne_std {In HX HY K G G₂ : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {u : List K}
  (pt : In → HX) (g₂ : G₂) (B : In → HY → G) (H : G) : Frm.Inv.OnStd (Frm.Inv.bbsPlus u g₂ pt B H) (fun x => x.fst) 0
-/
#guard_msgs in #check Frm.Inv.bbsOne_std
/-- info: 'Frm.Inv.bbsOne_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbsOne_std

-- For full Boneh–Boyen over a finite field, with g₂ ≠ 0, key (x,y), uniform t and signature ((x+ty+sc(m,H(m)))⁻¹g, t), the
-- program is 0-simulatable from the output. For every corrupt set and allowed sets and every number n of records, its ideal
-- execution on the standard source realizes the scheme as an oracle with error 0.
/--
info: Frm.Inv.bbFull_std {In HX HY K G G₂ : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {u : List K}
  (pt : In → HX) (hu : Frm.Inv.All u) {g₂ : G₂} (hg : g₂ ≠ 0) (g : G) (sc : In → HY → K) :
  Frm.Inv.OnStd (Frm.Inv.bbFull u g₂ pt g sc) (fun v => (v.fst, v.snd.fst)) 0
-/
#guard_msgs in #check Frm.Inv.bbFull_std
/-- info: 'Frm.Inv.bbFull_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbFull_std

-- For the group order q and field prime p of P-256 and of secp256k1, 2⌈p/q⌉ = 4 and 2^−254 < 4/(q−1) < 2^−253. This is
-- arithmetic only and does not prove the fibre bound for these curves.
/--
info: Frm.Inv.curve_numbers (c : Nat × Nat) :
  c ∈ [Frm.Inv.p256, Frm.Inv.secp256k1] →
    2 * Frm.Inv.ceilDiv c.snd c.fst = 4 ∧
      1 / 2 ^ 254 < (↑(c.fst - 1))⁻¹ * ↑(2 * Frm.Inv.ceilDiv c.snd c.fst) ∧
        (↑(c.fst - 1))⁻¹ * ↑(2 * Frm.Inv.ceilDiv c.snd c.fst) < 1 / 2 ^ 253
-/
#guard_msgs in #check Frm.Inv.curve_numbers
/-- info: 'Frm.Inv.curve_numbers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.curve_numbers

-- Fix a key k in the support of Gen, one-time slots and presignatures with no public part. Suppose each session's opened
-- values, for every input and hash value, are ε-close (ε ≥ 0) to ev's output followed by fake. Then the ideal execution on the
-- standard source with key k and n records realizes the oracle for ev with key k, with error nε and an explicit simulator.
/--
info: Frm.Inv.Plain.ideal_key {Pt Ky Pk In X O Out HX HY : Type} {ε : Rat} {k : Ky} {D : Frm.Inv.Cls Ky Pk Unit In X O HX HY}
  (L : Frm.Inv.Plain D Out) (P : Frm.Pol Pt) (n : Nat) (uY : List HY) (hε : 0 ≤ ε) (h : L.Hides ε) (hk : D.gen.Supp k) :
  Comp.Realizes (↑n * ε) (Frm.ideal D.prg P D.x0 uY ((D.at k).src n)) ((Frm.Inv.simA P n).comp (L.simB n))
    ((L.alg.at k).res P true uY)
-/
#guard_msgs in #check Frm.Inv.Plain.ideal_key
/-- info: 'Frm.Inv.Plain.ideal_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.Plain.ideal_key

-- For an inversion class with public presignature parts and a fixed key k in the support of key generation, assume ε ≥ 0 and
-- that the opened values are ε-simulatable from the output. Then the ideal execution of its one-time program on the standard
-- source with key k and n records realizes the scheme with presignatures at key k, with error nε and an explicit simulator.
/--
info: Frm.Inv.Behind.ideal_key {Pt Ky Pk Sp In X X' O Out HX HY : Type} {ε : Rat} {k : Ky}
  {C : Frm.Inv.Cls Ky Pk Sp In X O HX HY} {F : Frm.Pre.Two X' (Frm.Inv.Pub Pt Pk Sp) Sp In Out HX HY}
  (L : Frm.Inv.Behind C F) (P : Frm.Pol Pt) (n : Nat) {uY : List HY} (hε : 0 ≤ ε) (h : L.Hides uY ε)
  (hk : C.gen.Supp k) :
  Comp.Realizes (↑n * ε) (Frm.ideal C.prg P C.x0 uY ((C.at k).src n)) ((Frm.Inv.simA P n).comp (L.simu n))
    (Frm.Pre.preRes (F.at (L.put k)) P uY)
-/
#guard_msgs in #check Frm.Inv.Behind.ideal_key
/-- info: 'Frm.Inv.Behind.ideal_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.Behind.ideal_key

-- Fix a key x ≠ 0 and g ≠ 0, and let every fibre of conv on K^× have at most t elements. The ideal execution of ECDSA with a
-- late nonce point on n slots realizes the ECDSA signer, whose nonces give r, s ≠ 0, with error 2nt/|K^×|. The ideal execution
-- of ECDSA with a seed realizes the signer with re-randomized presignatures with error 0.
/--
info: Frm.Inv.ecdsa_key {Pt K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} {g : G} (conv : G → K)
  (pt : In → HX) (hs : HY → K) (hu : Frm.Inv.All u) (hg : g ≠ 0) {t : Nat} (ht : Frm.Inv.Fibres u g conv t)
  (P : Frm.Pol Pt) (n : Nat) (uY : List HY) {x : K} (hx : x ≠ 0) :
  Comp.Realizes (↑n * (2 * Frm.Inv.slotErr u t))
      (Frm.ideal (Frm.Inv.ecdsaLate u g conv pt hs).prg P Frm.Inv.z4 uY
        (((Frm.Inv.ecdsaLate u g conv pt hs).at x).src n))
      ((Frm.Inv.simA P n).comp ((Frm.Inv.ecdsaStd u g conv pt hs).simB n))
      (((Frm.Inv.ecdsaStd u g conv pt hs).alg.at x).res P true uY) ∧
    Comp.Realizes 0
      (Frm.ideal (Frm.Inv.ecdsaSeed u g conv pt hs).prg P Frm.Inv.z4 uY
        (((Frm.Inv.ecdsaSeed u g conv pt hs).at x).src n))
      ((Frm.Inv.simA P n).comp ((Frm.Inv.seedBehind u g conv pt hs).simu n))
      (Frm.Pre.preRes ((Frm.Inv.ecdsaRe u g conv pt hs).at x) P uY)
-/
#guard_msgs in #check Frm.Inv.ecdsa_key
/-- info: 'Frm.Inv.ecdsa_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_key

-- Take threshold ECDSA with a seed and n presignatures over an MPC layer that realizes F_open on its source with error δ, with
-- the protocol's corrupt set and maps that read only their named records. A forgery passing the standard verifier on an
-- unaccepted input has probability at most δ plus an explicit reduction's advantage in the game with re-randomized
-- presignatures.
/--
info: Frm.Inv.ecdsa_rerand_engine {Pt K G In HX HY A C : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} {g : G}
  (conv : G → K) (pt : In → HX) (hs : HY → K) (hu : Frm.Inv.All u) (hg : g ≠ 0) (P : Frm.Pol Pt) (n : Nat)
  (uY : List HY) (B : Frm.BoxPar Pt (Frm.Inv.V K) (Frm.Inv.W K G)) (hc : B.cor = P.cor) (hB : B.Reads)
  (h0 : B.x0 = Frm.Inv.z4) {δ : Rat}
  {R :
    Comp.Res (Frm.BH Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G)) (Frm.BB (Frm.Inv.Pub Pt G G) (Frm.Inv.W K G)) A
      C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕ Frm.Inv.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕ Frm.Inv.SC G G)}
  (h : Comp.Realizes δ R σ ((Frm.box B).on ((Frm.Inv.ecdsaSeed u g conv pt hs).src n)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB (Frm.Inv.Pub Pt G G) HY ⊕ Unit ⊕ C ⊕ HY)
      (Pt × In × K × K)) :
  Frm.forge P true (Frm.Inv.ecdsaVf g conv pt hs) (Frm.scheme (Frm.Inv.ecdsaSeed u g conv pt hs).prg P uY R) T ≤
    Frm.Pre.preEuf (Frm.Inv.ecdsaRe u g conv pt hs) (Frm.Inv.ecdsaVf g conv pt hs) uY
        (Frm.Pre.toPre
          (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun (Frm.Inv.ecdsaSeed u g conv pt hs).prg P B (Frm.Inv.SA Pt) (Frm.Inv.SC G G))).comp
                ((Frm.Inv.simA P n).comp ((Frm.Inv.seedBehind u g conv pt hs).simu n))).absorb
            T)) +
      δ
-/
#guard_msgs in #check Frm.Inv.ecdsa_rerand_engine
/-- info: 'Frm.Inv.ecdsa_rerand_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_rerand_engine

-- Run threshold Boneh–Boyen signatures (x+sc(m))⁻¹g, with x uniform nonzero and sc unhashed, over an MPC layer for the standard
-- source with error δ and the protocol's corrupt set. If every allowed set has an honest member and approvals lie in a list ms,
-- a forgery outside ms on an unaccepted input has probability at most δ plus a reduction's advantage in the weak game.
/--
info: Frm.Inv.bb_weak {Pt K G G₂ Gt In HX HY A C : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) {u : List K} (hu : Frm.Inv.All u) {g₂ : G₂} (hg : g₂ ≠ 0) (pt : In → HX) (g : G)
  (sc : In → K) (P : Frm.Pol Pt) (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false) (n : Nat) {uY : List HY}
  (hY : uY ≠ []) (Q : Frm.BoxPar Pt (Frm.Inv.V K) (Frm.Inv.W K G)) (hc : Q.cor = P.cor) (hr : Q.Reads) {δ : Rat}
  {R :
    Comp.Res (Frm.BH Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G))
      (Frm.BB (Frm.Inv.Pub Pt G₂ Unit) (Frm.Inv.W K G)) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕ Frm.Inv.Pub Pt G₂ Unit ⊕ Bool)}
  (ms : List In) :
  have D := (Frm.Inv.bbCls u g₂ pt g fun m x => sc m).keys (Skel.Dist.unif (Frm.Inv.nz u));
  have L := (Frm.Inv.bb u g₂ pt g fun m x => sc m).keys (Skel.Dist.unif (Frm.Inv.nz u));
  have vf := Frm.Inv.bbVf E g₂ pt g (fun m x => sc m) Pt;
  Comp.Realizes δ R σ ((Frm.box Q).on (D.stdSrc (fun x => x.fst) n)) →
    ∀
      (T :
        Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB (Frm.Inv.Pub Pt G₂ Unit) HY ⊕ Unit ⊕ C ⊕ HY)
          (Pt × In × G)),
      Frm.Ev.Only ms T →
        Frm.forge P true (Frm.Ev.outside ms vf) (Frm.scheme D.std P uY R) T ≤
          Frm.Ev.weak (Skel.Dist.unif (Frm.Inv.nz u)) (fun x => Frm.Inv.Pub.key (Frm.Mod.smul x g₂))
              (fun x m => Frm.Mod.smul (x + sc m)⁻¹ g) vf uY ms
              (Frm.Ev.toWeak pt
                (((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                          (Frm.simRun D.std P Q (Frm.Std.SA Pt) (Frm.Inv.Pub Pt G₂ Unit ⊕ Bool))).comp
                      (Frm.Std.simStd D.std P Frm.Inv.mkSlot some n L.sim)).absorb
                  T)) +
            δ
-/
#guard_msgs in #check Frm.Inv.bb_weak
/-- info: 'Frm.Inv.bb_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bb_weak

-- Consider threshold full Boneh–Boyen over a finite field K, with nonzero keys (x, y), presignatures (t, r, r(x+ty)) for
-- uniform t, r ∈ K, and g₂ ≠ 0. Over any MPC layer with error δ and n presignatures, forgery probability is at most the
-- explicit reduction's EUF-CMA advantage plus δ + n(1/|K| + 1/(|K|−1)); the reduced-to signer draws nonzero t with x+ty+sc(m) ≠
-- 0.
/--
info: Frm.Inv.bbStar_secure {K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) {u : List K} {g₂ : G₂} (pt : In → HX) (hu : Frm.Inv.All u) (hg : g₂ ≠ 0) (g : G)
  (sc : In → HY → K) :
  (Frm.Inv.bbStar u g₂ pt g sc).Secure (Frm.Inv.bbFullVf E g₂ pt g sc) ((↑u.length)⁻¹ + (↑(Frm.Inv.nz u).length)⁻¹)
-/
#guard_msgs in #check Frm.Inv.bbStar_secure
/-- info: 'Frm.Inv.bbStar_secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbStar_secure

-- Consider five threshold schemes over a finite field K with g₂ ≠ 0 and any key distribution: weak Boneh–Boyen, BBS and BBS+
-- opened from masked-inversion slots (ρ, ρx, e, s), and BBS and BBS+ from slots storing (x+e)⁻¹. Over any MPC layer with error
-- δ, forgery probability is at most δ plus the explicit reduction's EUF-CMA advantage.
/--
info: Frm.Inv.keys_secure {K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) {u : List K} {g₂ : G₂} (pt : In → HX) (hu : Frm.Inv.All u) (hg : g₂ ≠ 0)
  (gen : Skel.Dist K) (g P₀ : G) (sc : In → HY → K) (B : In → HY → G) :
  ((Frm.Inv.bb u g₂ pt g sc).keys gen).Secure (Frm.Inv.bbVf E g₂ pt g sc) 0 ∧
    ((Frm.Inv.bbsTwo u g₂ pt B).keys gen).Secure (Frm.Inv.bbsVf E g₂ pt B) 0 ∧
      ((Frm.Inv.bbs u g₂ pt fun m h s => B m h + Frm.Mod.smul s P₀).keys gen).Secure (Frm.Inv.bbsPlusVf E g₂ pt B P₀)
          0 ∧
        ((Frm.Inv.bbsStored u g₂ pt B).keys gen).Secure (Frm.Inv.bbsVf E g₂ pt B) 0 ∧
          ((Frm.Inv.bbsPlus u g₂ pt B P₀).keys gen).Secure (Frm.Inv.bbsPlusVf E g₂ pt B P₀) 0
-/
#guard_msgs in #check Frm.Inv.keys_secure
/-- info: 'Frm.Inv.keys_secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.keys_secure

-- Assume a class with empty public part satisfies the standard-source hypothesis at error ε ≥ 0: output simulatability and Exec
-- →_{nε} F_alg. Fix H and any key x in the support of Gen. Then Exec of the standard program on the standard source with key x
-- and n records realizes F_alg with key x and one-time acceptance, with error nε, via one x-independent simulator.
/--
info: Frm.Inv.OnStd.byKey {Pt Ky Pk In X O Out HX HY : Type} {D : Frm.Inv.Cls Ky Pk Unit In X O HX HY}
  {L : Frm.Inv.Plain D Out} {key : X → Ky} {ε : Rat} (h : Frm.Inv.OnStd L key ε) (hε : 0 ≤ ε) (P : Frm.Pol Pt) (n : Nat)
  {uY : List HY} (hY : uY ≠ []) {x : X} (hx : (Skel.Dist.map D.kval D.gen).Supp x) :
  Comp.Realizes (↑n * ε)
    (Frm.ideal D.std P D.x0 uY
      (Frm.Std.stdSrc (Skel.Dist.pure x) (fun x => Frm.Inv.Pub.key (D.pk (key x)))
        (fun x => Skel.Dist.map (fun x => x.snd) (D.slot (key x))) Frm.Inv.mkSlot n))
    (Frm.Std.simStd D.std P Frm.Inv.mkSlot some n L.sim) (((L.alg.stored D.kval key).at x).res P true uY)
-/
#guard_msgs in #check Frm.Inv.OnStd.byKey
/-- info: 'Frm.Inv.OnStd.byKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.OnStd.byKey

-- Over a finite field K with a pairing and g₂ ≠ 0, a source revealing t = (x+e)γ for uniform e, γ, releasing the slot only when
-- t ≠ 0, realizes with error 0 the source of slots (e, (x+e)⁻¹) with x+e ≠ 0. Over a layer that realizes F_open on this source
-- of slots with error δ, threshold BBS forgery is at most δ plus the EUF-CMA advantage against the BBS signer that draws e with
-- x+e ≠ 0. Over a layer that is complete on such slots with error δ, honest sessions verify with probability at least 1−δ.
/--
info: Frm.Inv.bbsInv_secure {Pt K G G₂ Gt In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] [Frm.Mod K Gt]
  (E : Frm.Pairing K G G₂ Gt) {u : List K} (pt : In → HX) (B : In → HY → G) (hu : Frm.Inv.All u) {g₂ : G₂} (hg : g₂ ≠ 0)
  (n : Nat) :
  Comp.Realizes 0 ((Frm.Inv.bbsInvRound u g₂ pt B).box n) ((Frm.Inv.bbsInvRound u g₂ pt B).simu n)
      ((Frm.Inv.bbsInvCls u g₂ pt B).src n) ∧
    (Frm.Inv.bbsInv u g₂ pt B).Secure (Frm.Inv.bbsVf E g₂ pt B) 0 ∧
      (Frm.Inv.bbsInvCls u g₂ pt B).Signs (fun x => x.fst) (Frm.Inv.bbsVf E g₂ pt B) Frm.Inv.bbsOut 1
-/
#guard_msgs in #check Frm.Inv.bbsInv_secure
/-- info: 'Frm.Inv.bbsInv_secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bbsInv_secure

/-! ## Noisy evaluation (Section 4) -/

-- Given ε-flooding on good inputs, the one-time noisy-evaluation protocol over an MPC layer realizing F_open with error δ
-- realizes the guarded evaluation oracle with error δ + nε + the chance that an adversary with unrestricted evaluation gets a
-- guard-passing output on an input not good for the key. Here n noise records, the corrupt set is shared, maps read only their
-- records.
/--
info: Frm.Ev.Gev.guarded {Pt Pb In X O Out HX HY α : Type} (N : Frm.Ev.Gev X Pb In O Out HX HY) (who : Pb → Option (List Pt))
  (o0 : O) (P : Frm.Pol Pt) (mk : List Pt → Pb) (n : Nat) {uY : List HY} {ε δ : Rat} (hε : 0 ≤ ε) (h : N.Flood ε)
  (hY : uY ≠ []) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) {A C : Type}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Pb ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (N.src mk n)))
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) α) :
  have T' := Frm.Std.inside (N.prg who o0) P B mk some n N.sim σ T;
  Skel.Close (δ + ↑n * ε + Frm.Std.unsound N.alg uY (Frm.Std.Passes N.good) (Frm.Std.toAsk T'))
    (T.out (Frm.scheme (N.prg who o0) P uY R).sys) (T'.out (N.alg.res P true uY).sys)
-/
#guard_msgs in #check Frm.Ev.Gev.guarded
/-- info: 'Frm.Ev.Gev.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Gev.guarded

-- Given ε-flooding on good inputs and an honest member in every allowed set, the one-time noisy-evaluation protocol over an MPC
-- layer realizing F_open with error δ realizes the guarded evaluation oracle with error δ + nε + the probability that an honest
-- party approves an input not good for the key. Here n noise records, the corrupt set is shared, maps read only their records.
/--
info: Frm.Ev.Gev.approved {Pt Pb In X O Out HX HY α : Type} (N : Frm.Ev.Gev X Pb In O Out HX HY) (who : Pb → Option (List Pt))
  (o0 : O) (P : Frm.Pol Pt) (mk : List Pt → Pb) (n : Nat) {uY : List HY} {ε δ : Rat} (hε : 0 ≤ ε) (h : N.Flood ε)
  (hY : uY ≠ []) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) {A C : Type}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Pb ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (N.src mk n))) (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) α) :
  have T' := Frm.Std.inside (N.prg who o0) P B mk some n N.sim σ T;
  Skel.Close (δ + ↑n * ε + Frm.Std.offside N.alg P true uY N.good T') (T.out (Frm.scheme (N.prg who o0) P uY R).sys)
    (T'.out (N.alg.res P true uY).sys)
-/
#guard_msgs in #check Frm.Ev.Gev.approved
/-- info: 'Frm.Ev.Gev.approved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Gev.approved

-- Given ε-flooding on good inputs and an honest member in every allowed set, suppose that the inputs in U(pk) are good for each
-- key with public key pk, and that the distinguisher has honest parties approve only inputs in U(pk) as long as the parties report
-- pk or no key, whatever the other answers are. Then under any guard the protocol over an MPC layer with error δ is the guarded
-- evaluation oracle up to δ + nε, one-sidedly. Here n noise records, the corrupt set is shared, maps read only their records.
/--
info: Frm.Ev.Gev.within {Pt Pb In X O Out HX HY α : Type} (N : Frm.Ev.Gev X Pb In O Out HX HY) (who : Pb → Option (List Pt))
  (o0 : O) (P : Frm.Pol Pt) (mk : List Pt → Pb) (n : Nat) {uY : List HY} {ε δ : Rat} (hε : 0 ≤ ε) (h : N.Flood ε)
  (hY : uY ≠ []) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) {A C : Type}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X O) (Frm.BB Pb O) A C}
  {σ : Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X O ⊕ Frm.Std.SA Pt) (Frm.BD Pt (Frm.Lab Nat In) X O ⊕ Pb ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (N.src mk n))) (hP : ∀ (W : List Pt), P.ok W → ∃ i, i ∈ W ∧ P.cor i = false)
  {U : Pb → In → Prop} (hU : ∀ (k : X) (m : In), N.gen.Supp k → U (N.pub k) m → N.good k m)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) α)
  (hT : ∀ (k : X), N.gen.Supp k → Frm.Std.Within P (U (N.pub k)) (N.pub k) T) :
  Skel.Close (δ + ↑n * ε) (T.out (Frm.scheme (N.prg who o0) P uY R).sys)
    ((Frm.Std.inside (N.prg who o0) P B mk some n N.sim σ T).out (N.alg.res P true uY).sys)
-/
#guard_msgs in #check Frm.Ev.Gev.within
/-- info: 'Frm.Ev.Gev.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Gev.within

-- Consider LWE decryption of k rows modulo q, scaled by Δ and decrypted by rounding, with flooding uniform on [lo, lo+B) per
-- row from n records. If every guard-accepted ciphertext has noise at most b per row, the ideal execution realizes the guarded
-- decryption oracle on one-time slots with error n·k·b/B.
/--
info: Frm.Ev.rows_realizes {Pr Pb Pt HX HY : Type} (who : Pb → Option (List Pt)) (P : Frm.Pol Pt) (mk : List Pt → Pb)
  (n : Nat) {uY : List HY} {q t Δ l w k B b : Nat} [NeZero q] [NeZero t] {lo : Int}
  {gen : Skel.Dist (Fin (l + w) → Fin q)} {pub : (Fin (l + w) → Fin q) → Pb}
  {guard : Pb → (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr → Frm.HP HX HY Bool} (hY : uY ≠ []) (o0 : Fin k → Fin q)
  (x0 : (Fin (l + w) → Fin q) × (Fin k → Fin q)) :
  have N := Frm.Ev.Lat.gev (Fin q) (Frm.Ev.rows q t Δ l w k B b lo gen pub guard);
  N.Sound →
    Comp.Realizes (↑n * (↑k * (↑b / ↑B))) (Frm.ideal (N.prg who o0) P x0 uY (N.src mk n))
      (Frm.Std.simStd (N.prg who o0) P mk some n N.sim) (N.alg.res P true uY)
-/
#guard_msgs in #check Frm.Ev.rows_realizes
/-- info: 'Frm.Ev.rows_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.rows_realizes

-- Over any commutative ring K with arbitrary enc, dec and x ∈ K, take decryption c₂ − a·s with flooding Σ uᵢxⁱ (i<N, each uᵢ
-- uniform on [lo, lo+B)) from n records. If every guard-accepted ciphertext has noise Σ zᵢxⁱ with |zᵢ| ≤ b, the ideal execution
-- realizes the guarded decryption oracle on one-time slots with error n·N·b/B.
/--
info: Frm.Ev.ring_realizes {M Pr Pb Pt HX HY K : Type} [Lean.Grind.CommRing K] (who : Pb → Option (List Pt)) (P : Frm.Pol Pt)
  (mk : List Pt → Pb) (n : Nat) {uY : List HY} {x : K} {N l w B b : Nat} {lo : Int} {gen : Skel.Dist (Fin (l + w) → K)}
  {pub : (Fin (l + w) → K) → Pb} {enc : M → K} {dec : K → M} {guard : Pb → (Fin l → K) × K × Pr → Frm.HP HX HY Bool}
  (hY : uY ≠ []) (o0 : K) (x0 : (Fin (l + w) → K) × K) :
  have G := Frm.Ev.Lat.gev K (Frm.Ev.ring x N l w B b lo gen pub enc dec guard);
  G.Sound →
    Comp.Realizes (↑n * (↑N * (↑b / ↑B))) (Frm.ideal (G.prg who o0) P x0 uY (G.src mk n))
      (Frm.Std.simStd (G.prg who o0) P mk some n G.sim) (G.alg.res P true uY)
-/
#guard_msgs in #check Frm.Ev.ring_realizes
/-- info: 'Frm.Ev.ring_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.ring_realizes

-- For noisy evaluation with H uniform and lazily sampled, suppose the guard makes one call of H at a point fixed by public key
-- and input, then tests the answer, and for every key and point at most a fraction η of H's values pass some bad input. Then q
-- calls of H or evaluation in total obtain an output on a bad input with probability at most qη.
/--
info: Frm.Ev.Gev.unsound_le {Pb In X O Out HX HY α : Type} (N : Frm.Ev.Gev X Pb In O Out HX HY) {uY : List HY}
  {pt : Pb → In → HX} {test : Pb → In → HY → Bool} {η : Rat} (hη : 0 ≤ η)
  (hg : ∀ (p : Pb) (m : In), N.guard p m = Frm.HP.ask (pt p m) fun y => Frm.HP.ret (test p m y))
  (hs :
    ∀ (k : X) (x : HX),
      N.gen.Supp k →
        ((Skel.Dist.unif uY).Pr fun y => decide (∃ m, ¬N.good k m ∧ pt (N.pub k) m = x ∧ test (N.pub k) m y = true)) ≤
          η)
  {D : Pb → Skel.Prog (HX ⊕ In) (HY ⊕ Option Out) α} {q : Nat}
  (hD : ∀ (p : Pb), Skel.Prog.Budget (fun x => 1) (D p) q) : Frm.Std.unsound N.alg uY (Frm.Std.Passes N.good) D ≤ ↑q * η
-/
#guard_msgs in #check Frm.Ev.Gev.unsound_le
/-- info: 'Frm.Ev.Gev.unsound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Gev.unsound_le

-- For a lattice scheme with a sound guard and a key s in the support of Gen, the ideal execution of one-time threshold
-- decryption realizes F_alg with key s, with error n·ℓ·b/B for ℓ basis vectors, via the standard simulator. Its standard source
-- has key s and n records of flooding noise Σuᵢβᵢ, with uᵢ uniform in [lo,lo+B).
/--
info: Frm.Ev.Lat.realizes_key {Pt Pb O HX HY S Ct M Pr : Type} (K : Type) [Lean.Grind.CommRing K] [Frm.Mod K O] [Frm.Mod K S]
  (L : Frm.Ev.Lat S O Ct M Pr Pb HX HY) (who : Pb → Option (List Pt)) (P : Frm.Pol Pt) (mk : List Pt → Pb) (n : Nat)
  {uY : List HY} (hs : (Frm.Ev.Lat.gev K L).Sound) (hY : uY ≠ []) (o0 : O) (x0 : S × O) {s : S} (h : L.gen.Supp s) :
  have N := Frm.Ev.Lat.gev K L;
  Comp.Realizes (↑n * (↑L.bs.length * (↑L.b / ↑L.B))) (Frm.ideal (N.prg who o0) P x0 uY ((N.at (s, 0)).src mk n))
    (Frm.Std.simStd (N.prg who o0) P mk some n N.sim) ((N.at (s, 0)).alg.res P true uY)
-/
#guard_msgs in #check Frm.Ev.Lat.realizes_key
/-- info: 'Frm.Ev.Lat.realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.Lat.realizes_key

/-! ## Linear systems (Section 4) -/

-- For an oil-and-vinegar family whose polar form is linear and whose public map vanishes on oil, with col inverting the polar
-- form on full-rank vinegars: if an MPC layer realizes F_open over the standard source with n presignatures with error δ,
-- forgery against the two-round threshold signer is at most δ plus the salted-UOV EUF-CMA advantage of an explicit reduction.
/--
info: Frm.Oil.oil_cma {K Key Pk Sa Vn U V J Pt In : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V]
  {S : Frm.Oil K Key Pk Sa Vn U V J} [Arith.FinT Vn] [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key]
  (h : S.Ok) {δ : Rat} {A' C' : Type} {col : Key → V → J → U} (hc : S.Inv col) (P : Frm.Pol Pt) (Q : List Pt → Prop)
  (n : Nat) {uY : List (J → K)} (hY : uY ≠ [])
  {R :
    Comp.Res (Frm.BH Pt (Frm.Lab Nat In) (Frm.Key.MX Sa (J → V) V Key) (Sa × V)) (Frm.BB (Pk ⊕ List Pt) (Sa × V)) A' C'}
  {σ :
    Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Nat In) (Frm.Key.MX Sa (J → V) V Key) (Sa × V) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) (Frm.Key.MX Sa (J → V) V Key) (Sa × V) ⊕ (Pk ⊕ List Pt) ⊕ Bool)}
  (hR :
    Comp.Realizes δ R σ
      ((Frm.box (Frm.Key.linBox K P.cor Q)).on
        (Frm.Std.stdSrc (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr n)))
  (T :
    Skel.Prog (Frm.SH Pt In (In × Sa) ⊕ Pt × Frm.Act Nat In ⊕ A' ⊕ In × Sa)
      (Frm.SB (Pk ⊕ List Pt) (J → K) ⊕ Unit ⊕ C' ⊕ (J → K)) (Pt × In × Sa × V)) :
  Frm.forge P true S.vf (Frm.scheme ((S.mayo col).prog K) P uY R) T ≤
    Frm.cma (S.alg Pt In) S.vf uY
        (Frm.Ev.toCma
          (((((σ.left (In × Sa) (J → K)).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun ((S.mayo col).prog K) P (Frm.Key.linBox K P.cor Q) (Frm.Std.SA Pt)
                      ((Pk ⊕ List Pt) ⊕ Bool))).comp
                (Frm.Std.simStd ((S.mayo col).prog K) P Sum.inr some n (Frm.Key.Mayo.sim K))).absorb
            T)) +
      δ
-/
#guard_msgs in #check Frm.Oil.oil_cma
/-- info: 'Frm.Oil.oil_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.oil_cma

-- Let P vanish on the oil space, its polar form be linear in the second argument, the oil map be linear, and col right-invert y
-- ↦ A(v,y) wherever it is onto. Against a lazy random oracle, the preimage-plus-uniform-kernel signer equals, in output and
-- table, the signer drawing a uniform solution of P(v+oil y)=t with v uniform where A is onto.
/--
info: Frm.Oil.signer_eq {K Key Pk Sa Vn U V J Pt In : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V]
  {S : Frm.Oil K Key Pk Sa Vn U V J} [Arith.FinT Vn] [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key]
  (h : S.Ok) {col : Key → V → J → U} (hc : S.Inv col) (uY : List (J → K)) (x : Frm.Key.MX Sa (J → V) V Key) (m : In)
  (τ : Skel.Table (In × Sa) (J → K)) :
  (Skel.Prog.run (Skel.lazy uY) (((S.mayo col).alg K).eval x m) τ).Eqv
    (Skel.Prog.run (Skel.lazy uY) ((S.alg Pt In).eval x m) τ)
-/
#guard_msgs in #check Frm.Oil.signer_eq
/-- info: 'Frm.Oil.signer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.signer_eq

-- For a finite type and a predicate p satisfied by some element, a subdistribution D equals one round of rejection sampling
-- (draw uniformly; return the draw if it satisfies p, else continue as D) exactly when D is uniform on the elements satisfying
-- p. Equality means equal expectation of every rational-valued function.
/--
info: Frm.Ov.retry_iff {α : Type} [Arith.FinT α] {p : α → Prop} (h : ∃ a, p a) (D : Skel.Dist α) :
  D.Eqv (Frm.Ov.retry p D) ↔ D.Eqv (Frm.Ov.cond p)
-/
#guard_msgs in #check Frm.Ov.retry_iff
/-- info: 'Frm.Ov.retry_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ov.retry_iff

-- Fix a UOV key k and a nonempty hash range, and take plain UOV or its whipped MAYO map with any κ and E. For every col
-- inverting the polar map on full-rank vinegars, the ideal execution of the two-opening program over the standard source with
-- key k and n slots realizes, with error 0 and the output simulator, the signing oracle for k.
/--
info: Frm.Oil.uov_mayo_key {K Sa Pt In : Type} [Lean.Grind.CommRing K] [Arith.FinT K] [Frm.Mod K Sa] {v o m κ : Nat}
  (gen : Skel.Dist (Frm.Oil.UKey K v o m)) (salt : Skel.Dist Sa) (E : Fin κ → Fin κ → Frm.Oil.Mat K m m)
  (P : Frm.Pol Pt) (n : Nat) {uY : List (Fin m → K)} (hY : uY ≠ []) (k : Frm.Oil.UKey K v o m) :
  have S := Frm.Oil.uov gen salt;
  have S' := S.whip κ E;
  (∀ (col : Frm.Oil.UKey K v o m → (Fin v → K) × (Fin o → K) → Fin m → Fin o → K),
      S.Inv col →
        Comp.Realizes 0
          (Frm.ideal ((S.mayo col).prog K) P 0 uY
            (Frm.Std.stdSrc ((S.fix k).alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr n))
          (Frm.Std.simStd ((S.mayo col).prog K) P Sum.inr some n (Frm.Key.Mayo.sim K))
          (((S.fix k).alg Pt In).res P true uY)) ∧
    ∀ (col : Frm.Oil.UKey K v o m → (Fin κ → (Fin v → K) × (Fin o → K)) → Fin m → Fin κ → Fin o → K),
      S'.Inv col →
        Comp.Realizes 0
          (Frm.ideal ((S'.mayo col).prog K) P 0 uY
            (Frm.Std.stdSrc ((S'.fix k).alg Pt In).gen (S'.alg Pt In).pub ((S'.mayo col).slot K) Sum.inr n))
          (Frm.Std.simStd ((S'.mayo col).prog K) P Sum.inr some n (Frm.Key.Mayo.sim K))
          (((S'.fix k).alg Pt In).res P true uY)
-/
#guard_msgs in #check Frm.Oil.uov_mayo_key
/-- info: 'Frm.Oil.uov_mayo_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.uov_mayo_key

-- Let the UOV/MAYO map be well formed and col invert the polar map on full-rank vinegars. If the MPC layer realizes the
-- resource for linear openings over the standard source with error δ, forgery against the threshold protocol is at most δ + nε
-- plus the reduction's EUF-CMA advantage against the signer abandoning after r vinegar draws, where ε is the mean over keys of
-- Pr[vinegar not of full rank]ʳ.
/--
info: Frm.Oil.capped_cma {K Key Pk Sa Vn U V J Pt In : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V]
  [Arith.FinT Vn] [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key] {S : Frm.Oil K Key Pk Sa Vn U V J}
  (h : S.Ok) {col : Key → V → J → U} (hc : S.Inv col) {δ : Rat} {A' C' : Type} (r : Nat) (P : Frm.Pol Pt)
  (Q : List Pt → Prop) (n : Nat) {uY : List (J → K)} (hY : uY ≠ [])
  {R :
    Comp.Res (Frm.BH Pt (Frm.Lab Nat In) (Frm.Key.MX Sa (J → V) V Key) (Sa × V)) (Frm.BB (Pk ⊕ List Pt) (Sa × V)) A' C'}
  {σ :
    Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Nat In) (Frm.Key.MX Sa (J → V) V Key) (Sa × V) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) (Frm.Key.MX Sa (J → V) V Key) (Sa × V) ⊕ (Pk ⊕ List Pt) ⊕ Bool)}
  (hR :
    Comp.Realizes δ R σ
      ((Frm.box (Frm.Key.linBox K P.cor Q)).on
        (Frm.Std.stdSrc (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr n)))
  (T :
    Skel.Prog (Frm.SH Pt In (In × Sa) ⊕ Pt × Frm.Act Nat In ⊕ A' ⊕ In × Sa)
      (Frm.SB (Pk ⊕ List Pt) (J → K) ⊕ Unit ⊕ C' ⊕ (J → K)) (Pt × In × Sa × V)) :
  Frm.forge P true S.vf (Frm.scheme ((S.mayo col).prog K) P uY R) T ≤
    Frm.cma (S.capped Pt In r) S.vf uY
        (Frm.Ev.toCma
          (((((σ.left (In × Sa) (J → K)).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun ((S.mayo col).prog K) P (Frm.Key.linBox K P.cor Q) (Frm.Std.SA Pt)
                      ((Pk ⊕ List Pt) ⊕ Bool))).comp
                (Frm.Std.simStd ((S.mayo col).prog K) P Sum.inr some n (Frm.Key.Mayo.sim K))).absorb
            T)) +
      (δ + ↑n * S.gen.E fun k => S.fails k ^ r)
-/
#guard_msgs in #check Frm.Oil.capped_cma
/-- info: 'Frm.Oil.capped_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.capped_cma

-- For oil and vinegar with v vinegar variables, o oil variables and m equations over a field with q elements, and a uniform key
-- (O, P1, P2), the mean over keys of Pr[vinegar not of full rank]ʳ is at most (q^(m−o)/(q−1))ˢ + q^(s−v) for every s ≤ r.
/--
info: Frm.Oil.uov_uniform {K : Type} [Lean.Grind.Field K] [Arith.FinT K] {v : Nat} {Sa : Type} [Frm.Mod K Sa] {o m : Nat}
  (salt : Skel.Dist Sa) {r s : Nat} (h : s ≤ r) :
  have S := Frm.Oil.uov (Unif.unifT (Frm.Oil.UKey K v o m)) salt;
  have q := ↑(Arith.card K);
  (S.gen.E fun k => S.fails k ^ r) ≤ (q ^ m / q ^ o / (q - 1)) ^ s + q ^ s / q ^ v
-/
#guard_msgs in #check Frm.Oil.uov_uniform
/-- info: 'Frm.Oil.uov_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.uov_uniform

/-! ## Selection (Section 4) -/

-- If a resource realizes with error δ the ideal execution of the LMS-type program on the presignature source with n records,
-- over a nonempty hash range, a forger's winning probability (party's key returned, input not accepted, signature valid) is at
-- most δ plus the stateful EUF-CMA success of an explicit adversary built from the forger and the simulators. The verifier is
-- arbitrary and the same in both games.
/--
info: Frm.Pre.Lms.bound {h p w : Nat} {V In HX HY Pt : Type} (L : Frm.Pre.Lms h p w V In HX HY)
  (ver : Frm.Pre.Lms.Ver h p V In HX HY) {A C : Type} {δ : Rat} (P : Frm.Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ [])
  {R : Comp.Res (Frm.SH Pt In HX) (Frm.SB (Frm.Pre.SPb Pt V V) HY) A C}
  {σ :
    Comp.Simu A C (Frm.EA Pt In Nat ⊕ Frm.Std.SA Pt ⊕ HX)
      (Frm.EC Pt (Frm.Pre.SPb Pt V V) In (Frm.Pre.Pl h p w → V) ⊕ Frm.Pre.SC (Frm.Pre.SPb Pt V V) V ⊕ HY)}
  (e : Comp.Realizes δ R σ (Frm.ideal (L.sel.prg Pt) P (fun x => L.v0) uY (L.sel.src Pt n)))
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ A) (Frm.SB (Frm.Pre.SPb Pt V V) HY ⊕ C) (Pt × In × Frm.Pre.LSig h p V)) :
  Frm.forge P true (Frm.Pre.Lms.vf ver) R T ≤
    L.euf ver uY
        (L.toEuf (Frm.Pre.toPre ((σ.comp (Frm.Pre.simPre (L.sel.prg Pt) P Frm.Pre.mkS n Frm.Pre.selSim)).absorb T))) +
      δ
-/
#guard_msgs in #check Frm.Pre.Lms.bound
/-- info: 'Frm.Pre.Lms.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.Lms.bound

-- For an LMS-type scheme with Winternitz chains under a Merkle tree and arbitrary hash functions, success in the game with
-- presignatures is at most an explicit adversary's success in stateful EUF-CMA, where each leaf j < 2^h signs once with a fresh
-- randomiser in an order the adversary chooses. The verifier is arbitrary and the same in both games. There is no additive loss
-- and no hardness claim.
/--
info: Frm.Pre.Lms.pre_le_euf {h p w : Nat} {V In HX HY Pt : Type} (L : Frm.Pre.Lms h p w V In HX HY)
  (ver : Frm.Pre.Lms.Ver h p V In HX HY) (uY : List HY)
  (B :
    Frm.Pre.SPb Pt V V →
      Skel.Prog (Frm.Pre.GQ In HX) (Frm.Pre.GA V (Frm.Pre.Lms.Out h p w V) HY) (In × Frm.Pre.LSig h p V)) :
  Frm.Pre.preEuf (L.sel.two Pt) (Frm.Pre.Lms.vf ver) uY B ≤ L.euf ver uY (L.toEuf B)
-/
#guard_msgs in #check Frm.Pre.Lms.pre_le_euf
/-- info: 'Frm.Pre.Lms.pre_le_euf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.Lms.pre_le_euf

-- For a selection scheme and each key k in the support of Gen, Exec(Prg, Src) realizes with error 0 the oracle F_alg with
-- presignatures, where the standard source has n records and the key is fixed to k. F_alg outputs just the two opened values,
-- and the simulator does not depend on k.
/--
info: Frm.Pre.sel_realizes_key {Pt Pk Pp In I V Ch HX HY : Type} (S : Frm.Pre.Sel Pk Pp In I V Ch HX HY) (P : Frm.Pol Pt)
  (n : Nat) {uY : List HY} (hY : uY ≠ []) {k : I → V} (hk : S.gen.Supp k) :
  Comp.Realizes 0 (Frm.ideal (S.prg Pt) P (fun x => S.v0) uY (Frm.Pre.preSrc ((S.two Pt).at k) Frm.Pre.mkS n))
    (Frm.Pre.simPre (S.prg Pt) P Frm.Pre.mkS n Frm.Pre.selSim) (Frm.Pre.preRes ((S.two Pt).at k) P uY)
-/
#guard_msgs in #check Frm.Pre.sel_realizes_key
/-- info: 'Frm.Pre.sel_realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.sel_realizes_key

-- For every corrupt set and allowed sets, number n of presignature records, and LMS key k in the support of key generation,
-- Exec(Prg, Src) for the LMS program on the standard source fixed at k realizes with error 0 the LMS oracle with presignatures,
-- form (b), at k. The simulator returns each signature as the session's opened values.
/--
info: Frm.Pre.Lms.realizes_key {Pt In V HX HY : Type} {h w p : Nat} (L : Frm.Pre.Lms h p w V In HX HY) (P : Frm.Pol Pt)
  (n : Nat) {uY : List HY} (hY : uY ≠ []) {k : Frm.Pre.Pl h p w → V} (hk : L.sel.gen.Supp k) :
  Comp.Realizes 0 (Frm.ideal (L.sel.prg Pt) P (fun x => L.v0) uY (Frm.Pre.preSrc ((L.sel.two Pt).at k) Frm.Pre.mkS n))
    (Frm.Pre.simPre (L.sel.prg Pt) P Frm.Pre.mkS n Frm.Pre.selSim) (Frm.Pre.preRes ((L.sel.two Pt).at k) P uY)
-/
#guard_msgs in #check Frm.Pre.Lms.realizes_key
/-- info: 'Frm.Pre.Lms.realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.Lms.realizes_key

-- Take LMS parameters with u+v hash chains of length w whose digit map is the Winternitz encoding (u message digits a(y), then
-- v base-(w+1) checksum digits), and assume u·w < (w+1)^v. Then every chain position revealed by a signature on digest y₁ is at
-- most the position needed for digest y exactly when a(y₁) = a(y).
/--
info: Frm.Pre.Lms.cover_one {In V HX HY : Type} {h u v w : Nat} (L : Frm.Pre.Lms h (u + v) w V In HX HY)
  (hv : u * w < (w + 1) ^ v) {a : HY → Fin u → Fin (w + 1)} (e : ∀ (y : HY), L.dig y = Frm.Pre.winternitz v (a y))
  (y₁ y : HY) : L.Covers y₁ y₁ y ↔ a y₁ = a y
-/
#guard_msgs in #check Frm.Pre.Lms.cover_one
/-- info: 'Frm.Pre.Lms.cover_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.Lms.cover_one

/-! ## Public presignatures and re-randomized commitments (Section 4) -/

-- With two nonces (d, e) whose images R₁ = φ(d) and R₂ = φ(e) are revealed when their record is drawn, the ideal execution of
-- the one-map program realizes with error 0 the oracle with presignatures returning d + ρe + c·x, where ρ comes from H(enc₂(y,
-- R₁, R₂, m)) and c from H(enc(y, R₁ + ρR₂, m)).
/--
info: Frm.Sig.pair_realizes {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (enc₂ : Y → Y → Y → In → HX) (P : Frm.Pol Pt) (n : Nat) {uY : List HY}
  (hY : uY ≠ []) :
  Comp.Realizes 0
    (Frm.ideal (Frm.Sig.pair S enc₂) P (0, 0) uY (Frm.Pre.preSrc (S.two enc₂) (fun W r => Sum.inr (W, r)) n))
    (Frm.Pre.simPre (Frm.Sig.pair S enc₂) P (fun W r => Sum.inr (W, r)) n (Frm.Sig.simOne id))
    (Frm.Pre.preRes (S.two enc₂) P uY)
-/
#guard_msgs in #check Frm.Sig.pair_realizes
/-- info: 'Frm.Sig.pair_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.pair_realizes

-- For the seeded program, opening hidden nonce d and then k + d + c·x with φ(k) public, the protocol over any resource
-- realizing F_open with error δ allows forgery with probability at most ko + a(q+1+a)pr + δ. Here ko is an explicit key-only
-- reduction's forgery probability, q bounds H calls plus activations, a bounds activations, pr ≥ Pr[φ(d)=r], enc is injective,
-- uniform nonces are shift-invariant, and openings read only named records.
/--
info: Frm.Sig.seeded_engine {K X Y In HX HY Pt A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X (Y × X)) (hc : B.cor = P.cor) (hB : B.Reads)
  (h0 : B.x0 = 0) (n : Nat) {uY : List HY} (hY : uY ≠ []) {δ : Rat}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat In) X (Y × X)) (Frm.BB (Frm.Sig.Pub Pt Y) (Y × X)) A C} {pr : Rat}
  (F : S.Fit pr)
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Sig.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat In) X (Y × X) ⊕ Option Y)}
  (h : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Sig.src S Frm.Sig.even n)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ A ⊕ HX) (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Unit ⊕ C ⊕ HY)
      (Pt × In × Y × X))
  {q a : Nat} (bH : Skel.Prog.Budget Frm.Sig.tH T q) (bA : Skel.Prog.Budget Frm.Sig.tA T a) :
  Frm.forge P true S.vf (Frm.scheme (Frm.Sig.seeded S) P uY R) T ≤
    Frm.Sig.ko S uY
          (Frm.Sig.toKo S P uY n
            ((((σ.left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                  (Frm.simRun (Frm.Sig.seeded S) P B (Frm.Sig.SA Pt) (Option Y))).absorb
              T)) +
        ↑(a * (q + 1 + a)) * pr +
      δ
-/
#guard_msgs in #check Frm.Sig.seeded_engine
/-- info: 'Frm.Sig.seeded_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.seeded_engine

-- For a Schnorr-type signer over linear φ, with adversarial offset d hashed into the commitment φk+d, signing only inputs
-- accepted by all honest members of an allowed set, with at most qH hash and qS signing calls, forgery probability is at most
-- an explicit reduction's key-only forgery plus qS(qH+qS)p. Nonces are nonempty, shift-invariant and uniform, encoding is
-- injective, and Pr[φ(u)=r] ≤ p.
/--
info: Frm.Con.offs_ko {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  {S : Frm.Sig.Sigma K X Y In HX HY} (uY : List HY) {p : Rat} (F : S.Fit p) (P : Frm.Pol Pt) {qH qS : Nat}
  (T : Skel.Prog (Frm.Con.OQ Pt In Y HX) (Frm.Con.OB Pt In X Y HY) (Pt × In × Y × X))
  (h1 : Skel.Prog.Budget Frm.Con.oH T qH) (h2 : Skel.Prog.Budget Frm.Con.oS T qS) :
  Frm.forge P true S.vf (Frm.Con.offs S P uY) T ≤ Frm.Sig.ko S uY (Frm.Con.toKoO S uY T) + ↑(qS * (qH + qS)) * p
-/
#guard_msgs in #check Frm.Con.offs_ko
/-- info: 'Frm.Con.offs_ko' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.offs_ko

-- In the ideal execution where a one-time session has public R = φ(k), opens a hidden uniform δ, then z = k + δ + c·x with c =
-- H(y, R + φδ, m), forgery on an unaccepted input with qH hash queries and qS openings is at most an explicit key-only forger's
-- success plus qS(qH+1+qS)·pr, for shift-invariant uniform nonces, each φ-image of probability at most pr, and hash input
-- determining (R, m).
/--
info: Frm.Sig.seeded_ko {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  {S : Frm.Sig.Sigma K X Y In HX HY} {P : Frm.Pol Pt} {uY : List HY} {n : Nat} {pr : Rat} (F : S.Fit pr) (hY : uY ≠ [])
  (T : Skel.Prog (Frm.Sig.Qy Pt In HX) (Frm.Sig.An Pt X Y In HY) (Pt × In × Y × X)) {qH qS : Nat}
  (bH : Skel.Prog.Budget Frm.Sig.cH T qH) (bS : Skel.Prog.Budget Frm.Sig.cS T qS) :
  Frm.forge P true S.vf (Frm.Sig.idl S (Frm.Sig.seeded S) P uY Frm.Sig.even n) T ≤
    Frm.Sig.ko S uY (Frm.Sig.toKo S P uY n T) + ↑(qS * (qH + 1 + qS)) * pr
-/
#guard_msgs in #check Frm.Sig.seeded_ko
/-- info: 'Frm.Sig.seeded_ko' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.seeded_ko

-- Assume nonces are uniform on a finite module X, listed once each, and the hash input determines (R, m). Then the condition of
-- the re-randomized Schnorr-type bound holds with p = 1/|im φ|: uniform nonces are shift-invariant, and φ(δ) hits each point of
-- Y with probability at most 1/|im φ|.
/--
info: Frm.Sig.fit_image {K X Y In HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (hn : S.uX.Nodup) (hu : ∀ (x : X), x ∈ S.uX) {im : List Y} (hi : im.Nodup)
  (hm : ∀ (r : Y), r ∈ im ↔ ∃ d, S.φ d = r)
  (he : ∀ (y r r' : Y) (m m' : In), S.enc y r m = S.enc y r' m' → r = r' ∧ m = m') : S.Fit (↑im.length)⁻¹
-/
#guard_msgs in #check Frm.Sig.fit_image
/-- info: 'Frm.Sig.fit_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.fit_image

-- For Schnorr over a finite field K with |K| ≥ 2^(194+b), g ≠ 0 and enc injective in (R, m), an adversary making at most 2^128
-- calls of H and at most 2^65 Open calls forges against the seeded ideal execution on an unaccepted input with probability at
-- most the key-only forging probability of the explicit reduction toKo plus 2^−b.
/--
info: Frm.Sig.schnorr_seeded {K G In HX HY Pt : Type} [Lean.Grind.Field K] [Frm.Mod K G] (gen : Skel.Dist K) {u : List K}
  (hu : Frm.Inv.All u) (chal : HY → K) {g : G} (hg : g ≠ 0) {enc : G → G → In → HX}
  (he : ∀ (y r r' : G) (m m' : In), enc y r m = enc y r' m' → r = r' ∧ m = m') (P : Frm.Pol Pt) {uY : List HY} (n : Nat)
  {b : Nat} (hN : 2 ^ (194 + b) ≤ u.length) (hY : uY ≠ [])
  (T : Skel.Prog (Frm.Sig.Qy Pt In HX) (Frm.SB (Frm.Sig.Pub Pt G) HY ⊕ Frm.Sig.IC Pt K G In HY) (Pt × In × G × K))
  (bH : Skel.Prog.Budget Frm.Sig.cH T (2 ^ 128)) (bS : Skel.Prog.Budget Frm.Sig.cS T (2 ^ 65)) :
  Frm.forge P true (Frm.Sig.schnorr gen u chal g enc).vf
      (Frm.Sig.idl (Frm.Sig.schnorr gen u chal g enc) (Frm.Sig.seeded (Frm.Sig.schnorr gen u chal g enc)) P uY
        Frm.Sig.even n)
      T ≤
    Frm.Sig.ko (Frm.Sig.schnorr gen u chal g enc) uY (Frm.Sig.toKo (Frm.Sig.schnorr gen u chal g enc) P uY n T) +
      (↑(2 ^ b))⁻¹
-/
#guard_msgs in #check Frm.Sig.schnorr_seeded
/-- info: 'Frm.Sig.schnorr_seeded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.schnorr_seeded

-- For Schnorr over a finite field K with |K| ≥ 2^(194+b), g ≠ 0 and enc injective in (R, m), consider the signer whose calls
-- sign(m, d) on an accepted m return (kg, k + c·x), c hashed at R + d for an adversary's offset d, and stop otherwise. With at
-- most 2^128 H calls and 2^65 sign calls, forgery on an unaccepted input is at most the key-only forging probability of the
-- explicit reduction toKoO plus 2^−b.
/--
info: Frm.Sig.schnorr_offset {K G In HX HY Pt : Type} [Lean.Grind.Field K] [Frm.Mod K G] (gen : Skel.Dist K) {u : List K}
  (hu : Frm.Inv.All u) (chal : HY → K) {g : G} (hg : g ≠ 0) {enc : G → G → In → HX}
  (he : ∀ (y r r' : G) (m m' : In), enc y r m = enc y r' m' → r = r' ∧ m = m') (P : Frm.Pol Pt) {uY : List HY} {b : Nat}
  (hN : 2 ^ (194 + b) ≤ u.length)
  (T : Skel.Prog (Frm.Con.OQ Pt In G HX) (Frm.SB (Frm.Sig.Pub Pt G) HY ⊕ Frm.Con.OC Pt In K G HY) (Pt × In × G × K))
  (bH : Skel.Prog.Budget Frm.Con.oH T (2 ^ 128)) (bS : Skel.Prog.Budget Frm.Con.oS T (2 ^ 65)) :
  Frm.forge P true (Frm.Sig.schnorr gen u chal g enc).vf (Frm.Con.offs (Frm.Sig.schnorr gen u chal g enc) P uY) T ≤
    Frm.Sig.ko (Frm.Sig.schnorr gen u chal g enc) uY (Frm.Con.toKoO (Frm.Sig.schnorr gen u chal g enc) uY T) +
      (↑(2 ^ b))⁻¹
-/
#guard_msgs in #check Frm.Sig.schnorr_offset
/-- info: 'Frm.Sig.schnorr_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.schnorr_offset

-- For each key x, corrupt and allowed sets, nonce-record cap n and nonempty hash range, the ideal execution of one-nonce
-- Schnorr realizes with error 0 the presignature game at x, via a simulator outputting (0, z). For each x′, two-nonce z = d +
-- ρe + cx realizes with error 0 the game at (x, x′), via a simulator outputting z.
/--
info: Frm.Sig.early_key {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) (x : X)
  (enc₂ : Y → Y → Y → In → HX) :
  Comp.Realizes 0
      (Frm.ideal (Frm.Sig.early S) P 0 uY (Frm.Pre.preSrc (S.shown.at x) (fun W r => Frm.Sig.Pub.slot W (some r)) n))
      (Frm.Pre.simPre (Frm.Sig.early S) P (fun W r => Frm.Sig.Pub.slot W (some r)) n (Frm.Sig.simOne fun z => (0, z)))
      (Frm.Pre.preRes (S.shown.at x) P uY) ∧
    ∀ (x' : X),
      Comp.Realizes 0
        (Frm.ideal (Frm.Sig.pair S enc₂) P (0, 0) uY
          (Frm.Pre.preSrc ((S.two enc₂).at (x, x')) (fun W r => Sum.inr (W, r)) n))
        (Frm.Pre.simPre (Frm.Sig.pair S enc₂) P (fun W r => Sum.inr (W, r)) n (Frm.Sig.simOne id))
        (Frm.Pre.preRes ((S.two enc₂).at (x, x')) P uY)
-/
#guard_msgs in #check Frm.Sig.early_key
/-- info: 'Frm.Sig.early_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.early_key

/-! ## Dealings that split (Section 5) -/

-- A linear dealing splits. The secret x ← gen is shared as Σ_j M_{ij}c_j + ν_i x with public value pub(x) and independent coins
-- c_j uniform on a translation-invariant list, indexed without repetition. If μ = ν + M·b for some b and μ_i x = 0 for corrupt i
-- and all x, the dealing equals drawing a = M·c independently of x and giving a_i + μ_i x; corrupt shares are a_i.
/--
info: Frm.Con.linear_splits {Pt Pb X K J : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] (cor : Pt → Bool) (gen : Skel.Dist X)
  (pub : X → Pb) {uX : List X} (M : Pt → J → K) {js : List J} (ν μ : Pt → K)
  (hs : ∀ (t : X) (G : X → Rat), ((Skel.Dist.unif uX).E fun z => G (z + t)) = (Skel.Dist.unif uX).E G) (hn : js.Nodup)
  (b : J → K) (hb : ∀ (i : Pt), μ i = ν i + Frm.Lss.ksum js fun j => M i j * b j)
  (h0 : ∀ (i : Pt), cor i = true → ∀ (x : X), Frm.Mod.smul (μ i) x = 0) :
  Frm.Con.Splits cor (Frm.Con.linDeal gen pub uX M js ν) (Frm.Con.linSplit gen pub μ)
    (Skel.Dist.map (Frm.Con.row M js) (Frm.Con.coinsJ K uX js)) fun a j => a j
-/
#guard_msgs in #check Frm.Con.linear_splits
/-- info: 'Frm.Con.linear_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.linear_splits

-- A piecewise dealing splits. Independent pieces p_j ← d, for j in a repetition-free list, with public value pub(p), give each
-- party its pieces. If some listed piece j₀ is held by no corrupt party, the dealing equals drawing the other pieces and then,
-- independently, x ← d as piece j₀. Corrupt shares then do not depend on x.
/--
info: Frm.Con.pieces_split {Pt Pb X J : Type} (cor : Pt → Bool) (d : Skel.Dist X) (x0 : X) {js : List J} (hn : js.Nodup)
  (pub : (J → X) → Pb) (has : Pt → J → Bool) {j0 : J} (hj : j0 ∈ js)
  (h0 : ∀ (i : Pt), cor i = true → has i j0 = false) :
  Frm.Con.Splits cor (Frm.Con.pieceDeal d x0 js pub has) (Frm.Con.pieceSplit d x0 pub has j0)
    (Skel.prodF (Skel.setAt (fun x => d) j0 (Skel.Dist.pure x0)) (fun x => x0) js) fun a i j =>
    if has i j = true then a j else x0
-/
#guard_msgs in #check Frm.Con.pieces_split
/-- info: 'Frm.Con.pieces_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.pieces_split

-- Suppose a dealing's joint law of public value and shares splits: it equals drawing a, then x, and outputting pub(a,x) with
-- shares sh(a,x), where corrupt shares depend on a alone. Then for any map f, including the identity, adding every party's
-- image f(shareᵢ) to the public value still splits, with the same draws and shares. This is bookkeeping and claims no secrecy.
/--
info: Frm.Con.Splits.images {Pt A X Pb S Im : Type} {cor : Pt → Bool} {D : Skel.Dist (Pb × (Pt → S))}
  {Y : Frm.Con.Split Pt A X Pb S} {DA : Skel.Dist A} {vis : A → Pt → S} (h : Frm.Con.Splits cor D Y DA vis)
  (f : S → Im) :
  Frm.Con.Splits cor (Skel.Dist.map (fun k => ((k.fst, fun i => f (k.snd i)), k.snd)) D)
    { gen := Y.gen, pub := fun a x => (Y.pub a x, fun i => f (Y.sh a x i)), sh := Y.sh } DA vis
-/
#guard_msgs in #check Frm.Con.Splits.images
/-- info: 'Frm.Con.Splits.images' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.Splits.images

-- Over a commutative ring, Shamir dealing of key x with |C| uniform coefficients at powers pt(i)^{j+1} equals in law a mask
-- a(i) plus ℓ(pt i)·x, where ℓ of a point is ∏_{c∈C}(1+γ_c times that point), and corrupt shares equal a(j) alone. This
-- requires every corrupt party to be in C, (1+γ_c·pt(c))·x=0 for c in C and all x, and a shift-invariant uniform coin
-- list.
/--
info: Frm.Con.shamir_splits {Pt Pb X K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] (cor : Pt → Bool) (gen : Skel.Dist X)
  (pub : X → Pb) {uX : List X}
  (hs : ∀ (t : X) (G : X → Rat), ((Skel.Dist.unif uX).E fun z => G (z + t)) = (Skel.Dist.unif uX).E G) (pt γ : Pt → K)
  (C : List Pt) (hC : ∀ (i : Pt), cor i = true → i ∈ C)
  (hγ : ∀ (c : Pt), c ∈ C → ∀ (x : X), Frm.Mod.smul (1 + γ c * pt c) x = 0) :
  Frm.Con.Splits cor (Frm.Con.linDeal gen pub uX (fun i j => pt i ^ (j + 1)) (List.range C.length) fun x => 1)
    (Frm.Con.linSplit gen pub fun i => Frm.Con.ell γ C (pt i))
    (Skel.Dist.map (Frm.Con.row (fun i j => pt i ^ (j + 1)) (List.range C.length))
      (Frm.Con.coinsJ K uX (List.range C.length)))
    fun a j => a j
-/
#guard_msgs in #check Frm.Con.shamir_splits
/-- info: 'Frm.Con.shamir_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.shamir_splits

/-! ## Reduction to one machine (Section 5) -/

-- The central machine, in which the adversary names a and the machine draws x, realizes with error 0 the same machine in which
-- the parties of a set Z are also counted as corrupt, provided every share of a party in Z is a function of a alone.
/--
info: Frm.Con.drop_known {Pt In N Im Rep Msg S Pb HX HY A X : Type} (L : Frm.Con.LPrg Pt In N Im Rep Msg S Pb HX HY)
  (uY : List HY) (P : Frm.Pol Pt) (Y : Frm.Con.Split Pt A X Pb S) (Z : Pt → Bool) {vis : A → Pt → S}
  (hv : ∀ (a : A) (x : X) (j : Pt), Z j = true → Y.sh a x j = vis a j) :
  Comp.Realizes 0 (Frm.Con.execC L P Y uY) (Frm.Con.simD L P Z vis) (Frm.Con.execC L (Frm.Con.more P Z) Y uY)
-/
#guard_msgs in #check Frm.Con.drop_known
/-- info: 'Frm.Con.drop_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.drop_known

-- Let π be any protocol and Q any resource beside the dealer. If D splits as a ← DA′, x ← gen with corrupt shares depending on
-- a alone, then π over (dealer of law D ∥ Q) realizes with error 0 π over (a resource where the adversary names a, which draws
-- x ← gen and gives each given party the public key and its share ∥ Q).
/--
info: Frm.Con.on_split {Pt A X Pb Sh : Type} {cor : Pt → Bool} {D : Skel.Dist (Pb × (Pt → Sh))}
  {Y : Frm.Con.Split Pt A X Pb Sh} {DA' : Skel.Dist A} {vis : A → Pt → Sh} (hs : Frm.Con.Splits cor D Y DA' vis)
  {H B N E H₂ B₂ A₂ C₂ : Type} (π : Comp.Proto H B N E (Pt ⊕ H₂) (Option (Pb × Sh) ⊕ B₂)) (Q : Comp.Res H₂ B₂ A₂ C₂) :
  Comp.Realizes 0 (π.on ((Frm.Con.dealer D cor).par Q)) (((Frm.Con.simDeal cor DA' vis).left A₂ C₂).right N E)
    (π.on ((Frm.Con.named Y).par Q))
-/
#guard_msgs in #check Frm.Con.on_split
/-- info: 'Frm.Con.on_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.on_split

-- For every local program, parties on a dealer with shares a_i + μ_i x and pk = φ(x), where φ is linear, the masks a are drawn
-- independently of x, and corrupt shares equal their mask, realize with error 0 the central machine that holds x and runs the
-- program. This holds even if the adversary also sees φ(share_i) for every party.
/--
info: Frm.Con.keys_realizes {K X Y In HX HY Pt N Im Rep Msg : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (L : Frm.Con.LPrg Pt In N Im Rep Msg X Y HX HY) (P : Frm.Pol Pt) (μ : Pt → K)
  {D : Skel.Dist (Y × (Pt → X))} {DA' : Skel.Dist (Pt → X)} (uY : List HY)
  (hs : Frm.Con.Splits P.cor D (Frm.Con.linSplit S.gen S.φ μ) DA' fun a j => a j) :
  Comp.Realizes 0 (Frm.Con.realKeys S L P D uY) (Frm.Con.simKeys S P μ DA')
    (Frm.Con.execC L P (Frm.Con.linSplit S.gen S.φ μ) uY)
-/
#guard_msgs in #check Frm.Con.keys_realizes
/-- info: 'Frm.Con.keys_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.keys_realizes

-- Fix a secret x, and draw the known part a from a given law. If corrupt parties' shares depend on a only, parties on the
-- dealing of a with x, over tags and H, realize with error 0 the machine that holds (a, x) and runs the honest parties' steps.
-- The simulator draws a itself and does not depend on x.
/--
info: Frm.Con.con_realizes_key {Pt In N Im Rep Msg S Pb HX HY A X : Type} (L : Frm.Con.LPrg Pt In N Im Rep Msg S Pb HX HY)
  (P : Frm.Pol Pt) (uY : List HY) (Y : Frm.Con.Split Pt A X Pb S) (DA' : Skel.Dist A) {vis : A → Pt → S}
  (hv : ∀ (a : A) (x : X) (j : Pt), P.cor j = true → Y.sh a x j = vis a j) (x : X) :
  Comp.Realizes 0 (Frm.Con.real L P (Skel.Dist.map (fun a => (Y.pub a x, Y.sh a x)) DA') uY)
    (Frm.Con.simC P.cor DA' vis) (Frm.Con.execC L P (Y.at x) uY)
-/
#guard_msgs in #check Frm.Con.con_realizes_key
/-- info: 'Frm.Con.con_realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.con_realizes_key

-- Fix a secret x. If corrupt parties' shares depend on a only, parties on the dealing of a with x realize with error 0 the machine
-- that draws a from its law, shows it to the adversary and accepts no named value. The simulator reads a from the machine and
-- depends neither on x nor on the law of a.
/--
info: Frm.Con.drawn_realizes_key {Pt In N Im Rep Msg S Pb HX HY A X : Type} (L : Frm.Con.LPrg Pt In N Im Rep Msg S Pb HX HY)
  (P : Frm.Pol Pt) (Y : Frm.Con.Split Pt A X Pb S) (DA' : Skel.Dist A) {vis : A → Pt → S} (uY : List HY)
  (hv : ∀ (a : A) (x : X) (j : Pt), P.cor j = true → Y.sh a x j = vis a j) (x : X) :
  Comp.Realizes 0 (Frm.Con.real L P (Skel.Dist.map (fun a => (Y.pub a x, Y.sh a x)) DA') uY) (Frm.Con.simE P.cor vis)
    (Frm.Con.execD L P (Y.at x) DA' uY)
-/
#guard_msgs in #check Frm.Con.drawn_realizes_key
/-- info: 'Frm.Con.drawn_realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.drawn_realizes_key

-- The machine that draws and shows the known part a realizes with error 0 the same machine in which the parties of a set Z are
-- also counted as corrupt, provided every share of a party in Z is a function of a alone.
/--
info: Frm.Con.drawn_drop {Pt In N Im Rep Msg S Pb HX HY A X : Type} (L : Frm.Con.LPrg Pt In N Im Rep Msg S Pb HX HY)
  (P : Frm.Pol Pt) (Y : Frm.Con.Split Pt A X Pb S) (DA' : Skel.Dist A) (Z : Pt → Bool) {vis : A → Pt → S} (uY : List HY)
  (hv : ∀ (a : A) (x : X) (j : Pt), Z j = true → Y.sh a x j = vis a j) :
  Comp.Realizes 0 (Frm.Con.execD L P Y DA' uY) (Frm.Con.simF L P Z vis) (Frm.Con.execD L (Frm.Con.more P Z) Y DA' uY)
-/
#guard_msgs in #check Frm.Con.drawn_drop
/-- info: 'Frm.Con.drawn_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.drawn_drop

-- Suppose a dealing splits: it equals in law drawing a known part a and then a secret x, with corrupt parties' shares depending
-- on a only. Then its dealer realizes, with error 0, the dealer in which the adversary names a and x is drawn from its law. The
-- simulator draws a itself and answers corrupt shares from a.
/--
info: Frm.Con.dealer_splits {Pt A X Pb Sh : Type} {cor : Pt → Bool} {D : Skel.Dist (Pb × (Pt → Sh))}
  {Y : Frm.Con.Split Pt A X Pb Sh} {DA' : Skel.Dist A} {vis : A → Pt → Sh} (hs : Frm.Con.Splits cor D Y DA' vis) :
  Comp.Realizes 0 (Frm.Con.dealer D cor) (Frm.Con.simDeal cor DA' vis) (Frm.Con.named Y)
-/
#guard_msgs in #check Frm.Con.dealer_splits
/-- info: 'Frm.Con.dealer_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.dealer_splits

-- If a real system realizes an ideal one with error 0, forgery against the real system is at most forgery against the ideal one
-- by the adversary run with the simulator. Under the one-honest-approval rule, only the ideal side also counts the parties of Z
-- as corrupt; under the all-honest-members rule, both sides do.
/--
info: Frm.Con.forge_dropped {Pt In Pb HX HY A : Type} (P : Frm.Pol Pt) {Out A' C' C : Type} (Z : Pt → Bool)
  {R : Comp.Res (Frm.SH Pt In HX) (Frm.SB Pb HY) A' C'} {I : Comp.Res (Frm.SH Pt In HX) (Frm.SB Pb HY) A C}
  {σ : Comp.Simu A' C' A C} (h : Comp.Realizes 0 R σ I) (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ A') (Frm.SB Pb HY ⊕ C') (Pt × In × Out)) :
  Frm.forge P false vf R T ≤ Frm.forge (Frm.Con.more P Z) false vf I (σ.absorb T) ∧
    Frm.forge (Frm.Con.more P Z) true vf R T ≤ Frm.forge (Frm.Con.more P Z) true vf I (σ.absorb T)
-/
#guard_msgs in #check Frm.Con.forge_dropped
/-- info: 'Frm.Con.forge_dropped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.forge_dropped

/-! ## Binding factors (Section 5) -/

-- For a fixed key x, two-nonce signing realizes the machine with error 0. The dealer gives shares x + Σ_{j<|C|} (coefficient
-- j)·pt_i^{j+1} with uniform coefficients and reveals every φ(share_i). The machine holds x with shares a_i + μ_i x, μ_i =
-- Π_{c∈C}(1+γ_c pt_i), and counts Z as corrupt. Assumed: shift-invariant uniform sampling; C contains every corrupt party and
-- every party of Z; (1+γ_c pt_c)·x = 0 for c in C and all x.
/--
info: Frm.Con.twoNonce_keys_key {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) (uY : List HY) (bind : Y → List Pt → In → (Pt → Y × Y) → Pt → HX)
  (lam : List Pt → Pt → K) (Z : Pt → Bool)
  (hs : ∀ (t : X) (G : X → Rat), ((Skel.Dist.unif S.uX).E fun z => G (z + t)) = (Skel.Dist.unif S.uX).E G)
  (pt γ : Pt → K) (C : List Pt) (hC : ∀ (i : Pt), (Frm.Con.more P Z).cor i = true → i ∈ C)
  (hγ : ∀ (c : Pt), c ∈ C → ∀ (x : X), Frm.Mod.smul (1 + γ c * pt c) x = 0) (x : X) :
  Comp.Realizes 0
    (Frm.Con.realKeys S (Frm.Con.twoNonce S bind lam) P
      (Frm.Con.linDeal (Skel.Dist.pure x) S.φ S.uX (fun i j => pt i ^ (j + 1)) (List.range C.length) fun x => 1) uY)
    (Frm.Con.simTwo S P bind lam Z pt γ C)
    (Frm.Con.execC (Frm.Con.twoNonce S bind lam) (Frm.Con.more P Z)
      (Frm.Con.linSplit (Skel.Dist.pure x) S.φ fun i => Frm.Con.ell γ C (pt i)) uY)
-/
#guard_msgs in #check Frm.Con.twoNonce_keys_key
/-- info: 'Frm.Con.twoNonce_keys_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.twoNonce_keys_key

-- For two-nonce threshold Schnorr with any weights, shares x+Σ_{j<|C|} pt_i^{j+1}c_j and public verification keys, forging an
-- input no honest party of an allowed set approved is no likelier than forging, via a fixed simulator, against the central
-- execution with shares a_i+μ_i x and Z also corrupt. Assumes shift-invariant nonce draws, corrupt and Z parties in C,
-- (1+γ_c·pt_c)·x=0 there for all x.
/--
info: Frm.Con.twoNonce_forge {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) (uY : List HY) (bind : Y → List Pt → In → (Pt → Y × Y) → Pt → HX)
  (lam : List Pt → Pt → K) (Z : Pt → Bool)
  (hs : ∀ (t : X) (G : X → Rat), ((Skel.Dist.unif S.uX).E fun z => G (z + t)) = (Skel.Dist.unif S.uX).E G)
  (pt γ : Pt → K) (C : List Pt) (hC : ∀ (i : Pt), (Frm.Con.more P Z).cor i = true → i ∈ C)
  (hγ : ∀ (c : Pt), c ∈ C → ∀ (x : X), Frm.Mod.smul (1 + γ c * pt c) x = 0)
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Frm.Con.LAsk Pt In (Pt → Y × Y) HX ⊕ Pt)
      (Frm.SB Y HY ⊕ Frm.Con.LAns Pt In (Y × Y) X (Pt → Y × Y) X Y HY ⊕ Option Y) (Pt × In × Y × X)) :
  Frm.forge P false (fun y => S.vf (Frm.Sig.Pub.key y))
      (Frm.Con.realKeys S (Frm.Con.twoNonce S bind lam) P
        (Frm.Con.linDeal S.gen S.φ S.uX (fun i j => pt i ^ (j + 1)) (List.range C.length) fun x => 1) uY)
      T ≤
    Frm.forge (Frm.Con.more P Z) false (fun y => S.vf (Frm.Sig.Pub.key y))
      (Frm.Con.twoNonceGame S bind lam (fun i => Frm.Con.ell γ C (pt i)) (Frm.Con.more P Z) uY)
      ((Frm.Con.simTwo S P bind lam Z pt γ C).absorb T)
-/
#guard_msgs in #check Frm.Con.twoNonce_forge
/-- info: 'Frm.Con.twoNonce_forge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.twoNonce_forge

/-! ## Commitments (Section 5) -/

-- With a nonempty nonce set, key generation of total probability 1, allowed sets without repeats and a linear dealer split
-- publishing all share images, parties committing, echoing, opening and responding over ideal commitments (any adversarial
-- label), ideal tags and H realize with error 0 a reference machine that draws key and nonces and returns images and responses.
-- The echo is checked before opening (four rounds) or before the response (three).
/--
info: Frm.Con.rounds_cr {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (Z : Frm.Con.Shr Pt K) (uY : List HY)
  {D : Skel.Dist (Y × (Pt → X))} {DA' : Skel.Dist (Pt → X)} (hX : S.uX ≠ []) (hg : S.gen.mass = 1)
  (hW : ∀ (W : List Pt), P.ok W → W.Nodup)
  (hs : Frm.Con.Splits P.cor D (Frm.Con.linSplit S.gen S.φ Z.μ) DA' fun a j => a j) :
  Comp.Realizes 0 (Frm.Con.rounds S early Z.lam P id uY (Frm.Con.dealer (Frm.Con.withImages S D) P.cor))
    (Frm.Con.simNetD S early P Z DA' id 0) (Frm.Con.cr S P Z uY)
-/
#guard_msgs in #check Frm.Con.rounds_cr
/-- info: 'Frm.Con.rounds_cr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rounds_cr

-- Assume φ of a uniform nonce hits any point with probability at most p, uniform nonces are shift-invariant, the encoding for H
-- is injective, key generation has total probability 1, the honest coefficients have a sum that acts on X as 1, and the dealer split is
-- linear. Then forgery on inputs not accepted against the four- or three-round protocol is at most key-only forgery plus
-- qS(qH+qS)p.
/--
info: Frm.Con.rounds_ko {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (Z : Frm.Con.Shr Pt K) (uY : List HY)
  {D : Skel.Dist (Y × (Pt → X))} {DA' : Skel.Dist (Pt → X)} {p : Rat} (hS : S.Fit p) (hY : uY ≠ [])
  (hg : S.gen.mass = 1) (hZ : Z.Ok X P)
  (hs : Frm.Con.Splits P.cor D (Frm.Con.linSplit S.gen S.φ Z.μ) DA' fun a j => a j) {qH qS : Nat}
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Frm.Con.NetA Pt In Y Y HX) (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Frm.Con.NetC Pt In X Y HY)
      (Pt × In × Y × X))
  (h1 : Skel.Prog.Budget Frm.Con.nHash T qH) (h2 : Skel.Prog.Budget Frm.Con.nOpen T qS) :
  Frm.forge P true S.vf (Frm.Con.rounds S early Z.lam P id uY (Frm.Con.dealer (Frm.Con.withImages S D) P.cor)) T ≤
    Frm.Sig.ko S uY
        (Frm.Con.toKoO S uY ((Frm.Con.simCr S P Z).absorb ((Frm.Con.simNetD S early P Z DA' id 0).absorb T))) +
      ↑(qS * (qH + qS)) * p
-/
#guard_msgs in #check Frm.Con.rounds_ko
/-- info: 'Frm.Con.rounds_ko' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rounds_ko

-- For threshold Schnorr (φ(x) = x·g, g ≠ 0) over a finite field with a Shamir dealing of degree |C|, Lagrange weights at
-- distinct nonzero points, every corrupt party in C, allowed sets of at least |C|+1 distinct parties, hash input injective in
-- (R, m), and four or three rounds, forgery is at most key-only forgery plus q_S(q_H+q_S)/|K|, with q_H hash-causing queries and q_S
-- openings.
/--
info: Frm.Con.rounds_schnorr {In HX HY Pt : Type} (early : Bool) (uY : List HY) {K Y : Type} [Lean.Grind.Field K]
  [Arith.FinT K] [Frm.Mod K Y] {pt : Pt → K} (hp : Frm.Con.Points pt) {gen : Skel.Dist K} (hm : gen.mass = 1)
  (chal : HY → K) {g : Y} (hg : g ≠ 0) {enc : Y → Y → In → HX}
  (he : ∀ (y r r' : Y) (m m' : In), enc y r m = enc y r' m' → r = r' ∧ m = m') (hY : uY ≠ []) {cor : Pt → Bool}
  {C : List Pt} (hC : ∀ (i : Pt), cor i = true → i ∈ C) {qH qS : Nat}
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Frm.Con.NetA Pt In Y Y HX)
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕
        Frm.Con.NC K Y ⊕ Option (Frm.Con.PK Pt Y ⊕ K) ⊕ Nat ⊕ List (Pt × Frm.Con.Echo Pt In) ⊕ HY)
      (Pt × In × Y × K))
  (h1 : Skel.Prog.Budget Frm.Con.nHash T qH) (h2 : Skel.Prog.Budget Frm.Con.nOpen T qS) :
  have S := Frm.Sig.schnorr gen (Arith.univ K) chal g enc;
  have P := Frm.Con.tOf cor (C.length + 1);
  have Z := { μ := Frm.Con.root pt C, lam := Frm.Con.lagrange pt };
  Frm.forge P true S.vf
      (Frm.Con.rounds S early (Frm.Con.lagrange pt) P id uY
        (Frm.Con.dealer (Frm.Con.withImages S (Frm.Con.shamirDeal S pt C.length)) cor))
      T ≤
    Frm.Sig.ko S uY
        (Frm.Con.toKoO S uY
          ((Frm.Con.simCr S P Z).absorb
            ((Frm.Con.simNetD S early P Z (Frm.Con.shamirKnown S pt C.length) id 0).absorb T))) +
      ↑(qS * (qH + qS)) * (1 / ↑(Arith.card K))
-/
#guard_msgs in #check Frm.Con.rounds_schnorr
/-- info: 'Frm.Con.rounds_schnorr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rounds_schnorr

-- For threshold EdDSA with scalars modulo a prime L, a base point g ≠ 0 with L·g = 0 and images in the whole group, a Shamir
-- dealing of degree |C| modulo L, Lagrange weights read as integers, every corrupt party in C, allowed sets of at least |C|+1
-- distinct parties and hash input injective in (R, m), forgery in four or three rounds is at most key-only forgery plus
-- q_S(q_H+q_S)/L.
/--
info: Frm.Con.rounds_eddsa {G In HX HY Pt : Type} [Frm.Mod Int G] {L : Nat} [Arith.FermatPrime L] {pt : Pt → Arith.Zp L}
  (hp : Frm.Con.Points pt) {gen : Skel.Dist (Fin L)} (chal : HY → Int) {g : G} (hg : Frm.Mod.smul (↑L) g = 0)
  (g0 : g ≠ 0) {enc : G → G → In → HX} (he : ∀ (y r r' : G) (m m' : In), enc y r m = enc y r' m' → r = r' ∧ m = m')
  {cor : Pt → Bool} {C : List Pt} (hC : ∀ (i : Pt), cor i = true → i ∈ C) (early : Bool) {uY : List HY}
  (hm : gen.mass = 1) (hY : uY ≠ []) {qH qS : Nat}
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Frm.Con.NetA Pt In G G HX)
      (Frm.SB (Frm.Sig.Pub Pt G) HY ⊕
        Frm.Con.NC (Fin L) G ⊕ Option (Frm.Con.PK Pt G ⊕ Fin L) ⊕ Nat ⊕ List (Pt × Frm.Con.Echo Pt In) ⊕ HY)
      (Pt × In × G × Fin L))
  (h1 : Skel.Prog.Budget Frm.Con.nHash T qH) (h2 : Skel.Prog.Budget Frm.Con.nOpen T qS) :
  have S := Frm.Sig.eddsa g hg gen enc chal;
  have P := Frm.Con.tOf cor (C.length + 1);
  have pt' := fun i => Frm.Con.up (pt i);
  have Z := Frm.Con.upShr pt C;
  Frm.forge P true S.vf
      (Frm.Con.rounds S early Z.lam P id uY
        (Frm.Con.dealer (Frm.Con.withImages S (Frm.Con.shamirDeal S pt' C.length)) cor))
      T ≤
    Frm.Sig.ko S uY
        (Frm.Con.toKoO S uY
          ((Frm.Con.simCr S P Z).absorb
            ((Frm.Con.simNetD S early P Z (Frm.Con.shamirKnown S pt' C.length) id 0).absorb T))) +
      ↑(qS * (qH + qS)) * (1 / ↑L)
-/
#guard_msgs in #check Frm.Con.rounds_eddsa
/-- info: 'Frm.Con.rounds_eddsa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rounds_eddsa

-- For a fixed key x, with a nonempty nonce range, allowed sets without repeats and a dealer whose shares are a_i + μ_i x with
-- corrupt shares fixed by the mask a, the signers over extractable commitments, echo tags and a random oracle realize with
-- error 0 the central machine cr, which holds x and computes the same responses.
/--
info: Frm.Con.rounds_cr_key {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (Z : Frm.Con.Shr Pt K) (uY : List HY)
  {D : Skel.Dist (Y × (Pt → X))} {DA' : Skel.Dist (Pt → X)} (hX : S.uX ≠ []) (hW : ∀ (W : List Pt), P.ok W → W.Nodup)
  (x : X) (hs : Frm.Con.Splits P.cor D (Frm.Con.linSplit (Skel.Dist.pure x) S.φ Z.μ) DA' fun a j => a j) :
  Comp.Realizes 0 (Frm.Con.rounds S early Z.lam P id uY (Frm.Con.dealer (Frm.Con.withImages S D) P.cor))
    (Frm.Con.simNetD S early P Z DA' id 0)
    (Frm.Con.cr { φ := S.φ, lin := ⋯, gen := Skel.Dist.pure x, uX := S.uX, enc := S.enc, chal := S.chal } P Z uY)
-/
#guard_msgs in #check Frm.Con.rounds_cr_key
/-- info: 'Frm.Con.rounds_cr_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rounds_cr_key

-- The signers over standard commitments realize, with error 0 and an explicit simulator, the same signers over extractable
-- commitments. On the standard board the adversary's commitments start closed, it opens them when it likes or never, and it
-- reads all labels and opened values. This holds for any key resource, coefficients, corrupt set and allowed sets, commitment
-- map, oracle range and echo placement.
/--
info: Frm.Con.std_realizes {K X Y V In HX HY Pt A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (lam : List Pt → Pt → K) (P : Frm.Pol Pt) (f : V → Y) (uY : List HY)
  (R : Comp.Res Pt (Option (Frm.Con.PK Pt Y × X)) A C) :
  Comp.Realizes 0 (Frm.Con.roundsStd S early lam P f uY R) (Frm.Con.simStdCom f) (Frm.Con.rounds S early lam P f uY R)
-/
#guard_msgs in #check Frm.Con.std_realizes
/-- info: 'Frm.Con.std_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.std_realizes

-- For signers over standard commitments with f = id, forgery on inputs that no allowed set's honest members all approved has
-- probability at most the key-only success of a reduction seeing only φ(x), plus qS(qH+qS)p. This assumes linear shares a_i +
-- μ_i x, shift-invariant uniform nonces with Pr[φ(z)=r] ≤ p, injective hash encoding, and coefficients whose sum acts on X
-- as 1.
/--
info: Frm.Con.std_ko {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (uY : List HY) (Z : Frm.Con.Shr Pt K)
  {D : Skel.Dist (Y × (Pt → X))} {DA' : Skel.Dist (Pt → X)} {p : Rat} (hS : S.Fit p) (hY : uY ≠ [])
  (hg : S.gen.mass = 1) (hZ : Z.Ok X P)
  (hs : Frm.Con.Splits P.cor D (Frm.Con.linSplit S.gen S.φ Z.μ) DA' fun a j => a j) {qH qS : Nat}
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Frm.Con.SdA Pt In Y Y HX (Frm.Con.DA Pt))
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕
        Frm.Con.NC X Y ⊕
          Option (Frm.Con.PK Pt Y ⊕ X) ⊕
            (Nat ⊕ List (Frm.Con.CLab Pt In × Option Y)) ⊕ List (Pt × Frm.Con.Echo Pt In) ⊕ HY)
      (Pt × In × Y × X))
  (h1 : Skel.Prog.Budget Frm.Con.sHash T qH) (h2 : Skel.Prog.Budget Frm.Con.sOpen T qS) :
  Frm.forge P true S.vf (Frm.Con.roundsStd S early Z.lam P id uY (Frm.Con.dealer (Frm.Con.withImages S D) P.cor)) T ≤
    Frm.Sig.ko S uY
        (Frm.Con.toKoO S uY
          ((Frm.Con.simCr S P Z).absorb
            ((Frm.Con.simNetD S early P Z DA' id 0).absorb ((Frm.Con.simStdCom id).absorb T)))) +
      ↑(qS * (qH + qS)) * p
-/
#guard_msgs in #check Frm.Con.std_ko
/-- info: 'Frm.Con.std_ko' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.std_ko

-- With commitments to unchecked images rather than preimages, suppose an adversary makes at most q_H hash calls and response
-- messages together, and at most q_S opening messages. Then, for any public key y, the key-only reduction built from it with
-- the simulators calls H at most q_H times. The bound on q_S is not used.
/--
info: Frm.Con.std_ko_budget {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (uY : List HY) (Z : Frm.Con.Shr Pt K)
  {DA' : Skel.Dist (Pt → X)} {qH qS : Nat}
  {T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Frm.Con.SdA Pt In Y Y HX (Frm.Con.DA Pt))
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Frm.Con.SdC Pt In X Y HY (Option (Frm.Con.PK Pt Y ⊕ X))) (Pt × In × Y × X)}
  (h1 : Skel.Prog.Budget Frm.Con.sHash T qH) (h2 : Skel.Prog.Budget Frm.Con.sOpen T qS) (y : Y) :
  Skel.Prog.Budget (fun x => 1)
    (Frm.Con.toKoO S uY
      ((Frm.Con.simCr S P Z).absorb ((Frm.Con.simNetD S early P Z DA' id 0).absorb ((Frm.Con.simStdCom id).absorb T)))
      y)
    qH
-/
#guard_msgs in #check Frm.Con.std_ko_budget
/-- info: 'Frm.Con.std_ko_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.std_ko_budget

-- The commit–list–open–respond protocol over a linear dealer (corrupt shares are masks from DA′), ideal tags, a random oracle
-- and ideal commitments where the adversary commits nonces by giving preimages under φ realizes with error 0 the Schnorr-type
-- signing oracle on inputs approved by all honest members of an allowed set. It assumes Fit, key generation of total
-- probability 1, and reconstructing coefficients.
/--
info: Frm.Con.std_alg {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (uY : List HY) (Z : Frm.Con.Shr Pt K)
  {D : Skel.Dist (Y × (Pt → X))} {DA' : Skel.Dist (Pt → X)} {p : Rat} (hS : S.Fit p) (hY : uY ≠ [])
  (hg : S.gen.mass = 1) (hZ : Z.Ok X P)
  (hs : Frm.Con.Splits P.cor D (Frm.Con.linSplit S.gen S.φ Z.μ) DA' fun a j => a j) :
  Comp.Realizes 0 (Frm.Con.roundsStd S early Z.lam P S.φ uY (Frm.Con.dealer (Frm.Con.withImages S D) P.cor))
    ((Frm.Con.simStdCom S.φ).comp
      ((Frm.Con.simNetD S early P Z DA' S.φ 0).comp ((Frm.Con.simK S P Z).comp (Frm.Con.simP S))))
    (S.alg.res P true uY)
-/
#guard_msgs in #check Frm.Con.std_alg
/-- info: 'Frm.Con.std_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.std_alg

-- Assume Fit (uniform, shift-invariant nonces; hash input injective in (R,m)), a nonempty oracle range, Σλ_jμ_j over each
-- allowed set's honest members acting on X as 1, and a dealing splitting as a_i + μ_i x for a fixed key x. Then threshold Schnorr signing with
-- echo tags, a random oracle and preimage commitments storing φ(v) realizes F_alg for Schnorr at x under the one-time rule,
-- with error 0 via an explicit simulator.
/--
info: Frm.Con.std_alg_key {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (uY : List HY) (Z : Frm.Con.Shr Pt K)
  {D : Skel.Dist (Y × (Pt → X))} {DA' : Skel.Dist (Pt → X)} {p : Rat} (hS : S.Fit p) (hY : uY ≠ []) (hZ : Z.Ok X P)
  (x : X) (hs : Frm.Con.Splits P.cor D (Frm.Con.linSplit (Skel.Dist.pure x) S.φ Z.μ) DA' fun a j => a j) :
  Comp.Realizes 0 (Frm.Con.roundsStd S early Z.lam P S.φ uY (Frm.Con.dealer (Frm.Con.withImages S D) P.cor))
    ((Frm.Con.simStdCom S.φ).comp
      ((Frm.Con.simNetD S early P Z DA' S.φ 0).comp ((Frm.Con.simK S P Z).comp (Frm.Con.simP S))))
    ((S.alg.at x).res P true uY)
-/
#guard_msgs in #check Frm.Con.std_alg_key
/-- info: 'Frm.Con.std_alg_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.std_alg_key

-- Assume nonces uniform on a nonempty list, shift-invariant, with the challenge input injective in (R, m); a nonempty hash
-- range; key generation of mass 1; reconstructing coefficients; and a linearly splitting dealing. Then forgery against
-- threshold Schnorr signing, with commitments whose preimages the adversary submits, is at most the Schnorr EUF-CMA advantage
-- of an explicit reduction built from the simulators.
/--
info: Frm.Con.std_cma {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (uY : List HY) (Z : Frm.Con.Shr Pt K)
  {D : Skel.Dist (Y × (Pt → X))} {DA' : Skel.Dist (Pt → X)} {p : Rat} (hS : S.Fit p) (hY : uY ≠ [])
  (hg : S.gen.mass = 1) (hZ : Z.Ok X P)
  (hs : Frm.Con.Splits P.cor D (Frm.Con.linSplit S.gen S.φ Z.μ) DA' fun a j => a j)
  (T :
    Skel.Prog
      (Frm.SH Pt In HX ⊕ Pt × Frm.Con.NA Pt In Y ⊕ Frm.Con.DA Pt ⊕ Frm.Con.StA (Frm.Con.CLab Pt In) X ⊕ Unit ⊕ HX)
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕
        Frm.Con.NC X Y ⊕
          Option (Frm.Con.PK Pt Y ⊕ X) ⊕
            (Nat ⊕ List (Frm.Con.CLab Pt In × Option Y)) ⊕ List (Pt × Frm.Con.Echo Pt In) ⊕ HY)
      (Pt × In × Y × X)) :
  Frm.forge P true S.vf (Frm.Con.roundsStd S early Z.lam P S.φ uY (Frm.Con.dealer (Frm.Con.withImages S D) P.cor)) T ≤
    Frm.cma S.alg S.vf uY
      (Frm.Ev.toCma
        (((Frm.Con.simNetD S early P Z DA' S.φ 0).comp ((Frm.Con.simK S P Z).comp (Frm.Con.simP S))).absorb
          ((Frm.Con.simStdCom S.φ).absorb T)))
-/
#guard_msgs in #check Frm.Con.std_cma
/-- info: 'Frm.Con.std_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.std_cma

-- Suppose an adversary against the commitment-based threshold signing protocol (standard commitments, dealer) makes at most q_H
-- hash-type queries (hashes and response messages) and at most q_S opening messages. Then the EUF-CMA reduction running it
-- through the commitment, network and key simulators makes at most q_H hash queries and q_S signing queries. Only query counts
-- are bounded.
/--
info: Frm.Con.std_cma_budget {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (Z : Frm.Con.Shr Pt K) {DA' : Skel.Dist (Pt → X)}
  {qH qS : Nat}
  {T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Frm.Con.SdA Pt In X Y HX (Frm.Con.DA Pt))
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Frm.Con.SdC Pt In X Y HY (Option (Frm.Con.PK Pt Y ⊕ X))) (Pt × In × Y × X)}
  (h1 : Skel.Prog.Budget Frm.Con.sHash T qH) (h2 : Skel.Prog.Budget Frm.Con.sOpen T qS) (y : Frm.Sig.Pub Pt Y) :
  have B :=
    Frm.Ev.toCma
      (((Frm.Con.simNetD S early P Z DA' S.φ 0).comp ((Frm.Con.simK S P Z).comp (Frm.Con.simP S))).absorb
        ((Frm.Con.simStdCom S.φ).absorb T))
      y;
  Skel.Prog.Budget (Sum.elim (fun x => 1) fun x => 0) B qH ∧ Skel.Prog.Budget (Sum.elim (fun x => 0) fun x => 1) B qS
-/
#guard_msgs in #check Frm.Con.std_cma_budget
/-- info: 'Frm.Con.std_cma_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.std_cma_budget

/-! ## Proofs of knowledge (Section 5) -/

-- With ideal proofs of knowledge, where the adversary commits by giving a preimage, the threshold Schnorr-type signing protocol
-- realizes with error 0 the single-party signer on accepted inputs, with either echo placement. The dealer gives shares aᵢ +
-- μᵢx, corrupt shares do not depend on x, and the sum of the honest weights λ_W(j)μ_j acts on X as 1 on allowed sets.
/--
info: Frm.Con.rounds_alg {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (Z : Frm.Con.Shr Pt K) (uY : List HY)
  {D : Skel.Dist (Y × (Pt → X))} {DA' : Skel.Dist (Pt → X)} {p : Rat} (hS : S.Fit p) (hY : uY ≠ [])
  (hg : S.gen.mass = 1) (hZ : Z.Ok X P)
  (hs : Frm.Con.Splits P.cor D (Frm.Con.linSplit S.gen S.φ Z.μ) DA' fun a j => a j) :
  Comp.Realizes 0 (Frm.Con.rounds S early Z.lam P S.φ uY (Frm.Con.dealer (Frm.Con.withImages S D) P.cor))
    ((Frm.Con.simNetD S early P Z DA' S.φ 0).comp ((Frm.Con.simK S P Z).comp (Frm.Con.simP S))) (S.alg.res P true uY)
-/
#guard_msgs in #check Frm.Con.rounds_alg
/-- info: 'Frm.Con.rounds_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rounds_alg

-- With ideal proofs of knowledge, forgery on a non-accepted input against the threshold Schnorr-type protocol on Shamir's
-- dealer of degree |C| is at most the EUF-CMA advantage of the adversary run with the simulators. This holds when the corrupt
-- parties lie in C, each point of C acts invertibly on X, and every allowed set has weights interpolating at zero in the
-- action on X.
/--
info: Frm.Con.rounds_shamir_cma {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (uY : List HY) {p : Rat} (hS : S.Fit p)
  (hY : uY ≠ []) (hg : S.gen.mass = 1) (pt γ : Pt → K) (C : List Pt) (hC : ∀ (i : Pt), P.cor i = true → i ∈ C)
  (hγ : ∀ (c : Pt), c ∈ C → ∀ (x : X), Frm.Mod.smul (1 + γ c * pt c) x = 0) (lam : List Pt → Pt → K)
  (hW : ∀ (W : List Pt), P.ok W → W.Nodup ∧ Frm.Con.WeightsOn X pt C.length W (lam W))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Con.NA Pt In Y ⊕ Frm.Con.DA Pt ⊕ Frm.Con.CLab Pt In × X ⊕ Unit ⊕ HX)
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕
        Frm.Con.NC X Y ⊕ Option (Frm.Con.PK Pt Y ⊕ X) ⊕ Nat ⊕ List (Pt × Frm.Con.Echo Pt In) ⊕ HY)
      (Pt × In × Y × X)) :
  Frm.forge P true S.vf
      (Frm.Con.rounds S early lam P S.φ uY
        (Frm.Con.dealer (Frm.Con.withImages S (Frm.Con.shamirDeal S pt C.length)) P.cor))
      T ≤
    Frm.cma S.alg S.vf uY
      (Frm.Ev.toCma
        (((Frm.Con.simNetD S early P { μ := fun i => Frm.Con.ell γ C (pt i), lam := lam }
                  (Frm.Con.shamirKnown S pt C.length) S.φ 0).comp
              ((Frm.Con.simK S P { μ := fun i => Frm.Con.ell γ C (pt i), lam := lam }).comp (Frm.Con.simP S))).absorb
          T))
-/
#guard_msgs in #check Frm.Con.rounds_shamir_cma
/-- info: 'Frm.Con.rounds_shamir_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rounds_shamir_cma

-- For a fixed key x, the threshold Schnorr protocol, with either echo placement, realizes with error 0 the Schnorr oracle F_alg
-- with key x and one-time acceptance, via a simulator not given x. It assumes dealer shares a_i + μ_i x with corrupt shares the masks a_i,
-- commitments where corrupt parties supply preimages, shift-invariant nonces, an injective hash encoding, and Σ_{honest j∈W}
-- λ_W(j)μ_j acting on X as 1.
/--
info: Frm.Con.rounds_alg_key {K X Y In HX HY Pt : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (early : Bool) (P : Frm.Pol Pt) (Z : Frm.Con.Shr Pt K) (uY : List HY)
  {D : Skel.Dist (Y × (Pt → X))} {DA' : Skel.Dist (Pt → X)} {p : Rat} (hS : S.Fit p) (hY : uY ≠ []) (hZ : Z.Ok X P)
  (x : X) (hs : Frm.Con.Splits P.cor D (Frm.Con.linSplit (Skel.Dist.pure x) S.φ Z.μ) DA' fun a j => a j) :
  Comp.Realizes 0 (Frm.Con.rounds S early Z.lam P S.φ uY (Frm.Con.dealer (Frm.Con.withImages S D) P.cor))
    ((Frm.Con.simNetD S early P Z DA' S.φ 0).comp ((Frm.Con.simK S P Z).comp (Frm.Con.simP S)))
    ((S.alg.at x).res P true uY)
-/
#guard_msgs in #check Frm.Con.rounds_alg_key
/-- info: 'Frm.Con.rounds_alg_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Con.rounds_alg_key

/-! ## Shares, tags and pads (Section 6) -/

-- Over a field, suppose each committee has a duplicate-free list of rows containing every row of its corrupt members, and no
-- linear combination of a list's rows equals (1,0,…,0). Then, with the matrix and rows unchanged, some choice of random
-- coefficients κ gives a sharing of 1 whose share is 0 on every corrupt row.
/--
info: Frm.Lss.hides_of_private {Pt R K : Type} [Lean.Grind.Field K] (S : Frm.Lss.Par Pt R K) (cor : Pt → Bool)
  (bad : Nat → List (Pt × R)) (hn : ∀ (c : Nat), (bad c).Nodup)
  (hb : ∀ (j : Pt), cor j = true → ∀ (k : R), k ∈ S.rows j → (j, k) ∈ bad (S.com j))
  (h : ∀ (c : Nat) (a : Pt × R → K), ¬S.Recovers c (bad c) a) :
  ∃ κ, { com := S.com, rows := S.rows, one := S.one, mat := S.mat, dim := S.dim, κ := κ }.Hides cor
-/
#guard_msgs in #check Frm.Lss.hides_of_private
/-- info: 'Frm.Lss.hides_of_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Lss.hides_of_private

-- For any source, if the pad distribution d has total probability 1 and is shift-invariant, and every set W allowed by Q′ has
-- no repeats, sums with pairwise pads (mask Σ_j T(i,j)−T(j,i), pads with a corrupt end readable) realize with error 0 sums
-- whose honest masks are fresh and sum to zero. The simulator draws the corrupt pads and never names corrupt masks.
/--
info: Frm.Sum.padPair_realizes_all {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (S : Frm.Lss.Par Pt R K) (co : List Pt → Pt × R → K) (B : Frm.BoxPar Pt X O) (Q' : Frm.Sum.GReq Pt L X O → Prop)
  {d : Skel.Dist O} (hd : Frm.Sum.Flat K d) (hn : ∀ (x : Frm.Sum.GReq Pt L X O), Q' x → x.r.W.Nodup)
  (Y : Frm.Src Pt Pb (R → X) A C) :
  Comp.Realizes 0 (Frm.Sum.padEnginePair S co B Q' d Y)
    ((Frm.Sum.padPair K B.cor d (Frm.Lss.Dlv Pt R L X O) Bool (A ⊕ Unit) (C ⊕ List (Pt × Frm.Lss.Msg Pt R L X O))).comp
      (((Frm.Sum.noName (Frm.Sum.Naming Pt L X O)).right (A ⊕ Unit) (C ⊕ List (Pt × Frm.Lss.Msg Pt R L X O))).right
        (Frm.Lss.Dlv Pt R L X O ⊕ Pt × Frm.Sum.GReq Pt L X O) (Bool ⊕ Option O)))
    (Frm.Sum.padEngineAll S co B Q' d Y)
-/
#guard_msgs in #check Frm.Sum.padPair_realizes_all
/-- info: 'Frm.Sum.padPair_realizes_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.padPair_realizes_all

-- For parties checking tags only on delivery, tags mac(key, message) + pad from pairwise keys realize ideal tags with error nε
-- against distinguishers making at most n deliveries with receivers. This holds if pads are shift-invariant and hit any value
-- with probability at most ε, MAC differences likewise, keys on corrupt pairs are independent of the rest, and index and
-- message fix the payload.
/--
info: Frm.Tag.macs_le {Pt K Z I M Ky T H B A C H' B' N D : Type} [Lean.Grind.CommRing K] [Frm.Mod K T]
  {c : Frm.Tag.Code Z I M Ky T} {cor : Pt → Bool} {d : Skel.Dist T} {Ω : Skel.Dist (Frm.Tag.Keys Pt Ky)} {ε : Rat}
  (hs : Frm.Tag.Sound K c cor d Ω ε) (hε : 0 ≤ ε) {π : Comp.Proto H' B' N D (H ⊕ Frm.Lss.TgH Pt Z) (B ⊕ Bool)}
  {s : Frm.Tag.Shape Pt Z N D} (hπ : Frm.Tag.Fits π s) (Y : Comp.Res H B A C) (n : Nat) :
  Comp.LeB (s.cost (A ⊕ Frm.Tag.MA Pt I)) n (↑n * ε) ((Frm.Tag.withMacs cor π s).on (Y.par (Frm.Tag.macs K c cor d Ω)))
    ((Frm.Tag.sim K c cor d Ω s A C).on (π.on (Y.par (Frm.Lss.tags cor Z))))
-/
#guard_msgs in #check Frm.Tag.macs_le
/-- info: 'Frm.Tag.macs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Tag.macs_le

-- For parties checking tags only on delivery, and messages of any type, tags that are uniform values among m+1, one for each
-- sender, receiver, whole message and message number, realize ideal tags with error n/(m+1) against distinguishers making at
-- most n deliveries with receivers.
/--
info: Frm.Tag.whole_le {Pt Z H B H' B' N D A C : Type} (m : Nat) (cor : Pt → Bool)
  {π : Comp.Proto H' B' N D (H ⊕ Frm.Lss.TgH Pt Z) (B ⊕ Bool)} {s : Frm.Tag.Shape Pt Z N D} (hπ : Frm.Tag.Fits π s)
  (Y : Comp.Res H B A C) (n : Nat) :
  Comp.LeB (s.cost (A ⊕ Frm.Tag.MA Pt Z)) n (↑n * (↑(m + 1))⁻¹)
    ((Frm.Tag.withMacs cor π s).on (Y.par (Frm.Tag.values Z m cor)))
    ((Frm.Tag.simValues m cor s A C).on (π.on (Y.par (Frm.Lss.tags cor Z))))
-/
#guard_msgs in #check Frm.Tag.whole_le
/-- info: 'Frm.Tag.whole_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Tag.whole_le

-- For any linear scheme over a commutative ring, any target, any source of shares and any class of delivered requests, openings
-- with these tags, without MACs or with MACs and a cap, are within n/(m+1) of the simulator over the same openings with ideal
-- tags, for n deliveries.
/--
info: Frm.Tag.opens_whole {Pt Pb L X O A C K R : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (S : Frm.Lss.Par Pt R K) (B : Frm.BoxPar Pt X O) (V : Frm.Req Pt L X O → Prop) (m n : Nat) :
  (∀ (Y : Frm.Src Pt Pb (R → X) A C),
      Comp.LeB ((Frm.Tag.openShape Pt R L X O).cost (A ⊕ Frm.Tag.MA Pt (Frm.Lss.Msg Pt R L X O))) n (↑n * (↑(m + 1))⁻¹)
        ((Frm.Tag.withMacs B.cor (Frm.Lss.partiesV S B V) (Frm.Tag.openShape Pt R L X O)).on
          (Comp.Res.par Y (Frm.Tag.values (Frm.Lss.Msg Pt R L X O) m B.cor)))
        ((Frm.Tag.simValues m B.cor (Frm.Tag.openShape Pt R L X O) A C).on (Frm.Lss.engineV S B V Y))) ∧
    ∀ (lam c : Nat) (Y : Comp.Res (Pt × Nat ⊕ Pt) (Option (Pb × Frm.Mac.Hold Pt R X) ⊕ (Pt → Nat → K)) A C),
      Comp.LeB ((Frm.Tag.macShape Pt R L X O).cost (A ⊕ Frm.Tag.MA Pt (Frm.Mac.Msg Pt R L X O))) n (↑n * (↑(m + 1))⁻¹)
        ((Frm.Tag.withMacs B.cor (Frm.Mac.partiesV S B lam c V) (Frm.Tag.macShape Pt R L X O)).on
          (Y.par (Frm.Tag.values (Frm.Mac.Msg Pt R L X O) m B.cor)))
        ((Frm.Tag.simValues m B.cor (Frm.Tag.macShape Pt R L X O) A C).on (Frm.Mac.engineV S B lam c V Y))
-/
#guard_msgs in #check Frm.Tag.opens_whole
/-- info: 'Frm.Tag.opens_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Tag.opens_whole

-- For any source Y and any local pieces, with pad distribution d of total probability 1, invariant under shifts, and with every
-- allowed request's set W free of repeats, pieces masked by pairwise pads (the sum over j∈W of T(i,j)−T(j,i)) realize with
-- error 0 pieces masked by pads summing to zero over W, under an explicit simulator.
/--
info: Frm.Sum.quadPair_realizes_all {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (loc : Frm.Sum.Loc Pt R L X O) (cor : Pt → Bool) (Q' : Frm.Sum.GReq Pt L X O → Prop) {d : Skel.Dist O}
  (hd : Frm.Sum.Flat K d) (hn : ∀ (x : Frm.Sum.GReq Pt L X O), Q' x → x.r.W.Nodup) (Y : Frm.Src Pt Pb (R → X) A C) :
  Comp.Realizes 0 (Frm.Sum.quadEnginePair K loc cor Q' d Y) (Frm.Sum.quadPairAll K cor d A C)
    (Frm.Sum.quadEngineAll K loc cor Q' d Y)
-/
#guard_msgs in #check Frm.Sum.quadPair_realizes_all
/-- info: 'Frm.Sum.quadPair_realizes_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.quadPair_realizes_all

/-! ## Shamir openings (Section 6) -/

-- On any source, linear secret sharing over a commutative ring, with adversary-named dealer coins, ideal tags and a codeword
-- test, realizes F_open on that source with error 0 if the sharing of 1 vanishes on corrupt rows, each set in Q lies in one
-- committee and its honest rows recover, and every allowed map is linear and reads only its records.
/--
info: Frm.Lss.lss_realizes {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (S : Frm.Lss.Par Pt R K) (B : Frm.BoxPar Pt X O) (hS : S.Hides B.cor) (hQ : S.Quorum B.cor B.Q)
  (hL : Frm.Lss.Linear K B) (Z : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 (Frm.Lss.engine S B ((Frm.Lss.deal S B.cor B.x0).on Z)) (Frm.Lss.sim S B.cor A C) ((Frm.box B).on Z)
-/
#guard_msgs in #check Frm.Lss.lss_realizes
/-- info: 'Frm.Lss.lss_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Lss.lss_realizes

-- Let Y be any dealable source and let X be finite. Shamir openings of degree f on the ordinary dealer realize F_open[Y] with
-- error 0. This needs at most f corrupt parties, invertible evaluation points with invertible pairwise differences, at least
-- 2f+1 distinct parties in every opening set, and linear allowed maps.
/--
info: Frm.Dl.open_ordinary {Pt K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {f : Nat}
  {pt inv : Pt → K} {bad : List Pt} {u : List X} (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u) {Y : Frm.Src Pt Pb X A C}
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (B : Frm.BoxPar Pt X O) (h : Frm.Dl.Few f pt inv bad B.cor)
  (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (2 * f + 1) W) (hL : Frm.Lss.Linear K B) :
  Comp.Realizes 0 (Frm.Lss.engine (Frm.Dl.sham f pt inv []) B (Frm.Dl.ordinary f pt inv B.cor u Z))
    ((((Frm.Dl.simO K f B.cor u Z.born).left Unit (List (Pt × Frm.Lss.Msg Pt Pt L X O))).right (Frm.Lss.Dlv Pt Pt L X O)
          Bool).comp
      (Frm.Lss.sim (Frm.Dl.sham f pt inv bad) B.cor A C))
    ((Frm.box B).on Y)
-/
#guard_msgs in #check Frm.Dl.open_ordinary
/-- info: 'Frm.Dl.open_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.open_ordinary

-- For Shamir sharing of degree deg over a field, with shares in a module and every evaluation point nonzero, fix deg c + 1
-- members of W with distinct points. The opening shares of W fit one sharing iff each equals the Lagrange interpolation of
-- these members' shares at its own point. If they fit, the opened value is that interpolation at 0.
/--
info: Frm.Lss.shamir_parity {Pt K O : Type} [Lean.Grind.Field K] [Frm.Mod K O] {com : Pt → Nat} {deg : Nat → Nat}
  {pt inv : Pt → K} {bad : Nat → List Pt} {W l : List Pt} (h : Frm.Lss.Points pt inv l) (hs : l ⊆ W) {c : Nat}
  (hl : l.length = deg c + 1) (e : Pt → Pt → O) :
  ((∃ v, (Frm.Lss.shamir com deg pt inv bad).Code c W e v) ↔
      ∀ (j : Pt), j ∈ W → e j j = Frm.Lss.msum K l fun b => Frm.Mod.smul (Frm.Lss.lag pt inv l (pt j) b) (e b b)) ∧
    ((∃ v, (Frm.Lss.shamir com deg pt inv bad).Code c W e v) →
      (Frm.Lss.shamir com deg pt inv bad).value c W e =
        Frm.Lss.msum K l fun b => Frm.Mod.smul (Frm.Lss.lag pt inv l 0 b) (e b b))
-/
#guard_msgs in #check Frm.Lss.shamir_parity
/-- info: 'Frm.Lss.shamir_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Lss.shamir_parity

-- Degree-f Shamir openings with pairwise MACs (λ uniform key elements of a finite field F, uniform pads), over the ordinary
-- dealer on a dealable source, realize F_open with error n·|F|^(−λ) for n deliveries. This assumes at most f corrupt parties,
-- distinct nonzero points, linear maps, and that every accepted request's set has at least 2f+1 distinct parties.
/--
info: Frm.Tag.opens_ordinary {Pt F O : Type} [Lean.Grind.Field F] [Frm.Mod F O] {lam : Nat} {Pb L X A C : Type} [Frm.Mod F X]
  {all : List Pt} {uK : List F} {w : List (Fin lam → Pt → O)} {f : Nat} {pt inv : Pt → F} {bad : List Pt}
  (B : Frm.BoxPar Pt X O) {u : List X} {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv)
  (h : Frm.Tag.Full F all uK w) (j₀ : Pt) (n : Nat) (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u) (V : Frm.Req Pt L X O → Prop)
  (few : Frm.Dl.Few f pt inv bad B.cor) (hQ : ∀ (r : Frm.Req Pt L X O), V r → Frm.Dl.Big (2 * f + 1) r.W)
  (hL : Frm.Lss.Linear F B) :
  Comp.LeB ((Frm.Tag.openShape Pt Pt L X O).cost ((Nat × Pt ⊕ A) ⊕ Frm.Tag.MA Pt (Frm.Req Pt L X O))) n
    (↑n * (↑uK.length)⁻¹ ^ lam + 0)
    (Frm.Tag.opens (Frm.Dl.sham f pt inv []) B all uK w V (Frm.Dl.ordinary f pt inv B.cor u Z))
    ((Frm.Tag.sim F (Frm.Tag.linear F lam Prod.fst Prod.snd) B.cor (Skel.Dist.unif w) (Frm.Mac.keyLaw all uK lam)
          (Frm.Tag.openShape Pt Pt L X O) (Nat × Pt ⊕ A) (Option (Pt → X) ⊕ C)).on
      (((((Frm.Dl.simO F f B.cor u Z.born).left Unit (List (Pt × Frm.Lss.Msg Pt Pt L X O))).right
                (Frm.Lss.Dlv Pt Pt L X O) Bool).comp
            (Frm.Lss.simV (Frm.Dl.sham f pt inv bad) B.cor V A C)).on
        ((Frm.box B).on Y)))
-/
#guard_msgs in #check Frm.Tag.opens_ordinary
/-- info: 'Frm.Tag.opens_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Tag.opens_ordinary

-- For Shamir sharing over a commutative ring, with party i's share s + Σ_{j<deg(c)} r_j·pt_i^{j+1} in committee c: if every
-- point pt_i is a unit, each committee's list bad c has at most deg(c) parties, and each corrupt party is on its committee's
-- list, then a vector (1, κ) is orthogonal to every corrupt share. κ is built from the lists.
/--
info: Frm.Lss.shamir_hides {Pt K : Type} [Lean.Grind.CommRing K] {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → K}
  {bad : Nat → List Pt} {cor : Pt → Bool} (hu : ∀ (i : Pt), inv i * pt i = 1)
  (few : ∀ (c : Nat), (bad c).length ≤ deg c) (hc : ∀ (j : Pt), cor j = true → j ∈ bad (com j)) :
  (Frm.Lss.shamir com deg pt inv bad).Hides cor
-/
#guard_msgs in #check Frm.Lss.shamir_hides
/-- info: 'Frm.Lss.shamir_hides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Lss.shamir_hides

-- For Shamir sharing over a commutative ring: if the points of distinct parties in one committee differ by a unit, then every
-- duplicate-free party set within one committee c with at least deg(c) + 1 honest members has coefficients on its honest
-- members' shares that yield the secret. This is algebraic existence only; wrong shares are not treated.
/--
info: Frm.Lss.shamir_quorum {Pt K : Type} [Lean.Grind.CommRing K] {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → K}
  {bad : Nat → List Pt} {cor : Pt → Bool} (hu : ∀ (i j : Pt), i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1)
  {Q : List Pt → Prop}
  (h :
    ∀ (W : List Pt),
      Q W → W.Nodup ∧ ∃ c, (∀ (j : Pt), j ∈ W → com j = c) ∧ deg c + 1 ≤ (List.filter (fun j => !cor j) W).length) :
  (Frm.Lss.shamir com deg pt inv bad).Quorum cor Q
-/
#guard_msgs in #check Frm.Lss.shamir_quorum
/-- info: 'Frm.Lss.shamir_quorum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Lss.shamir_quorum

/-! ## MAC openings (Section 6) -/

-- Over any commutative ring, suppose shares hide the value from corrupt parties, each set in Q holds rows recovering it,
-- openings are linear, and a key pair's lam coordinates satisfy any fixed equations for a nonzero difference with probability
-- at most ε. Then MAC openings over the MAC dealing with an authenticated channel and n deliveries realize F_open with error
-- nε.
/--
info: Frm.Mac.mac_sound {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (S : Frm.Lss.Par Pt R K) (B : Frm.BoxPar Pt X O) (hS : S.Hides B.cor) (hQ : Frm.Mac.Sets S B.Q)
  (hL : Frm.Lss.Linear K B) {Ω : Skel.Dist (Frm.Mac.Keys Pt K)} {lam : Nat} {ε : Rat} (hG : Frm.Mac.Sound O Ω lam ε)
  (hε : 0 ≤ ε) (n : Nat) (v0 : Frm.Mac.Fix Pt R K X) (Z : Frm.Src Pt Pb X A C) :
  Comp.Realizes (↑n * ε) (Frm.Mac.engine S B lam n (Frm.Mac.dealM S B.cor B.x0 Ω v0 Z))
    (Frm.Mac.sim S B.cor lam n v0 A C) ((Frm.box B).on Z)
-/
#guard_msgs in #check Frm.Mac.mac_sound
/-- info: 'Frm.Mac.mac_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.mac_sound

-- Over a field, suppose shares hide the value from corrupt parties, each set in Q holds rows recovering it, and openings are
-- linear. Then MAC openings over the MAC dealing with an authenticated channel and n deliveries realize F_open with error
-- n·|uK|^(−lam), when each ordered pair of parties has lam keys drawn independently and uniformly from a set uK.
/--
info: Frm.Mac.mac_field {Pt R Pb L X O A C F : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] (S : Frm.Lss.Par Pt R F)
  (B : Frm.BoxPar Pt X O) (hS : S.Hides B.cor) (hQ : Frm.Mac.Sets S B.Q) (hL : Frm.Lss.Linear F B) {all : List Pt}
  (ha : all.Nodup) (hm : ∀ (i : Pt), i ∈ all) {uK : List F} (hn : uK.Nodup) (lam n : Nat) (v0 : Frm.Mac.Fix Pt R F X)
  (Z : Frm.Src Pt Pb X A C) :
  Comp.Realizes (↑n * (↑uK.length)⁻¹ ^ lam)
    (Frm.Mac.engine S B lam n (Frm.Mac.dealM S B.cor B.x0 (Frm.Mac.keyLaw all uK lam) v0 Z))
    (Frm.Mac.sim S B.cor lam n v0 A C) ((Frm.box B).on Z)
-/
#guard_msgs in #check Frm.Mac.mac_field
/-- info: 'Frm.Mac.mac_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.mac_field

-- For one committee, with hiding shares, keys independent across parties, coins invariant under shifts by the value, and masks
-- β invariant under shifts in the first lam coordinates, a dealer drawing keys at the start and coins and β at each record's
-- creation realizes the MAC dealing with error 0 on a dealable source. Both sides blank honest-interface answers for corrupt
-- parties. For lam ≥ 1, a nonzero module and β of positive mass, the invariance asks for finitely many parties and rows and
-- a finite module, as in Shamir's scheme over a finite field.
/--
info: Frm.Mac.dealer_deals {Pt R K Pb X A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] {S : Frm.Lss.Par Pt R K}
  {cor : Pt → Bool} {lam : Nat} (Y : Frm.Src Pt Pb X A C) {x0 : X} {Ω : Skel.Dist (Frm.Mac.Keys Pt K)}
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (hc : ∀ (i : Pt), S.com i = 0) (hS : S.Hides cor) (hΩ : Frm.Mac.Indep Ω lam)
  {U : Skel.Dist (Nat → X)} {V : Skel.Dist (Pt → Frm.Mac.Tri Pt R X)} (hU : Frm.Dl.Fair S U)
  (hV : Frm.Mac.FlatB K V lam) :
  Comp.Realizes 0 (Frm.Mac.blank cor (Frm.Mac.dealer S cor Ω (Frm.Mac.dealLaw U V) Z))
    (Frm.Mac.dealSim S cor Ω (Frm.Mac.dealLaw U V) Z.born)
    (Frm.Mac.blank cor (Frm.Mac.dealM S cor x0 Ω (fun x => none, none) Y))
-/
#guard_msgs in #check Frm.Mac.dealer_deals
/-- info: 'Frm.Mac.dealer_deals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.dealer_deals

-- Over a finite field F, with distinct nonzero points, at most f corrupt parties, allowed sets of at least f+1 distinct
-- parties, linear maps, values in a finite module and a dealable source, MAC openings without a delivery cap on the ordinary
-- dealer realize F_open. Against distinguishers making at most n deliveries, the error is n·|F|^(−lam).
/--
info: Frm.Mac.openings_le {Pt F Pb L X O A C : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {f : Nat} (lam : Nat)
  {pt : Pt → F} {B : Frm.BoxPar Pt X O} {all : List Pt} {uK : List F} {u : List X} {Y : Frm.Src Pt Pb X A C}
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (h : Frm.Mac.Setting f pt B all uK u) (n : Nat) :
  Comp.LeB Frm.Mac.deliveries n (0 + ↑n * (↑uK.length)⁻¹ ^ lam) (Frm.Mac.openings f lam pt B all uK u Z L)
    ((Frm.Mac.simOpenings f lam pt B all uK u Z L n).on ((Frm.box B).on Y))
-/
#guard_msgs in #check Frm.Mac.openings_le
/-- info: 'Frm.Mac.openings_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.openings_le

-- Over a finite field F, with distinct nonzero points, at most f corrupt parties, allowed sets of at least f+1 distinct
-- parties, linear maps, values in a finite module and a dealable source, MAC openings that stop after n deliveries realize
-- F_open with error n·|F|^(−lam). They run on a dealer of uniform degree-f Shamir coefficients, keys and masks.
/--
info: Frm.Mac.mac_dealer_field {Pt Pb L X O A C F : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] (f lam n : Nat)
  {pt : Pt → F} (h0 : ∀ (i : Pt), pt i ≠ 0) (h1 : ∀ (i j : Pt), i ≠ j → pt i ≠ pt j) (B : Frm.BoxPar Pt X O)
  {all : List Pt} (ha : all.Nodup) (hm : ∀ (i : Pt), i ∈ all) (few : (List.filter B.cor all).length ≤ f)
  (hQ : ∀ (W : List Pt), B.Q W → W.Nodup ∧ f + 1 ≤ W.length) (hL : Frm.Lss.Linear F B) {uK : List F} (hn : uK.Nodup)
  (hK : ∀ (a : F), a ∈ uK) {u : List X} (hu : u.Nodup) (hx : ∀ (x : X), x ∈ u) {Y : Frm.Src Pt Pb X A C}
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) :
  have S := Frm.Lss.shamir (fun x => 0) (fun x => f) pt (fun i => (pt i)⁻¹) fun x => List.filter B.cor all;
  Comp.Realizes (↑n * (↑uK.length)⁻¹ ^ lam)
    (Frm.Mac.engine (Frm.Lss.shamir (fun x => 0) (fun x => f) pt (fun i => (pt i)⁻¹) fun x => []) B lam n
      (Frm.Mac.shamirDealer f lam pt B.cor all uK u Z))
    ((((Frm.Mac.dealSim S B.cor (Frm.Mac.keyLaw all uK lam)
                  (Frm.Mac.dealLaw (Frm.Lss.coins F (Skel.Dist.unif u) f) (Frm.Mac.betaLaw F all all u lam))
                  Z.born).left
              Unit (List (Pt × Frm.Mac.Msg Pt Pt L X O))).right
          (Frm.Mac.Dlv Pt Pt L X O) Bool).comp
      (Frm.Mac.sim S B.cor lam n (fun x => none, none) A C))
    ((Frm.box B).on Y)
-/
#guard_msgs in #check Frm.Mac.mac_dealer_field
/-- info: 'Frm.Mac.mac_dealer_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.mac_dealer_field

-- For a finite field F, finite X and finite nonzero O, MAC openings of linear maps on degree-f Shamir shares at distinct
-- nonzero points, from an ordinary dealer over tagged channels, realize F_open on a dealable source. The error is one-sided,
-- 2n·|F|^(−λ), against adversaries making at most n deliveries, given at most f corrupt parties and every set in Q having at
-- least f+1 distinct parties.
/--
info: Frm.Tag.macOpens_ordinary {Pt F Pb L X O A C : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {lam f : Nat}
  {all : List Pt} {uK : List F} {w : List (Fin lam → Pt → O)} {pt : Pt → F} (B : Frm.BoxPar Pt X O) {u : List X}
  {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (h : Frm.Tag.Full F all uK w) (j₀ : Pt) (n : Nat)
  (hs : Frm.Mac.Setting f pt B all uK u) :
  Comp.LeB
    ((Frm.Tag.macShape Pt Pt L X O).cost
      ((Nat × Pt ⊕ A) ⊕ Frm.Tag.MA Pt (Frm.Req Pt L X O × Option (Frm.Mac.Tri Pt Pt O))))
    n (↑n * (↑uK.length)⁻¹ ^ lam + (0 + ↑n * (↑uK.length)⁻¹ ^ lam))
    ((Frm.Tag.withMacs B.cor
          (Frm.Mac.partiesU (Frm.Lss.shamir (fun x => 0) (fun x => f) pt (fun i => (pt i)⁻¹) fun x => []) B lam)
          (Frm.Tag.macShape Pt Pt L X O)).on
      ((Frm.Mac.shamirDealer f lam pt B.cor all uK u Z).par
        (Frm.Tag.macs F (Frm.Tag.macCode F lam L X) B.cor (Skel.Dist.unif w) (Frm.Mac.keyLaw all uK lam))))
    ((Frm.Tag.sim F (Frm.Tag.macCode F lam L X) B.cor (Skel.Dist.unif w) (Frm.Mac.keyLaw all uK lam)
          (Frm.Tag.macShape Pt Pt L X O) (Nat × Pt ⊕ A) (Frm.Mac.Peek Pt Pt F X ⊕ C)).on
      ((Frm.Mac.simOpenings f lam pt B all uK u Z L n).on ((Frm.box B).on Y)))
-/
#guard_msgs in #check Frm.Tag.macOpens_ordinary
/-- info: 'Frm.Tag.macOpens_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Tag.macOpens_ordinary

-- With the same dealt shares, MACs and tags, a layer capped at n tests of MACs that never delivers requests marked last, and
-- delivers others only to duplicate-free sets of at least f+1 parties, realizes F_open with one-sided error 2n·|F|^(−λ) against
-- adversaries making at most n deliveries.
/--
info: Frm.Tag.lastMac_ordinary {Pt F Pb L X O A C : Type} {lam f : Nat} {all : List Pt} {uK : List F} [Lean.Grind.Field F]
  [Frm.Mod F X] [Frm.Mod F O] {w : List (Fin lam → Pt → O)} {pt : Pt → F} (B : Frm.BoxPar Pt X O) {u : List X}
  {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (h : Frm.Tag.Full F all uK w) (j₀ : Pt) (n : Nat)
  (h0 : ∀ (i : Pt), pt i ≠ 0) (h1 : ∀ (i j : Pt), i ≠ j → pt i ≠ pt j) (last : L → Prop)
  (few : (List.filter B.cor all).length ≤ f) (hL : Frm.Lss.Linear F B) (hu : u.Nodup) (hx : ∀ (x : X), x ∈ u) :
  have S := Frm.Lss.shamir (fun x => 0) (fun x => f) pt (fun i => (pt i)⁻¹) fun x => List.filter B.cor all;
  have V := fun r => ¬last r.lab ∧ r.W.Nodup ∧ f + 1 ≤ r.W.length;
  Comp.LeB
    ((Frm.Tag.macShape Pt Pt L X O).cost
      ((Nat × Pt ⊕ A) ⊕ Frm.Tag.MA Pt (Frm.Req Pt L X O × Option (Frm.Mac.Tri Pt Pt O))))
    n (↑n * (↑uK.length)⁻¹ ^ lam + ↑n * (↑uK.length)⁻¹ ^ lam)
    ((Frm.Tag.withMacs B.cor
          (Frm.Mac.partiesV (Frm.Lss.shamir (fun x => 0) (fun x => f) pt (fun i => (pt i)⁻¹) fun x => []) B lam n V)
          (Frm.Tag.macShape Pt Pt L X O)).on
      ((Frm.Mac.shamirDealer f lam pt B.cor all uK u Z).par
        (Frm.Tag.macs F (Frm.Tag.macCode F lam L X) B.cor (Skel.Dist.unif w) (Frm.Mac.keyLaw all uK lam))))
    ((Frm.Tag.sim F (Frm.Tag.macCode F lam L X) B.cor (Skel.Dist.unif w) (Frm.Mac.keyLaw all uK lam)
          (Frm.Tag.macShape Pt Pt L X O) (Nat × Pt ⊕ A) (Frm.Mac.Peek Pt Pt F X ⊕ C)).on
      (((((Frm.Mac.dealSim S B.cor (Frm.Mac.keyLaw all uK lam)
                        (Frm.Mac.dealLaw (Frm.Lss.coins F (Skel.Dist.unif u) f) (Frm.Mac.betaLaw F all all u lam))
                        Z.born).left
                    Unit (List (Pt × Frm.Mac.Msg Pt Pt L X O))).right
                (Frm.Mac.Dlv Pt Pt L X O) Bool).comp
            (Frm.Mac.simV S B.cor lam n V (fun x => none, none) A C)).on
        ((Frm.box B).on Y)))
-/
#guard_msgs in #check Frm.Tag.lastMac_ordinary
/-- info: 'Frm.Tag.lastMac_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Tag.lastMac_ordinary

/-! ## Plain sums (Section 6) -/

-- For any source, the sum protocol over the share dealer, ideal tags and ideal zero-sum pads over W, with corrupt pads named by
-- the adversary, realizes the resource for sums with error 0. This needs corrupt shares hiding the value, honest recovery sets,
-- linear maps, unconditional sums recovered from all rows of W, and a shift-invariant pad distribution.
/--
info: Frm.Sum.padsAll_realizes {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (S : Frm.Lss.Par Pt R K) (co : List Pt → Pt × R → K) (B : Frm.BoxPar Pt X O) (Q' : Frm.Sum.GReq Pt L X O → Prop)
  (d : Skel.Dist O) (hS : S.Hides B.cor) (hQ : S.Quorum B.cor B.Q) (hL : Frm.Lss.Linear K B)
  (hQ' : Frm.Sum.SumSets S co Q') (hd : Frm.Sum.Flat K d) (Z : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 (Frm.Sum.padEngineAll S co B Q' d ((Frm.Lss.deal S B.cor B.x0).on Z))
    ((Frm.Sum.padShift K B.cor (Frm.Lss.Dlv Pt R L X O) Bool ((Frm.Lss.DN Pt X ⊕ A) ⊕ Unit)
          ((Option (R → X) ⊕ C) ⊕ List (Pt × Frm.Lss.Msg Pt R L X O))).comp
      (Frm.Sum.padSim S co B.cor d A C))
    ((Frm.Sum.gbox B Q').on Z)
-/
#guard_msgs in #check Frm.Sum.padsAll_realizes
/-- info: 'Frm.Sum.padsAll_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.padsAll_realizes

-- With at most f corrupt parties, degree-f Shamir sharing at distinct invertible points, and linear maps, unconditional sums
-- among at least f+1 distinct parties, beside openings among at least 2f+1, realize F_sum with error 0. This holds on the
-- ordinary dealer with flat pads over all of W, for any dealable source.
/--
info: Frm.Dl.sums_ordinary {Pt K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {f : Nat}
  {pt inv : Pt → K} {bad : List Pt} {u : List X} (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u) {Y : Frm.Src Pt Pb X A C}
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (B : Frm.BoxPar Pt X O) (Q' : Frm.Sum.GReq Pt L X O → Prop)
  (h : Frm.Dl.Few f pt inv bad B.cor) (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (2 * f + 1) W) (hL : Frm.Lss.Linear K B)
  (hQ' : ∀ (x : Frm.Sum.GReq Pt L X O), Q' x → x.gate = false ∧ Frm.Dl.Big (f + 1) x.r.W) {d : Skel.Dist O}
  (hd : Frm.Sum.Flat K d) :
  Comp.Realizes 0
    (Frm.Sum.padEngineAll (Frm.Dl.sham f pt inv []) (Frm.Sum.coOf (Frm.Dl.sham f pt inv [])) B Q' d
      (Frm.Dl.ordinary f pt inv B.cor u Z))
    ((Frm.Sum.padShift K B.cor (Frm.Lss.Dlv Pt Pt L X O) Bool ((Nat × Pt ⊕ A) ⊕ Unit)
          ((Option (Pt → X) ⊕ C) ⊕ List (Pt × Frm.Lss.Msg Pt Pt L X O))).comp
      (((((Frm.Dl.simO K f B.cor u Z.born).left Unit (List (Pt × Frm.Lss.Msg Pt Pt L X O))).left Empty Empty).right
            (Frm.Lss.Dlv Pt Pt L X O ⊕ Pt × Frm.Sum.GReq Pt L X O) (Bool ⊕ Option O)).comp
        (Frm.Sum.padSim (Frm.Dl.sham f pt inv bad) (Frm.Sum.coOf (Frm.Dl.sham f pt inv [])) B.cor d A C)))
    ((Frm.Sum.gbox B Q').on Y)
-/
#guard_msgs in #check Frm.Dl.sums_ordinary
/-- info: 'Frm.Dl.sums_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.sums_ordinary

-- On a dealable source, with linear maps and at most f corrupt parties, plain unconditional sums among at least f+1 distinct
-- parties and openings among at least 2f+1, run on the ordinary degree-f Shamir dealer over finite X with pairwise pads from a
-- shift-invariant distribution, realize F_sum with error 0.
/--
info: Frm.Sum.sumsPair_ordinary {Pt K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {f : Nat}
  {pt inv : Pt → K} {bad : List Pt} {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv) {d : Skel.Dist O}
  (hd : Frm.Sum.Flat K d) {u : List X} (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u) (B : Frm.BoxPar Pt X O)
  (Q' : Frm.Sum.GReq Pt L X O → Prop) (h : Frm.Dl.Few f pt inv bad B.cor)
  (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (2 * f + 1) W) (hL : Frm.Lss.Linear K B)
  (hQ' : ∀ (x : Frm.Sum.GReq Pt L X O), Q' x → x.gate = false ∧ Frm.Dl.Big (f + 1) x.r.W) :
  Comp.Realizes 0
    (Frm.Sum.padEnginePair (Frm.Dl.sham f pt inv []) (Frm.Sum.coOf (Frm.Dl.sham f pt inv [])) B Q' d
      (Frm.Dl.ordinary f pt inv B.cor u Z))
    (((Frm.Sum.padPair K B.cor d (Frm.Lss.Dlv Pt Pt L X O) Bool ((Nat × Pt ⊕ A) ⊕ Unit)
              ((Option (Pt → X) ⊕ C) ⊕ List (Pt × Frm.Lss.Msg Pt Pt L X O))).comp
          (((Frm.Sum.noName (Frm.Sum.Naming Pt L X O)).right ((Nat × Pt ⊕ A) ⊕ Unit)
                ((Option (Pt → X) ⊕ C) ⊕ List (Pt × Frm.Lss.Msg Pt Pt L X O))).right
            (Frm.Lss.Dlv Pt Pt L X O ⊕ Pt × Frm.Sum.GReq Pt L X O) (Bool ⊕ Option O))).comp
      ((Frm.Sum.padShift K B.cor (Frm.Lss.Dlv Pt Pt L X O) Bool ((Nat × Pt ⊕ A) ⊕ Unit)
            ((Option (Pt → X) ⊕ C) ⊕ List (Pt × Frm.Lss.Msg Pt Pt L X O))).comp
        (((((Frm.Dl.simO K f B.cor u Z.born).left Unit (List (Pt × Frm.Lss.Msg Pt Pt L X O))).left Empty Empty).right
              (Frm.Lss.Dlv Pt Pt L X O ⊕ Pt × Frm.Sum.GReq Pt L X O) (Bool ⊕ Option O)).comp
          (Frm.Sum.padSim (Frm.Dl.sham f pt inv bad) (Frm.Sum.coOf (Frm.Dl.sham f pt inv [])) B.cor d A C))))
    ((Frm.Sum.gbox B Q').on Y)
-/
#guard_msgs in #check Frm.Sum.sumsPair_ordinary
/-- info: 'Frm.Sum.sumsPair_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.sumsPair_ordinary

/-! ## Sums with a product (Section 6) -/

-- Consider a one-time program whose maps read only their slot's records. Suppose shares realize the dealt source with error δ
-- under a sharing that hides corrupt parties and is multiplicative on each request set. Then the protocol opening one value per
-- session, a linear map plus one product of records, with shift-invariant pads summing to zero over W, realizes the ideal
-- execution with error δ.
/--
info: Frm.Sum.prod_onceAll {Pt R K Pb X O A C A' C' : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {δ : Rat}
  {In Sl HX HY : Type} {S : Frm.Lss.Par Pt R K} {co : List Pt → Pt × R → K}
  {Q' : Frm.Sum.GReq Pt (Frm.Lab Sl In) X O → Prop} (hM : Frm.Sum.MultSets S co Q')
  (hq : ∀ (x : Frm.Sum.GReq Pt (Frm.Lab Sl In) X O), Q' x → x.gate = false ∧ Frm.Sum.Quad K x.r.G x.r.fn)
  (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt) (ho : Γ.once = true) (hL : Frm.Sum.Local Γ) (hS : S.Hides P.cor)
  {d : Skel.Dist O} (hd : Frm.Sum.Flat K d) (x0 : X) (uY : List HY) {Z : Frm.Src Pt Pb X A C}
  {Y : Frm.Src Pt Pb (R → X) A' C'} {τ : Comp.Simu A' C' (Frm.Lss.DN Pt X ⊕ A) (Option (R → X) ⊕ C)}
  (h : Comp.Realizes δ Y τ ((Frm.Lss.deal S P.cor x0).on Z)) :
  Comp.Realizes δ
    (Frm.Sum.schemeS Γ Frm.Sum.first P uY
      (Frm.Sum.quadEngineAll K (Frm.Sum.locP S co) P.cor
        (fun x => Q' x ∧ Frm.Sum.GReq.Ok { cor := P.cor, Q := fun x => False, adm := Frm.Rd, x0 := x0 } x) d Y))
    (Frm.Sum.simAll Γ Frm.Sum.first P { cor := P.cor, Q := fun x => False, adm := Frm.Rd, x0 := x0 } Q'
      (Skel.Dist.pure Γ.o0)
      (((τ.left (Frm.Sum.Naming Pt (Frm.Lab Sl In) X O) Unit).right (Pt × Frm.Sum.GReq Pt (Frm.Lab Sl In) X O)
            (Option O)).comp
        ((Frm.Sum.quadShift K P.cor (Frm.Lss.DN Pt X ⊕ A) (Option (R → X) ⊕ C)).comp
          (Frm.Sum.quadSim S (Frm.Sum.locP S co) P.cor d A C))))
    (Frm.ideal Γ P x0 uY Z)
-/
#guard_msgs in #check Frm.Sum.prod_onceAll
/-- info: 'Frm.Sum.prod_onceAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.prod_onceAll

-- Take a dealable source, the ordinary Shamir dealer of degree f, at most f corrupt parties and distinct invertible points.
-- Then unconditional sums of a linear map plus one bilinear product among at least 2f+1 distinct parties, with zero-sum pads
-- over W from a shift-invariant distribution, realize the resource for sums alone with error 0.
/--
info: Frm.Dl.quad_ordinary {Pt K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {f : Nat}
  {pt inv : Pt → K} {bad : List Pt} {cor : Pt → Bool} {u : List X} (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u)
  {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (Q' : Frm.Sum.GReq Pt L X O → Prop)
  (h : Frm.Dl.Few f pt inv bad cor) (x0 : X)
  (hQ' :
    ∀ (x : Frm.Sum.GReq Pt L X O), Q' x → x.gate = false ∧ Frm.Sum.Quad K x.r.G x.r.fn ∧ Frm.Dl.Big (2 * f + 1) x.r.W)
  {d : Skel.Dist O} (hd : Frm.Sum.Flat K d) :
  Comp.Realizes 0
    (Frm.Sum.quadEngineAll K (Frm.Sum.locP (Frm.Dl.sham f pt inv []) (Frm.Sum.coM (Frm.Dl.sham f pt inv []))) cor Q' d
      (Frm.Dl.ordinary f pt inv cor u Z))
    ((((Frm.Dl.simO K f cor u Z.born).left (Frm.Sum.Naming Pt L X O) Unit).right (Pt × Frm.Sum.GReq Pt L X O)
          (Option O)).comp
      ((Frm.Sum.quadShift K cor (Frm.Lss.DN Pt X ⊕ A) (Option (Pt → X) ⊕ C)).comp
        (Frm.Sum.quadSim (Frm.Dl.sham f pt inv bad)
          (Frm.Sum.locP (Frm.Dl.sham f pt inv []) (Frm.Sum.coM (Frm.Dl.sham f pt inv []))) cor d A C)))
    ((Frm.Sum.qbox cor x0 Q').on Y)
-/
#guard_msgs in #check Frm.Dl.quad_ordinary
/-- info: 'Frm.Dl.quad_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.quad_ordinary

-- Local evaluation of a linear map plus one product on degree-f Shamir shares from the ordinary dealer, with uniform
-- coefficients over finite X and pairwise pads of shift-invariant law d, realizes the resource for sums alone on a dealable
-- source with error 0. This holds for unconditional sums among at least 2f+1 distinct parties, at most f corrupt and distinct
-- invertible points. Honest parties receive no outputs.
/--
info: Frm.Sum.quadPair_ordinary {Pt K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {f : Nat}
  {pt inv : Pt → K} {bad : List Pt} {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv) {d : Skel.Dist O}
  (hd : Frm.Sum.Flat K d) {cor : Pt → Bool} {u : List X} (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u)
  (Q' : Frm.Sum.GReq Pt L X O → Prop) (h : Frm.Dl.Few f pt inv bad cor) (x0 : X)
  (hQ' :
    ∀ (x : Frm.Sum.GReq Pt L X O), Q' x → x.gate = false ∧ Frm.Sum.Quad K x.r.G x.r.fn ∧ Frm.Dl.Big (2 * f + 1) x.r.W) :
  Comp.Realizes 0
    (Frm.Sum.quadEnginePair K (Frm.Sum.locP (Frm.Dl.sham f pt inv []) (Frm.Sum.coM (Frm.Dl.sham f pt inv []))) cor Q' d
      (Frm.Dl.ordinary f pt inv cor u Z))
    ((Frm.Sum.quadPairAll K cor d (Nat × Pt ⊕ A) (Option (Pt → X) ⊕ C)).comp
      ((((Frm.Dl.simO K f cor u Z.born).left (Frm.Sum.Naming Pt L X O) Unit).right (Pt × Frm.Sum.GReq Pt L X O)
            (Option O)).comp
        ((Frm.Sum.quadShift K cor (Frm.Lss.DN Pt X ⊕ A) (Option (Pt → X) ⊕ C)).comp
          (Frm.Sum.quadSim (Frm.Dl.sham f pt inv bad)
            (Frm.Sum.locP (Frm.Dl.sham f pt inv []) (Frm.Sum.coM (Frm.Dl.sham f pt inv []))) cor d A C))))
    ((Frm.Sum.qbox cor x0 Q').on Y)
-/
#guard_msgs in #check Frm.Sum.quadPair_ordinary
/-- info: 'Frm.Sum.quadPair_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.quadPair_ordinary

/-! ## Verified sums (Section 6) -/

-- With tags and at most n deliveries, the MAC-based MPC layer realizes the resource for verified sums with error nε. It assumes
-- linear maps reading records below N, honest keys forged with probability ≤ ε, shift-invariant β below N and pads over W, a
-- sharing hiding values from corrupt parties, and sets ungated, duplicate-free, in one committee with recovery coefficients.
/--
info: Frm.Mac.Vs.vsumAll_realizes {Pt Rw K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {lam N : Nat} (B : Frm.BoxPar Pt X O) (hL : Frm.Lss.Linear K B)
  (hN : ∀ (G : List Nat) (φ : (Nat → X) → O), B.adm G φ → ∀ (g : Nat), g ∈ G → g < N)
  {Ω : Skel.Dist (Frm.Mac.Vs.Al Pt K)} {ε : Rat} (hG : Frm.Mac.Vs.Sound' O Ω lam ε) (hε : 0 ≤ ε)
  {D : Skel.Dist (Frm.Mac.Vs.Be Pt X lam)} (hD : Frm.Mac.Vs.Flat' K D N) (n : Nat) (a0 : Frm.Mac.Vs.Al Pt K)
  (Z : Frm.Src Pt Pb X A C) (S : Frm.Lss.Par Pt Rw K) (co : List Pt → Pt × Rw → K) (hS : S.Hides B.cor)
  (hQ : Frm.Sum.SumSets S co (Frm.Mac.Vs.lowQ B)) {d : Skel.Dist (Frm.Mac.Vs.Au Pt lam O)} (hd : Frm.Sum.Flat K d) :
  Comp.Realizes (0 + ↑n * ε) (Frm.Mac.Vs.engine B n a0 Ω D (Frm.Mac.Vs.belowAll S co B d Z))
    (((((Frm.Sum.padShift K B.cor
                      (Frm.Lss.Dlv Pt Rw (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O)) Bool
                      ((Frm.Lss.DN Pt (Frm.Mac.Vs.Au Pt lam X) ⊕ A) ⊕ Unit)
                      ((Option (Rw → Frm.Mac.Vs.Au Pt lam X) ⊕ C) ⊕
                        List
                          (Pt ×
                            Frm.Lss.Msg Pt Rw (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X)
                              (Frm.Mac.Vs.Au Pt lam O)))).comp
                  (Frm.Sum.padSim S co B.cor d A C)).left
              Unit (List (Pt × Frm.Req Pt L X O))).right
          (Frm.Mac.Vs.VQ Pt L X O lam) (Frm.Mac.Vs.VA K X lam)).comp
      (Frm.Mac.Vs.sim B.cor n a0 D A C))
    ((Frm.Ad.vbox B).on Z)
-/
#guard_msgs in #check Frm.Mac.Vs.vsumAll_realizes
/-- info: 'Frm.Mac.Vs.vsumAll_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.Vs.vsumAll_realizes

-- With finite 𝔽, parties, X, O and dealable records, verified sums (uniform MAC keys and β, ordinary-dealer degree-f Shamir
-- sharings, pairwise pads) exceed the simulated resource for verified sums by ≤ n|𝔽|^(−λ) for distinguishers making ≤ n
-- deliveries, given invertible points and differences, ≤ f corrupt parties, openings by ≥ f+1 distinct parties, linear allowed
-- maps reading records below N.
/--
info: Frm.Mac.Vs.vsums_le {Pt F Pb L X O A C : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {lam N f : Nat}
  {pt inv : Pt → F} {B : Frm.BoxPar Pt X O} (U : Frm.Mac.Vs.Lists Pt F X O lam N) {Y : Frm.Src Pt Pb X A C}
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) {bad : List Pt} (h : Frm.Dl.Few f pt inv bad B.cor)
  (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (f + 1) W) (hL : Frm.Lss.Linear F B)
  (hN : ∀ (G : List Nat) (φ : (Nat → X) → O), B.adm G φ → ∀ (g : Nat), g ∈ G → g < N) (n : Nat) :
  Comp.LeB Frm.Mac.Vs.deliveries n (0 + (0 + ↑n * (↑U.fld.length)⁻¹ ^ lam)) (Frm.Mac.Vs.vsums f pt inv B U Z L)
    ((Frm.Mac.Vs.simVsums f pt inv B U Z L bad n).on ((Frm.Ad.vbox B).on Y))
-/
#guard_msgs in #check Frm.Mac.Vs.vsums_le
/-- info: 'Frm.Mac.Vs.vsums_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.Vs.vsums_le

-- Verified sums over a finite field 𝔽 use uniform MAC keys and β, degree-f Shamir sharings from the ordinary dealer, pads over
-- all of W, tags, and parties stopping after n deliveries. With at most f corrupt parties, opening sets of at least f+1
-- distinct parties, and linear maps on records below N, they realize the resource for verified sums with error n|𝔽|^(−λ).
/--
info: Frm.Mac.Vs.vsum_ordinary {Pt Pb L X O A C : Type} {lam N : Nat} {F : Type} [Lean.Grind.Field F] [Frm.Mod F X]
  [Frm.Mod F O] {f : Nat} {pt inv : Pt → F} {bad : List Pt} (B : Frm.BoxPar Pt X O) (h : Frm.Dl.Few f pt inv bad B.cor)
  (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (f + 1) W) (hL : Frm.Lss.Linear F B)
  (hN : ∀ (G : List Nat) (φ : (Nat → X) → O), B.adm G φ → ∀ (g : Nat), g ∈ G → g < N) (n : Nat)
  (U : Frm.Mac.Vs.Lists Pt F X O lam N) {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv) :
  Comp.Realizes (↑n * (↑U.fld.length)⁻¹ ^ lam) (Frm.Mac.Vs.ordinaryVs f pt inv B n U Z)
    (Frm.Mac.Vs.simVs L f pt inv bad B.cor n U Z.born) ((Frm.Ad.vbox B).on Y)
-/
#guard_msgs in #check Frm.Mac.Vs.vsum_ordinary
/-- info: 'Frm.Mac.Vs.vsum_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.Vs.vsum_ordinary

-- Over a finite field F, verified sums realize the resource for verified sums on a dealable source with error 2n|F|^(−λ)
-- against adversaries making at most n deliveries. The protocol uses λ-element MAC keys, degree-f Shamir shares from the
-- ordinary dealer, pairwise pads and ideal uniform tags on acknowledgements, assuming sets of at least f+1 distinct parties, at
-- most f corrupt, distinct invertible points, and linear maps.
/--
info: Frm.Tag.sums_ordinary {Pt F Pb L X O A C : Type} {lam N : Nat} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O]
  {f : Nat} {pt inv : Pt → F} {B : Frm.BoxPar Pt X O} (U : Frm.Mac.Vs.Lists Pt F X O lam N) {Y : Frm.Src Pt Pb X A C}
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) {w : List (Fin lam → Unit → O)} (r₀ : Frm.Req Pt L X O) {bad : List Pt}
  (hw : Frm.Tag.Full F U.pts U.fld w) (j₀ : Pt) (h : Frm.Dl.Few f pt inv bad B.cor)
  (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (f + 1) W) (hL : Frm.Lss.Linear F B)
  (hN : ∀ (G : List Nat) (φ : (Nat → X) → O), B.adm G φ → ∀ (g : Nat), g ∈ G → g < N) (n : Nat) :
  Comp.LeB
    ((Frm.Tag.sumShape F lam r₀).cost
      (((Frm.Lss.Dlv Pt Pt (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O) ⊕
            Pt × Frm.Sum.GReq Pt (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O)) ⊕
          ((Nat × Pt ⊕ A) ⊕ Unit) ⊕
            Frm.Sum.PKey Pt (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O)) ⊕
        Frm.Tag.MA Pt (Frm.Req Pt L X O)))
    n (↑n * (↑U.fld.length)⁻¹ ^ lam + 0 + (0 + (0 + ↑n * (↑U.fld.length)⁻¹ ^ lam))) (Frm.Tag.sums U Z r₀ f pt inv B w)
    ((Frm.Tag.sim F (Frm.Tag.sumCode F lam Pt L X) B.cor (Skel.Dist.unif w) (Frm.Mac.keyLaw U.pts U.fld lam)
          (Frm.Tag.sumShape F lam r₀)
          ((Frm.Lss.Dlv Pt Pt (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O) ⊕
              Pt × Frm.Sum.GReq Pt (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O)) ⊕
            ((Nat × Pt ⊕ A) ⊕ Unit) ⊕
              Frm.Sum.PKey Pt (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O))
          ((Bool ⊕ Option (Frm.Mac.Vs.Au Pt lam O)) ⊕
            ((Option (Pt → Frm.Mac.Vs.Au Pt lam X) ⊕ C) ⊕
                List (Pt × Frm.Lss.Msg Pt Pt (Frm.Req Pt L X O) (Frm.Mac.Vs.Au Pt lam X) (Frm.Mac.Vs.Au Pt lam O))) ⊕
              Option (Frm.Mac.Vs.Au Pt lam O))).on
      ((Frm.Mac.Vs.simVsums f pt inv B U Z L bad n).on ((Frm.Ad.vbox B).on Y)))
-/
#guard_msgs in #check Frm.Tag.sums_ordinary
/-- info: 'Frm.Tag.sums_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Tag.sums_ordinary

-- Over a finite field F, assume nonzero distinct points, corrupt parties among at most f, allowed sets of at least 2f+1
-- distinct parties, and linear maps reading records below N. Then the MPC layer with λ MAC tags per party, the ordinary dealer
-- on dealable records, uniform pairwise pads and ideal tags, stopping after n deliveries of sums, realizes the resource for
-- openings and verified sums with error n·|F|^(−λ).
/--
info: Frm.Mac.Vs.mix_ordinary {Pt Pb L X O A C : Type} {lam N : Nat} (sum : L → Bool) {F : Type} [Lean.Grind.Field F]
  [Frm.Mod F X] [Frm.Mod F O] {f : Nat} {pt inv : Pt → F} {B : Frm.BoxPar Pt X O} (U : Frm.Mac.Vs.Lists Pt F X O lam N)
  {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (n : Nat) {bad : List Pt}
  (h : Frm.Dl.Few f pt inv bad B.cor) (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (2 * f + 1) W) (hL : Frm.Lss.Linear F B)
  (hN : ∀ (G : List Nat) (φ : (Nat → X) → O), B.adm G φ → ∀ (g : Nat), g ∈ G → g < N) :
  Comp.Realizes (0 + ↑n * (↑U.fld.length)⁻¹ ^ lam) (Frm.Mac.Vs.mixed sum f pt inv B U Z n)
    (Frm.Mac.Vs.simMixed sum f pt inv B U Z n bad) ((Frm.Ad.W.mbox sum B).on Y)
-/
#guard_msgs in #check Frm.Mac.Vs.mix_ordinary
/-- info: 'Frm.Mac.Vs.mix_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.Vs.mix_ordinary

/-! ## Conditional sums (Section 6) -/

-- Over any source, with masks for claims drawn from D and zero-sum pads over all of W, the MPC layer for conditional sums on a
-- dealer whose randomness the adversary may set realizes the resource for sums with error 0. This holds when plain openings are
-- disabled, maps are linear, corrupt rows hide values, the mask product is bilinear, claims are masked, and sets allow
-- multiplicative recovery.
/--
info: Frm.Sum.gateAll_realizes {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {M U : Type}
  [Frm.Mod K M] {D : Skel.Dist U} {d : Skel.Dist O} (V : Frm.Sum.Cover K U M D d) (γ : Frm.Sum.GReq Pt L X O → Nat)
  (S : Frm.Lss.Par Pt R K) (co : List Pt → Pt × R → K) (B : Frm.BoxPar Pt X O) (Q' : Frm.Sum.GReq Pt L X O → Prop)
  (hD : D.mass = 1) (hd : Frm.Sum.Flat K d) (hQ : ∀ (W : List Pt), ¬B.Q W) (hL : Frm.Lss.Linear K B)
  (hS : S.Hides B.cor) (hV : Frm.Sum.Bilinear V) (hC : Frm.Sum.Covered V γ Q') (hM : Frm.Sum.MultSets S co Q')
  (Z : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 (Frm.Sum.gateEngineAll V γ S co B Q' ((Frm.Lss.deal S B.cor (B.x0, V.m0)).on (Frm.Sum.covered V Z)))
    (Frm.Sum.gateSimAll V γ S co B.cor A C) ((Frm.Sum.gbox B Q').on Z)
-/
#guard_msgs in #check Frm.Sum.gateAll_realizes
/-- info: 'Frm.Sum.gateAll_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.gateAll_realizes

-- On the ordinary Shamir dealer of degree f, with at most f corrupt parties, over finite K and X, the MPC layer for conditional
-- sums with pads over all of W realizes the resource for sums with error 0 for outputs in Kˡ. Sets have at least 2f+1 distinct
-- parties and plain openings are disabled. A conditional request has at most n claims, an in-range read condition index, and a
-- set fixed by that index.
/--
info: Frm.Sum.vec_gate_ordinary {K X : Type} [Lean.Grind.Field K] {l N : Nat} {Pt Pb L A C : Type} [Frm.Mod K X] {f n : Nat}
  {pt inv : Pt → K} {bad : List Pt} {D : Skel.Dist (Fin l → Frm.Sum.Covers K N (n * l))} (hD : Frm.Sum.Flat K D)
  {d : Skel.Dist (Fin l → K)} (hd : Frm.Sum.Flat K d) (γ : Frm.Sum.GReq Pt L X (Fin l → K) → Nat) (Wof : Nat → List Pt)
  (B : Frm.BoxPar Pt X (Fin l → K)) (h : Frm.Dl.Few f pt inv bad B.cor) (hQ : ∀ (W : List Pt), ¬B.Q W)
  (hL : Frm.Lss.Linear K B) {w : List (X × (Fin l → Fin (n * l) → K))} (hn : w.Nodup)
  (hm : ∀ (x : X × (Fin l → Fin (n * l) → K)), x ∈ w) {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv) :
  Comp.Realizes 0
    (Frm.Sum.gateEngineAll (Frm.Sum.vecCover hD d) γ (Frm.Dl.sham f pt inv []) (Frm.Sum.coM (Frm.Dl.sham f pt inv [])) B
      (Frm.Sum.VecSets f N n γ Wof)
      (Frm.Dl.ordinary f pt inv B.cor w (Frm.Dl.maskBorn Y Z D fun a g x => (x, (Frm.Sum.vecCover hD d).cov a g))))
    (((((Frm.Dl.simO K f B.cor w Z.born).left
                  (Frm.Sum.Naming Pt (Frm.Sum.GReq Pt L X (Fin l → K) × Bool) (X × (Fin l → Fin (n * l) → K))
                    (Fin l → K))
                  Unit).right
              (Pt ×
                Frm.Sum.GReq Pt (Frm.Sum.GReq Pt L X (Fin l → K) × Bool) (X × (Fin l → Fin (n * l) → K)) (Fin l → K))
              (Option (Fin l → K))).right
          Empty Empty).comp
      (Frm.Sum.gateSimAll (Frm.Sum.vecCover hD d) γ (Frm.Dl.sham f pt inv bad) (Frm.Sum.coM (Frm.Dl.sham f pt inv []))
        B.cor A C))
    ((Frm.Sum.gbox B (Frm.Sum.VecSets f N n γ Wof)).on Y)
-/
#guard_msgs in #check Frm.Sum.vec_gate_ordinary
/-- info: 'Frm.Sum.vec_gate_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.vec_gate_ordinary

-- With at most f corrupt parties and every allowed set of at least 2f+1 distinct parties, conditional sums with pairwise pads,
-- on the ordinary dealer of values and masks over a finite value set, realize F_sum on the source with error 0. The maps must
-- be linear, the masks must satisfy the conditions for masking claims, and plain openings must be allowed on no set.
/--
info: Frm.Sum.gatePair_ordinary {Pt K Pb L X M U O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {f : Nat}
  {pt inv : Pt → K} {bad : List Pt} {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv) {d : Skel.Dist O}
  (hd : Frm.Sum.Flat K d) [Frm.Mod K M] {D : Skel.Dist U} (V : Frm.Sum.Cover K U M D d)
  (γ : Frm.Sum.GReq Pt L X O → Nat) (B : Frm.BoxPar Pt X O) (Q' : Frm.Sum.GReq Pt L X O → Prop)
  (h : Frm.Dl.Few f pt inv bad B.cor) (hD : D.mass = 1) (hQ : ∀ (W : List Pt), ¬B.Q W) (hL : Frm.Lss.Linear K B)
  (hV : Frm.Sum.Bilinear V) (hC : Frm.Sum.Covered V γ Q')
  (hQ' : ∀ (x : Frm.Sum.GReq Pt L X O), Q' x → Frm.Dl.Big (2 * f + 1) x.r.W) {w : List (X × M)} (hn : w.Nodup)
  (hm : ∀ (x : X × M), x ∈ w) :
  Comp.Realizes 0
    (Frm.Sum.gateEnginePair V γ (Frm.Dl.sham f pt inv []) (Frm.Sum.coM (Frm.Dl.sham f pt inv [])) B Q'
      (Frm.Dl.ordinary f pt inv B.cor w (Frm.Dl.maskBorn Y Z D fun a g x => (x, V.cov a g))))
    (((Frm.Sum.quadPairAll K B.cor d (Nat × Pt ⊕ A) (Option (Pt → X × M) ⊕ C)).right Empty Empty).comp
      (((((Frm.Dl.simO K f B.cor w Z.born).left (Frm.Sum.Naming Pt (Frm.Sum.GReq Pt L X O × Bool) (X × M) O) Unit).right
                (Pt × Frm.Sum.GReq Pt (Frm.Sum.GReq Pt L X O × Bool) (X × M) O) (Option O)).right
            Empty Empty).comp
        (Frm.Sum.gateSimAll V γ (Frm.Dl.sham f pt inv bad) (Frm.Sum.coM (Frm.Dl.sham f pt inv [])) B.cor A C)))
    ((Frm.Sum.gbox B Q').on Y)
-/
#guard_msgs in #check Frm.Sum.gatePair_ordinary
/-- info: 'Frm.Sum.gatePair_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.gatePair_ordinary

/-! ## Generation of shares (Section 6) -/

-- Take a dealable source over a finite module, with f ≤ deg. An ordinary Shamir dealer draws uniform degree-deg coefficients
-- when a record is created and shows corrupt parties their shares. With error 0 and an explicit simulator, it realizes the
-- dealing protocol over that source in which the adversary sets the coefficients.
/--
info: Frm.Dl.dealt {K Pb X O : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {a : Frm.Arr.Arr}
  (w : Frm.Arr.World a) (E : Frm.Arr.Env a K X O) {A C : Type} (hf : a.f ≤ a.deg) {u : List X} (hn : u.Nodup)
  (hm : ∀ (x : X), x ∈ u) (Y : Frm.Src (Fin a.N) Pb X A C) (Z : Frm.Dl.Born Y.init Y.hon Y.adv) :
  Comp.Realizes 0 (Frm.Dl.dealerG (Frm.Arr.sh a w E) (Frm.Arr.cor a w) (Frm.Lss.coins K (Skel.Dist.unif u) a.deg) Z)
    (Frm.Dl.simG (Fin a.N) (Frm.Arr.cor a w) (Frm.Lss.coins K (Skel.Dist.unif u) a.deg) Z.born)
    ((Frm.Lss.deal (Frm.Arr.sh a w E) (Frm.Arr.cor a w) 0).on Y)
-/
#guard_msgs in #check Frm.Dl.dealt
/-- info: 'Frm.Dl.dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.dealt

-- Over a finite field K, a source drawing uniform k, γ, μ per slot and releasing the openings kγ and γx − μ, with a slot
-- released only once its opening is fixed correctly and kγ ≠ 0, realizes with error 0 the standard ECDSA source of n
-- presignatures (k, k⁻¹, k⁻¹x), with k uniform nonzero and x uniform nonzero.
/--
info: Frm.Inv.ecdsa_source {Pt K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} (n : Nat)
  (hu : Frm.Inv.All u) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) :
  Comp.Realizes 0 ((Frm.Inv.ecdsaRound u g conv pt hs).box n) ((Frm.Inv.ecdsaRound u g conv pt hs).simu n)
    ((Frm.Inv.ecdsaLate u g conv pt hs).src n)
-/
#guard_msgs in #check Frm.Inv.ecdsa_source
/-- info: 'Frm.Inv.ecdsa_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_source

-- Over a finite field K, a source drawing uniform ρ, μ per slot and releasing the opening ρx − μ, with a slot released only
-- once that opening is fixed correctly, realizes with error 0 the standard source of n records (ρ, ρx) with ρ uniform and the
-- key x uniform in K.
/--
info: Frm.Inv.bb_source {Pt K G G₂ In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {u : List K} (n : Nat)
  (hu : Frm.Inv.All u) (g₂ : G₂) (pt : In → HX) (g : G) (sc : In → HY → K) :
  Comp.Realizes 0 ((Frm.Inv.bbRound u g₂ pt g sc).box n) ((Frm.Inv.bbRound u g₂ pt g sc).simu n)
    ((Frm.Inv.bbCls u g₂ pt g sc).src n)
-/
#guard_msgs in #check Frm.Inv.bb_source
/-- info: 'Frm.Inv.bb_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bb_source

-- On any dealable source with values in a finite module, a dealer that draws uniform coins separately for each of m committees
-- realizes the dealing resource over that source with error 0. This requires every party's committee to be numbered below m and
-- the scheme to hide the value on corrupt rows.
/--
info: Frm.Dl.dealerN_realizes {Pt R K Pb X A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] {S : Frm.Lss.Par Pt R K}
  {cor : Pt → Bool} {x0 : X} {m : Nat} (Y : Frm.Src Pt Pb X A C) (Z : Frm.Dl.Born Y.init Y.hon Y.adv)
  (hc : ∀ (i : Pt), S.com i < m) (hS : S.Hides cor) {u : List X} (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u) :
  Comp.Realizes 0 (Frm.Dl.dealerN S cor (Frm.Dl.coinsN S u m) Z) (Frm.Dl.simN R cor m (Frm.Dl.coinsN S u m) Z.born)
    ((Frm.Lss.deal S cor x0).on Y)
-/
#guard_msgs in #check Frm.Dl.dealerN_realizes
/-- info: 'Frm.Dl.dealerN_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.dealerN_realizes

-- Let a dealer have empty public data for slots, and let a key map invert its key value. Suppose a round of share generation
-- for n slots couples: its draws couple with the simulator's published values and the dealer's slot distribution. Then it
-- realizes the standard source with error 0, with a simulator that samples the published values without the key.
/--
info: Frm.Inv.box_std {Pt Ky Pk In X O HX HY Ω Z : Type} {D : Frm.Inv.Cls Ky Pk Unit In X O HX HY} {key : X → Ky}
  (hk : ∀ (k : Ky), key (D.kval k) = k) (n : Nat) {B : Frm.Inv.Round D Ω Z} (hB : B.Couples) :
  Comp.Realizes 0 (B.box n) ((B.simu n).comp (Frm.Inv.toStd Pt Pk)) (D.stdSrc key n)
-/
#guard_msgs in #check Frm.Inv.box_std
/-- info: 'Frm.Inv.box_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.box_std

-- Over a finite field, the ECDSA round that draws uniform k, γ, μ and leaks (kγ, γx − μ) couples exactly, for every key x, with
-- a simulated leak z independent of the key and an independent ideal presignature (k′, k′⁻¹, k′⁻¹x, 0) with k′ uniform nonzero.
-- Whenever kγ ≠ 0, the presignature equals (k, γ/(kγ), (μ+z₂)/(kγ), 0). When kγ = 0 it is unconstrained.
/--
info: Frm.Inv.ecdsa_couples {K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} (hu : Frm.Inv.All u) (g : G)
  (conv : G → K) (pt : In → HX) (hs : HY → K) : (Frm.Inv.ecdsaRound u g conv pt hs).Couples
-/
#guard_msgs in #check Frm.Inv.ecdsa_couples
/-- info: 'Frm.Inv.ecdsa_couples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_couples

-- Over a finite field, the Boneh–Boyen round draws uniform ρ, μ and leaks ρx − μ. For every key x it couples exactly with a
-- uniform simulated leak z and an independent ideal slot (ρ′, ρ′x, 0, 0), where ρ′ is uniform. Under this coupling z is the
-- leak and the slot equals (ρ, μ+z, 0, 0).
/--
info: Frm.Inv.bb_couples {K G G₂ In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {u : List K}
  (hu : Frm.Inv.All u) (g₂ : G₂) (pt : In → HX) (g : G) (sc : In → HY → K) : (Frm.Inv.bbRound u g₂ pt g sc).Couples
-/
#guard_msgs in #check Frm.Inv.bb_couples
/-- info: 'Frm.Inv.bb_couples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.bb_couples

-- Over a finite field and for every distribution of keys, four rounds couple exactly with a uniform simulated leak and an
-- independent slot. Three draw uniform ρ, μ and leak ρx − μ, for the slots (ρ, ρx), (ρ, ρx, θ) and (ρ, ρx, θ, s) with uniform
-- θ and s. The fourth, on the key (x, y), draws uniform θ, ρ, ν, μ and leaks θy − ν and ρ(x + θy) − μ, for the slot (θ, ρ,
-- ρ(x + θy)).
/--
info: Frm.Inv.masked_couple {K G G₂ In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {u : List K} (g₂ : G₂)
  (pt : In → HX) (hu : Frm.Inv.All u) (gen : Skel.Dist K) (gen₂ : Skel.Dist (K × K)) (g : G) (sc : In → HY → K)
  (B : In → HY → G) (B' : In → HY → K → G) :
  ((Frm.Inv.bbRound u g₂ pt g sc).keys gen).Couples ∧
    ((Frm.Inv.bbsRound u g₂ pt B).keys gen).Couples ∧
      ((Frm.Inv.bbsPlusRound u g₂ pt B').keys gen).Couples ∧ ((Frm.Inv.bbFullRound u g₂ pt g sc).keys gen₂).Couples
-/
#guard_msgs in #check Frm.Inv.masked_couple
/-- info: 'Frm.Inv.masked_couple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.masked_couple

-- Over a finite field, n runs of these rounds on the box realize with error 0 the sources that bb_weak (keys x ≠ 0), the
-- depth-two halves of bbs_secure and bbsPlus_secure, and bbStd_secure and bbStar_secure (keys x, y ≠ 0) assume.
/--
info: Frm.Inv.masked_sources {Pt K G G₂ In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {u : List K}
  (g₂ : G₂) (pt : In → HX) (hu : Frm.Inv.All u) (n : Nat) (g : G) (sc : In → HY → K) (B : In → HY → G)
  (B' : In → HY → K → G) :
  have R₁ := (Frm.Inv.bbRound u g₂ pt g sc).keys (Skel.Dist.unif (Frm.Inv.nz u));
  have R₂ := Frm.Inv.bbsRound u g₂ pt B;
  have R₃ := Frm.Inv.bbsPlusRound u g₂ pt B';
  have R₄ := (Frm.Inv.bbFullRound u g₂ pt g sc).keys (Frm.Inv.bbStdCls u g₂ pt g sc).gen;
  Comp.Realizes 0 (R₁.box n) ((R₁.simu n).comp (Frm.Inv.toStd Pt G₂))
      (((Frm.Inv.bbCls u g₂ pt g sc).keys (Skel.Dist.unif (Frm.Inv.nz u))).stdSrc (fun x => x.fst) n) ∧
    Comp.Realizes 0 (R₂.box n) (R₂.simu n) ((Frm.Inv.bbsTwoCls u g₂ pt B).src n) ∧
      Comp.Realizes 0 (R₃.box n) (R₃.simu n) ((Frm.Inv.bbsCls u g₂ pt B').src n) ∧
        Comp.Realizes 0 (R₄.box n) (R₄.simu n) ((Frm.Inv.bbStdCls u g₂ pt g sc).src n)
-/
#guard_msgs in #check Frm.Inv.masked_sources
/-- info: 'Frm.Inv.masked_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.masked_sources

-- With uniform coins over a finite X, the ordinary dealer's degree-f Shamir shares of the round resource's n records realize
-- with error 0 the Shamir dealing over the standard source with n records. This holds provided the round couples with the slot
-- distribution, keys are recoverable from their values, corrupt parties lie in a list of length ≤ f, and points and their
-- differences are invertible.
/--
info: Frm.Dl.box_shared {Pt Ky Pk In X O HX HY Ω Z : Type} {D : Frm.Inv.Cls Ky Pk Unit In X O HX HY} (B : Frm.Inv.Round D Ω Z)
  (n : Nat) {K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] {key : X → Ky} (hk : ∀ (k : Ky), key (D.kval k) = k)
  (hB : B.Couples) {f : Nat} {pt inv : Pt → K} {bad : List Pt} {cor : Pt → Bool} (h : Frm.Dl.Few f pt inv bad cor)
  {u : List X} (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u) (x0 : X) :
  Comp.Realizes 0 (Frm.Dl.ordinary f pt inv cor u (Frm.Dl.boxBorn B n))
    ((Frm.Dl.simO K f cor u (Frm.Dl.boxBorn B n).born).comp
      (((B.simu n).comp (Frm.Inv.toStd Pt Pk)).right (Frm.Lss.DN Pt X) (Option (Pt → X))))
    ((Frm.Lss.deal (Frm.Dl.sham f pt inv bad) cor x0).on (D.stdSrc key n))
-/
#guard_msgs in #check Frm.Dl.box_shared
/-- info: 'Frm.Dl.box_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.box_shared

-- Take a dealable source whose records created by the adversary have indices below n, and a single linear sharing whose corrupt
-- rows are independent of the value. If the coins U are one-sidedly ε-close to U shifted by the mask of each such value, then
-- the dealer with coins U realizes the dealing over that source with error n·ε.
/--
info: Frm.Dl.dealer_near {Pt R K Pb X A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] {S : Frm.Lss.Par Pt R K}
  {cor : Pt → Bool} {U : Skel.Dist (Nat → X)} {x0 : X} {ε : Rat} {n : Nat} (Y : Frm.Src Pt Pb X A C)
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (hc : ∀ (i : Pt), S.com i = 0) (hS : S.Hides cor) (hε : 0 ≤ ε) {J : Y.σ → Prop}
  (hB : Frm.Dl.Bounded Z n (Frm.Dl.Near S U ε) J) :
  Comp.Realizes (↑n * ε) (Frm.Dl.dealerG S cor U Z) (Frm.Dl.simG R cor U Z.born) ((Frm.Lss.deal S cor x0).on Y)
-/
#guard_msgs in #check Frm.Dl.dealer_near
/-- info: 'Frm.Dl.dealer_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.dealer_near

-- Consider openings of linear maps of the key alone (standard source, no further records) using replicated shares with n sets
-- of at most f parties, corrupt parties inside one set, ideal authenticated messages, and quorums of at least 2f+1 distinct
-- parties. Over any commutative ring they realize F_open with error (n−1)·ε if the coins are one-sidedly ε-close to their shift
-- by each key.
/--
info: Frm.Dl.rep_realizes {Pt K Pb X O L : Type} {n f t : Nat} {sets : Nat → List Pt} [Lean.Grind.CommRing K] [Frm.Mod K X]
  [Frm.Mod K O] {B : Frm.BoxPar Pt X O} (h : Frm.Dl.Covers n f sets t B.cor B.Q) (hL : Frm.Lss.Linear K B)
  {d gen : Skel.Dist X} {ε : Rat} (hε : 0 ≤ ε) (hd : ∀ (k : X), gen.Supp k → Frm.Dl.Slides K ε d k) (pub : X → Pb)
  (mk : List Pt → Pb) :
  Comp.Realizes (↑(n - 1) * ε) (Frm.Dl.repLayer K L n sets B d gen pub mk) (Frm.Dl.repSim K L O n sets t B.cor d pub mk)
    ((Frm.box B).on (Frm.Std.stdSrc gen pub (fun x => Skel.Dist.pure B.x0) mk 0))
-/
#guard_msgs in #check Frm.Dl.rep_realizes
/-- info: 'Frm.Dl.rep_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.rep_realizes

-- The same openings on J replicated shares, with tags that are uniform values among m+1 for each sender, receiver, whole
-- message and message number in place of ideal tags, realize F_open with error n/(m+1) + (J−1)·ε for n deliveries, over any
-- commutative ring and for any target module.
/--
info: Frm.Tag.rep_tags {Pt K Pb X O L : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {J f t : Nat}
  {sets : Nat → List Pt} {B : Frm.BoxPar Pt X O} (h : Frm.Dl.Covers J f sets t B.cor B.Q) (hL : Frm.Lss.Linear K B)
  {d : Skel.Dist X} (m : Nat) {gen : Skel.Dist X} {ε : Rat} (hε : 0 ≤ ε)
  (hd : ∀ (k : X), gen.Supp k → Frm.Dl.Slides K ε d k) (pub : X → Pb) (mk : List Pt → Pb) (n : Nat) :
  Comp.LeB
    ((Frm.Tag.openShape Pt Nat L X O).cost ((Nat × Pt ⊕ Frm.Std.SA Pt) ⊕ Frm.Tag.MA Pt (Frm.Lss.Msg Pt Nat L X O))) n
    (↑n * (↑(m + 1))⁻¹ + ↑(J - 1) * ε) (Frm.Tag.repOpens K L m J sets B d gen pub mk)
    ((Frm.Tag.simValues m B.cor (Frm.Tag.openShape Pt Nat L X O) (Nat × Pt ⊕ Frm.Std.SA Pt)
          (Option (Nat → X) ⊕ Pb ⊕ Bool)).on
      ((Frm.Dl.repSim K L O J sets t B.cor d pub mk).on
        ((Frm.box B).on (Frm.Std.stdSrc gen pub (fun x => Skel.Dist.pure B.x0) mk 0))))
-/
#guard_msgs in #check Frm.Tag.rep_tags
/-- info: 'Frm.Tag.rep_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Tag.rep_tags

/-! ## Online variants (Section 6) -/

-- For any program and source, the protocol over openings released once a quorum's honest members ask, with resettable parties
-- whose state the adversary may copy, exactly realizes Exec under acceptance rule P′, provided allowed maps read only their
-- records, two usable quorums share an honest non-resettable party on one-time slots, and P′ accepts every input approved as
-- required.
/--
info: Frm.Late.quorum_realizes {Pt Pb In Sl X O HX HY A C : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P P' : Frm.Pol Pt)
  (Z : Frm.Late.Par Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (hM : Frm.Late.Meets Γ P Z)
  (hP : Frm.Late.Counts Γ.once In P P' Z) (uY : List HY) (S : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 (Frm.Late.scheme Γ P Z uY ((Frm.Late.qbox B Z.quo).on S)) (Frm.Late.sim Γ P Z B A C)
    (Frm.ideal Γ P' B.x0 uY S)
-/
#guard_msgs in #check Frm.Late.quorum_realizes
/-- info: 'Frm.Late.quorum_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.quorum_realizes

-- Take a program on one-time slots whose maps and the resource's allowed maps read only named records, each step claimed, a sum
-- or a conditional sum. If an MPC layer realizes the resource for conditional sums over the source with masks from D with error
-- δ, and the masks hide later sums, the protocol over it and H realizes Exec over the masked source with error δ.
/--
info: Frm.Sum.gated_realizes {Pt Pb In Sl X X₀ U O HX HY A C A' C' : Type} {δ : Rat} (Γ : Frm.Prg Pt Pb In Sl X O HX HY)
  (kind : Nat → Frm.Sum.Kind) (P : Frm.Pol Pt) (h1 : Γ.once = true) (hL : Frm.Sum.Local Γ) (B : Frm.BoxPar Pt X O)
  (hc : B.cor = P.cor) (hB : Frm.Sum.Reads B) (Q' : Frm.Sum.GReq Pt (Frm.Lab Sl In) X O → Prop) (uY : List HY)
  (d : Skel.Dist O) {R : Comp.Res (Frm.Sum.GH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {σ :
    Comp.Simu A' C' ((Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Sum.GN Pt (Frm.Lab Sl In) X O) ⊕ A)
      ((Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Frm.Sum.GD Pt (Frm.Lab Sl In) X O) ⊕ C)}
  {D : Skel.Dist U} {emb : U → Nat → X₀ → X} (M : Frm.Sum.Masked Γ kind D emb B.x0 d) {S : Frm.Src Pt Pb X₀ A C}
  (h : Comp.Realizes δ R σ ((Frm.Sum.gbox B Q').on (Frm.Sum.withMask S D emb))) :
  Comp.Realizes δ (Frm.Sum.schemeS Γ kind P uY R) (Frm.Sum.simAll Γ kind P B Q' d σ)
    (Frm.ideal Γ P B.x0 uY (Frm.Sum.withMask S D emb))
-/
#guard_msgs in #check Frm.Sum.gated_realizes
/-- info: 'Frm.Sum.gated_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.gated_realizes

-- Take a program on one-time slots whose maps and the resource's allowed maps read only named records, step 1 a sum and every
-- later step a conditional sum. If an MPC layer realizes the resource for conditional sums over the source with error δ, the
-- protocol over it and H realizes Exec of the program and the source with error δ, with no masking assumption.
/--
info: Frm.Sum.sum_once {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  (h1 : Γ.once = true) (hL : Frm.Sum.Local Γ) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : Frm.Sum.Reads B)
  (Q' : Frm.Sum.GReq Pt (Frm.Lab Sl In) X O → Prop) (uY : List HY)
  {R : Comp.Res (Frm.Sum.GH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {σ :
    Comp.Simu A' C' ((Frm.BN Pt (Frm.Lab Sl In) X O ⊕ Frm.Sum.GN Pt (Frm.Lab Sl In) X O) ⊕ A)
      ((Frm.BD Pt (Frm.Lab Sl In) X O ⊕ Frm.Sum.GD Pt (Frm.Lab Sl In) X O) ⊕ C)}
  {S : Frm.Src Pt Pb X A C} (h : Comp.Realizes δ R σ ((Frm.Sum.gbox B Q').on S)) :
  Comp.Realizes δ (Frm.Sum.schemeS Γ Frm.Sum.first P uY R)
    (Frm.Sum.simAll Γ Frm.Sum.first P B Q' (Skel.Dist.pure Γ.o0) σ) (Frm.ideal Γ P B.x0 uY S)
-/
#guard_msgs in #check Frm.Sum.sum_once
/-- info: 'Frm.Sum.sum_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.sum_once

-- Let masks u(g,k), g<N, k<n, be drawn independently from μ. Assume μ and d have total probability 1, μ is invariant under
-- bump(·,δ), and d is invariant under adding y. Suppose each slot a with a set reads record γ(a)<N, and a's maps at sum steps
-- k≥2 add δ when mask (γ(a),k) is bumped by δ. Suppose also that other slots' and earlier steps' maps ignore the bump. Then Γ,
-- with a row of n masks attached to each record, is masked in the paper's sense.
/--
info: Frm.Sum.Own.suffices {Pt Pb In Sl X₀ M O HX HY : Type} {N n : Nat} {Γ : Frm.Prg Pt Pb In Sl (X₀ × (Fin n → M)) O HX HY}
  {kind : Nat → Frm.Sum.Kind} {bump : M → O → M} {add : O → O → O} {γ : Sl → Nat} (h : Frm.Sum.Own Γ kind bump add γ N)
  {μ : Skel.Dist M} (hμ : μ.mass = 1) (flat : ∀ (δ : O), Comp.Ad.Pres μ fun x => bump x δ) {d : Skel.Dist O}
  (mass : d.mass = 1) (hide : ∀ (y : O) (G : O → Rat), (d.E fun δ => G (add y δ)) = d.E G) (z : M)
  (x0 : X₀ × (Fin n → M)) : Nonempty (Frm.Sum.Masked Γ kind (Frm.Sum.masks μ z N n) Frm.Sum.beside x0 d)
-/
#guard_msgs in #check Frm.Sum.Own.suffices
/-- info: 'Frm.Sum.Own.suffices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.Own.suffices

-- Suppose an MPC layer realizes with error δ the resource for openings with delivery by quorums over a source, with P's corrupt
-- set and allowed maps reading only their records; on one-time slots any two usable quorums share an honest non-resettable
-- party; and honest quorum approvals give acceptance under P′. Then the online variant realizes Exec(Γ,P′,S) with error δ.
/--
info: Frm.Late.quorum_engine {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat} (Γ : Frm.Prg Pt Pb In Sl X O HX HY)
  (P P' : Frm.Pol Pt) (Z : Frm.Late.Par Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads)
  (hM : Frm.Late.Meets Γ P Z) (hP : Frm.Late.Counts Γ.once In P P' Z) (uY : List HY) (S : Frm.Src Pt Pb X A C)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {σ : Comp.Simu A' C' (Frm.Late.QN Pt (Frm.Lab Sl In) X O ⊕ A) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C)}
  (h : Comp.Realizes δ R σ ((Frm.Late.qbox B Z.quo).on S)) :
  Comp.Realizes δ (Frm.Late.scheme Γ P Z uY R) (Frm.Late.simOn Γ P Z B σ) (Frm.ideal Γ P' B.x0 uY S)
-/
#guard_msgs in #check Frm.Late.quorum_engine
/-- info: 'Frm.Late.quorum_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.quorum_engine

-- Suppose an MPC layer realizes F_open over a source with error δ, with P's corrupt set and allowed maps reading only their
-- records, delivery requires the whole set, and on one-time slots any two usable sets share an honest non-resettable party.
-- Then the online variant with late signer sets and resets realizes Exec(Γ,P,S) with error δ.
/--
info: Frm.Late.late_engine {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat} (Γ : Frm.Prg Pt Pb In Sl X O HX HY)
  (P : Frm.Pol Pt) (Z : Frm.Late.Par Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads)
  (hq : Z.quo = Frm.Late.whole) (hM : Frm.Late.Meets Γ P Z) (uY : List HY) (S : Frm.Src Pt Pb X A C)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {σ : Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C)}
  (h : Comp.Realizes δ R σ ((Frm.box B).on S)) :
  Comp.Realizes δ (Frm.Late.scheme Γ P Z uY R)
    (Frm.Late.simOn Γ P Z B (σ.comp (Frm.Late.toQ Pt (Frm.Lab Sl In) X O A C))) (Frm.ideal Γ P B.x0 uY S)
-/
#guard_msgs in #check Frm.Late.late_engine
/-- info: 'Frm.Late.late_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.late_engine

-- Over a resource on one source that reveals a requested value once all honest members of its set request it for labels marked
-- as sums, or once one does for other labels, parties without the echo realize Exec of the program and the source with error 0,
-- provided step 1 on one-time slots is a sum, corrupt sets agree and maps read only their records.
/--
info: Frm.Ad.W.mix_realizes {Pt Pb In Sl X O HX HY A C : Type} (sum : Frm.Lab Sl In → Bool)
  (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (h1 : Γ.once = true → ∀ (a : Sl) (m : In), sum (a, m, 1) = true) (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (uY : List HY) (S : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 (Frm.Ad.W.scheme Γ P uY ((Frm.Ad.W.mbox sum B).on S)) (Frm.Ad.W.simMix sum Γ P B A C)
    (Frm.ideal Γ P B.x0 uY S)
-/
#guard_msgs in #check Frm.Ad.W.mix_realizes
/-- info: 'Frm.Ad.W.mix_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.W.mix_realizes

-- For a standard one-time-slot program with masked sum steps, ε-simulatable from the output, run over an MPC layer realizing
-- with error δ conditional release on the standard source with n records and independent masks, forgery on an input not
-- accepted has probability at most δ + nε plus an explicit reduction's EUF-CMA advantage.
/--
info: Frm.Sum.masked_cma {Pt Pb In Sl X M O Out HX HY A C : Type} {Γ : Frm.Prg Pt Pb In Sl (X × M) O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {δ ε : Rat} {μ : Skel.Dist M}
  (hμ : μ.mass = 1) (m0 : M) (P : Frm.Pol Pt) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Std.Shape Γ idx d)
  (h : Frm.Std.OutSim Γ (Frm.Sum.padAlg F μ) (fun k => Frm.Sum.both (D k.fst) μ) mk idx d uY sim ε)
  {kind : Nat → Frm.Sum.Kind} (h1 : Γ.once = true) (B : Frm.BoxPar Pt (X × M) O) (hc : B.cor = P.cor)
  (hB : Frm.Sum.Reads B) (Q' : Frm.Sum.GReq Pt (Frm.Lab Sl In) (X × M) O → Prop) {w : Skel.Dist O}
  (K : Frm.Sum.Masked Γ kind (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside B.x0 w)
  {R : Comp.Res (Frm.Sum.GH Pt (Frm.Lab Sl In) (X × M) O) (Frm.BB Pb O) A C}
  {σ :
    Comp.Simu A C ((Frm.BN Pt (Frm.Lab Sl In) (X × M) O ⊕ Frm.Sum.GN Pt (Frm.Lab Sl In) (X × M) O) ⊕ Frm.Std.SA Pt)
      ((Frm.BD Pt (Frm.Lab Sl In) (X × M) O ⊕ Frm.Sum.GD Pt (Frm.Lab Sl In) (X × M) O) ⊕ Pb ⊕ Bool)}
  (hR :
    Comp.Realizes δ R σ
      ((Frm.Sum.gbox B Q').on
        (Frm.Sum.withMask (Frm.Std.stdSrc F.gen F.pub D mk n) (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside)))
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Sum.Act Sl In O ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Out)) :
  Frm.forge P true vf (Frm.Sum.schemeS Γ kind P uY R) T ≤
    Frm.cma F vf uY
        (Frm.Ev.toCma (((Frm.Sum.simAll Γ kind P B Q' w σ).comp (Frm.Std.simStd Γ P mk idx n sim)).absorb T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Sum.masked_cma
/-- info: 'Frm.Sum.masked_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.masked_cma

-- In the online variant, suppose a resource realizes with error δ over S the resource for openings revealing a request once all
-- honest members of W ask for sum labels, or once one asks otherwise; step 1 of each one-time session is a sum label; corrupt
-- sets agree; and allowed maps read only named records. Then π over it with H realizes Exec(Γ,S) with error δ.
/--
info: Frm.Ad.W.mix_engine {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat} (sum : Frm.Lab Sl In → Bool)
  (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (h1 : Γ.once = true → ∀ (a : Sl) (m : In), sum (a, m, 1) = true) (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (uY : List HY) {S : Frm.Src Pt Pb X A C}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {σ : Comp.Simu A' C' (Frm.Ad.VN Pt (Frm.Lab Sl In) X O ⊕ A) (Frm.Ad.VD Pt (Frm.Lab Sl In) X O ⊕ C)}
  (h : Comp.Realizes δ R σ ((Frm.Ad.W.mbox sum B).on S)) :
  Comp.Realizes δ (Frm.Ad.W.scheme Γ P uY R)
    (((σ.left HX HY).right (Pt × Frm.Act Sl In) Unit).comp (Frm.Ad.W.simMix sum Γ P B A C)) (Frm.ideal Γ P B.x0 uY S)
-/
#guard_msgs in #check Frm.Ad.W.mix_engine
/-- info: 'Frm.Ad.W.mix_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.W.mix_engine

-- Let μ have total probability 1. If Fin with masks, averaged over a fresh mask, is within 0 (one-sided) of Fin followed by a
-- public map ext for every supported key, key mask and presignature, then the presignature scheme whose key and states carry
-- μ-masks realizes the unchanged scheme with error 0, with a simulator relaying calls and applying ext.
/--
info: Frm.Sum.pad_realizes {Pt Pb Pp In X M Out Out' HX HY : Type} {F : Frm.Pre.Two X Pb Pp In Out HX HY} {μ : Skel.Dist M}
  {fin : X × M → Pp → X × M → In → Skel.Prog HX HY Out'} {ext : Pb → Pp → In → Out → Skel.Prog HX HY Out'}
  {uY : List HY} (P : Frm.Pol Pt) (hμ : μ.mass = 1) (m0 : M) (h : Frm.Sum.Extends F μ fin ext uY) :
  Comp.Realizes 0 (Frm.Pre.preRes (Frm.Sum.padTwo F μ fin) P uY) (Frm.Sum.extSim ext) (Frm.Pre.preRes F P uY)
-/
#guard_msgs in #check Frm.Sum.pad_realizes
/-- info: 'Frm.Sum.pad_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.pad_realizes

-- Let an MPC layer δ-realize the resource for sums over an n-slot presignature source whose key and records carry independent
-- μ-masks, with sum steps re-randomized by the masks and others unaffected. If Γ is one-time of depth d and ε-simulatable from
-- a masked Fin extending Fin, forgery against conditional release has probability at most δ + nε plus a reduction's advantage
-- in the unchanged scheme's presignature game.
/--
info: Frm.Sum.masked_pre_plain {Pt Pb Pp In X M O Out Out' Sg HX HY A C : Type} {F : Frm.Pre.Two X Pb Pp In Out HX HY}
  {μ : Skel.Dist M} {fin : X × M → Pp → X × M → In → Skel.Prog HX HY Out'}
  {ext : Pb → Pp → In → Out → Skel.Prog HX HY Out'} {uY : List HY} (P : Frm.Pol Pt)
  {Γ : Frm.Prg Pt Pb In Nat (X × M) O HX HY} {mk : List Pt → Pp → Pb} {d : Nat}
  {sim : Nat → List Pb → In → Out' → Skel.Prog HX HY (List O)} {δ ε : Rat} (hμ : μ.mass = 1) (m0 : M) (n : Nat)
  (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Pre.Shape Γ d) (h : Frm.Pre.FinSim Γ (Frm.Sum.padTwo F μ fin) mk d uY sim ε)
  (hx : Frm.Sum.Extends F μ fin ext uY) {kind : Nat → Frm.Sum.Kind} (B : Frm.BoxPar Pt (X × M) O) (hc : B.cor = P.cor)
  (hB : Frm.Sum.Reads B) (Q' : Frm.Sum.GReq Pt (Frm.Lab Nat In) (X × M) O → Prop) {w : Skel.Dist O}
  (K : Frm.Sum.Masked Γ kind (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside B.x0 w)
  {R : Comp.Res (Frm.Sum.GH Pt (Frm.Lab Nat In) (X × M) O) (Frm.BB Pb O) A C}
  {σ :
    Comp.Simu A C ((Frm.BN Pt (Frm.Lab Nat In) (X × M) O ⊕ Frm.Sum.GN Pt (Frm.Lab Nat In) (X × M) O) ⊕ Frm.Std.SA Pt)
      ((Frm.BD Pt (Frm.Lab Nat In) (X × M) O ⊕ Frm.Sum.GD Pt (Frm.Lab Nat In) (X × M) O) ⊕ Frm.Pre.SC Pb Pp)}
  (hR :
    Comp.Realizes δ R σ
      ((Frm.Sum.gbox B Q').on (Frm.Sum.withMask (Frm.Pre.preSrc F mk n) (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside)))
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Sum.Act Nat In O ⊕ A ⊕ HX) (Frm.SB Pb HY ⊕ Unit ⊕ C ⊕ HY) (Pt × In × Sg)) :
  Frm.forge P true vf (Frm.Sum.schemeS Γ kind P uY R) T ≤
    Frm.Pre.preEuf F vf uY
        (Frm.Pre.toPre
          (((Frm.Sum.simAll Γ kind P B Q' w σ).comp ((Frm.Pre.simPre Γ P mk n sim).comp (Frm.Sum.extSim ext))).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Sum.masked_pre_plain
/-- info: 'Frm.Sum.masked_pre_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.masked_pre_plain

/-! ## The condition on sets and quorums (Section 6) -/

-- Consider reusable slots, any condition relating a session's set to its slot's set, and any resettable parties. Suppose R
-- realizes F_open on the source S with error δ, F_open has the program's corrupt set, and its maps read only their named
-- records. If delivery needs all of W, the protocol over R and H realizes Exec with error δ.
/--
info: Frm.Late.resets_free {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat} (Γ : Frm.Prg Pt Pb In Sl X O HX HY)
  (P : Frm.Pol Pt) (Z : Frm.Late.Par Pt) (B : Frm.BoxPar Pt X O) (ho : Γ.once = false) (hc : B.cor = P.cor)
  (hB : B.Reads) (hq : Z.quo = Frm.Late.whole) (uY : List HY) (S : Frm.Src Pt Pb X A C)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {σ : Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) (Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C)}
  (h : Comp.Realizes δ R σ ((Frm.box B).on S)) :
  Comp.Realizes δ (Frm.Late.scheme Γ P Z uY R)
    (Frm.Late.simOn Γ P Z B (σ.comp (Frm.Late.toQ Pt (Frm.Lab Sl In) X O A C))) (Frm.ideal Γ P B.x0 uY S)
-/
#guard_msgs in #check Frm.Late.resets_free
/-- info: 'Frm.Late.resets_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.resets_free

-- For any source, parties that broadcast opening shares of a linear sharing scheme over ideal authenticated tags realize F_open
-- with delivery by quorums with error 0, even when the adversary may fix the dealer's randomness. This requires that corrupt
-- rows carry no secret, allowed maps are linear, and each quorum of an allowed set lies in one committee whose honest rows
-- recover.
/--
info: Frm.Quo.quorum_lss {Pt R K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (S : Frm.Lss.Par Pt R K) (B : Frm.BoxPar Pt X O) (quo : List Pt → List Pt → Prop) (hS : S.Hides B.cor)
  (hQ : Frm.Quo.Enough S B quo) (hL : Frm.Lss.Linear K B) (Z : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 (Frm.Quo.engine S B quo ((Frm.Lss.deal S B.cor B.x0).on Z)) (Frm.Quo.sim S B.cor quo A C)
    ((Frm.Late.qbox B quo).on Z)
-/
#guard_msgs in #check Frm.Quo.quorum_lss
/-- info: 'Frm.Quo.quorum_lss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Quo.quorum_lss

-- Suppose each holder set on which the parties' test lets a session begin has at most m members, at most f of them corrupt and
-- at most e resettable. Suppose each usable set lies in its holder set, each quorum of an allowed set has at least T distinct
-- members, and m + f + e < 2T. Then, on one-time slots, any two usable quorums of one holder set share an honest,
-- non-resettable party.
/--
info: Frm.Late.meets_of_count {Pt Pb In Sl X O HX HY : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  (Z : Frm.Late.Par Pt) {m T f e : Nat}
  (hH :
    ∀ (a : Sl) (p : List Pb) (H W : List Pt),
      Γ.W a p = some H → Z.use H W → H.length ≤ m ∧ (List.filter P.cor H).length ≤ f ∧ (List.filter Z.res H).length ≤ e)
  (hU : ∀ (H W : List Pt), Z.use H W → W ⊆ H) (hV : ∀ (W V : List Pt), P.ok W → Z.quo W V → V.Nodup ∧ T ≤ V.length)
  (h : m + f + e < 2 * T) : Frm.Late.Meets Γ P Z
-/
#guard_msgs in #check Frm.Late.meets_of_count
/-- info: 'Frm.Late.meets_of_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.meets_of_count

-- The same for every program: the parties test that the set lies among at most m distinct holders, the lists bad and res hold
-- all corrupt and all resettable parties, each quorum of an allowed set has at least T distinct members, and
-- m + |bad| + |res| < 2T.
/--
info: Frm.Late.meets_tested {Pt Pb In Sl X O HX HY : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  (Z : Frm.Late.Par Pt) {m T : Nat} {bad res : List Pt} (hb : ∀ (j : Pt), P.cor j = true → j ∈ bad)
  (hr : ∀ (j : Pt), Z.res j = true → j ∈ res) (hU : ∀ (H W : List Pt), Z.use H W → Frm.Late.Among m H W)
  (hV : ∀ (W V : List Pt), P.ok W → Z.quo W V → V.Nodup ∧ T ≤ V.length) (h : m + bad.length + res.length < 2 * T) :
  Frm.Late.Meets Γ P Z
-/
#guard_msgs in #check Frm.Late.meets_tested
/-- info: 'Frm.Late.meets_tested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.meets_tested

-- Suppose only approvals for all sets count. Enlarging the allowed sets by every quorum V ⊆ W of an allowed set W that contains
-- an honest party satisfies the counting condition. On one-time slots, an input approved by all honest members of such a quorum
-- is accepted. On reusable slots, approval by one honest member of an allowed set suffices.
/--
info: Frm.Late.counts_quorum {Pt In : Type} (P : Frm.Pol Pt) (Z : Frm.Late.Par Pt) (once : Bool) (hn : Z.named = false) :
  Frm.Late.Counts once In P (Frm.Late.quorumPol P Z) Z
-/
#guard_msgs in #check Frm.Late.counts_quorum
/-- info: 'Frm.Late.counts_quorum' depends on axioms: [propext] -/
#guard_msgs in #print axioms Frm.Late.counts_quorum

-- Take a dealable source. Degree-f Shamir openings on the ordinary dealer, with uniform coefficients over a finite module,
-- realize F_open with delivery by quorums with error 0. This requires at most f corrupt parties, invertible points and point
-- differences, quorums of at least 2f+1 distinct members, and linear opened maps.
/--
info: Frm.Dl.quorum_ordinary {Pt K Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {f : Nat}
  {pt inv : Pt → K} {bad : List Pt} {u : List X} (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u) {Y : Frm.Src Pt Pb X A C}
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (B : Frm.BoxPar Pt X O) (quo : List Pt → List Pt → Prop)
  (h : Frm.Dl.Few f pt inv bad B.cor) (hQ : ∀ (W V : List Pt), B.Q W → quo W V → Frm.Dl.Big (2 * f + 1) V)
  (hL : Frm.Lss.Linear K B) :
  Comp.Realizes 0 (Frm.Quo.engine (Frm.Dl.sham f pt inv []) B quo (Frm.Dl.ordinary f pt inv B.cor u Z))
    ((((Frm.Dl.simO K f B.cor u Z.born).left Unit (List (Pt × Frm.Lss.Msg Pt Pt L X O))).right (Frm.Quo.QD Pt Pt L X O)
          Bool).comp
      (Frm.Quo.sim (Frm.Dl.sham f pt inv bad) B.cor quo A C))
    ((Frm.Late.qbox B quo).on Y)
-/
#guard_msgs in #check Frm.Dl.quorum_ordinary
/-- info: 'Frm.Dl.quorum_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.quorum_ordinary

-- A small example one-time program opens key half m ∈ {0,1} of two uniform halves in K. Let f < T ≤ n, parties 0…f−1 be
-- corrupt, the next e resettable, and sets have at least T distinct parties with echo from all. If n + f + e < 2T, the given
-- simulator realizes the ideal execution with error 0; otherwise every simulator errs by at least 1 − 1/|K|.
/--
info: Frm.Late.Twice.late_exact {K : Type} [Arith.FinT K] [Nonempty K] (z : K) {n T f : Nat} (e : Nat) (hf : f < T)
  (hT : T ≤ n) :
  have Γ := Frm.Late.Twice.prg (List.range n) z;
  have P := Frm.Late.Twice.pol T f;
  have Z := Frm.Late.Twice.place f e Frm.Late.whole true;
  have I := Frm.ideal Γ P (fun x => z) [] (Frm.Late.Twice.src Nat K);
  (n + f + e < 2 * T →
      Comp.Realizes 0 (Frm.Late.Twice.real (List.range n) z P Z)
        (Frm.Late.sim Γ P Z (Frm.Late.Twice.par z P) Empty Empty) I) ∧
    (2 * T ≤ n + f + e →
      ∀ (δ : Rat)
        (σ :
          Comp.Simu
            (Frm.Late.Ev Nat Unit Bool ⊕
              (Frm.Late.Dl Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕
                  Frm.Late.QN Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕ Empty) ⊕
                Empty)
            (Unit ⊕ (Unit ⊕ Frm.BD Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕ Empty) ⊕ Empty)
            (Frm.EA Nat Bool Unit ⊕ Empty ⊕ Empty) (Frm.EC Nat (Option (Frm.Late.Twice.Key K)) Bool K ⊕ Empty ⊕ Empty)),
        Comp.Realizes δ (Frm.Late.Twice.real (List.range n) z P Z) σ I → 1 - 1 / ↑(Arith.card K) ≤ δ)
-/
#guard_msgs in #check Frm.Late.Twice.late_exact
/-- info: 'Frm.Late.Twice.late_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Twice.late_exact

-- One-time program opens half m∈{0,1} of a uniform key in K². With f<t≤T≤n, parties 0…f−1 corrupt, the next e resettable, echo
-- delivered by quorums of ≥t distinct members of T-sets, and parties heeding only approvals for all sets, the error against the
-- ideal also accepting all honest quorum members' approval is 0 if n+f+e<2t, else ≥1−1/|K| for every simulator.
/--
info: Frm.Late.Twice.quorum_exact {K : Type} [Arith.FinT K] [Nonempty K] (z : K) {n T t f : Nat} (e : Nat) (hf : f < t)
  (ht : t ≤ T) (hT : T ≤ n) :
  have Γ := Frm.Late.Twice.prg (List.range n) z;
  have P := Frm.Late.Twice.pol T f;
  have Z := Frm.Late.Twice.place f e (Frm.Quo.atLeast t) false;
  have I := Frm.ideal Γ (Frm.Late.quorumPol P Z) (fun x => z) [] (Frm.Late.Twice.src Nat K);
  (n + f + e < 2 * t →
      Comp.Realizes 0 (Frm.Late.Twice.real (List.range n) z P Z)
        (Frm.Late.sim Γ P Z (Frm.Late.Twice.par z P) Empty Empty) I) ∧
    (2 * t ≤ n + f + e →
      ∀ (δ : Rat)
        (σ :
          Comp.Simu
            (Frm.Late.Ev Nat Unit Bool ⊕
              (Frm.Late.Dl Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕
                  Frm.Late.QN Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕ Empty) ⊕
                Empty)
            (Unit ⊕ (Unit ⊕ Frm.BD Nat (Frm.Lab Unit Bool) (Frm.Late.Twice.Key K) K ⊕ Empty) ⊕ Empty)
            (Frm.EA Nat Bool Unit ⊕ Empty ⊕ Empty) (Frm.EC Nat (Option (Frm.Late.Twice.Key K)) Bool K ⊕ Empty ⊕ Empty)),
        Comp.Realizes δ (Frm.Late.Twice.real (List.range n) z P Z) σ I → 1 - 1 / ↑(Arith.card K) ≤ δ)
-/
#guard_msgs in #check Frm.Late.Twice.quorum_exact
/-- info: 'Frm.Late.Twice.quorum_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Twice.quorum_exact

-- Let quorums be sets of at least t parties inside an allowed set, with t ≤ T, fewer than t corrupt parties and at least T
-- parties in all. For both kinds of slot, the T-threshold corrupt set and allowed sets with these quorums accept exactly what
-- the threshold-t ones accept. If every approval is for all sets, a one-time input is accepted exactly when t − |Cs| distinct
-- honest parties approved it.
/--
info: Frm.Late.quorum_level {Pt In : Type} {Cs all : List Pt} {T t : Nat} {Z : Frm.Late.Par Pt} {l : List (Frm.Appr Pt In)}
  {m : In} (hq : Z.quo = Frm.Quo.atLeast t) (ht : t ≤ T) (hf : Cs.length < t) (hC : Cs.Nodup) (hn : all.Nodup)
  (ha : ∀ (i : Pt), i ∈ all) (hT : T ≤ all.length) :
  (∀ (once : Bool), (Frm.Late.quorumPol (Frm.Ev.thr Cs T) Z).Signed once l m ↔ (Frm.Ev.thr Cs t).Signed once l m) ∧
    (Frm.Ev.Free l → ((Frm.Late.quorumPol (Frm.Ev.thr Cs T) Z).Signed true l m ↔ Frm.Ev.tf1 Cs t l m))
-/
#guard_msgs in #check Frm.Late.quorum_level
/-- info: 'Frm.Late.quorum_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.quorum_level

-- Over a field F, degree-f Shamir openings at distinct nonzero points realize the resource for openings with delivery by
-- quorums on a dealable source. Shares come from the ordinary dealer, and pairwise MACs use uniform keys in F^λ and uniform
-- pads. This requires at most f corrupt parties, quorums of at least 2f+1 distinct parties, and linear allowed maps. The error
-- is n·|F|^(−λ) for n deliveries.
/--
info: Frm.Tag.quorums_ordinary {Pt F Pb L X O A C : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O] {lam f : Nat}
  {all : List Pt} {uK : List F} {w : List (Fin lam → Pt → O)} {pt : Pt → F} (B : Frm.BoxPar Pt X O) {u : List X}
  {Y : Frm.Src Pt Pb X A C} (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (h : Frm.Tag.Full F all uK w) (j₀ : Pt) (n : Nat)
  {inv : Pt → F} {bad : List Pt} (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u) (quo : List Pt → List Pt → Prop)
  (few : Frm.Dl.Few f pt inv bad B.cor) (hQ : ∀ (W V : List Pt), B.Q W → quo W V → Frm.Dl.Big (2 * f + 1) V)
  (hL : Frm.Lss.Linear F B) :
  Comp.LeB ((Frm.Tag.quoShape Pt Pt L X O).cost ((Nat × Pt ⊕ A) ⊕ Frm.Tag.MA Pt (Frm.Req Pt L X O))) n
    (↑n * (↑uK.length)⁻¹ ^ lam + 0)
    ((Frm.Tag.withMacs B.cor (Frm.Quo.parties (Frm.Dl.sham f pt inv []) B quo) (Frm.Tag.quoShape Pt Pt L X O)).on
      (Comp.Res.par (Frm.Dl.ordinary f pt inv B.cor u Z)
        (Frm.Tag.macs F (Frm.Tag.linear F lam Prod.fst Prod.snd) B.cor (Skel.Dist.unif w) (Frm.Mac.keyLaw all uK lam))))
    ((Frm.Tag.sim F (Frm.Tag.linear F lam Prod.fst Prod.snd) B.cor (Skel.Dist.unif w) (Frm.Mac.keyLaw all uK lam)
          (Frm.Tag.quoShape Pt Pt L X O) (Nat × Pt ⊕ A) (Option (Pt → X) ⊕ C)).on
      (((((Frm.Dl.simO F f B.cor u Z.born).left Unit (List (Pt × Frm.Lss.Msg Pt Pt L X O))).right
                (Frm.Quo.QD Pt Pt L X O) Bool).comp
            (Frm.Quo.sim (Frm.Dl.sham f pt inv bad) B.cor quo A C)).on
        ((Frm.Late.qbox B quo).on Y)))
-/
#guard_msgs in #check Frm.Tag.quorums_ordinary
/-- info: 'Frm.Tag.quorums_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Tag.quorums_ordinary

/-! ## Protocols with sums (Section 6) -/

-- For every source, the protocol without echo realizes Exec(Prg,Src) with error 0 for the given simulator. It runs over the
-- resource for verified sums with the same corrupt set, delivery by the whole set, and copies of resettable parties' sessions.
-- It assumes allowed maps read only their records, step-1 one-time openings are sums, and any two usable allowed sets there
-- share an honest, non-resettable party.
/--
info: Frm.Late.Sum.sum_realizes {Pt Pb In Sl X O HX HY A C : Type} (sum : Frm.Lab Sl In → Bool)
  (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt) (Z : Frm.Late.Par Pt) (B : Frm.BoxPar Pt X O) (uY : List HY)
  (h1 : Γ.once = true → ∀ (a : Sl) (m : In), sum (a, m, 1) = true) (hc : B.cor = P.cor) (hB : B.Reads)
  (hq : Z.quo = Frm.Late.whole) (hM : Frm.Late.Meets Γ P Z) (S : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 (Frm.Late.Sum.scheme Γ P Z uY ((Frm.Ad.W.mbox sum B).on S)) (Frm.Late.Sum.sim sum Γ P Z B A C)
    (Frm.ideal Γ P B.x0 uY S)
-/
#guard_msgs in #check Frm.Late.Sum.sum_realizes
/-- info: 'Frm.Late.Sum.sum_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Sum.sum_realizes

-- For a linear scheme with public presignature commitment φ(k), the program opens the mask d as a sum and k+d+c·x as a
-- conditional sum on the claim d. Over any MPC layer δ-realizing F_sum on this source, with injective encoding and pr bounding
-- Pr[φ(d)=r], forgery is at most key-only ROM forgery plus a(q+2a+1)pr+δ.
/--
info: Frm.Sum.seed_gated {K X Y In HX HY Pt A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X X) (hc : B.cor = P.cor)
  (hB : Frm.Sum.Reads B) (h0 : B.x0 = 0) (Q' : Frm.Sum.GReq Pt (Frm.Lab Nat In) X X → Prop) (n : Nat) {uY : List HY}
  (hY : uY ≠ []) {δ pr : Rat} (F : S.Fit pr)
  {R : Comp.Res (Frm.Sum.GH Pt (Frm.Lab Nat In) X X) (Frm.BB (Frm.Sig.Pub Pt Y) X) A C}
  {σ :
    Comp.Simu A C ((Frm.BN Pt (Frm.Lab Nat In) X X ⊕ Frm.Sum.GN Pt (Frm.Lab Nat In) X X) ⊕ Frm.Sig.SA Pt)
      ((Frm.BD Pt (Frm.Lab Nat In) X X ⊕ Frm.Sum.GD Pt (Frm.Lab Nat In) X X) ⊕ Option Y)}
  (h : Comp.Realizes δ R σ ((Frm.Sum.gbox B Q').on (Frm.Sig.src S Frm.Sig.even n)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Sum.Act Nat In X ⊕ A ⊕ HX) (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Unit ⊕ C ⊕ HY)
      (Pt × In × Y × X))
  {q a : Nat} (bH : Skel.Prog.Budget Frm.Sum.sH T q) (bA : Skel.Prog.Budget Frm.Sum.sA T a) :
  Frm.forge P true S.vf (Frm.Sum.schemeS (Frm.Sum.seedPrg S) Frm.Sum.first P uY R) T ≤
    Frm.Sig.ko S uY (Frm.Sum.seedKo S P B Q' uY n σ T) + ↑(a * (q + a + 1 + a)) * pr + δ
-/
#guard_msgs in #check Frm.Sum.seed_gated
/-- info: 'Frm.Sum.seed_gated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.seed_gated

-- For Schnorr over a finite field K with injective x↦x·g and injective hash encoding, the seeded program runs on the Shamir sum
-- layer of degree deg with distinct nonzero points. Corrupt parties lie in a list of at most deg, and nonces and masks are
-- uniform. Forgery is then at most key-only ROM forgery plus a(q+2a+1)/|K|.
/--
info: Frm.Sum.schnorr_gated {K Y In HX HY Pt : Type} [Lean.Grind.Field K] [Arith.FinT K] [Frm.Mod K Y] (gen : Skel.Dist K)
  (chal : HY → K) (g : Y) (enc : Y → Y → In → HX) (hg : ∀ (a b : K), Frm.Mod.smul a g = Frm.Mod.smul b g → a = b)
  (he : ∀ (y r r' : Y) (m m' : In), enc y r m = enc y r' m' → r = r' ∧ m = m') (P : Frm.Pol Pt) (n deg : Nat)
  {pt : Pt → K} (h0 : ∀ (i : Pt), pt i ≠ 0) (h1 : ∀ (i j : Pt), i ≠ j → pt i ≠ pt j) {bad : List Pt}
  (few : bad.length ≤ deg) (hc : ∀ (j : Pt), P.cor j = true → j ∈ bad) (set : Nat → List Pt) {uY : List HY}
  (hY : uY ≠ [])
  (T :
    Skel.Prog
      (Frm.SH Pt In HX ⊕
        Pt × Frm.Sum.Act Nat In K ⊕
          (Empty ⊕
              Pt × Frm.Sum.GReq Pt (Frm.Sum.GReq Pt (Frm.Lab Nat In) K K × Bool) (K × (Fin 1 → K)) K ⊕
                (Nat × Pt ⊕ Frm.Sig.SA Pt) ⊕
                  Frm.Sum.Naming Pt (Frm.Sum.GReq Pt (Frm.Lab Nat In) K K × Bool) (K × (Fin 1 → K)) K) ⊕
            HX)
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕
        Unit ⊕ (Empty ⊕ Option K ⊕ (Option (Pt → K × (Fin 1 → K)) ⊕ Option Y) ⊕ Unit) ⊕ HY)
      (Pt × In × Y × K))
  {q a : Nat} (bH : Skel.Prog.Budget Frm.Sum.sH T q) (bA : Skel.Prog.Budget Frm.Sum.sA T a) :
  have S := Frm.Sig.schnorr gen (Arith.univ K) chal g enc;
  Frm.forge P true S.vf
      (Frm.Sum.schemeS (Frm.Sum.seedPrg S) Frm.Sum.first P uY
        (Frm.Sum.seedLayer S P n deg pt (fun i => (pt i)⁻¹) bad set ⋯ (Skel.Dist.unif (Arith.univ K))
          (Arith.univ (K × (Fin 1 → K)))))
      T ≤
    Frm.Sig.ko S uY
        (Frm.Sum.seedKo S P (Frm.Sum.seedBox P) (Frm.Sum.seedSets n deg set ⋯ (Skel.Dist.unif (Arith.univ K))) uY n
          (Frm.Sum.seedSim S P n deg pt (fun i => (pt i)⁻¹) bad ⋯ (Skel.Dist.unif (Arith.univ K))
            (Arith.univ (K × (Fin 1 → K))))
          T) +
      ↑(a * (q + a + 1 + a)) * (↑(Arith.card K))⁻¹
-/
#guard_msgs in #check Frm.Sum.schnorr_gated
/-- info: 'Frm.Sum.schnorr_gated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sum.schnorr_gated

-- Assume one-time programs open a sum first, the resource reads only named records, quorums are whole sets, and any two usable
-- sets of a one-time slot share an honest party that cannot be reset. If an MPC layer realizes the resource for sums on S with
-- error δ, the protocol with resettable parties over it and H realizes Exec(Prg,S) with error δ.
/--
info: Frm.Late.Sum.sum_engine {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat} (sum : Frm.Lab Sl In → Bool)
  (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt) (Z : Frm.Late.Par Pt) (B : Frm.BoxPar Pt X O) (uY : List HY)
  (h1 : Γ.once = true → ∀ (a : Sl) (m : In), sum (a, m, 1) = true) (hc : B.cor = P.cor) (hB : B.Reads)
  (hq : Z.quo = Frm.Late.whole) (hM : Frm.Late.Meets Γ P Z) {S : Frm.Src Pt Pb X A C}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O) (Frm.BB Pb O) A' C'}
  {σ : Comp.Simu A' C' (Frm.Ad.VN Pt (Frm.Lab Sl In) X O ⊕ A) (Frm.Ad.VD Pt (Frm.Lab Sl In) X O ⊕ C)}
  (h : Comp.Realizes δ R σ ((Frm.Ad.W.mbox sum B).on S)) :
  Comp.Realizes δ (Frm.Late.Sum.scheme Γ P Z uY R)
    ((((σ.right (Frm.Late.Dl Pt (Frm.Lab Sl In) X O) Unit).left HX HY).right (Frm.Late.Ev Pt Sl In) Unit).comp
      (Frm.Late.Sum.sim sum Γ P Z B A C))
    (Frm.ideal Γ P B.x0 uY S)
-/
#guard_msgs in #check Frm.Late.Sum.sum_engine
/-- info: 'Frm.Late.Sum.sum_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Sum.sum_engine

-- Late signer sets with sums, run over verified sums on degree-f Shamir shares from the ordinary dealer on a dealable source,
-- realize the ideal execution with error n·|F|^(−λ). This needs a finite field F, at most f corrupt, linear openings on records
-- below N, opening sets of at least f+1 distinct parties, delivery to whole sets, Meets, and at most n verifications.
/--
info: Frm.Late.Sum.ordinary_realizes {Pt F Pb In Sl X O HX HY A C : Type} [Lean.Grind.Field F] [Frm.Mod F X] [Frm.Mod F O]
  {lam N f : Nat} {pt inv : Pt → F} {bad : List Pt} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (P : Frm.Pol Pt)
  (Z : Frm.Late.Par Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hq : Z.quo = Frm.Late.whole)
  (h : Frm.Dl.Few f pt inv bad B.cor) (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (f + 1) W) (hL : Frm.Lss.Linear F B)
  (n : Nat) (U : Frm.Mac.Vs.Lists Pt F X O lam N) (uY : List HY) {Y : Frm.Src Pt Pb X A C}
  (D : Frm.Dl.Born Y.init Y.hon Y.adv) (hM : Frm.Late.Meets Γ P Z)
  (hN : ∀ (G : List Nat) (φ : (Nat → X) → O), B.adm G φ → ∀ (g : Nat), g ∈ G → g < N) :
  Comp.Realizes (↑n * (↑U.fld.length)⁻¹ ^ lam) (Frm.Late.Sum.scheme Γ P Z uY (Frm.Mac.Vs.ordinaryVs f pt inv B n U D))
    (((((Frm.Mac.Vs.simVs (Frm.Lab Sl In) f pt inv bad B.cor n U D.born).right (Frm.Late.Dl Pt (Frm.Lab Sl In) X O)
                  Unit).left
              HX HY).right
          (Frm.Late.Ev Pt Sl In) Unit).comp
      (Frm.Late.Sum.sim (fun x => true) Γ P Z B A C))
    (Frm.ideal Γ P B.x0 uY Y)
-/
#guard_msgs in #check Frm.Late.Sum.ordinary_realizes
/-- info: 'Frm.Late.Sum.ordinary_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Late.Sum.ordinary_realizes

/-! ## Input-free openings (Section 7) -/

-- Suppose an MPC layer R realizes F_open over the source with error δ, and every allowed map reads only its named records. Then
-- the protocol opening each input-free map ψ(g) on records D(g) and attaching its value to record g's public data, run on R,
-- realizes F_open over the source extended by these published values with error δ.
/--
info: Frm.Pub.publish_of {Pt Pb L X O A C A' C' : Type} {δ : Rat} (Z : Frm.Pub.Par X O) (B : Frm.BoxPar Pt X O) (hB : B.Reads)
  {S : Frm.Src Pt Pb X A C} {R : Comp.Res (Frm.BH Pt (L ⊕ Nat) X O) (Frm.BB Pb O) A' C'}
  {σ : Comp.Simu A' C' (Frm.BN Pt (L ⊕ Nat) X O ⊕ A) (Frm.BD Pt (L ⊕ Nat) X O ⊕ C)}
  (h : Comp.Realizes δ R σ ((Frm.box B).on S)) :
  Comp.Realizes δ ((Frm.Pub.publish Z B).on R) ((σ.right (Pt × Frm.Pub.Act Pt) Unit).comp (Frm.Pub.sim Z B A C))
    ((Frm.box B).on ((Frm.Pub.shown Z B.x0).on S))
-/
#guard_msgs in #check Frm.Pub.publish_of
/-- info: 'Frm.Pub.publish_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pub.publish_of

-- Assume record 0 publishes nothing, the input-free opening on record g+1 reads that record and returns back(π_g(k,x)) for key
-- k and record value x, and through f and pr the keys, presignatures and public data match the two-phase scheme F. Then the
-- standard source with these published values realizes F's source with public presignatures with error 0.
/--
info: Frm.Pub.shown_pre {Pt Pb Pb' Pp X X' O' In Out HX HY : Type} {Z : Frm.Pub.Par X' O'} {f : Pb' × Option O' → Pb}
  {pr : X' → X} {gen : Skel.Dist X'} {pub : X' → Pb'} {D : X' → Skel.Dist X'} {mk₀ : List Pt → Pb'}
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk' : List Pt → Pp → Pb} {π : Nat → X' → X' → Pp} {back : Pp → O'}
  {key : Pb → Pb'} (H : Frm.Pub.Shows Z f pr gen pub D mk₀ F mk' π back key) (x0 : X') (n : Nat) :
  Comp.Realizes 0 (Frm.Pub.mapSrc f pr ((Frm.Pub.shown Z x0).on (Frm.Std.stdSrc gen pub D mk₀ n)))
    (Frm.Pub.simShown Z.D back key) (Frm.Pre.preSrc F mk' n)
-/
#guard_msgs in #check Frm.Pub.shown_pre
/-- info: 'Frm.Pub.shown_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pub.shown_pre

-- Let an MPC layer realize F_open over a standard source of n records with error δ and publish presignatures via input-free
-- openings matching F. Let a one-time program of depth d, whose slot g names the key and record g+1, be ε-simulatable from F's
-- output, with ε ≥ 0. Then forgery on a non-accepted input is at most δ+nε plus an explicit reduction's presignature-game
-- advantage.
/--
info: Frm.Pub.published_pre {Pt Pb Pb' Pp X X' O O' In Out Sg HX HY A C : Type} {δ ε : Rat} {Z : Frm.Pub.Par X' O'}
  {V : Frm.Pub.View (Pb' × Option O') X' O' Pb X O} {gen : Skel.Dist X'} {pub : X' → Pb'} {D : X' → Skel.Dist X'}
  {mk₀ : List Pt → Pb'} {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {π : Nat → X' → X' → Pp}
  {back : Pp → O'} {key : Pb → Pb'} {B' : Frm.BoxPar Pt X' O'} {B : Frm.BoxPar Pt X O} {n : Nat}
  {Γ : Frm.Prg Pt Pb In Nat X O HX HY} {d : Nat} {uY : List HY}
  {sm : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)}
  (H : Frm.Pub.Shows Z V.f V.pr gen pub D mk₀ F mk π back key) (hV : V.Fits B' B) (hB' : B'.Reads) (P : Frm.Pol Pt)
  (hc : B.cor = P.cor) (hB : B.Reads) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Pre.Shape Γ d)
  (h : Frm.Pre.FinSim Γ F mk d uY sm ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Req Pt (Frm.Lab Nat In) X O ⊕ Nat) X' O') (Frm.BB Pb' O') A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Req Pt (Frm.Lab Nat In) X O ⊕ Nat) X' O' ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Req Pt (Frm.Lab Nat In) X O ⊕ Nat) X' O' ⊕ Pb' ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box B').on (Frm.Std.stdSrc gen pub D mk₀ n)))
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ (Empty ⊕ Pt × Frm.Pub.Act Pt ⊕ A) ⊕ HX)
      (Frm.SB Pb HY ⊕ Unit ⊕ (Empty ⊕ Unit ⊕ C) ⊕ HY) (Pt × In × Sg)) :
  Frm.forge P true vf (Frm.scheme Γ P uY (Frm.Pub.published Z V B' B R)) T ≤
    Frm.Pre.preEuf F vf uY
        (Frm.Pre.toPre
          ((((((Frm.Pub.simPublished Z V B' back key σ).left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun Γ P B (Frm.Std.SA Pt) (Frm.Pre.SC Pb Pp))).comp
                (Frm.Pre.simPre Γ P mk n sm)).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Pub.published_pre
/-- info: 'Frm.Pub.published_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pub.published_pre

-- The same bound if the distance ε is taken over the state of a presignature, for each public part.
/--
info: Frm.Pub.published_avg {Pt Pb Pb' Pp X X' O O' In Out Sg HX HY A C : Type} {δ ε : Rat} {Z : Frm.Pub.Par X' O'}
  {V : Frm.Pub.View (Pb' × Option O') X' O' Pb X O} {gen : Skel.Dist X'} {pub : X' → Pb'} {D : X' → Skel.Dist X'}
  {mk₀ : List Pt → Pb'} {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {π : Nat → X' → X' → Pp}
  {back : Pp → O'} {key : Pb → Pb'} {B' : Frm.BoxPar Pt X' O'} {B : Frm.BoxPar Pt X O} {n : Nat}
  {Γ : Frm.Prg Pt Pb In Nat X O HX HY} {d : Nat} {uY : List HY}
  {sm : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} {A₀ : X → Skel.Dist Pp} {C₀ : X → Pp → Skel.Dist X}
  (H : Frm.Pub.Shows Z V.f V.pr gen pub D mk₀ F mk π back key) (hV : V.Fits B' B) (hB' : B'.Reads) (P : Frm.Pol Pt)
  (hc : B.cor = P.cor) (hB : B.Reads) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Pre.Shape Γ d) (hp : Frm.Pre.Split F A₀ C₀)
  (h : Frm.Pre.FinAvg Γ F A₀ C₀ mk d uY sm ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Req Pt (Frm.Lab Nat In) X O ⊕ Nat) X' O') (Frm.BB Pb' O') A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Req Pt (Frm.Lab Nat In) X O ⊕ Nat) X' O' ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Req Pt (Frm.Lab Nat In) X O ⊕ Nat) X' O' ⊕ Pb' ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box B').on (Frm.Std.stdSrc gen pub D mk₀ n)))
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ (Empty ⊕ Pt × Frm.Pub.Act Pt ⊕ A) ⊕ HX)
      (Frm.SB Pb HY ⊕ Unit ⊕ (Empty ⊕ Unit ⊕ C) ⊕ HY) (Pt × In × Sg)) :
  Frm.forge P true vf (Frm.scheme Γ P uY (Frm.Pub.published Z V B' B R)) T ≤
    Frm.Pre.preEuf F vf uY
        (Frm.Pre.toPre
          ((((((Frm.Pub.simPublished Z V B' back key σ).left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun Γ P B (Frm.Std.SA Pt) (Frm.Pre.SC Pb Pp))).comp
                (Frm.Pre.simPre Γ P mk n sm)).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Pub.published_avg
/-- info: 'Frm.Pub.published_avg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pub.published_avg

-- For BBS on slots (ω, ωx, θ) over an MPC layer with error δ for linear maps, with θ opened before the input is chosen and
-- g₂ ≠ 0, forgery on a non-accepted input is at most δ plus an explicit reduction's advantage in the game with presignatures.
/--
info: Frm.Pub.published_bbs {Pt In HX HY A C : Type} {δ : Rat} {K G G₂ Gt : Type} [Lean.Grind.Field K] [Frm.Mod K G]
  [Frm.Mod K G₂] [Frm.Mod K Gt] (u : List K) (g₂ : G₂) (pt : In → HX) (Bm : In → HY → G) (P : Frm.Pol Pt)
  (Q : List Pt → Prop) (n : Nat) {uY : List HY} (E : Frm.Pairing K G G₂ Gt) (hu : Frm.Inv.All u) (hg : g₂ ≠ 0)
  (hY : uY ≠ [])
  {R :
    Comp.Res (Frm.BH Pt (Frm.Req Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕ Nat) (Frm.Inv.V K) (Frm.Inv.W K G))
      (Frm.BB (Frm.Inv.Pub Pt G₂ Unit) (Frm.Inv.W K G)) A C}
  {σ :
    Comp.Simu A C
      (Frm.BN Pt (Frm.Req Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕ Nat) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕
        Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Req Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕ Nat) (Frm.Inv.V K) (Frm.Inv.W K G) ⊕
        Frm.Inv.Pub Pt G₂ Unit ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box (Frm.Key.linBox K P.cor Q)).on (Frm.Pub.bbsSrc u g₂ n)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ (Empty ⊕ Pt × Frm.Pub.Act Pt ⊕ A) ⊕ HX)
      (Frm.SB (Frm.Inv.Pub Pt G₂ K) HY ⊕ Unit ⊕ (Empty ⊕ Unit ⊕ C) ⊕ HY) (Pt × In × G × K)) :
  Frm.forge P true (Frm.Inv.bbsPVf g₂ pt Bm E)
      (Frm.scheme (Frm.Inv.bbsP pt Bm) P uY
        (Frm.Pub.published (Frm.Pub.bbsZ G) (Frm.Pub.bbsV K G) (Frm.Key.linBox K P.cor Q) (Frm.Key.linBox K P.cor Q) R))
      T ≤
    Frm.Pre.preEuf (Frm.Inv.bbsPre u g₂ pt Bm) (Frm.Inv.bbsPVf g₂ pt Bm E) uY
        (Frm.Pre.toPre
          ((((((Frm.Pub.simPublished (Frm.Pub.bbsZ G) (Frm.Pub.bbsV K G) (Frm.Key.linBox K P.cor Q) (fun e => (e, 0, 0))
                                Frm.Pub.hideExp σ).left
                            HX HY).right
                        (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun (Frm.Inv.bbsP pt Bm) P (Frm.Key.linBox K P.cor Q) (Frm.Std.SA Pt)
                      (Frm.Pre.SC (Frm.Inv.Pub Pt G₂ K) K))).comp
                (Frm.Pre.simPre (Frm.Inv.bbsP pt Bm) P Frm.Inv.Pub.slot n (Frm.Inv.bbsSim u g₂ pt Bm))).absorb
            T)) +
      δ
-/
#guard_msgs in #check Frm.Pub.published_bbs
/-- info: 'Frm.Pub.published_bbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pub.published_bbs

-- Let an MPC layer δ-realize linear openings over the ECDSA source: key x uniform nonzero, records (k, k⁻¹, k⁻¹x) with k
-- uniform nonzero, public data only the holder set. With the nonce point k·g opened before the input, forgery against threshold
-- ECDSA under any verifier is at most an explicit reduction's presignature-game advantage plus δ.
/--
info: Frm.Pub.published_ecdsa {K In HX HY Pt Sg A C : Type} {δ : Rat} {G : Type} [Lean.Grind.Field K] [Frm.Mod K G]
  (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) (P : Frm.Pol Pt) (Q : List Pt → Prop) (n : Nat)
  {uY : List HY} (hY : uY ≠ [])
  {R :
    Comp.Res (Frm.BH Pt (Frm.Req Pt (Frm.Lab Nat In) (K × K) K ⊕ Nat) (K × K × K) (G × K))
      (Frm.BB (Frm.Inv.Pub Pt G Unit) (G × K)) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Req Pt (Frm.Lab Nat In) (K × K) K ⊕ Nat) (K × K × K) (G × K) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Req Pt (Frm.Lab Nat In) (K × K) K ⊕ Nat) (K × K × K) (G × K) ⊕ Frm.Inv.Pub Pt G Unit ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box (Frm.Key.linBox K P.cor Q)).on (Frm.Pub.ecdsaSrc u g n)))
  (vf : Frm.Inv.Pub Pt G G → In → Sg → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ (Empty ⊕ Pt × Frm.Pub.Act Pt ⊕ A) ⊕ HX)
      (Frm.SB (Frm.Inv.Pub Pt G G) HY ⊕ Unit ⊕ (Empty ⊕ Unit ⊕ C) ⊕ HY) (Pt × In × Sg)) :
  Frm.forge P true vf
      (Frm.scheme (Frm.Inv.ecdsaP conv pt hs) P uY
        (Frm.Pub.published (Frm.Pub.ecdsaZ g) (Frm.Pub.ecdsaV K) (Frm.Key.linBox K P.cor Q) (Frm.Key.linBox K P.cor Q)
          R))
      T ≤
    Frm.Pre.preEuf (Frm.Inv.ecdsaTwo u g conv pt hs) vf uY
        (Frm.Pre.toPre
          ((((((Frm.Pub.simPublished (Frm.Pub.ecdsaZ g) (Frm.Pub.ecdsaV K) (Frm.Key.linBox K P.cor Q) (fun r => (r, 0))
                                Frm.Pub.hide σ).left
                            HX HY).right
                        (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun (Frm.Inv.ecdsaP conv pt hs) P (Frm.Key.linBox K P.cor Q) (Frm.Std.SA Pt)
                      (Frm.Pre.SC (Frm.Inv.Pub Pt G G) G))).comp
                (Frm.Pre.simPre (Frm.Inv.ecdsaP conv pt hs) P Frm.Inv.Pub.slot n Frm.Inv.simS)).absorb
            T)) +
      δ
-/
#guard_msgs in #check Frm.Pub.published_ecdsa
/-- info: 'Frm.Pub.published_ecdsa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pub.published_ecdsa

-- Assume uniform shift-invariant nonces, Pr[φ(d)=r] ≤ pr, and injective hash encoding. Take an MPC layer with error δ for the
-- hidden-nonce source, with the given corrupt set, zero default value and maps reading only named records. Forgery against the
-- seeded program, with φ(k) published early, is at most key-only forgery + a(q+1+a)pr + δ, for q hashes plus activations and a
-- activations.
/--
info: Frm.Pub.published_seeded {K X Y In HX HY Pt A C : Type} {δ : Rat} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (n : Nat) (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X (Y × X)) (hc : B.cor = P.cor)
  (hB : B.Reads) (h0 : B.x0 = 0) {uY : List HY} (hY : uY ≠ [])
  {R :
    Comp.Res (Frm.BH Pt (Frm.Req Pt (Frm.Lab Nat In) X (Y × X) ⊕ Nat) X (Y × X)) (Frm.BB (Frm.Sig.Pub Pt Y) (Y × X)) A
      C}
  {pr : Rat} (F : S.Fit pr)
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Req Pt (Frm.Lab Nat In) X (Y × X) ⊕ Nat) X (Y × X) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Req Pt (Frm.Lab Nat In) X (Y × X) ⊕ Nat) X (Y × X) ⊕ Frm.Sig.Pub Pt Y ⊕ Bool)}
  (h : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Pub.hidden S n)))
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ (Empty ⊕ Pt × Frm.Pub.Act Pt ⊕ A) ⊕ HX)
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Unit ⊕ (Empty ⊕ Unit ⊕ C) ⊕ HY) (Pt × In × Y × X))
  {q a : Nat} (bH : Skel.Prog.Budget Frm.Sig.tH T q) (bA : Skel.Prog.Budget Frm.Sig.tA T a) :
  Frm.forge P true S.vf (Frm.scheme (Frm.Sig.seeded S) P uY (Frm.Pub.withNonces S B R)) T ≤
    Frm.Sig.ko S uY
          (Frm.Sig.toKo S P uY n
            (((((Frm.Pub.simNonces S n B σ).left HX HY).right (Pt × Frm.Act Nat In) Unit).comp
                  (Frm.simRun (Frm.Sig.seeded S) P B (Frm.Sig.SA Pt) (Option Y))).absorb
              T)) +
        ↑(a * (q + 1 + a)) * pr +
      δ
-/
#guard_msgs in #check Frm.Pub.published_seeded
/-- info: 'Frm.Pub.published_seeded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pub.published_seeded

-- Let an MPC layer δ-realize linear openings over the source with key x and record pairs (d, e) of uniform nonces whose public
-- data is only the holder set. With φ(d), φ(e) opened before the input, forgery against the two-nonce program under any
-- verifier is at most an explicit reduction's two-nonce presignature-game advantage plus δ.
/--
info: Frm.Pub.published_pair {K X Y In HX HY Pt Sg A C : Type} {δ : Rat} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) (Q : List Pt → Prop) (n : Nat) {uY : List HY}
  (enc₂ : Y → Y → Y → In → HX) (hY : uY ≠ [])
  {R :
    Comp.Res (Frm.BH Pt (Frm.Req Pt (Frm.Lab Nat In) (X × X) X ⊕ Nat) (X × X) ((Y × Y) × X))
      (Frm.BB (Y ⊕ List Pt) ((Y × Y) × X)) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Req Pt (Frm.Lab Nat In) (X × X) X ⊕ Nat) (X × X) ((Y × Y) × X) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Req Pt (Frm.Lab Nat In) (X × X) X ⊕ Nat) (X × X) ((Y × Y) × X) ⊕ (Y ⊕ List Pt) ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box (Frm.Key.linBox K P.cor Q)).on (Frm.Pub.pairSrc S n)))
  (vf : Frm.Sig.Pub2 Pt Y → In → Sg → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ (Empty ⊕ Pt × Frm.Pub.Act Pt ⊕ A) ⊕ HX)
      (Frm.SB (Frm.Sig.Pub2 Pt Y) HY ⊕ Unit ⊕ (Empty ⊕ Unit ⊕ C) ⊕ HY) (Pt × In × Sg)) :
  Frm.forge P true vf
      (Frm.scheme (Frm.Sig.pair S enc₂) P uY
        (Frm.Pub.published (Frm.Pub.pairZ S) (Frm.Pub.pairV K) (Frm.Key.linBox K P.cor Q) (Frm.Key.linBox K P.cor Q) R))
      T ≤
    Frm.Pre.preEuf (S.two enc₂) vf uY
        (Frm.Pre.toPre
          ((((((Frm.Pub.simPublished (Frm.Pub.pairZ S) (Frm.Pub.pairV K) (Frm.Key.linBox K P.cor Q) (fun r => (r, 0))
                                (Sum.map id fun x => x.fst) σ).left
                            HX HY).right
                        (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun (Frm.Sig.pair S enc₂) P (Frm.Key.linBox K P.cor Q) (Frm.Std.SA Pt)
                      (Frm.Pre.SC (Frm.Sig.Pub2 Pt Y) (Y × Y)))).comp
                (Frm.Pre.simPre (Frm.Sig.pair S enc₂) P (fun W r => Sum.inr (W, r)) n (Frm.Sig.simOne id))).absorb
            T)) +
      δ
-/
#guard_msgs in #check Frm.Pub.published_pair
/-- info: 'Frm.Pub.published_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pub.published_pair

/-! ## Resharing (Section 7) -/

-- Suppose a layer realizes, with error δ, F_open for linear maps into X × O on a source headed by a mask record drawn from M.
-- Suppose also that M is invariant under x ↦ a − x and that every allowed set has an honest member. Then resharing over this
-- layer realizes F_open into O with error δ, on the source where new parties may hold the key after an old party has read it.
/--
info: Frm.Key.reshare_any {Pt Pb L X O A C A' C' K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {δ : Rat}
  {M : Skel.Dist X} (p : Pb) (cor nw : Pt → Bool) (Q : List Pt → Prop)
  (hQ : ∀ (W : List Pt), Q W → ∃ j, j ∈ W ∧ cor j = false) (hM : Frm.Key.Flip K M) {S : Frm.Src Pt Pb X A C}
  {R : Comp.Res (Frm.BH Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X (X × O)) X (X × O)) (Frm.BB Pb (X × O)) A' C'}
  {σ :
    Comp.Simu A' C' (Frm.BN Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X (X × O)) X (X × O) ⊕ Pt ⊕ A)
      (Frm.BD Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X (X × O)) X (X × O) ⊕ Unit ⊕ C)}
  (h : Comp.Realizes δ R σ ((Frm.box (Frm.Key.linBox K cor Q)).on ((Frm.Key.masked M p).on S))) :
  Comp.Realizes δ (Frm.Key.reshWide K id cor nw Q R)
    (((((σ.left Unit (List (Pt × Frm.Key.Tg Pt Pb X))).right (Pt × Frm.Key.RAct Pt Pb X) Bool).comp
              (Frm.Key.simResh Frm.Key.Code.inl M cor nw Q A C)).right
          Empty Empty).comp
      (Frm.Pub.simNarrow (Frm.Key.wide K Pb O id) (Frm.Key.MvA Pt ⊕ A) (Option Pb ⊕ C)))
    ((Frm.box (Frm.Key.linBox K cor Q)).on (Frm.Key.movedT nw S))
-/
#guard_msgs in #check Frm.Key.reshare_any
/-- info: 'Frm.Key.reshare_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.reshare_any

-- For any key generation, slot distribution, n records and split of parties into old and new, the standard source behind the
-- move step realizes the standard source with error 0. New parties get the key only when the adversary moves it, and moves pass
-- only after a touch of an old holder returned the key.
/--
info: Frm.Key.moved_std {Pt Pb X : Type} (gen : Skel.Dist X) (pub : X → Pb) (D : X → Skel.Dist X) (mk : List Pt → Pb)
  (n : Nat) (nw : Pt → Bool) :
  Comp.Realizes 0 (Frm.Key.movedT nw (Frm.Std.stdSrc gen pub D mk n)) (Frm.Key.simStdMoved Pb nw)
    (Frm.Std.stdSrc gen pub D mk n)
-/
#guard_msgs in #check Frm.Key.moved_std
/-- info: 'Frm.Key.moved_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.moved_std

-- Assume a layer realizes, with error δ, F_open into X × O on a standard source with n records, headed by a mask from M
-- invariant under x ↦ a − x. Assume every allowed set has an honest member, and the standard program is ε-simulatable from the
-- output (ε ≥ 0). Then forgery over resharing is at most δ + nε plus an explicit reduction's EUF-CMA advantage.
/--
info: Frm.Key.reshare_any_cma {Pt Pb X O A' C' K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {δ ε : Rat}
  {M : Skel.Dist X} (p : Pb) (nw : Pt → Bool) (Q : List Pt → Prop) {In Sl Out HX HY : Type} (P : Frm.Pol Pt)
  (hQ : ∀ (W : List Pt), Q W → ∃ j, j ∈ W ∧ P.cor j = false) {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (hM : Frm.Key.Flip K M) (n : Nat)
  (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Std.Shape Γ idx d) (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε)
  {R :
    Comp.Res (Frm.BH Pt (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Sl In) X O) X (X × O)) X (X × O)) (Frm.BB Pb (X × O)) A' C'}
  {σ :
    Comp.Simu A' C'
      (Frm.BN Pt (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Sl In) X O) X (X × O)) X (X × O) ⊕ Pt ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Sl In) X O) X (X × O)) X (X × O) ⊕ Unit ⊕ Pb ⊕ Bool)}
  (hR :
    Comp.Realizes δ R σ
      ((Frm.box (Frm.Key.linBox K P.cor Q)).on ((Frm.Key.masked M p).on (Frm.Std.stdSrc F.gen F.pub D mk n))))
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Sl In ⊕ (Empty ⊕ Pt × Frm.Key.RAct Pt Pb X ⊕ A' ⊕ Unit) ⊕ HX)
      (Frm.SB Pb HY ⊕ Unit ⊕ (Empty ⊕ Bool ⊕ C' ⊕ List (Pt × Frm.Key.Tg Pt Pb X)) ⊕ HY) (Pt × In × Out)) :
  Frm.forge P Γ.once vf (Frm.scheme Γ P uY (Frm.Key.reshWide K id P.cor nw Q R)) T ≤
    Frm.cma F vf uY
        (Frm.Ev.toCma
          (((((((((((σ.left Unit (List (Pt × Frm.Key.Tg Pt Pb X))).right (Pt × Frm.Key.RAct Pt Pb X) Bool).comp
                                            (Frm.Key.simResh Frm.Key.Code.inl M P.cor nw Q (Frm.Std.SA Pt)
                                              (Pb ⊕ Bool))).right
                                        Empty Empty).comp
                                    (Frm.Pub.simNarrow (Frm.Key.wide K Pb O id) (Frm.Key.MvA Pt ⊕ Frm.Std.SA Pt)
                                      (Option Pb ⊕ Pb ⊕ Bool))).comp
                                ((Frm.Key.simStdMoved Pb nw).right (Frm.BN Pt (Frm.Lab Sl In) X O)
                                  (Frm.BD Pt (Frm.Lab Sl In) X O))).left
                            HX HY).right
                        (Pt × Frm.Act Sl In) Unit).comp
                    (Frm.simRun Γ P (Frm.Key.linBox K P.cor Q) (Frm.Std.SA Pt) (Pb ⊕ Bool))).comp
                (Frm.Std.simStd Γ P mk idx n sim)).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Key.reshare_any_cma
/-- info: 'Frm.Key.reshare_any_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.reshare_any_cma

-- Threshold ECDSA with key resharing runs over a resource that δ-realizes F_open on allowed sets, each with an honest member,
-- above a masked standard source with n presignatures and a mask distribution M invariant under x ↦ a − x. Forgery on an
-- unaccepted input is at most δ + n·t/|nonzero nonces| plus an explicit reduction's EUF-CMA advantage, where t bounds the
-- nonces sharing one conv(k·g).
/--
info: Frm.Key.Ecdsa.reshared {Pt K G In HX HY A C : Type} [Lean.Grind.Field K] [Frm.Mod K G] (u : List K) (g : G)
  (conv : G → K) (pt : In → HX) (hs : HY → K) {δ : Rat} {t : Nat}
  (ht : ∀ (c : K), (List.filter (fun k => decide (conv (Frm.Mod.smul k g) = c)) (Frm.Inv.nz u)).length ≤ t)
  (P : Frm.Pol Pt) (Q : List Pt → Prop) (n : Nat) {uY : List HY} (hY : uY ≠ []) {M : Skel.Dist (Frm.Inv.V K)}
  (hM : Frm.Key.Flip K M) (p : Frm.Key.Ecdsa.PK Pt G) (nw : Pt → Bool)
  (hQ : ∀ (W : List Pt), Q W → ∃ j, j ∈ W ∧ P.cor j = false)
  {R :
    Comp.Res
      (Frm.BH Pt
        (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G)) (Frm.Inv.V K)
          (Frm.Inv.V K × Frm.Inv.W K G))
        (Frm.Inv.V K) (Frm.Inv.V K × Frm.Inv.W K G))
      (Frm.BB (Frm.Key.Ecdsa.PK Pt G) (Frm.Inv.V K × Frm.Inv.W K G)) A C}
  {σ :
    Comp.Simu A C
      (Frm.BN Pt
          (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G)) (Frm.Inv.V K)
            (Frm.Inv.V K × Frm.Inv.W K G))
          (Frm.Inv.V K) (Frm.Inv.V K × Frm.Inv.W K G) ⊕
        Pt ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt
          (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G)) (Frm.Inv.V K)
            (Frm.Inv.V K × Frm.Inv.W K G))
          (Frm.Inv.V K) (Frm.Inv.V K × Frm.Inv.W K G) ⊕
        Unit ⊕ Frm.Key.Ecdsa.PK Pt G ⊕ Bool)}
  (hR :
    Comp.Realizes δ R σ
      ((Frm.box (Frm.Key.linBox K P.cor Q)).on
        ((Frm.Key.masked M p).on
          (Frm.Std.stdSrc (Frm.Key.Ecdsa.alg u g conv pt hs).gen (Frm.Key.Ecdsa.alg u g conv pt hs).pub
            (Frm.Key.Ecdsa.slot u) Frm.Inv.mkSlot n))))
  (T :
    Skel.Prog
      (Frm.SH Pt In HX ⊕
        Pt × Frm.Act Nat In ⊕ (Empty ⊕ Pt × Frm.Key.RAct Pt (Frm.Inv.Pub Pt G Unit) (Frm.Inv.V K) ⊕ A ⊕ Unit) ⊕ HX)
      (Frm.SB (Frm.Inv.Pub Pt G Unit) HY ⊕
        Unit ⊕ (Empty ⊕ Bool ⊕ C ⊕ List (Pt × Frm.Key.Tg Pt (Frm.Inv.Pub Pt G Unit) (Frm.Inv.V K))) ⊕ HY)
      (Pt × In × K × K)) :
  Frm.forge P true (Frm.Inv.ecdsaVf g conv pt hs)
      (Frm.scheme (Frm.Key.Ecdsa.prg g conv pt hs) P uY (Frm.Key.reshWide K id P.cor nw Q R)) T ≤
    Frm.cma (Frm.Key.Ecdsa.alg u g conv pt hs) (Frm.Inv.ecdsaVf g conv pt hs) uY
        (Frm.Ev.toCma
          (((((((((((σ.left Unit (List (Pt × Frm.Key.Tg Pt (Frm.Key.Ecdsa.PK Pt G) (Frm.Inv.V K)))).right
                                                (Pt × Frm.Key.RAct Pt (Frm.Key.Ecdsa.PK Pt G) (Frm.Inv.V K)) Bool).comp
                                            (Frm.Key.simResh Frm.Key.Code.inl M P.cor nw Q (Frm.Std.SA Pt)
                                              (Frm.Key.Ecdsa.PK Pt G ⊕ Bool))).right
                                        Empty Empty).comp
                                    (Frm.Pub.simNarrow (Frm.Key.wide K (Frm.Key.Ecdsa.PK Pt G) (Frm.Inv.W K G) id)
                                      (Frm.Key.MvA Pt ⊕ Frm.Std.SA Pt)
                                      (Option (Frm.Key.Ecdsa.PK Pt G) ⊕ Frm.Key.Ecdsa.PK Pt G ⊕ Bool))).comp
                                ((Frm.Key.simStdMoved (Frm.Key.Ecdsa.PK Pt G) nw).right
                                  (Frm.BN Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G))
                                  (Frm.BD Pt (Frm.Lab Nat In) (Frm.Inv.V K) (Frm.Inv.W K G)))).left
                            HX HY).right
                        (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun (Frm.Key.Ecdsa.prg g conv pt hs) P (Frm.Key.linBox K P.cor Q) (Frm.Std.SA Pt)
                      (Frm.Key.Ecdsa.PK Pt G ⊕ Bool))).comp
                (Frm.Std.simStd (Frm.Key.Ecdsa.prg g conv pt hs) P Frm.Inv.mkSlot some n
                  (Frm.Key.Ecdsa.sim g pt hs))).absorb
            T)) +
      (δ + ↑n * Frm.Inv.slotErr u t)
-/
#guard_msgs in #check Frm.Key.Ecdsa.reshared
/-- info: 'Frm.Key.Ecdsa.reshared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.Ecdsa.reshared

-- For any target O, take Shamir openings into X × O for two committees, over uniform dealing on finite X. The old committee
-- opens the key minus a mask from M invariant under x ↦ a − x and attests it. This resharing realizes F_open for linear maps
-- into O on the standard source with error 0. It needs invertible points with invertible differences within a committee, at
-- most deg c corrupt members in committee c, and allowed sets without repeats within one committee c having deg c + 1 honest
-- members.
/--
info: Frm.Dl.two_committees {Pt K Pb L X O : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {M : Skel.Dist X}
  (p : Pb) (cor nw : Pt → Bool) (deg : Nat → Nat) (pt inv : Pt → K) (bad : Nat → List Pt)
  (hu : ∀ (i : Pt), inv i * pt i = 1) (few : ∀ (c : Nat), (bad c).length ≤ deg c)
  (hc : ∀ (j : Pt), cor j = true → j ∈ bad (nw j).toNat)
  (ap : ∀ (i j : Pt), i ≠ j → (nw i).toNat = (nw j).toNat → ∃ u, u * (pt i - pt j) = 1) (Q : List Pt → Prop)
  (hQ :
    ∀ (W : List Pt),
      Q W →
        W.Nodup ∧ ∃ c, (∀ (j : Pt), j ∈ W → (nw j).toNat = c) ∧ deg c + 1 ≤ (List.filter (fun j => !cor j) W).length)
  {u : List X} (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u) {gen : Skel.Dist X} {pub : X → Pb} {D : X → Skel.Dist X}
  {mk : List Pt → Pb} {n : Nat} (hM : Frm.Key.Flip K M) :
  have S := fun bad => Frm.Lss.shamir (fun i => (nw i).toNat) deg pt inv bad;
  have Z := Frm.Dl.eagerBorn M p (Frm.Dl.stdBorn gen pub D mk n);
  Comp.Realizes 0
    (Frm.Key.reshWide K id cor nw Q
      (Frm.Lss.engine (S fun x => []) (Frm.Key.linBox K cor Q)
        (Frm.Dl.dealerN (S fun x => []) cor (Frm.Dl.coinsN (S fun x => []) u 2) Z)))
    ((((((((((Frm.Dl.simN Pt cor 2 (Frm.Dl.coinsN (S fun x => []) u 2) Z.born).left Unit
                                      (List
                                        (Pt ×
                                          Frm.Lss.Msg Pt Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X (X × O)) X
                                            (X × O)))).right
                                  (Frm.Lss.Dlv Pt Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X (X × O)) X (X × O)) Bool).comp
                              (Frm.Lss.sim (S bad) cor (Pt ⊕ Frm.Std.SA Pt) (Unit ⊕ Pb ⊕ Bool))).left
                          Unit (List (Pt × Frm.Key.Tg Pt Pb X))).right
                      (Pt × Frm.Key.RAct Pt Pb X) Bool).comp
                  (Frm.Key.simResh Frm.Key.Code.inl M cor nw Q (Frm.Std.SA Pt) (Pb ⊕ Bool))).right
              Empty Empty).comp
          (Frm.Pub.simNarrow (Frm.Key.wide K Pb O id) (Frm.Key.MvA Pt ⊕ Frm.Std.SA Pt) (Option Pb ⊕ Pb ⊕ Bool))).comp
      ((Frm.Key.simStdMoved Pb nw).right (Frm.BN Pt L X O) (Frm.BD Pt L X O)))
    ((Frm.box (Frm.Key.linBox K cor Q)).on (Frm.Std.stdSrc gen pub D mk n))
-/
#guard_msgs in #check Frm.Dl.two_committees
/-- info: 'Frm.Dl.two_committees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.two_committees

-- If every allowed set has an honest member, the mask M is invariant under x ↦ a − x, pr: X′ → X is linear with D(pr k) =
-- pr(D′(k)), and R realizes with error δ F_open over the masked standard source on X′, then resharing on R with a tag board,
-- seen through pr, realizes F_open over the standard source (pr(gen), D) with error δ.
/--
info: Frm.Key.reshare_image {Pt Pb L X X' O A' C' K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K X'] [Frm.Mod K O]
  {δ : Rat} (p : Pb) (cor nw : Pt → Bool) (Q : List Pt → Prop) (hQ : ∀ (W : List Pt), Q W → ∃ j, j ∈ W ∧ cor j = false)
  {M : Skel.Dist X'} (hM : Frm.Key.Flip K M) {pr : X' → X}
  (hp : ∀ (a b : X') (r : K), pr (a + Frm.Mod.smul r b) = pr a + Frm.Mod.smul r (pr b)) {gen : Skel.Dist X'}
  {D' : X' → Skel.Dist X'} {D : X → Skel.Dist X} (hD : ∀ (k : X'), (D (pr k)).Eqv (Skel.Dist.map pr (D' k)))
  {pub : X → Pb} {mk : List Pt → Pb} {n : Nat}
  {R : Comp.Res (Frm.BH Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X' (X' × O)) X' (X' × O)) (Frm.BB Pb (X' × O)) A' C'}
  {σ :
    Comp.Simu A' C' (Frm.BN Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X' (X' × O)) X' (X' × O) ⊕ Pt ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Key.RL Pt (Frm.Req Pt L X O) X' (X' × O)) X' (X' × O) ⊕ Unit ⊕ Pb ⊕ Bool)}
  (h :
    Comp.Realizes δ R σ
      ((Frm.box (Frm.Key.linBox K cor Q)).on
        ((Frm.Key.masked M p).on (Frm.Std.stdSrc gen (fun k => pub (pr k)) D' mk n)))) :
  Comp.Realizes δ (Frm.Key.reshWide K pr cor nw Q R)
    ((((((σ.left Unit (List (Pt × Frm.Key.Tg Pt Pb X'))).right (Pt × Frm.Key.RAct Pt Pb X') Bool).comp
                  (Frm.Key.simResh Frm.Key.Code.inl M cor nw Q (Frm.Std.SA Pt) (Pb ⊕ Bool))).comp
              ((Frm.Key.simStdMoved Pb nw).right (Frm.BN Pt (Frm.Req Pt L X O) X' (X' × O))
                (Frm.BD Pt (Frm.Req Pt L X O) X' (X' × O)))).right
          Empty Empty).comp
      (Frm.Pub.simNarrow (Frm.Key.wide K Pb O pr) (Frm.Std.SA Pt) (Pb ⊕ Bool)))
    ((Frm.box (Frm.Key.linBox K cor Q)).on (Frm.Std.stdSrc (Skel.Dist.map pr gen) pub D mk n))
-/
#guard_msgs in #check Frm.Key.reshare_image
/-- info: 'Frm.Key.reshare_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.reshare_image

-- If every set in Q has an honest member, M is invariant under x ↦ a − x, the hash range is nonempty, the program has
-- presignature shape and is ε-simulatable (ε ≥ 0), and R realizes F_open over the masked presignature source with n records
-- with error δ, then unaccepted-input forgery against the program over resharing on R is at most δ + nε plus an explicit
-- reduction's presignature-game advantage.
/--
info: Frm.Key.reshare_any_pre {Pt Pb X O A' C' K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {δ ε : Rat}
  {M : Skel.Dist X} (p : Pb) (nw : Pt → Bool) (Q : List Pt → Prop) {In Out HX HY : Type} (P : Frm.Pol Pt)
  (hQ : ∀ (W : List Pt), Q W → ∃ j, j ∈ W ∧ P.cor j = false) {Pp Sg : Type} {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat} {uY : List HY}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} (hM : Frm.Key.Flip K M) (n : Nat) (hY : uY ≠ [])
  (hε : 0 ≤ ε) (hs : Frm.Pre.Shape Γ d) (h : Frm.Pre.FinSim Γ F mk d uY sim ε)
  {R :
    Comp.Res (Frm.BH Pt (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Nat In) X O) X (X × O)) X (X × O)) (Frm.BB Pb (X × O)) A'
      C'}
  {σ :
    Comp.Simu A' C'
      (Frm.BN Pt (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Nat In) X O) X (X × O)) X (X × O) ⊕ Pt ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Nat In) X O) X (X × O)) X (X × O) ⊕ Unit ⊕ Frm.Pre.SC Pb Pp)}
  (hR : Comp.Realizes δ R σ ((Frm.box (Frm.Key.linBox K P.cor Q)).on ((Frm.Key.masked M p).on (Frm.Pre.preSrc F mk n))))
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH Pt In HX ⊕ Pt × Frm.Act Nat In ⊕ (Empty ⊕ Pt × Frm.Key.RAct Pt Pb X ⊕ A' ⊕ Unit) ⊕ HX)
      (Frm.SB Pb HY ⊕ Unit ⊕ (Empty ⊕ Bool ⊕ C' ⊕ List (Pt × Frm.Key.Tg Pt Pb X)) ⊕ HY) (Pt × In × Sg)) :
  Frm.forge P true vf (Frm.scheme Γ P uY (Frm.Key.reshWide K id P.cor nw Q R)) T ≤
    Frm.Pre.preEuf F vf uY
        (Frm.Pre.toPre
          (((((((((((σ.left Unit (List (Pt × Frm.Key.Tg Pt Pb X))).right (Pt × Frm.Key.RAct Pt Pb X) Bool).comp
                                            (Frm.Key.simResh Frm.Key.Code.inl M P.cor nw Q (Frm.Std.SA Pt)
                                              (Frm.Pre.SC Pb Pp))).right
                                        Empty Empty).comp
                                    (Frm.Pub.simNarrow (Frm.Key.wide K Pb O id) (Frm.Key.MvA Pt ⊕ Frm.Std.SA Pt)
                                      (Option Pb ⊕ Frm.Pre.SC Pb Pp))).comp
                                ((Frm.Key.simPreMoved Pb Pp nw).right (Frm.BN Pt (Frm.Lab Nat In) X O)
                                  (Frm.BD Pt (Frm.Lab Nat In) X O))).left
                            HX HY).right
                        (Pt × Frm.Act Nat In) Unit).comp
                    (Frm.simRun Γ P (Frm.Key.linBox K P.cor Q) (Frm.Key.SAP Pt) (Frm.Pre.SC Pb Pp))).comp
                (Frm.Pre.simPre Γ P mk n sim)).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Key.reshare_any_pre
/-- info: 'Frm.Key.reshare_any_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.reshare_any_pre

/-! ## Derived keys (Section 7) -/

-- On any source, the stateless protocol without messages realizes F_open for affine maps from F_open for linear maps, with
-- error 0 and the given simulator. Each affine map is opened through its linear part, and its constant is added on delivery.
/--
info: Frm.Key.affine_realizes {Pt Pb L X O A C : Type} (K : Type) [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  (cor : Pt → Bool) (Q : List Pt → Prop) (S : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 ((Frm.Key.affine K).on ((Frm.box (Frm.Key.linBox K cor Q)).on S)) (Frm.Key.simAff K A C)
    ((Frm.box (Frm.Key.affBox K cor Q)).on S)
-/
#guard_msgs in #check Frm.Key.affine_realizes
/-- info: 'Frm.Key.affine_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.affine_realizes

-- Let Γ be standard and ε-simulatable from the output (ε ≥ 0), with a tweak (τ, dp, sh, ok) fitting the scheme. If an MPC layer
-- δ-realizes F_open for linear maps over the standard source with n records, then the derived-key protocol on inputs (w, m),
-- opening affine maps through it, (δ + nε)-realizes F_alg under key x + τ(w), answering only when ok(w, pk) holds.
/--
info: Frm.Key.derive_slots_engine {Pt Pb In Sl X O Out HX HY Tw A C : Type} (K : Type) [Lean.Grind.CommRing K] [Frm.Mod K X]
  {Z : Frm.Key.Tweak Tw X Pb} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} [Frm.Mod K O] {F : Frm.Alg X Pb In Out HX HY}
  {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat} {uY : List HY}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {δ ε : Rat} (hs : Frm.Std.Shape Γ idx d)
  (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε) (hZ : Frm.Key.Tweak.Fits K Z F D) (P : Frm.Pol Pt) (Q : List Pt → Prop)
  (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Req Pt (Frm.Lab Sl (Tw × In)) X O) X O) (Frm.BB Pb O) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Req Pt (Frm.Lab Sl (Tw × In)) X O) X O ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Req Pt (Frm.Lab Sl (Tw × In)) X O) X O ⊕ Pb ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box (Frm.Key.linBox K P.cor Q)).on (Frm.Std.stdSrc F.gen F.pub D mk n))) :
  Comp.Realizes (δ + ↑n * ε) (Frm.scheme (Frm.Key.Tweak.prg K Z Γ) P uY ((Frm.Key.affine K).on R))
    ((((((σ.right Empty Empty).comp (Frm.Key.simAff K (Frm.Std.SA Pt) (Pb ⊕ Bool))).left HX HY).right
              (Pt × Frm.Act Sl (Tw × In)) Unit).comp
          (Frm.simRun (Frm.Key.Tweak.prg K Z Γ) P (Frm.Key.affBox K P.cor Q) (Frm.Std.SA Pt) (Pb ⊕ Bool))).comp
      (Frm.Std.simStd (Frm.Key.Tweak.prg K Z Γ) P mk idx n (Z.sim sim)))
    ((Frm.Key.Tweak.alg K Z F).res P Γ.once uY)
-/
#guard_msgs in #check Frm.Key.derive_slots_engine
/-- info: 'Frm.Key.derive_slots_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.derive_slots_engine

-- Fix a key k in Gen's support. Let the program be standard and ε-simulatable from the output, with ε ≥ 0. Suppose pk(k+τ(w)) =
-- dp_w(pk), the support is closed under allowed tweaks, and D(k+τ(w)) ≡ sh_w(D(k)). Then Exec of the key-derived program, on a
-- standard source with key k and n records, realizes F_alg of the derived scheme at k with error nε.
/--
info: Frm.Key.derive_slots_key {Pt Pb In Sl X O Out HX HY Tw : Type} (K : Type) [Lean.Grind.CommRing K] [Frm.Mod K X]
  {Z : Frm.Key.Tweak Tw X Pb} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X}
  {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat} {uY : List HY}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε : Rat} (hs : Frm.Std.Shape Γ idx d)
  (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε) (hZ : Frm.Key.Tweak.Fits K Z F D) (P : Frm.Pol Pt) (x0 : X) (n : Nat)
  (hY : uY ≠ []) (hε : 0 ≤ ε) {k : X} (hk : F.gen.Supp k) :
  Comp.Realizes (↑n * ε) (Frm.ideal (Frm.Key.Tweak.prg K Z Γ) P x0 uY (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n))
    (Frm.Std.simStd (Frm.Key.Tweak.prg K Z Γ) P mk idx n (Z.sim sim)) (((Frm.Key.Tweak.alg K Z F).at k).res P Γ.once uY)
-/
#guard_msgs in #check Frm.Key.derive_slots_key
/-- info: 'Frm.Key.derive_slots_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.derive_slots_key

-- In the related-key EUF-CMA game of BLS, (w,m) is signed with key x+τ(w) and verified under pk+τ(w)g. The adversary's
-- advantage is at most, with no loss, the EUF-CMA advantage of an explicit converter against BLS on pairs (w,m) hashed as
-- enc(y+τ(w)g, m). The pairing need only be linear in its first argument, with pair(ah,g)=pair(h,ag).
/--
info: Frm.Key.bls_related_le {In HX Tw K G Gt : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (g : G) (enc : G → In → HX)
  (τ : Tw → K) [Frm.Mod K Gt] (gen : Skel.Dist K) (pair : G → G → Gt)
  (hl : ∀ (a b : G) (r : K), pair (a + Frm.Mod.smul r b) g = pair a g + Frm.Mod.smul r (pair b g))
  (hp : ∀ (a : K) (h : G), pair (Frm.Mod.smul a h) g = pair h (Frm.Mod.smul a g)) (uY : List G)
  (B : G → Skel.Prog (HX ⊕ Tw × In) (G ⊕ Option G) ((Tw × In) × Option G)) :
  Frm.cma (Frm.Key.related K (Frm.Ev.bls gen g enc).alg τ)
      (Frm.Key.relVf (Frm.Ev.blsVf g enc pair) fun w y => y + Frm.Mod.smul (τ w) g) uY B ≤
    Frm.cma (Frm.Ev.bls gen g (Frm.Key.encD g enc τ)).alg (Frm.Ev.blsVf g (Frm.Key.encD g enc τ) pair) uY
      (Frm.Key.convert (Frm.Key.blsShift g enc τ 1) (Frm.Key.blsShift g enc τ (-1)) B)
-/
#guard_msgs in #check Frm.Key.bls_related_le
/-- info: 'Frm.Key.bls_related_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.bls_related_le

-- Consider two-round seeded Schnorr with derived keys, where the challenge hashes y+φ(τ(w)) and the response uses the untweaked
-- x, on an MPC layer with error δ. Forgery on an unaccepted (w,m) under key y+φ(τ(w)) has probability at most a key-only
-- reduction's success plus a(q+1+a)pr + δ. Here q counts hash calls plus activations and a counts activations. This assumes
-- injective φ∘τ, an injective hash encoding, and nonce spread pr.
/--
info: Frm.Sig.tweaked_engine {K X Y In HX HY Pt Tw A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  {pr δ : Rat} {S : Frm.Sig.Sigma K X Y In HX HY} {τ : Tw → X} (F : S.Fit pr)
  (hτ : ∀ (w w' : Tw), S.φ (τ w) = S.φ (τ w') → w = w')
  (hy : ∀ (y y' r r' : Y) (m m' : In), S.enc y r m = S.enc y' r' m' → y = y') (P : Frm.Pol Pt) (n : Nat) {uY : List HY}
  (hY : uY ≠ []) (B : Frm.BoxPar Pt X (Y × X)) (hc : B.cor = P.cor) (hB : B.Reads) (h0 : B.x0 = 0)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat (Tw × In)) X (Y × X)) (Frm.BB (Frm.Sig.Pub Pt Y) (Y × X)) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat (Tw × In)) X (Y × X) ⊕ Frm.Sig.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat (Tw × In)) X (Y × X) ⊕ Option Y)}
  (h : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Sig.src (S.tweaked τ) Frm.Sig.even n)))
  (T :
    Skel.Prog (Frm.SH Pt (Tw × In) HX ⊕ Pt × Frm.Act Nat (Tw × In) ⊕ A ⊕ HX)
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Unit ⊕ C ⊕ HY) (Pt × (Tw × In) × Y × X))
  {q a : Nat} (bH : Skel.Prog.Budget Frm.Sig.tH T q) (bA : Skel.Prog.Budget Frm.Sig.tA T a) :
  Frm.forge P true (S.vfD τ) (Frm.scheme (Frm.Sig.seeded (S.tweaked τ)) P uY R) T ≤
    Frm.Sig.koBy (S.tweaked τ) (S.vfD τ) uY
          (Frm.Sig.toKo (S.tweaked τ) P uY n
            ((((σ.left HX HY).right (Pt × Frm.Act Nat (Tw × In)) Unit).comp
                  (Frm.simRun (Frm.Sig.seeded (S.tweaked τ)) P B (Frm.Sig.SA Pt) (Option Y))).absorb
              T)) +
        ↑(a * (q + 1 + a)) * pr +
      δ
-/
#guard_msgs in #check Frm.Sig.tweaked_engine
/-- info: 'Frm.Sig.tweaked_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.tweaked_engine

-- Let k be a key in the support of Gen. Suppose Γ is standard, records are drawn from a key-independent D, Γ is ε-simulatable
-- from the output under each key k'+τ(w) with k' in the support of Gen, pk(k+τ(w)) = dp_w(pk(k)), and ε ≥ 0. Then Exec of the
-- tweak-derived program on the standard source with key k and n records realizes F_alg of the related-key scheme at k with
-- error nε.
/--
info: Frm.Key.derive_realizes_key {Pt Pb In Sl X O Out HX HY Tw : Type} {ε : Rat} (K : Type) [Lean.Grind.CommRing K]
  [Frm.Mod K X] {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY} {D : Skel.Dist X}
  {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat} {uY : List HY}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (hs : Frm.Std.Shape Γ idx d) {τ : Tw → X}
  (h : ∀ (k : X) (w : Tw), F.gen.Supp k → Frm.Std.OutSim Γ (F.at (k + τ w)) (fun x => D) mk idx d uY sim ε)
  {dp : Tw → Pb → Pb} (hp : ∀ (k : X) (w : Tw), F.pub (k + τ w) = dp w (F.pub k)) (P : Frm.Pol Pt) (x0 : X) (n : Nat)
  (hY : uY ≠ []) (hε : 0 ≤ ε) {k : X} (h0 : F.gen.Supp k) :
  Comp.Realizes (↑n * ε)
    (Frm.ideal (Frm.Key.derive K Γ τ dp) P x0 uY (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub (fun x => D) mk n))
    (Frm.Std.simStd (Frm.Key.derive K Γ τ dp) P mk idx n fun a p m => sim a (Frm.Key.onHead (dp m.fst) p) m.snd)
    (((Frm.Key.related K F τ).at k).res P Γ.once uY)
-/
#guard_msgs in #check Frm.Key.derive_realizes_key
/-- info: 'Frm.Key.derive_realizes_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.derive_realizes_key

-- For Fiat–Shamir signatures with a linear map φ, any adversary's winning probability in the related-key game is at most the
-- EUF-CMA winning probability of an explicit wrapper of it against the tweaked scheme. The game signs (w,m) under x+τ(w) and
-- verifies under pk+φ(τ(w)). The tweaked scheme signs with x and hashes pk+φ(τ(w)) with the commitment and m.
/--
info: Frm.Key.sigma_related_le {Pt In X HX HY Tw K Y : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (τ : Tw → X) (uY : List HY)
  (B : Frm.Sig.Pub Pt Y → Skel.Prog (HX ⊕ Tw × In) (HY ⊕ Y × X) ((Tw × In) × Y × X)) :
  Frm.cma (Frm.Key.related K S.alg τ) (S.vfD τ) uY B ≤
    Frm.cma (S.tweaked τ).alg (S.tweaked τ).vf uY
      (Frm.Key.convert (Frm.Key.sigShift S τ 1) (Frm.Key.sigShift S τ (-1)) B)
-/
#guard_msgs in #check Frm.Key.sigma_related_le
/-- info: 'Frm.Key.sigma_related_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.sigma_related_le

-- A Fiat–Shamir signer answers (w,m) under the key x+τ(w), with a challenge from any input S.enc that is a function of the
-- public key of x, R and (w,m), and signatures are verified under the derived key with the same input. A forgery in this game has
-- probability at most the EUF-CMA advantage against S on pairs (w,m), for an adversary that adds and removes c·τ(w).
/--
info: Frm.Key.sigma_named_le {Pt In X HX HY Tw K Y : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y (Tw × In) HX HY) (τ : Tw → X) (uY : List HY)
  (B : Frm.Sig.Pub Pt Y → Skel.Prog (HX ⊕ Tw × In) (HY ⊕ Y × X) ((Tw × In) × Y × X)) :
  Frm.cma
      (have __src := S.alg;
      { gen := __src.gen, pub := __src.pub, eval := Frm.Key.sigNamed S τ })
      (Frm.Key.sigNamedVf S τ) uY B ≤
    Frm.cma S.alg S.vf uY (Frm.Key.convert (Frm.Key.sigNamedShift S τ 1) (Frm.Key.sigNamedShift S τ (-1)) B)
-/
#guard_msgs in #check Frm.Key.sigma_named_le
/-- info: 'Frm.Key.sigma_named_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.sigma_named_le

-- BLS answers (w,m) under the key x+τ(w), hashing any function enc of the public key of x and (w,m), and signatures are
-- verified under the derived key with the same input. For a pairing that is linear on the left with pair(ah,g)=pair(h,ag), a
-- forgery has probability at most the EUF-CMA advantage against BLS on pairs (w,m) with this input.
/--
info: Frm.Key.bls_named_le {In HX Tw K G Gt : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] (g : G) (enc : G → Tw × In → HX)
  (τ : Tw → K) [Frm.Mod K Gt] (gen : Skel.Dist K) (pair : G → G → Gt)
  (hl : ∀ (a b : G) (r : K), pair (a + Frm.Mod.smul r b) g = pair a g + Frm.Mod.smul r (pair b g))
  (hp : ∀ (a : K) (h : G), pair (Frm.Mod.smul a h) g = pair h (Frm.Mod.smul a g)) (uY : List G)
  (B : G → Skel.Prog (HX ⊕ Tw × In) (G ⊕ Option G) ((Tw × In) × Option G)) :
  Frm.cma
      (have __src := (Frm.Ev.bls gen g enc).alg;
      { gen := __src.gen, pub := __src.pub, eval := Frm.Key.blsNamed g enc τ })
      (Frm.Key.blsNamedVf g enc τ pair) uY B ≤
    Frm.cma (Frm.Ev.bls gen g enc).alg (Frm.Ev.blsVf g enc pair) uY
      (Frm.Key.convert (Frm.Key.blsNamedShift enc τ 1) (Frm.Key.blsNamedShift enc τ (-1)) B)
-/
#guard_msgs in #check Frm.Key.bls_named_le
/-- info: 'Frm.Key.bls_named_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.bls_named_le

-- Let the program be standard, with nonces drawn independently of the key, and ε-simulatable from the output under each key
-- x+τ(w) with x in the support of Gen, and let dp(w, pk) be the public key of x+τ(w). On an MPC layer for linear maps with error δ, forgery
-- under a derived key is at most an explicit adversary's EUF-CMA advantage against signing with x+τ(w), plus δ + nε.
/--
info: Frm.Key.derive_cma {Pt Pb In Sl X O Out HX HY Tw A C : Type} {δ ε : Rat} {K : Type} [Lean.Grind.CommRing K]
  [Frm.Mod K X] [Frm.Mod K O] {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY} {D : Skel.Dist X}
  {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat} {uY : List HY}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (hs : Frm.Std.Shape Γ idx d) {τ : Tw → X}
  (h : ∀ (k : X) (w : Tw), F.gen.Supp k → Frm.Std.OutSim Γ (F.at (k + τ w)) (fun x => D) mk idx d uY sim ε)
  {dp : Tw → Pb → Pb} (hp : ∀ (k : X) (w : Tw), F.pub (k + τ w) = dp w (F.pub k)) (P : Frm.Pol Pt) (Q : List Pt → Prop)
  (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Req Pt (Frm.Lab Sl (Tw × In)) X O) X O) (Frm.BB Pb O) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Req Pt (Frm.Lab Sl (Tw × In)) X O) X O ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Req Pt (Frm.Lab Sl (Tw × In)) X O) X O ⊕ Pb ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box (Frm.Key.linBox K P.cor Q)).on (Frm.Std.stdSrc F.gen F.pub (fun x => D) mk n)))
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH Pt (Tw × In) HX ⊕ Pt × Frm.Act Sl (Tw × In) ⊕ (Empty ⊕ A) ⊕ HX)
      (Frm.SB Pb HY ⊕ Unit ⊕ (Empty ⊕ C) ⊕ HY) (Pt × (Tw × In) × Out)) :
  Frm.forge P Γ.once (Frm.Key.relVf vf dp) (Frm.scheme (Frm.Key.derive K Γ τ dp) P uY ((Frm.Key.affine K).on R)) T ≤
    Frm.cma (Frm.Key.related K F τ) (Frm.Key.relVf vf dp) uY
        (Frm.Ev.toCma
          (((((((σ.right Empty Empty).comp (Frm.Key.simAff K (Frm.Std.SA Pt) (Pb ⊕ Bool))).left HX HY).right
                        (Pt × Frm.Act Sl (Tw × In)) Unit).comp
                    (Frm.simRun (Frm.Key.derive K Γ τ dp) P (Frm.Key.affBox K P.cor Q) (Frm.Std.SA Pt)
                      (Pb ⊕ Bool))).comp
                (Frm.Std.simStd (Frm.Key.derive K Γ τ dp) P mk idx n fun a p m =>
                  sim a (Frm.Key.onHead (dp m.fst) p) m.snd)).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Key.derive_cma
/-- info: 'Frm.Key.derive_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.derive_cma

-- The related-key game in which the signer answers only tweaks that pass a public test reduces without loss to the game with no
-- test. The reduction runs the test. The verifier rejects the empty answer and does not run the test, so forgeries under any
-- tweak count.
/--
info: Frm.Key.tested_le {Pb In X Out HX HY Tw K : Type} [Lean.Grind.CommRing K] (Z : Frm.Key.Tweak Tw X Pb) [Frm.Mod K X]
  (F : Frm.Alg X Pb In Out HX HY) (vf : Pb → Tw × In → Out → Skel.Prog HX HY Bool) (uY : List HY)
  (B : Pb → Skel.Prog (HX ⊕ Tw × In) (HY ⊕ Option Out) ((Tw × In) × Option Out)) :
  Frm.cma (Frm.Key.Tweak.alg K Z F) (Frm.Key.someVf vf) uY B ≤
    Frm.cma (Frm.Key.related K F Z.τ) vf uY (Frm.Key.screen Z B)
-/
#guard_msgs in #check Frm.Key.tested_le
/-- info: 'Frm.Key.tested_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.tested_le

-- Let the program be standard and ε-simulatable from the output, and let the tweaks fit it: those that pass the test keep the
-- support of Gen, dp gives the derived public key, and sh maps slots. On an MPC layer for linear maps with error δ, forgery
-- against the program with the test is at most an explicit adversary's advantage in the related-key game, plus δ + nε.
/--
info: Frm.Key.derive_slots_cma {Pt Pb In Sl X O Out HX HY Tw A C : Type} {δ ε : Rat} {K : Type} [Lean.Grind.CommRing K]
  (Z : Frm.Key.Tweak Tw X Pb) [Frm.Mod K X] [Frm.Mod K O] {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (hs : Frm.Std.Shape Γ idx d)
  (h : Frm.Std.OutSim Γ F D mk idx d uY sim ε) (hZ : Frm.Key.Tweak.Fits K Z F D) (P : Frm.Pol Pt) (Q : List Pt → Prop)
  (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Req Pt (Frm.Lab Sl (Tw × In)) X O) X O) (Frm.BB Pb O) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Req Pt (Frm.Lab Sl (Tw × In)) X O) X O ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Req Pt (Frm.Lab Sl (Tw × In)) X O) X O ⊕ Pb ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box (Frm.Key.linBox K P.cor Q)).on (Frm.Std.stdSrc F.gen F.pub D mk n)))
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH Pt (Tw × In) HX ⊕ Pt × Frm.Act Sl (Tw × In) ⊕ (Empty ⊕ A) ⊕ HX)
      (Frm.SB Pb HY ⊕ Unit ⊕ (Empty ⊕ C) ⊕ HY) (Pt × (Tw × In) × Option Out)) :
  Frm.forge P Γ.once (Frm.Key.someVf (Frm.Key.relVf vf Z.dp))
      (Frm.scheme (Frm.Key.Tweak.prg K Z Γ) P uY ((Frm.Key.affine K).on R)) T ≤
    Frm.cma (Frm.Key.related K F Z.τ) (Frm.Key.relVf vf Z.dp) uY
        (Frm.Key.screen Z
          (Frm.Ev.toCma
            (((((((σ.right Empty Empty).comp (Frm.Key.simAff K (Frm.Std.SA Pt) (Pb ⊕ Bool))).left HX HY).right
                          (Pt × Frm.Act Sl (Tw × In)) Unit).comp
                      (Frm.simRun (Frm.Key.Tweak.prg K Z Γ) P (Frm.Key.affBox K P.cor Q) (Frm.Std.SA Pt)
                        (Pb ⊕ Bool))).comp
                  (Frm.Std.simStd (Frm.Key.Tweak.prg K Z Γ) P mk idx n (Z.sim sim))).absorb
              T))) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Key.derive_slots_cma
/-- info: 'Frm.Key.derive_slots_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.derive_slots_cma

-- Consider threshold BLS with derived keys x+τ(w) and any key generator, where pair is linear in its first argument with
-- pair(a·h, g) = pair(h, a·g). On an MPC layer for linear maps with error δ, forgery under a derived key is at most an explicit
-- adversary's EUF-CMA advantage against BLS on messages (w, m) hashing the derived public key with m, plus δ.
/--
info: Frm.Key.bls_derived_cma {Pt In HX Tw A C : Type} {δ : Rat} {K : Type} [Lean.Grind.CommRing K] {G Gt : Type}
  [Frm.Mod K G] {Nm : Type} [Frm.Mod K Gt] (gen : Skel.Dist K) (g : G) (enc : G → In → HX) (pair : G → G → Gt)
  (hl : ∀ (a b : G) (r : K), pair (a + Frm.Mod.smul r b) g = pair a g + Frm.Mod.smul r (pair b g))
  (hp : ∀ (a : K) (h : G), pair (Frm.Mod.smul a h) g = pair h (Frm.Mod.smul a g)) (once : Bool) (τ : Tw → K)
  (P : Frm.Pol Pt) (Q : List Pt → Prop) (mk : List Pt → G) {uY : List G} (hY : uY ≠ [])
  {R : Comp.Res (Frm.BH Pt (Frm.Req Pt (Frm.Lab (Nm × List Pt) (Tw × In)) K G) K G) (Frm.BB G G) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Req Pt (Frm.Lab (Nm × List Pt) (Tw × In)) K G) K G ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Req Pt (Frm.Lab (Nm × List Pt) (Tw × In)) K G) K G ⊕ G ⊕ Bool)}
  (hR :
    Comp.Realizes δ R σ
      ((Frm.box (Frm.Key.linBox K P.cor Q)).on
        (Frm.Std.stdSrc gen (fun x => Frm.Mod.smul x g) (fun x => Skel.Dist.pure 0) mk 0)))
  (T :
    Skel.Prog (Frm.SH Pt (Tw × In) HX ⊕ Pt × Frm.Act (Nm × List Pt) (Tw × In) ⊕ (Empty ⊕ A) ⊕ HX)
      (Frm.SB G G ⊕ Unit ⊕ (Empty ⊕ C) ⊕ G) (Pt × (Tw × In) × Option G)) :
  have L := Frm.Ev.bls gen g enc;
  have Γ := Frm.Key.derive K (L.prg once 0) τ fun w y => y + Frm.Mod.smul (τ w) g;
  Frm.forge P once (Frm.Key.relVf (Frm.Ev.blsVf g enc pair) fun w y => y + Frm.Mod.smul (τ w) g)
      (Frm.scheme Γ P uY ((Frm.Key.affine K).on R)) T ≤
    Frm.cma (Frm.Ev.bls gen g (Frm.Key.encD g enc τ)).alg (Frm.Ev.blsVf g (Frm.Key.encD g enc τ) pair) uY
        (Frm.Key.convert (Frm.Key.blsShift g enc τ 1) (Frm.Key.blsShift g enc τ (-1))
          (Frm.Ev.toCma
            (((((((σ.right Empty Empty).comp (Frm.Key.simAff K (Frm.Std.SA Pt) (G ⊕ Bool))).left HX G).right
                          (Pt × Frm.Act (Nm × List Pt) (Tw × In)) Unit).comp
                      (Frm.simRun Γ P (Frm.Key.affBox K P.cor Q) (Frm.Std.SA Pt) (G ⊕ Bool))).comp
                  (Frm.Std.simStd Γ P mk (fun x => none) 0 fun a p m =>
                    L.sim a (Frm.Key.onHead (fun x => x + Frm.Mod.smul (τ m.fst) g) p) m.snd)).absorb
              T))) +
      δ
-/
#guard_msgs in #check Frm.Key.bls_derived_cma
/-- info: 'Frm.Key.bls_derived_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.bls_derived_cma

-- Consider Fiat–Shamir signatures with the commitment opened before z and with derived keys. Assume uniform nonces fitting p,
-- injective φ∘τ and a hash encoding injective in the key; the key generator is arbitrary. On an MPC layer for linear maps with error δ,
-- forgery under a derived key is at most key-only forgery against the scheme hashing the derived key, plus qS(qH+2qS+1)p + δ.
/--
info: Frm.Key.sigma_derived_ko {Pt In X HX HY Tw A C K : Type} [Lean.Grind.CommRing K] {Y : Type} [Frm.Mod K X] [Frm.Mod K Y]
  {S : Frm.Sig.Sigma K X Y In HX HY} {τ : Tw → X} {p δ : Rat} (F : S.Fit p)
  (hτ : ∀ (w w' : Tw), S.φ (τ w) = S.φ (τ w') → w = w')
  (hy : ∀ (y y' r r' : Y) (m m' : In), S.enc y r m = S.enc y' r' m' → y = y') (P : Frm.Pol Pt) (Q : List Pt → Prop)
  (n : Nat) {uY : List HY} (hY : uY ≠ [])
  {R :
    Comp.Res (Frm.BH Pt (Frm.Req Pt (Frm.Lab Nat (Tw × In)) X (Y × X)) X (Y × X)) (Frm.BB (Frm.Sig.Pub Pt Y) (Y × X)) A
      C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Req Pt (Frm.Lab Nat (Tw × In)) X (Y × X)) X (Y × X) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Req Pt (Frm.Lab Nat (Tw × In)) X (Y × X)) X (Y × X) ⊕ Frm.Sig.Pub Pt Y ⊕ Bool)}
  (hR :
    Comp.Realizes δ R σ
      ((Frm.box (Frm.Key.linBox K P.cor Q)).on
        (Frm.Std.stdSrc S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n)))
  (T :
    Skel.Prog (Frm.SH Pt (Tw × In) HX ⊕ Pt × Frm.Act Nat (Tw × In) ⊕ (Empty ⊕ A) ⊕ HX)
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Unit ⊕ (Empty ⊕ C) ⊕ HY) (Pt × (Tw × In) × Y × X)) :
  have Γ := Frm.Key.derive K (Frm.Sig.late S) τ fun w => Frm.Key.shiftKey S (τ w);
  have U :=
    ((((((σ.right Empty Empty).comp (Frm.Key.simAff K (Frm.Std.SA Pt) (Frm.Sig.Pub Pt Y ⊕ Bool))).left HX HY).right
                  (Pt × Frm.Act Nat (Tw × In)) Unit).comp
              (Frm.simRun Γ P (Frm.Key.affBox K P.cor Q) (Frm.Std.SA Pt) (Frm.Sig.Pub Pt Y ⊕ Bool))).comp
          (Frm.Std.simStd Γ P Frm.Sig.mkSlot some n fun a p m =>
            Frm.Sig.simLate a (Frm.Key.onHead (Frm.Key.shiftKey S (τ m.fst)) p) m.snd)).absorb
      T;
  ∀ {qH qS : Nat},
    Skel.Prog.Budget (Frm.sCost 1 1) T qH →
      Skel.Prog.Budget (Frm.sCost 0 1) T qS →
        Frm.forge P true (S.vfD τ) (Frm.scheme Γ P uY ((Frm.Key.affine K).on R)) T ≤
          Frm.Sig.ko (S.tweaked τ) uY
                (Frm.Con.toKoO (S.tweaked τ) uY (Frm.Key.takeOff S τ ((Frm.Key.simOff S τ).absorb U))) +
              ↑(qS * (qH + qS + 1 + qS)) * p +
            δ
-/
#guard_msgs in #check Frm.Key.sigma_derived_ko
/-- info: 'Frm.Key.sigma_derived_ko' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.sigma_derived_ko

-- For every adversary, the probability of a key-only forgery under the derived key y+φ(τ(w)), with tweak w chosen by the
-- forger, equals exactly the success of an explicit reduction in the key-only game of the tweaked scheme on pairs (w,m). The
-- reduction makes one extra H call and outputs z−c·τ(w).
/--
info: Frm.Sig.koBy_tweak {K X Y In HX HY Pt Tw : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (τ : Tw → X) (uY : List HY) (B : Y → Skel.Prog HX HY ((Tw × In) × Y × X)) :
  Frm.Sig.koBy (S.tweaked τ) (S.vfD τ) uY B = Frm.Sig.ko (S.tweaked τ) uY (Frm.Sig.untweak S τ B)
-/
#guard_msgs in #check Frm.Sig.koBy_tweak
/-- info: 'Frm.Sig.koBy_tweak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.koBy_tweak

-- Fix a public key y and derived keys y + τ(w)·g. Suppose the encoding of a group element and a message as an input of H is
-- injective in the pair, and w ↦ τ(w)·g is injective. Then distinct pairs m, m' of a tweak w and a message give distinct inputs
-- enc(y + τ(w)·g, message) of H.
/--
info: Frm.Key.encD_inj {In HX Tw K : Type} [Lean.Grind.CommRing K] {G : Type} [Frm.Mod K G] (g : G) (enc : G → In → HX)
  (τ : Tw → K) (he : ∀ (y y' : G) (m m' : In), enc y m = enc y' m' → y = y' ∧ m = m')
  (hτ : ∀ (w w' : Tw), Frm.Mod.smul (τ w) g = Frm.Mod.smul (τ w') g → w = w') (y : G) (m m' : Tw × In)
  (h : Frm.Key.encD g enc τ y m = Frm.Key.encD g enc τ y m') : m = m'
-/
#guard_msgs in #check Frm.Key.encD_inj
/-- info: 'Frm.Key.encD_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.encD_inj

-- For ECDSA over a finite field K with adversary-chosen additive key tweaks w, signing under k+w and refusing if (k+w)·g = 0,
-- the ideal execution on a standard source with fixed key k ≠ 0 and n presignature records realizes the tweaked signing oracle
-- at that key with error n·t/(|K|−1), provided at most t nonzero nonces in u share each value conv(nonce·g).
/--
info: Frm.Key.Ecdsa.tweak_key {Pt In HX HY K G : Type} [Lean.Grind.Field K] [Frm.Mod K G] (u : List K) (g : G) (conv : G → K)
  (pt : In → HX) (hs : HY → K) {t : Nat}
  (ht : ∀ (c : K), (List.filter (fun k => decide (conv (Frm.Mod.smul k g) = c)) (Frm.Inv.nz u)).length ≤ t)
  (P : Frm.Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) (hu : Frm.Inv.All u) {k : Frm.Inv.V K}
  (hk : (Frm.Key.Ecdsa.alg u g conv pt hs).gen.Supp k) :
  Comp.Realizes (↑n * Frm.Inv.slotErr u t)
    (Frm.ideal (Frm.Key.Tweak.prg K (Frm.Key.Ecdsa.tweak g) (Frm.Key.Ecdsa.prg g conv pt hs)) P Frm.Inv.z4 uY
      (Frm.Std.stdSrc (Skel.Dist.pure k) (Frm.Key.Ecdsa.alg u g conv pt hs).pub (Frm.Key.Ecdsa.slot u) Frm.Inv.mkSlot
        n))
    (Frm.Std.simStd (Frm.Key.Tweak.prg K (Frm.Key.Ecdsa.tweak g) (Frm.Key.Ecdsa.prg g conv pt hs)) P Frm.Inv.mkSlot some
      n ((Frm.Key.Ecdsa.tweak g).sim (Frm.Key.Ecdsa.sim g pt hs)))
    (((Frm.Key.Tweak.alg K (Frm.Key.Ecdsa.tweak g) (Frm.Key.Ecdsa.alg u g conv pt hs)).at k).res P true uY)
-/
#guard_msgs in #check Frm.Key.Ecdsa.tweak_key
/-- info: 'Frm.Key.Ecdsa.tweak_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.Ecdsa.tweak_key

/-! ## Shared preprocessing (Section 7) -/

-- For independent keys k_j, j∈J, sharing n nonce records drawn from D independently of the keys, a standard program
-- ε-simulatable from its output, and an MPC layer realizing F_open over this pooled source with error δ: forgery on an
-- unaccepted (j,m) has probability at most δ+nε+Σ_j the EUF-CMA advantage of an explicit reduction embedding the challenge key
-- at j.
/--
info: Frm.Key.pool_secure {Pt Pb In Sl X O Out HX HY A' C' J : Type} {δ : Rat} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat} {uY : List HY}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {ε : Rat} (hs : Frm.Std.Shape Γ idx d)
  (h : Frm.Std.OutSim Γ F (fun x => D) mk idx d uY sim ε) (x0 : X) {u : List J} (hn : u.Nodup) (hu : ∀ (j : J), j ∈ u)
  (j0 : J) (P : Frm.Pol Pt) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (B : Frm.BoxPar Pt (J → X) O) (hc : B.cor = P.cor)
  (hB : B.Reads) (h0 : B.x0 = fun x => x0)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl (J × In)) (J → X) O) (Frm.BB (J → Pb) O) A' C'}
  {σ :
    Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Sl (J × In)) (J → X) O ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Sl (J × In)) (J → X) O ⊕ (J → Pb) ⊕ Bool)}
  (hR :
    Comp.Realizes δ R σ
      ((Frm.box B).on
        (Frm.Std.stdSrc (Frm.Key.many F x0 u).gen (Frm.Key.many F x0 u).pub (fun x => Skel.Dist.map (fun x x_1 => x) D)
          (fun W x => mk W) n)))
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH Pt (J × In) HX ⊕ Pt × Frm.Act Sl (J × In) ⊕ A' ⊕ HX) (Frm.SB (J → Pb) HY ⊕ Unit ⊕ C' ⊕ HY)
      (Pt × (J × In) × Out)) :
  Frm.forge P Γ.once (fun p m o => vf (p m.fst) m.snd o) (Frm.scheme (Frm.Key.pool Γ j0) P uY R) T ≤
    (Skel.lsum u fun j =>
          Frm.cma F vf uY
            (Frm.Key.single F x0 u j
              (Frm.Ev.toCma
                (((((σ.left HX HY).right (Pt × Frm.Act Sl (J × In)) Unit).comp
                          (Frm.simRun (Frm.Key.pool Γ j0) P B (Frm.Std.SA Pt) ((J → Pb) ⊕ Bool))).comp
                      (Frm.Std.simStd (Frm.Key.pool Γ j0) P (fun W x => mk W) idx n fun a p m =>
                        sim a (List.map (fun x => x m.fst) p) m.snd)).absorb
                  T)))) +
        δ +
      ↑n * ε
-/
#guard_msgs in #check Frm.Key.pool_secure
/-- info: 'Frm.Key.pool_secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_secure

-- For a standard program with ε-simulatable output, pooled over finitely many independent keys sharing n nonce records, with
-- slot sets chosen by any rule on the keys' public data: over a resource realizing with error δ the resource for openings on
-- this source, with matching corruptions and maps reading only their records, forgery probability ≤ Σ_j EUF-CMA advantage + δ +
-- nε.
/--
info: Frm.Key.pool_sets {Pt Pb In Sl X O Out HX HY A' C' J : Type} {δ ε : Rat} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat} {uY : List HY}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (hs : Frm.Std.Shape Γ idx d)
  (h : Frm.Std.OutSim Γ F (fun x => D) mk idx d uY sim ε) (x0 : X) {u : List J} (hn : u.Nodup) (hu : ∀ (j : J), j ∈ u)
  (j0 : J) (w : Sl → List (J → Pb) → Option (List Pt)) (P : Frm.Pol Pt) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  (B : Frm.BoxPar Pt (J → X) O) (hc : B.cor = P.cor) (hB : B.Reads)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl (J × In)) (J → X) O) (Frm.BB (J → Pb) O) A' C'}
  {σ :
    Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Sl (J × In)) (J → X) O ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Sl (J × In)) (J → X) O ⊕ (J → Pb) ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Key.poolSrc F x0 u D mk n)))
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH Pt (J × In) HX ⊕ Pt × Frm.Act Sl (J × In) ⊕ A' ⊕ HX) (Frm.SB (J → Pb) HY ⊕ Unit ⊕ C' ⊕ HY)
      (Pt × (J × In) × Out)) :
  Frm.forge P Γ.once (fun p m o => vf (p m.fst) m.snd o) (Frm.scheme (Frm.Key.withSets (Frm.Key.pool Γ j0) w) P uY R)
      T ≤
    (Skel.lsum u fun j =>
          Frm.cma F vf uY
            (Frm.Key.single F x0 u j
              (Frm.Ev.toCma
                (((((σ.left HX HY).right (Pt × Frm.Act Sl (J × In)) Unit).comp
                          (Frm.simRun (Frm.Key.withSets (Frm.Key.pool Γ j0) w) P B (Frm.Std.SA Pt)
                            ((J → Pb) ⊕ Bool))).comp
                      (Frm.Std.simStd (Frm.Key.withSets (Frm.Key.pool Γ j0) w) P (fun W x => mk W) idx n
                        (Frm.Key.poolSim sim))).absorb
                  T)))) +
        δ +
      ↑n * ε
-/
#guard_msgs in #check Frm.Key.pool_sets
/-- info: 'Frm.Key.pool_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_sets

-- Schnorr with late nonce commitment on a finite pool of independent keys sharing uniform nonce records opens only K-linear
-- maps that read their records. Over any resource realizing with error δ the resource for openings restricted to linear maps on
-- this source, a forgery on an unaccepted input has probability at most the sum over keys of EUF-CMA advantage plus δ.
/--
info: Frm.Key.pool_schnorr {Pt In X HX HY A' C' J K : Type} {δ : Rat} [Lean.Grind.CommRing K] {Y : Type} [Frm.Mod K X]
  [Frm.Mod K Y] (S : Frm.Sig.Sigma K X Y In HX HY) {u : List J} (hn : u.Nodup) (hu : ∀ (j : J), j ∈ u) (j0 : J)
  (P : Frm.Pol Pt) (Q : List Pt → Prop) (n : Nat) {uY : List HY} (hY : uY ≠ [])
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat (J × In)) (J → X) (Y × X)) (Frm.BB (J → Frm.Sig.Pub Pt Y) (Y × X)) A' C'}
  {σ :
    Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Nat (J × In)) (J → X) (Y × X) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat (J × In)) (J → X) (Y × X) ⊕ (J → Frm.Sig.Pub Pt Y) ⊕ Bool)}
  (hR :
    Comp.Realizes δ R σ
      ((Frm.box (Frm.Key.linBox K P.cor Q)).on (Frm.Key.poolSrc S.alg 0 u (Skel.Dist.unif S.uX) Frm.Sig.mkSlot n)))
  (T :
    Skel.Prog (Frm.SH Pt (J × In) HX ⊕ Pt × Frm.Act Nat (J × In) ⊕ A' ⊕ HX)
      (Frm.SB (J → Frm.Sig.Pub Pt Y) HY ⊕ Unit ⊕ C' ⊕ HY) (Pt × (J × In) × Y × X)) :
  Frm.Key.Maps (Frm.Key.pool (Frm.Sig.late S) j0) (Frm.Lin K) ∧
    Frm.forge P true (fun p m o => S.vf (p m.fst) m.snd o) (Frm.scheme (Frm.Key.pool (Frm.Sig.late S) j0) P uY R) T ≤
      (Skel.lsum u fun j =>
          Frm.cma S.alg S.vf uY
            (Frm.Key.single S.alg 0 u j
              (Frm.Ev.toCma
                (((((σ.left HX HY).right (Pt × Frm.Act Nat (J × In)) Unit).comp
                          (Frm.simRun (Frm.Key.pool (Frm.Sig.late S) j0) P (Frm.Key.linBox K P.cor Q) (Frm.Std.SA Pt)
                            ((J → Frm.Sig.Pub Pt Y) ⊕ Bool))).comp
                      (Frm.Std.simStd (Frm.Key.pool (Frm.Sig.late S) j0) P (fun W x => Frm.Sig.mkSlot W) some n
                        (Frm.Key.poolSim Frm.Sig.simLate))).absorb
                  T)))) +
        δ
-/
#guard_msgs in #check Frm.Key.pool_schnorr
/-- info: 'Frm.Key.pool_schnorr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_schnorr

-- Fix a key vector k in the support of the product key generation. Suppose R δ-realizes the resource for openings over the
-- standard source with key k and key-independent slot draws from D. Then for standard programs ε-simulatable from the output,
-- the pooled protocol, where key j signs (j,m), realizes the scheme oracle at k with error δ+nε via the explicit simulator.
/--
info: Frm.Key.pool_engine_key {Pt Pb In Sl X O Out HX HY J A' C' : Type} {δ ε : Rat} {Γ : Frm.Prg Pt Pb In Sl X O HX HY}
  {F : Frm.Alg X Pb In Out HX HY} {D : Skel.Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat} {uY : List HY}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (hs : Frm.Std.Shape Γ idx d)
  (h : Frm.Std.OutSim Γ F (fun x => D) mk idx d uY sim ε) (x0 : X) {u : List J} (hu : ∀ (j : J), j ∈ u) (j0 : J)
  (P : Frm.Pol Pt) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (B : Frm.BoxPar Pt (J → X) O) (hc : B.cor = P.cor)
  (hB : B.Reads) {k : J → X} (h0 : (Frm.Key.many F x0 u).gen.Supp k)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl (J × In)) (J → X) O) (Frm.BB (J → Pb) O) A' C'}
  {σ :
    Comp.Simu A' C' (Frm.BN Pt (Frm.Lab Sl (J × In)) (J → X) O ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Sl (J × In)) (J → X) O ⊕ (J → Pb) ⊕ Bool)}
  (hR :
    Comp.Realizes δ R σ
      ((Frm.box B).on
        (Frm.Std.stdSrc (Skel.Dist.pure k) (Frm.Key.many F x0 u).pub (fun x => Skel.Dist.map (fun x x_1 => x) D)
          (fun W x => mk W) n))) :
  Comp.Realizes (δ + ↑n * ε) (Frm.scheme (Frm.Key.pool Γ j0) P uY R)
    ((((σ.left HX HY).right (Pt × Frm.Act Sl (J × In)) Unit).comp
          (Frm.simRun (Frm.Key.pool Γ j0) P B (Frm.Std.SA Pt) ((J → Pb) ⊕ Bool))).comp
      (Frm.Std.simStd (Frm.Key.pool Γ j0) P (fun W x => mk W) idx n (Frm.Key.poolSim sim)))
    (((Frm.Key.many F x0 u).at k).res P Γ.once uY)
-/
#guard_msgs in #check Frm.Key.pool_engine_key
/-- info: 'Frm.Key.pool_engine_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_engine_key

-- Fix a key vector k in the support of the product key generation. For a one-time program of finite depth, where a slot number
-- names the key and the next number the record, and which is ε-simulatable from the output, the ideal execution of the pooled
-- program realizes the scheme with presignatures at k, drawn from a key-independent D. The error is nε, via the explicit
-- simulator.
/--
info: Frm.Key.pool_pre_key {Pt Pb In X O Out HX HY J : Type} {ε : Rat} {Pp : Type} {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {D : Skel.Dist (Pp × X)} {mk : List Pt → Pp → Pb} {d : Nat} {uY : List HY}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} (hD : ∀ (k : X), F.pre k = D) (hs : Frm.Pre.Shape Γ d)
  (h : Frm.Pre.FinSim Γ F mk d uY sim ε) (x0 : X) {u : List J} (hu : ∀ (j : J), j ∈ u) (j0 : J) (P : Frm.Pol Pt)
  (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) {k : J → X} (h0 : (Frm.Key.manyPre F D x0 u).gen.Supp k) :
  Comp.Realizes (↑n * ε)
    (Frm.ideal (Frm.Key.pool Γ j0) P (fun x => x0) uY
      (Frm.Pre.preSrc ((Frm.Key.manyPre F D x0 u).at k) (fun W p x => mk W p) n))
    (Frm.Pre.simPre (Frm.Key.pool Γ j0) P (fun W p x => mk W p) n fun a p m =>
      sim a (List.map (fun x => x m.fst) p) m.snd)
    (Frm.Pre.preRes ((Frm.Key.manyPre F D x0 u).at k) P uY)
-/
#guard_msgs in #check Frm.Key.pool_pre_key
/-- info: 'Frm.Key.pool_pre_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_pre_key

-- Let R δ-realize F_open over a source with keys indexed by J and at most n presignatures shared by all keys, drawn from a
-- key-independent D. Let the pooled program be one-time, of depth d, reading only named records and ε-simulatable from the
-- output. Forgery is at most an explicit reduction's advantage in the many-key presignature game, plus δ + nε.
/--
info: Frm.Key.pool_pre_euf {Pt In HX HY X J Pb Pp O Out Sg A C : Type} {δ ε : Rat} {Γ : Frm.Prg Pt Pb In Nat X O HX HY}
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {D : Skel.Dist (Pp × X)} {mk : List Pt → Pp → Pb} {d : Nat} {uY : List HY}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} (hD : ∀ (k : X), F.pre k = D) (hs : Frm.Pre.Shape Γ d)
  (h : Frm.Pre.FinSim Γ F mk d uY sim ε) (x0 : X) {u : List J} (hu : ∀ (j : J), j ∈ u) (j0 : J) (P : Frm.Pol Pt)
  (B : Frm.BoxPar Pt (J → X) O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Nat (J × In)) (J → X) O) (Frm.BB (J → Pb) O) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Lab Nat (J × In)) (J → X) O ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Lab Nat (J × In)) (J → X) O ⊕ Frm.Pre.SC (J → Pb) Pp)}
  (hR : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Pre.preSrc (Frm.Key.manyPre F D x0 u) (fun W p x => mk W p) n)))
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH Pt (J × In) HX ⊕ Pt × Frm.Act Nat (J × In) ⊕ A ⊕ HX) (Frm.SB (J → Pb) HY ⊕ Unit ⊕ C ⊕ HY)
      (Pt × (J × In) × Sg)) :
  Frm.forge P true (fun p m o => vf (p m.fst) m.snd o) (Frm.scheme (Frm.Key.pool Γ j0) P uY R) T ≤
    Frm.Pre.preEuf (Frm.Key.manyPre F D x0 u) (fun p m o => vf (p m.fst) m.snd o) uY
        (Frm.Pre.toPre
          (((((σ.left HX HY).right (Pt × Frm.Act Nat (J × In)) Unit).comp
                    (Frm.simRun (Frm.Key.pool Γ j0) P B (Frm.Std.SA Pt) (Frm.Pre.SC (J → Pb) Pp))).comp
                (Frm.Pre.simPre (Frm.Key.pool Γ j0) P (fun W p x => mk W p) n fun a p m =>
                  sim a (List.map (fun x => x m.fst) p) m.snd)).absorb
            T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Key.pool_pre_euf
/-- info: 'Frm.Key.pool_pre_euf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_pre_euf

-- Records lie in J → X for finite X and J, and each record but the first is created as a constant vector. A dealer that does
-- not read the corrupt set draws degree-f Shamir coefficients uniform in J → X for record 0, and for other records uniform in X,
-- the same in all coordinates. With invertible points and differences and at most f corrupt parties it realizes the dealing with
-- error 0.
/--
info: Frm.Key.pool_deals {Pt Pb X A C J K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] {f : Nat} {pt inv : Pt → K}
  {bad : List Pt} {us : List (J → X)} {xs : List X} {Y : Frm.Src Pt Pb (J → X) A C} (un : us.Nodup)
  (um : ∀ (x : J → X), x ∈ us) (xn : xs.Nodup) (xm : ∀ (x : X), x ∈ xs) (Z : Frm.Dl.Born Y.init Y.hon Y.adv)
  (hZ : Frm.Key.Common Z) {cor : Pt → Bool} (h : Frm.Dl.Few f pt inv bad cor) (x0 : J → X) :
  Comp.Realizes 0 (Frm.Key.poolDealer f pt inv cor us xs Z) (Frm.Dl.simAt Pt cor (Frm.Key.poolCoins K us xs f) Z.born)
    ((Frm.Lss.deal (Frm.Dl.sham f pt inv bad) cor x0).on Y)
-/
#guard_msgs in #check Frm.Key.pool_deals
/-- info: 'Frm.Key.pool_deals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_deals

-- On this dealer, tagged Shamir openings of linear maps among sets of at least 2f+1 distinct parties realize F_open with
-- error 0.
/--
info: Frm.Key.pool_dealt {Pt Pb X O A C L J K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {f : Nat}
  {pt inv : Pt → K} {bad : List Pt} {us : List (J → X)} {xs : List X} {Y : Frm.Src Pt Pb (J → X) A C} (un : us.Nodup)
  (um : ∀ (x : J → X), x ∈ us) (xn : xs.Nodup) (xm : ∀ (x : X), x ∈ xs) (Z : Frm.Dl.Born Y.init Y.hon Y.adv)
  (hZ : Frm.Key.Common Z) (B : Frm.BoxPar Pt (J → X) O) (h : Frm.Dl.Few f pt inv bad B.cor)
  (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (2 * f + 1) W) (hL : Frm.Lss.Linear K B) :
  Comp.Realizes 0 (Frm.Lss.engine (Frm.Dl.sham f pt inv []) B (Frm.Key.poolDealer f pt inv B.cor us xs Z))
    ((((Frm.Dl.simAt Pt B.cor (Frm.Key.poolCoins K us xs f) Z.born).left Unit
              (List (Pt × Frm.Lss.Msg Pt Pt L (J → X) O))).right
          (Frm.Lss.Dlv Pt Pt L (J → X) O) Bool).comp
      (Frm.Lss.sim (Frm.Dl.sham f pt inv bad) B.cor A C))
    ((Frm.box B).on Y)
-/
#guard_msgs in #check Frm.Key.pool_dealt
/-- info: 'Frm.Key.pool_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_dealt

-- Over a finite field, the dealer of shares and MACs draws coefficients and values β uniform in J → X for record 0, and for
-- other records uniform in X, the same in all coordinates. MAC openings among at least f+1 parties realize F_open with error
-- n·|K|^(−λ) for n deliveries, and they serve behind a network that delivers.
/--
info: Frm.Key.pool_mac_dealt {Pt Pb X O A C L J K : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] {f lam : Nat}
  {pt : Pt → K} {all : List Pt} {uK : List K} {us : List (J → X)} {xs : List X} {Y : Frm.Src Pt Pb (J → X) A C}
  (n : Nat) (h0 : ∀ (i : Pt), pt i ≠ 0) (h1 : ∀ (i j : Pt), i ≠ j → pt i ≠ pt j) (B : Frm.BoxPar Pt (J → X) O)
  (ha : all.Nodup) (hm : ∀ (i : Pt), i ∈ all) (few : (List.filter B.cor all).length ≤ f)
  (hQ : ∀ (W : List Pt), B.Q W → Frm.Dl.Big (f + 1) W) (hL : Frm.Lss.Linear K B) (hn : uK.Nodup)
  (hK : ∀ (a : K), a ∈ uK) (un : us.Nodup) (um : ∀ (x : J → X), x ∈ us) (xn : xs.Nodup) (xm : ∀ (x : X), x ∈ xs)
  (Z : Frm.Dl.Born Y.init Y.hon Y.adv) (hZ : Frm.Key.Common Z) :
  have S := Frm.Dl.sham f pt fun i => (pt i)⁻¹;
  have D := Frm.Key.poolLaw K all us xs f lam;
  have M := Frm.Mac.engine (S []) B lam n (Frm.Mac.dealerAt (S []) B.cor (Frm.Mac.keyLaw all uK lam) D Z);
  Comp.Realizes (↑n * (↑uK.length)⁻¹ ^ lam) M
      ((((Frm.Mac.dealSimAt (S (List.filter B.cor all)) B.cor (Frm.Mac.keyLaw all uK lam) D Z.born).left Unit
                (List (Pt × Frm.Mac.Msg Pt Pt L (J → X) O))).right
            (Frm.Mac.Dlv Pt Pt L (J → X) O) Bool).comp
        (Frm.Mac.sim (S (List.filter B.cor all)) B.cor lam n (fun x => none, none) A C))
      ((Frm.box B).on Y) ∧
    Comp.Realizes 0 ((Frm.Arr.fair B Frm.Late.whole (some n)).on Y)
      (Frm.Mac.relay (S (List.filter B.cor all)) B.cor (Frm.Mac.fromHoldings (S []) B.cor) fun a =>
        Comp.inR (Comp.call a))
      M
-/
#guard_msgs in #check Frm.Key.pool_mac_dealt
/-- info: 'Frm.Key.pool_mac_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_mac_dealt

-- Schnorr with late nonce commitment on a pool of independent keys, over Shamir openings among 2f+1 parties on the dealer that
-- shares each nonce once: a forgery on an unaccepted input has probability at most the sum over keys of EUF-CMA advantages.
/--
info: Frm.Key.pool_schnorr_dealt {Pt In X HX HY J K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] {f : Nat} {pt inv : Pt → K}
  {bad : List Pt} {us : List (J → X)} {xs : List X} {Y : Type} [Frm.Mod K Y] (S : Frm.Sig.Sigma K X Y In HX HY)
  {u : List J} (hn : u.Nodup) (hu : ∀ (j : J), j ∈ u) (j0 : J) (un : us.Nodup) (um : ∀ (x : J → X), x ∈ us)
  (xn : xs.Nodup) (xm : ∀ (x : X), x ∈ xs) (P : Frm.Pol Pt) (h : Frm.Dl.Few f pt inv bad P.cor) (n : Nat) {uY : List HY}
  (hY : uY ≠ [])
  (T :
    Skel.Prog
      (Frm.SH Pt (J × In) HX ⊕
        Pt × Frm.Act Nat (J × In) ⊕
          Frm.Lss.EA Pt Pt (Frm.Lab Nat (J × In)) (J → X) (Y × X) (Nat × Pt ⊕ Frm.Std.SA Pt) ⊕ HX)
      (Frm.SB (J → Frm.Sig.Pub Pt Y) HY ⊕
        Unit ⊕
          Frm.Lss.EC Pt Pt (Frm.Lab Nat (J × In)) (J → X) (Y × X)
              (Option (Pt → J → X) ⊕ (J → Frm.Sig.Pub Pt Y) ⊕ Bool) ⊕
            HY)
      (Pt × (J × In) × Y × X)) :
  have B := Frm.Key.linBox K P.cor (Frm.Dl.Big (2 * f + 1));
  have Z :=
    Frm.Dl.stdBorn (Frm.Key.many S.alg 0 u).gen (Frm.Key.many S.alg 0 u).pub
      (fun x => Skel.Dist.map (fun x x_1 => x) (Skel.Dist.unif S.uX)) (fun W x => Frm.Sig.mkSlot W) n;
  have σ :=
    (((Frm.Dl.simAt Pt P.cor (Frm.Key.poolCoins K us xs f) Z.born).left Unit
              (List (Pt × Frm.Lss.Msg Pt Pt (Frm.Lab Nat (J × In)) (J → X) (Y × X)))).right
          (Frm.Lss.Dlv Pt Pt (Frm.Lab Nat (J × In)) (J → X) (Y × X)) Bool).comp
      (Frm.Lss.sim (Frm.Dl.sham f pt inv bad) P.cor (Frm.Std.SA Pt) ((J → Frm.Sig.Pub Pt Y) ⊕ Bool));
  Frm.forge P true (fun p m o => S.vf (p m.fst) m.snd o)
      (Frm.scheme (Frm.Key.pool (Frm.Sig.late S) j0) P uY
        (Frm.Lss.engine (Frm.Dl.sham f pt inv []) B (Frm.Key.poolDealer f pt inv P.cor us xs Z)))
      T ≤
    Skel.lsum u fun j =>
      Frm.cma S.alg S.vf uY
        (Frm.Key.single S.alg 0 u j
          (Frm.Ev.toCma
            (((((σ.left HX HY).right (Pt × Frm.Act Nat (J × In)) Unit).comp
                      (Frm.simRun (Frm.Key.pool (Frm.Sig.late S) j0) P B (Frm.Std.SA Pt)
                        ((J → Frm.Sig.Pub Pt Y) ⊕ Bool))).comp
                  (Frm.Std.simStd (Frm.Key.pool (Frm.Sig.late S) j0) P (fun W x => Frm.Sig.mkSlot W) some n
                    (Frm.Key.poolSim Frm.Sig.simLate))).absorb
              T)))
-/
#guard_msgs in #check Frm.Key.pool_schnorr_dealt
/-- info: 'Frm.Key.pool_schnorr_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_schnorr_dealt

/-! ## Compositions (Section 7) -/

-- Seeded threshold Schnorr publishes nonce images before the input, hashes the tweaked key y+φ(τ(w)) and answers with the
-- untweaked key, over any MPC layer with error δ for the hidden-nonce source. Assuming Fit, injective tweak images and hash
-- inputs that determine the key, a forgery on an unaccepted (w,m) verifying under the tweaked key has probability ≤ key-only
-- advantage + a(q+1+a)·pr + δ.
/--
info: Frm.Key.published_tweaked {K X Y In HX HY Pt A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  {δ pr : Rat} (S : Frm.Sig.Sigma K X Y In HX HY) {Tw : Type} {τ : Tw → X} (F : S.Fit pr)
  (hτ : ∀ (w w' : Tw), S.φ (τ w) = S.φ (τ w') → w = w')
  (hy : ∀ (y y' r r' : Y) (m m' : In), S.enc y r m = S.enc y' r' m' → y = y') (P : Frm.Pol Pt) (n : Nat) {uY : List HY}
  (hY : uY ≠ []) (B : Frm.BoxPar Pt X (Y × X)) (hc : B.cor = P.cor) (hB : B.Reads) (h0 : B.x0 = 0)
  {R :
    Comp.Res (Frm.BH Pt (Frm.Req Pt (Frm.Lab Nat (Tw × In)) X (Y × X) ⊕ Nat) X (Y × X))
      (Frm.BB (Frm.Sig.Pub Pt Y) (Y × X)) A C}
  {σ :
    Comp.Simu A C (Frm.BN Pt (Frm.Req Pt (Frm.Lab Nat (Tw × In)) X (Y × X) ⊕ Nat) X (Y × X) ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Req Pt (Frm.Lab Nat (Tw × In)) X (Y × X) ⊕ Nat) X (Y × X) ⊕ Frm.Sig.Pub Pt Y ⊕ Bool)}
  (h : Comp.Realizes δ R σ ((Frm.box B).on (Frm.Pub.hidden (S.tweaked τ) n)))
  (T :
    Skel.Prog (Frm.SH Pt (Tw × In) HX ⊕ Pt × Frm.Act Nat (Tw × In) ⊕ (Empty ⊕ Pt × Frm.Pub.Act Pt ⊕ A) ⊕ HX)
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Unit ⊕ (Empty ⊕ Unit ⊕ C) ⊕ HY) (Pt × (Tw × In) × Y × X))
  {q a : Nat} (bH : Skel.Prog.Budget Frm.Sig.tH T q) (bA : Skel.Prog.Budget Frm.Sig.tA T a) :
  Frm.forge P true (S.vfD τ) (Frm.scheme (Frm.Sig.seeded (S.tweaked τ)) P uY (Frm.Pub.withNonces (S.tweaked τ) B R)) T ≤
    Frm.Sig.koBy (S.tweaked τ) (S.vfD τ) uY
          (Frm.Sig.toKo (S.tweaked τ) P uY n
            (((((Frm.Pub.simNonces (S.tweaked τ) n B σ).left HX HY).right (Pt × Frm.Act Nat (Tw × In)) Unit).comp
                  (Frm.simRun (Frm.Sig.seeded (S.tweaked τ)) P B (Frm.Sig.SA Pt) (Option Y))).absorb
              T)) +
        ↑(a * (q + 1 + a)) * pr +
      δ
-/
#guard_msgs in #check Frm.Key.published_tweaked
/-- info: 'Frm.Key.published_tweaked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.published_tweaked

-- Let a standard program be ε-simulatable from the output under each key k+τ(w) with k in the support of Gen, with public keys
-- of k+τ(w) computable from pk. Then its pool version on inputs (j,w,m), run with affine openings over any MPC layer with error δ for
-- linear openings on the pool source, realizes the oracle for keys k_j+τ(w) with error δ+nε.
/--
info: Frm.Key.pool_derive {Pt Pb In Sl X O Out HX HY A' C' J K : Type} {δ ε : Rat} [Lean.Grind.CommRing K] {Tw : Type}
  [Frm.Mod K X] [Frm.Mod K O] {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY} {D : Skel.Dist X}
  {mk : List Pt → Pb} {idx : Sl → Option Nat} {d : Nat} {uY : List HY}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (hs : Frm.Std.Shape Γ idx d) {τ : Tw → X}
  (h : ∀ (k : X) (w : Tw), F.gen.Supp k → Frm.Std.OutSim Γ (F.at (k + τ w)) (fun x => D) mk idx d uY sim ε)
  {dp : Tw → Pb → Pb} (hp : ∀ (k : X) (w : Tw), F.pub (k + τ w) = dp w (F.pub k)) (x0 : X) {u : List J}
  (hu : ∀ (j : J), j ∈ u) (j0 : J) (P : Frm.Pol Pt) (Q : List Pt → Prop) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Comp.Res (Frm.BH Pt (Frm.Req Pt (Frm.Lab Sl (J × Tw × In)) (J → X) O) (J → X) O) (Frm.BB (J → Pb) O) A' C'}
  {σ :
    Comp.Simu A' C' (Frm.BN Pt (Frm.Req Pt (Frm.Lab Sl (J × Tw × In)) (J → X) O) (J → X) O ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Req Pt (Frm.Lab Sl (J × Tw × In)) (J → X) O) (J → X) O ⊕ (J → Pb) ⊕ Bool)}
  (hR : Comp.Realizes δ R σ ((Frm.box (Frm.Key.linBox K P.cor Q)).on (Frm.Key.poolSrc F x0 u D mk n))) :
  Comp.Realizes (δ + ↑n * ε) (Frm.scheme (Frm.Key.pool (Frm.Key.derive K Γ τ dp) j0) P uY ((Frm.Key.affine K).on R))
    ((((((σ.right Empty Empty).comp (Frm.Key.simAff K (Frm.Std.SA Pt) ((J → Pb) ⊕ Bool))).left HX HY).right
              (Pt × Frm.Act Sl (J × Tw × In)) Unit).comp
          (Frm.simRun (Frm.Key.pool (Frm.Key.derive K Γ τ dp) j0) P (Frm.Key.affBox K P.cor Q) (Frm.Std.SA Pt)
            ((J → Pb) ⊕ Bool))).comp
      (Frm.Std.simStd (Frm.Key.pool (Frm.Key.derive K Γ τ dp) j0) P (fun W x => mk W) idx n
        (Frm.Key.poolSim fun a p m => sim a (Frm.Key.onHead (dp m.fst) p) m.snd)))
    ((Frm.Key.many (Frm.Key.related K F τ) x0 u).res P Γ.once uY)
-/
#guard_msgs in #check Frm.Key.pool_derive
/-- info: 'Frm.Key.pool_derive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.pool_derive

-- Seeded threshold Schnorr publishes nonce images before the input and reshares its key to new parties through an opened masked
-- difference and an ideal tag channel. If the mask law is invariant under subtracting from any fixed constant, every set in Q
-- has an honest member and Fit holds, then over any MPC layer with error δ for linear openings into Y × X, the program's own
-- target, forgery probability is ≤ key-only advantage + a(q+1+a)·pr + δ.
/--
info: Frm.Key.reshare_seeded {K X Y In HX HY Pt A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y] {δ pr : Rat}
  (S : Frm.Sig.Sigma K X Y In HX HY) (F : S.Fit pr) (n : Nat) (P : Frm.Pol Pt) {M : Skel.Dist X} (hM : Frm.Key.Flip K M)
  (p : Frm.Sig.Pub Pt Y) (nw : Pt → Bool) (Q : List Pt → Prop)
  (hQ : ∀ (W : List Pt), Q W → ∃ j, j ∈ W ∧ P.cor j = false) {uY : List HY} (hY : uY ≠ [])
  {R :
    Comp.Res (Frm.BH Pt (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Nat In) X (Y × X) ⊕ Nat) X (Y × X)) X (Y × X))
      (Frm.BB (Frm.Sig.Pub Pt Y) (Y × X)) A C}
  {σ :
    Comp.Simu A C
      (Frm.BN Pt (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Nat In) X (Y × X) ⊕ Nat) X (Y × X)) X (Y × X) ⊕ Pt ⊕ Frm.Std.SA Pt)
      (Frm.BD Pt (Frm.Key.RL Pt (Frm.Req Pt (Frm.Lab Nat In) X (Y × X) ⊕ Nat) X (Y × X)) X (Y × X) ⊕
        Unit ⊕ Frm.Sig.Pub Pt Y ⊕ Bool)}
  (h : Comp.Realizes δ R σ ((Frm.box (Frm.Key.linBox K P.cor Q)).on ((Frm.Key.masked M p).on (Frm.Pub.hidden S n))))
  (T :
    Skel.Prog
      (Frm.SH Pt In HX ⊕
        Pt × Frm.Act Nat In ⊕ (Empty ⊕ Pt × Frm.Pub.Act Pt ⊕ Pt × Frm.Key.RAct Pt (Frm.Sig.Pub Pt Y) X ⊕ A ⊕ Unit) ⊕ HX)
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕
        Unit ⊕ (Empty ⊕ Unit ⊕ Bool ⊕ C ⊕ List (Pt × Frm.Key.Tg Pt (Frm.Sig.Pub Pt Y) X)) ⊕ HY)
      (Pt × In × Y × X))
  {q a : Nat} (bH : Skel.Prog.Budget Frm.Sig.tH T q) (bA : Skel.Prog.Budget Frm.Sig.tA T a) :
  Frm.forge P true S.vf
      (Frm.scheme (Frm.Sig.seeded S) P uY
        (Frm.Pub.withNonces S (Frm.Key.linBox K P.cor Q) (Frm.Key.withResh Frm.Key.Code.inr P.cor nw Q R)))
      T ≤
    Frm.Sig.ko S uY
          (Frm.Sig.toKo S P uY n
            (((((Frm.Pub.simNonces S n (Frm.Key.linBox K P.cor Q)
                              ((((σ.left Unit (List (Pt × Frm.Key.Tg Pt (Frm.Sig.Pub Pt Y) X))).right
                                        (Pt × Frm.Key.RAct Pt (Frm.Sig.Pub Pt Y) X) Bool).comp
                                    (Frm.Key.simResh Frm.Key.Code.inr M P.cor nw Q (Frm.Std.SA Pt)
                                      (Frm.Sig.Pub Pt Y ⊕ Bool))).comp
                                ((Frm.Key.simStdMoved (Frm.Sig.Pub Pt Y) nw).right
                                  (Frm.BN Pt (Frm.Req Pt (Frm.Lab Nat In) X (Y × X) ⊕ Nat) X (Y × X))
                                  (Frm.BD Pt (Frm.Req Pt (Frm.Lab Nat In) X (Y × X) ⊕ Nat) X (Y × X))))).left
                          HX HY).right
                      (Pt × Frm.Act Nat In) Unit).comp
                  (Frm.simRun (Frm.Sig.seeded S) P (Frm.Key.linBox K P.cor Q) (Frm.Sig.SA Pt) (Option Y))).absorb
              T)) +
        ↑(a * (q + 1 + a)) * pr +
      δ
-/
#guard_msgs in #check Frm.Key.reshare_seeded
/-- info: 'Frm.Key.reshare_seeded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.reshare_seeded

-- For a valid configuration with plain openings, a fitting program and a translation-invariant mask D, the protocol over an MPC
-- layer opening into X × O, with a D-drawn mask record and resharing of the key to new parties, realizes the ideal execution in
-- which a new party gets the key only after an old party read it. The error is the cap on deliveries times the MAC error with
-- MACs, otherwise the dealer's δ.
/--
info: Frm.Key.arrangement_reshared_any {K Pb In Sl X O HX HY A C A' C' : Type} [Lean.Grind.CommRing K] [Frm.Mod K X]
  [Frm.Mod K O] {δ : Rat} {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {E : Frm.Arr.Env a K X (X × O)} (hv : a.valid = true) (ho : Frm.Arr.Feat.opens ∈ a.form.needs)
  (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) {D : Skel.Dist X} (hD : Frm.Key.Flip K D) (p : Pb) (nw : Fin a.N → Bool)
  {S : Frm.Src (Fin a.N) Pb X A C} {Y : Frm.Src (Fin a.N) Pb (Fin a.N → X) A' C'}
  {τ : Comp.Simu A' C' (Frm.Lss.DN (Fin a.N) X ⊕ Fin a.N ⊕ A) (Option (Fin a.N → X) ⊕ Unit ⊕ C)}
  (hY : Comp.Realizes δ Y τ ((Frm.Lss.deal (Frm.Arr.sh a w E) (Frm.Arr.cor a w) 0).on ((Frm.Key.masked D p).on S))) :
  (Frm.Arr.formOn a w Γ uY (Frm.Arr.par a w K (Frm.Arr.Big a))
        {
          A' :=
            Empty ⊕
              Fin a.N × Frm.Key.RAct (Fin a.N) Pb X ⊕ (Frm.Arr.opener a w E ((Frm.Key.masked D p).on S) Y τ).A' ⊕ Unit,
          C' :=
            Empty ⊕
              Bool ⊕
                (Frm.Arr.opener a w E ((Frm.Key.masked D p).on S) Y τ).C' ⊕ List (Fin a.N × Frm.Key.Tg (Fin a.N) Pb X),
          R :=
            Frm.Key.reshWide K id (Frm.Arr.cor a w) nw (Frm.Arr.Big a)
              (Frm.Arr.opener a w E ((Frm.Key.masked D p).on S) Y τ).R,
          σ :=
            (((((Frm.Arr.opener a w E ((Frm.Key.masked D p).on S) Y τ).σ.left Unit
                              (List (Fin a.N × Frm.Key.Tg (Fin a.N) Pb X))).right
                          (Fin a.N × Frm.Key.RAct (Fin a.N) Pb X) Bool).comp
                      (Frm.Key.simResh Frm.Key.Code.inl D (Frm.Arr.cor a w) nw (Frm.Arr.Big a) A C)).right
                  Empty Empty).comp
              (Frm.Pub.simNarrow (Frm.Key.wide K Pb O id) (Frm.Key.MvA (Fin a.N) ⊕ A) (Option Pb ⊕ C)) }).Ok
    (Frm.Arr.err a E δ) (Frm.ideal Γ (Frm.Arr.pol a w) 0 uY (Frm.Key.movedT nw S))
-/
#guard_msgs in #check Frm.Key.arrangement_reshared_any
/-- info: 'Frm.Key.arrangement_reshared_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Key.arrangement_reshared_any

/-! ## Adaptive corruption: model and transfer (Section 7) -/

-- If an MPC layer δ-realizes the resource for openings under adaptive corruptions within the allowed corrupt sets, and
-- admissible maps read only their named records, then the parties' protocol over that layer and H realizes the ideal execution
-- under adaptive corruptions with error δ, with an explicit composed simulator. Here a corruption reveals no records or shares.
/--
info: Frm.Ad.engine_adaptive {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat} (Γ : Frm.Prg Pt Pb In Sl X O HX HY)
  (ok fit : List Pt → Prop) (B : Frm.BoxPar Pt X O) (hB : B.Reads) (uY : List HY) {S : Frm.Src Pt Pb X A C}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O ⊕ Pt) (Frm.BB Pb O ⊕ Unit) A' C'}
  {σ : Comp.Simu A' C' ((Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) ⊕ Unit) ((Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C) ⊕ List Pt)}
  (h : Comp.Realizes δ R σ (Frm.Ad.boxA fit B S)) :
  Comp.Realizes δ (Frm.Ad.schemeA Γ ok uY R)
    (((σ.left HX HY).right (Pt × Frm.Act Sl In ⊕ Pt) (Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O))).comp
      (Frm.Ad.simA Γ ok B A C))
    (Frm.Ad.idealA Γ ok fit B.x0 uY S)
-/
#guard_msgs in #check Frm.Ad.engine_adaptive
/-- info: 'Frm.Ad.engine_adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.engine_adaptive

-- Suppose admissible maps read only their records, an MPC layer δ-realizes the resource for openings under adaptive
-- corruptions, and the ideal execution with no corrupt party ε-realizes a resource I. Then forgery against the protocol under
-- adaptive corruptions, on an input not accepted at any time, has probability at most δ + ε plus forgery against I, by one
-- explicit reduction.
/--
info: Frm.Ad.adaptive_any {Pt Pb In Sl X O HX HY Out A C A' C' A₂ C₂ : Type} {δ ε : Rat} (Γ : Frm.Prg Pt Pb In Sl X O HX HY)
  (ok fit : List Pt → Prop) (B : Frm.BoxPar Pt X O) (hB : B.Reads) (uY : List HY) {S : Frm.Src Pt Pb X A C}
  {R : Comp.Res (Frm.BH Pt (Frm.Lab Sl In) X O ⊕ Pt) (Frm.BB Pb O ⊕ Unit) A' C'}
  {σ : Comp.Simu A' C' ((Frm.BN Pt (Frm.Lab Sl In) X O ⊕ A) ⊕ Unit) ((Frm.BD Pt (Frm.Lab Sl In) X O ⊕ C) ⊕ List Pt)}
  (h : Comp.Realizes δ R σ (Frm.Ad.boxA fit B S)) {I : Comp.Res (Frm.SH Pt In HX) (Frm.SB Pb HY) A₂ C₂}
  {τ : Comp.Simu (Frm.EA Pt In Sl ⊕ A ⊕ HX) (Frm.EC Pt Pb In O ⊕ C ⊕ HY) A₂ C₂}
  (h' : Comp.Realizes ε (Frm.ideal Γ (Frm.Ad.pol ok []) B.x0 uY S) τ I) (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T :
    Frm.Ad.GP Pt Pb In HX HY ((Pt × Frm.Act Sl In ⊕ Pt) ⊕ A' ⊕ HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O)) ⊕ C' ⊕ HY) (Pt × In × Out)) :
  Frm.Ad.forgeA ok Γ.once vf (Frm.Ad.schemeA Γ ok uY R) T ≤
    Frm.forge (Frm.Ad.pol ok []) Γ.once vf I
        (τ.absorb
          (Frm.Ad.toStill Γ ok fit
            ((((σ.left HX HY).right (Pt × Frm.Act Sl In ⊕ Pt) (Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O))).comp
                  (Frm.Ad.simA Γ ok B A C)).absorb
              T))) +
      (δ + ε)
-/
#guard_msgs in #check Frm.Ad.adaptive_any
/-- info: 'Frm.Ad.adaptive_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.adaptive_any

-- For every program, source, corrupt set and allowed-set family, with admissible maps reading only their records, the parties'
-- protocol over the resource for openings under adaptive corruptions, together with H, realizes the ideal execution under
-- adaptive corruptions with error 0. A corruption reveals the party's session states but none of its records or shares.
/--
info: Frm.Ad.run_adaptive {Pt Pb In Sl X O HX HY A C : Type} (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (ok fit : List Pt → Prop)
  (B : Frm.BoxPar Pt X O) (hB : B.Reads) (uY : List HY) (S : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 (Frm.Ad.schemeA Γ ok uY (Frm.Ad.boxA fit B S)) (Frm.Ad.simA Γ ok B A C)
    (Frm.Ad.idealA Γ ok fit B.x0 uY S)
-/
#guard_msgs in #check Frm.Ad.run_adaptive
/-- info: 'Frm.Ad.run_adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.run_adaptive

-- For reusable slots, with allowed sets the sets of at least t of finitely many parties, t ≤ the number of parties Ps.length,
-- and every logged approval issued for all sets, an input m is accepted at some time exactly when some party has approved m.
-- The corrupt set plays no role.
/--
info: Frm.Ad.Mut.excused_many {Pt In : Type} {Ps : List Pt} (hn : Ps.Nodup) (ha : ∀ (i : Pt), i ∈ Ps) {t : Nat}
  (ht : t ≤ Ps.length) {l : Frm.Ad.AL Pt In} (hl : ∀ (a : Frm.Appr Pt In), a ∈ l → a.snd.snd = none) (c : List Pt)
  (m : In) : Frm.Ad.Excused (fun W => W.Nodup ∧ t ≤ W.length) false (l, c) m ↔ ∃ i, (i, m, none) ∈ l
-/
#guard_msgs in #check Frm.Ad.Mut.excused_many
/-- info: 'Frm.Ad.Mut.excused_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Mut.excused_many

/-! ## Adaptive corruption: Shamir openings with a solver (Section 7) -/

-- For any resource parameters, the map that uses the axiom of choice to pick a common solution y of a list of equations φ(y) =
-- o, when one exists, is a solver. Since running time is not modelled, the solver hypothesis of the adaptive Shamir theorem can
-- always be met, though not necessarily efficiently.
/--
info: Frm.Ad.Eng.byChoice_solves {Pt X O : Type} (B : Frm.BoxPar Pt X O) (x0 : X) :
  Frm.Ad.Eng.Solves B (Frm.Ad.Eng.byChoice x0)
-/
#guard_msgs in #check Frm.Ad.Eng.byChoice_solves
/-- info: 'Frm.Ad.Eng.byChoice_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.byChoice_solves

-- Over a field K, Gaussian elimination on the coefficients for the unit vectors of the slots below m is a solver if four conditions hold: a finite
-- list spans X; finitely many linear functionals on O separate the values of allowed maps; every allowed map is linear and
-- reads only its records; and those records are numbered below m.
/--
info: Frm.Ad.Eng.solveK_solves' {K Pt X O : Type} [Lean.Grind.Field K] [DecidableEq K] [Frm.Mod K X] [Frm.Mod K O] {m : Nat}
  {bs : List X} (hb : ∀ (x : X), ∃ κ, x = Frm.Lss.msum K bs fun b => Frm.Mod.smul (κ b) b) {co : List (O → K)}
  (cl : ∀ (c : O → K), c ∈ co → ∀ (a b : O) (r : K), c (a + Frm.Mod.smul r b) = c a + r * c b) {B : Frm.BoxPar Pt X O}
  (ci :
    ∀ (G : List Nat) (φ : (Nat → X) → O),
      B.adm G φ → ∀ (u v : Nat → X), (∀ (c : O → K), c ∈ co → c (φ u) = c (φ v)) → φ u = φ v)
  (ha : ∀ (G : List Nat) (φ : (Nat → X) → O), B.adm G φ → Frm.Lin K G φ ∧ ∀ (g : Nat), g ∈ G → g < m) :
  Frm.Ad.Eng.Solves B (Frm.Ad.Eng.solveK bs co m)
-/
#guard_msgs in #check Frm.Ad.Eng.solveK_solves'
/-- info: 'Frm.Ad.Eng.solveK_solves'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.solveK_solves'

-- Under f ≤ g adaptive corruptions, degree-g Shamir openings over finite X realize F_open exactly on any source, given a
-- solver, with shares a uniform mask plus the value times a sharing of 1 vanishing on parties corrupt at the record's first
-- read. Needs invertible points and differences, maps linear on records below m, quorums of ≥ g+f+1 distinct parties.
/--
info: Frm.Ad.Eng.shamirLe_falls {K Pt Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {pt inv : Pt → K} {g f m : Nat} (hf : f ≤ g) (hu : ∀ (i : Pt), inv i * pt i = 1)
  (hd : ∀ (i j : Pt), i ≠ j → ∃ u, u * (pt i - pt j) = 1) {B : Frm.BoxPar Pt X O}
  (ha : ∀ (G : List Nat) (φ : (Nat → X) → O), B.adm G φ → Frm.Lin K G φ ∧ ∀ (x : Nat), x ∈ G → x < m)
  (hq : ∀ (W : List Pt), B.Q W → W.Nodup ∧ g + f + 1 ≤ W.length) {xs : List X} (hn : xs.Nodup) (hx : ∀ (x : X), x ∈ xs)
  {solve : List (((Nat → X) → O) × O) → Nat → X} (hs : Frm.Ad.Eng.Solves B solve) (R : Frm.Src Pt Pb X A C) :
  Comp.Realizes 0 (Frm.Ad.Eng.engine (Frm.Ad.Eng.shamirLe X O pt inv g f m) B (Frm.Ad.Eng.uniform xs pt g m) R)
    (Frm.Ad.Eng.sim (Frm.Ad.Eng.shamirLe X O pt inv g f m) solve (Frm.Ad.Eng.uniform xs pt g m) A C)
    (Frm.Ad.boxA (fun x => x.length ≤ f) B R)
-/
#guard_msgs in #check Frm.Ad.Eng.shamirLe_falls
/-- info: 'Frm.Ad.Eng.shamirLe_falls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.shamirLe_falls

-- Under adaptive corruption of at most f ≤ g parties, degree-g Shamir openings on the ordinary dealer realize F_open with error
-- 0. The coefficients are uniform over finite X and the source has fixed values. It requires invertible points with invertible
-- pairwise differences, linear requests on records below m, opening sets of ≥ g+f+1 distinct parties, and a solver for
-- consistent opened equations.
/--
info: Frm.Ad.Eng.shamirLe_plain {K Pt Pb L X O A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {pt inv : Pt → K} {g f m : Nat} (hf : f ≤ g) (hu : ∀ (i : Pt), inv i * pt i = 1)
  (hd : ∀ (i j : Pt), i ≠ j → ∃ u, u * (pt i - pt j) = 1) {B : Frm.BoxPar Pt X O}
  (ha : ∀ (G : List Nat) (φ : (Nat → X) → O), B.adm G φ → Frm.Lin K G φ ∧ ∀ (x : Nat), x ∈ G → x < m)
  (hq : ∀ (W : List Pt), B.Q W → W.Nodup ∧ g + f + 1 ≤ W.length) {xs : List X} (hn : xs.Nodup) (hx : ∀ (x : X), x ∈ xs)
  {solve : List (((Nat → X) → O) × O) → Nat → X} (hs : Frm.Ad.Eng.Solves B solve) {R : Frm.Src Pt Pb X A C}
  {val : R.σ → Nat → X} (hR : Frm.Ad.Fixed R val) :
  Comp.Realizes 0 (Frm.Ad.Eng.plain (Frm.Ad.Eng.shamirLe X O pt inv g f m) B (Frm.Ad.Eng.uniform xs pt g m) R val)
    (Frm.Ad.Eng.sim (Frm.Ad.Eng.shamirLe X O pt inv g f m) solve (Frm.Ad.Eng.uniform xs pt g m) A C)
    (Frm.Ad.boxA (fun x => x.length ≤ f) B R)
-/
#guard_msgs in #check Frm.Ad.Eng.shamirLe_plain
/-- info: 'Frm.Ad.Eng.shamirLe_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.shamirLe_plain

-- Over a field, degree-d Shamir openings on the ordinary dealer, over a source with values fixed at the start, realize F_open
-- with error 0 under adaptive corruption of at most d parties. Opening sets have at least 2d+1 distinct parties, and requests
-- are linear maps on records below m whose values are determined by given linear functionals. Points are nonzero and distinct,
-- coefficients uniform over finite X, and the simulator uses Gaussian elimination.
/--
info: Frm.Ad.Eng.plain_field {K Pt Pb L X O A C : Type} [Lean.Grind.Field K] [DecidableEq K] [Frm.Mod K X] [Frm.Mod K O]
  {m : Nat} {bs xs : List X} {pt inv : Pt → K} (h : Frm.Ad.Eng.Setup K pt inv xs bs) (d : Nat) {co : List (O → K)}
  (cl : ∀ (c : O → K), c ∈ co → ∀ (a b : O) (r : K), c (a + Frm.Mod.smul r b) = c a + r * c b) {V : O → Prop}
  (ci : ∀ (a b : O), V a → V b → (∀ (c : O → K), c ∈ co → c a = c b) → a = b) (x0 : X) {R : Frm.Src Pt Pb X A C}
  {val : R.σ → Nat → X} (hR : Frm.Ad.Fixed R val) :
  Comp.Realizes 0
    (Frm.Ad.Eng.plain (Frm.Ad.Eng.shamir X O pt inv d m) (Frm.Ad.Eng.fieldBox K d m V x0) (Frm.Ad.Eng.uniform xs pt d m)
      R val)
    (Frm.Ad.Eng.sim (Frm.Ad.Eng.shamir X O pt inv d m) (Frm.Ad.Eng.solveK bs co m) (Frm.Ad.Eng.uniform xs pt d m) A C)
    (Frm.Ad.boxA (fun x => x.length ≤ d) (Frm.Ad.Eng.fieldBox K d m V x0) R)
-/
#guard_msgs in #check Frm.Ad.Eng.plain_field
/-- info: 'Frm.Ad.Eng.plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.plain_field

/-! ## Adaptive corruption: the obstacle (Section 7) -/

-- The ordinary dealer Shamir-shares x ~ μ (X finite) with degree g ≥ f at distinct nonzero points. Any public data ψ(x) are
-- shown to parties and adversary, and honest parties open a linear φ by publishing φ of their shares. If a simulator realizes
-- F_open from this under f adaptive corruptions with error δ, an inverter built from it finds s with φ(s) = φ(x) from ψ(x) and
-- φ(x) with probability ≥ 1 − kδ, where k disjoint blocks of at most f parties cover at least g+1 members of a set of at least
-- g+f+1.
/--
info: Frm.Ad.Eng.All.shamir_wall_plain {K Pt L X O Y : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] {pt : Pt → K}
  {g f m : Nat} {φ : X → O} (hp : Frm.Ad.Eng.All.Points pt) (hf : f ≤ g) (hm : 0 < m)
  (hφ : Frm.Lin K [0] fun v => φ (v 0)) {xs : List X} (hn : xs.Nodup) (hx : ∀ (x : X), x ∈ xs) {μ : Skel.Dist X}
  (mμ : μ.mass = 1) (l : L) {W : List Pt} {Js : List (List Pt)} (h : Frm.Ad.Eng.All.Blocks g f W Js) {ψ : X → Y}
  {δ : Rat} (σ : Frm.Ad.Mut.SgT Pt L X O Y)
  (hσ :
    Comp.Realizes δ
      (Frm.Ad.Eng.plain (Frm.Ad.Eng.All.sch X O pt g f m) (Frm.Ad.Eng.All.linBox K g f m) (Frm.Ad.Eng.uniform xs pt g m)
        (Frm.Ad.Mut.told Pt ψ μ) fun x x_1 => x)
      σ (Frm.Ad.boxA (fun x => x.length ≤ f) (Frm.Ad.Eng.All.linBox K g f m) (Frm.Ad.Mut.told Pt ψ μ))) :
  1 - ↑Js.length * δ ≤
    μ.E fun x =>
      (Frm.Ad.Eng.All.inverter σ { lab := l, W := W, G := [0], fn := fun v => φ (v 0) } Js
            (fun i => Arith.lag pt Js.flatten i 0) (ψ x) (φ x)).E
        fun s => Skel.ind (decide (φ s = φ x))
-/
#guard_msgs in #check Frm.Ad.Eng.All.shamir_wall_plain
/-- info: 'Frm.Ad.Eng.All.shamir_wall_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.All.shamir_wall_plain

-- Take x ~ μ in a finite module with any public data ψ(x), Shamir-shared by the ordinary dealer with degree f ≥ 1 at distinct
-- nonzero points, a linear coordinate κ and P ≠ 0 in a module. Allow f adaptive corruptions and a set of at least 2f+1 parties.
-- If a simulator realizes F_open from this with error δ, an algorithm built from it recovers κ(x) from ψ(x) and κ(x)P with
-- probability ≥ 1 − 2δ.
/--
info: Frm.Ad.Eng.All.dlog_wall {Pt : Type} {f : Nat} {W : List Pt} {K L X O Y : Type} [Lean.Grind.Field K] [Frm.Mod K X]
  [Frm.Mod K O] {pt : Pt → K} (hp : Frm.Ad.Eng.All.Points pt) (h1 : 1 ≤ f) {P : O} (hP : P ≠ 0) (l : L)
  (hW : W.Nodup ∧ f + f + 1 ≤ W.length) {δ : Rat} {xs : List X} (hn : xs.Nodup) (hx : ∀ (x : X), x ∈ xs)
  {μ : Skel.Dist X} (mμ : μ.mass = 1) {κ : X → K} (hκ : ∀ (a b : X) (r : K), κ (a + Frm.Mod.smul r b) = κ a + r * κ b)
  {ψ : X → Y} (σ : Frm.Ad.Mut.SgT Pt L X O Y)
  (hσ :
    Comp.Realizes δ
      (Frm.Ad.Eng.plain (Frm.Ad.Eng.All.sch X O pt f f 1) (Frm.Ad.Eng.All.linBox K f f 1) (Frm.Ad.Eng.uniform xs pt f 1)
        (Frm.Ad.Mut.told Pt ψ μ) fun x x_1 => x)
      σ (Frm.Ad.boxA (fun x => x.length ≤ f) (Frm.Ad.Eng.All.linBox K f f 1) (Frm.Ad.Mut.told Pt ψ μ))) :
  1 - 2 * δ ≤
    μ.E fun x =>
      (Frm.Ad.Eng.All.logOf σ pt f l W κ P (ψ x) (Frm.Mod.smul (κ x) P)).E fun s => Skel.ind (decide (s = κ x))
-/
#guard_msgs in #check Frm.Ad.Eng.All.dlog_wall
/-- info: 'Frm.Ad.Eng.All.dlog_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.All.dlog_wall

-- The same for a record (x,k) of an independent key and nonce, where only the key has public data: an algorithm that draws
-- the key itself recovers k from kP alone with probability ≥ 1 − 2δ.
/--
info: Frm.Ad.Eng.All.nonce_wall {Pt : Type} {f : Nat} {W : List Pt} {K L X O Y : Type} [Lean.Grind.Field K] [Frm.Mod K X]
  [Frm.Mod K O] {pt : Pt → K} (hp : Frm.Ad.Eng.All.Points pt) (h1 : 1 ≤ f) {P : O} (hP : P ≠ 0) (l : L)
  (hW : W.Nodup ∧ f + f + 1 ≤ W.length) {δ : Rat} {xs : List (X × K)} (hn : xs.Nodup) (hx : ∀ (x : X × K), x ∈ xs)
  {gen : Skel.Dist X} (mg : gen.mass = 1) {d : Skel.Dist K} (md : d.mass = 1) (pub : X → Y)
  (σ : Frm.Ad.Mut.SgT Pt L (X × K) O Y) :
  let src := Frm.Ad.Mut.told Pt (fun z => pub z.fst) (d.bind fun k => Skel.Dist.map (fun x => (x, k)) gen);
  Comp.Realizes δ
      (Frm.Ad.Eng.plain (Frm.Ad.Eng.All.sch (X × K) O pt f f 1) (Frm.Ad.Eng.All.linBox K f f 1)
        (Frm.Ad.Eng.uniform xs pt f 1) src fun x x_1 => x)
      σ (Frm.Ad.boxA (fun x => x.length ≤ f) (Frm.Ad.Eng.All.linBox K f f 1) src) →
    1 - 2 * δ ≤
      d.E fun k =>
        (gen.bind fun x => Frm.Ad.Eng.All.logOf σ pt f l W Prod.snd P (pub x) (Frm.Mod.smul k P)).E fun s =>
          Skel.ind (decide (s = k))
-/
#guard_msgs in #check Frm.Ad.Eng.All.nonce_wall
/-- info: 'Frm.Ad.Eng.All.nonce_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.All.nonce_wall

-- The same for a key x with the public value xg, where the parties open xh for h = ρg with ρ ≠ 0: the algorithm recovers x
-- from xg and ρ with probability ≥ 1 − 2δ.
/--
info: Frm.Ad.Eng.All.point_wall {Pt : Type} {f : Nat} {W : List Pt} {K L O : Type} [Lean.Grind.Field K] [Frm.Mod K O]
  {pt : Pt → K} (hp : Frm.Ad.Eng.All.Points pt) (h1 : 1 ≤ f) {g : O} (hg : g ≠ 0) {ρ : K} (hρ : ρ ≠ 0) (l : L)
  (hW : W.Nodup ∧ f + f + 1 ≤ W.length) {δ : Rat} {xs : List K} (hn : xs.Nodup) (hx : ∀ (x : K), x ∈ xs)
  {gen : Skel.Dist K} (mg : gen.mass = 1) (σ : Frm.Ad.Mut.SgT Pt L K O O)
  (hσ :
    Comp.Realizes δ
      (Frm.Ad.Eng.plain (Frm.Ad.Eng.All.sch K O pt f f 1) (Frm.Ad.Eng.All.linBox K f f 1) (Frm.Ad.Eng.uniform xs pt f 1)
        (Frm.Ad.Mut.told Pt (fun x => Frm.Mod.smul x g) gen) fun x x_1 => x)
      σ
      (Frm.Ad.boxA (fun x => x.length ≤ f) (Frm.Ad.Eng.All.linBox K f f 1)
        (Frm.Ad.Mut.told Pt (fun x => Frm.Mod.smul x g) gen))) :
  1 - 2 * δ ≤
    gen.E fun x =>
      (Frm.Ad.Eng.All.logOf σ pt f l W id (Frm.Mod.smul ρ g) (Frm.Mod.smul x g) (Frm.Mod.smul ρ (Frm.Mod.smul x g))).E
        fun s => Skel.ind (decide (s = x))
-/
#guard_msgs in #check Frm.Ad.Eng.All.point_wall
/-- info: 'Frm.Ad.Eng.All.point_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.All.point_wall

-- The ordinary dealer Shamir-shares x and honest parties publish φ of their shares. For each of k disjoint blocks J, a test
-- opens φ at all members of the set, corrupts J, delivers the published values to a member outside J and checks them against
-- the value it accepts and J's shares. The real layer passes every test with probability 1, and a simulator passing each test
-- with probability ≥ 1 − δ yields a preimage of φ(x) from ψ(x) and φ(x) with probability ≥ 1 − kδ.
/--
info: Frm.Ad.Eng.All.wall_tests {K Pt L X O Y : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] {pt : Pt → K}
  {g f m : Nat} {φ : X → O} {W : List Pt} (hp : Frm.Ad.Eng.All.Points pt) (hf : f ≤ g) (hm : 0 < m)
  (hφ : Frm.Lin K [0] fun v => φ (v 0)) {xs : List X} (hn : xs.Nodup) (hx : ∀ (x : X), x ∈ xs) {μ : Skel.Dist X}
  (mμ : μ.mass = 1) (l : L) {Js : List (List Pt)} (h : Frm.Ad.Eng.All.Blocks g f W Js) (ψ : X → Y) :
  have r := { lab := l, W := W, G := [0], fn := fun v => φ (v 0) };
  have a := fun i => Arith.lag pt Js.flatten i 0;
  (∀ (J : List Pt),
      J ∈ Js →
        (∃ i, i ∈ W ∧ ¬i ∈ J) ∧
          ∀ (i : Pt),
            i ∈ W →
              ¬i ∈ J →
                (Skel.Prog.out (Frm.Ad.Eng.All.test r Js a Y φ i J)
                        (Frm.Ad.Eng.plain (Frm.Ad.Eng.All.sch X O pt g f m) (Frm.Ad.Eng.All.linBox K g f m)
                            (Frm.Ad.Eng.uniform xs pt g m) (Frm.Ad.Mut.told Pt ψ μ) fun x x_1 => x).sys).E
                    Skel.ind =
                  1) ∧
    ∀ (σ : Frm.Ad.Mut.SgT Pt L X O Y) (δ : Rat),
      (∀ (J : List Pt),
          J ∈ Js →
            ∃ i,
              1 - δ ≤
                (Skel.Prog.out (Frm.Ad.Eng.All.test r Js a Y φ i J)
                      (Comp.Simu.on σ
                          (Frm.Ad.boxA (fun x => x.length ≤ f) (Frm.Ad.Eng.All.linBox K g f m)
                            (Frm.Ad.Mut.told Pt ψ μ))).sys).E
                  Skel.ind) →
        1 - ↑Js.length * δ ≤
          μ.E fun x => (Frm.Ad.Eng.All.inverter σ r Js a (ψ x) (φ x)).E fun s => Skel.ind (decide (φ s = φ x))
-/
#guard_msgs in #check Frm.Ad.Eng.All.wall_tests
/-- info: 'Frm.Ad.Eng.All.wall_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.All.wall_tests

/-! ## Adaptive corruption: sums under pads (Section 7) -/

-- Under adaptive corruptions, opening shares of a host's fixed value x, masked by pairwise pads drawn uniformly from all pad
-- functions, realize with error 0 the resource revealing φ_l(x) once every honest member of W_l is logged for l. This needs
-- shift-invariant share randomness, additive maps, corrupt sets whose shares can be independent of x, and an honest member in
-- every set.
/--
info: Frm.Ad.Pad.pads_realize {Pt L N X O H B A C : Type} [Lean.Grind.IntModule N] [Lean.Grind.IntModule X]
  [Lean.Grind.IntModule O] (P : Frm.Ad.Sum.Par Pt L N X O) {fit : List Pt → Prop} {D : Skel.Dist N}
  {ps : List (Frm.Ad.Pad.Pads Pt O)} (Z : Frm.Ad.Pad.Host Pt L X H B A C)
  (hf : ∀ (c : List Pt), fit c → Frm.Ad.Sum.Safe P c) (hD : ∀ (δ : N) (G : N → Rat), (D.E fun ω => G (ω + δ)) = D.E G)
  (hn : ps.Nodup) (ha : ∀ (p : Frm.Ad.Pad.Pads Pt O), p ∈ ps) :
  Comp.Realizes 0 (Frm.Ad.Pad.engine P fit D ps Z) (Frm.Ad.Pad.sim P D ps A C) (Frm.Ad.Pad.sums P fit Z)
-/
#guard_msgs in #check Frm.Ad.Pad.pads_realize
/-- info: 'Frm.Ad.Pad.pads_realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.pads_realize

-- Degree-g Shamir shares with pairwise pads and MAC tags realize the resource for verified sums with error d/|K|. This holds
-- under at most f ≤ g adaptive corruptions, for a fixed source, distinct nonzero points, allowed sets of more than g distinct
-- parties, and linear maps between finite modules; the real system accepts at most d delivery attempts in total.
/--
info: Frm.Ad.Pad.shares_vbox {K Pt Pb L X O A C : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] [Arith.FinT K]
  [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O] {m g : Nat} {B : Frm.BoxPar Pt X O} {pt : Pt → K}
  {S : Frm.Src Pt Pb X A C} {val : S.σ → Nat → X} (h : Frm.Ad.Pad.Degree K pt B m g) (hS : Frm.Ad.Fixed S val) {f : Nat}
  (hf : f ≤ g) (d : Nat) :
  Comp.Realizes (↑d * (↑(Arith.card K))⁻¹) (Frm.Ad.Pad.shares L h hS f d) (Frm.Ad.Pad.sharesSim L A C h d)
    (Frm.Ad.vboxA (fun x => x.length ≤ f) B S)
-/
#guard_msgs in #check Frm.Ad.Pad.shares_vbox
/-- info: 'Frm.Ad.Pad.shares_vbox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.shares_vbox

-- Assume the ideal execution on the standard source, with no corruptions, ε-realizes F_alg. Then the threshold protocol over
-- degree-g Shamir and MAC shares, with f ≤ g adaptive corruptions and a cap of d deliveries, is forged on an input not accepted
-- by then-honest parties with probability at most d/|K| + ε plus an explicit reduction's EUF-CMA advantage.
/--
info: Frm.Ad.Pad.shares_cma {K Pt Pb In Sl X O HX HY Ky Out : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O]
  [Arith.FinT K] [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O] {m g f : Nat} {B : Frm.BoxPar Pt X O} {pt : Pt → K}
  (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (uY : List HY) (h : Frm.Ad.Pad.Degree K pt B m g)
  (hf : f ≤ g) (d : Nat) {gen : Skel.Dist X} {pub : X → Pb} {D : X → Skel.Dist X} {mk : List Pt → Pb} {n : Nat}
  (F : Frm.Alg Ky Pb In Out HX HY)
  {τ :
    Comp.Simu (Frm.EA Pt In Sl ⊕ Frm.Std.SA Pt ⊕ HX) (Frm.EC Pt Pb In O ⊕ (Pb ⊕ Bool) ⊕ HY) (Frm.FA Pt In HX)
      (Frm.FC Pt Pb In Out HY)}
  {ε : Rat}
  (h' :
    Comp.Realizes ε (Frm.ideal Γ (Frm.Ad.pol ok []) B.x0 uY (Frm.Std.stdSrc gen pub D mk n)) τ
      (F.res (Frm.Ad.pol ok []) Γ.once uY))
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T :
    Frm.Ad.GP Pt Pb In HX HY
      ((Pt × Frm.Act Sl In ⊕ Pt) ⊕
        ((Frm.Ad.Pad.EA Pt (Frm.Ad.Pad.Rq (Frm.Lab Sl In) B) ⊕ Frm.Ad.Pad.MA Pt (Frm.Lab Sl In) X O (Frm.Std.SA Pt)) ⊕
            Unit) ⊕
          HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O)) ⊕
        ((Frm.Ad.Pad.EC Pt (Frm.Ad.Pad.Rq (Frm.Lab Sl In) B) (Fin m → Option Pt → X) (Option Pt → O) ⊕
              Frm.Ad.Pad.MC m K Pt (Frm.Lab Sl In) X O (Pb ⊕ Bool)) ⊕
            List Pt) ⊕
          HY)
      (Pt × In × Out)) :
  Frm.Ad.forgeA ok Γ.once vf (Frm.Ad.W.schemeA Γ ok uY (Frm.Ad.Pad.shares (Frm.Lab Sl In) h ⋯ f d)) T ≤
    Frm.cma F vf uY
        (Frm.Ev.toCma
          (τ.absorb
            (Frm.Ad.toStill Γ ok (fun x => x.length ≤ f)
              (((((Frm.Ad.Pad.sharesSim (Frm.Lab Sl In) (Frm.Std.SA Pt) (Pb ⊕ Bool) h d).left HX HY).right
                        (Pt × Frm.Act Sl In ⊕ Pt) (Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O))).comp
                    (Frm.Ad.W.simA Γ ok B (Frm.Std.SA Pt) (Pb ⊕ Bool))).absorb
                T)))) +
      (↑d * (↑(Arith.card K))⁻¹ + ε)
-/
#guard_msgs in #check Frm.Ad.Pad.shares_cma
/-- info: 'Frm.Ad.Pad.shares_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.shares_cma

-- Degree-g Shamir shares with pads, over the resource for openings on a source whose record values never change, realize the
-- resource for verified sums with error 0 under at most f ≤ g adaptive corruptions. Allowed sets exceed g parties, points are
-- distinct and nonzero, maps are linear on m records, and no honest party receives a value.
/--
info: Frm.Ad.Pad.shares_sums {K Pt Pb L X O A C : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] [Arith.FinT Pt]
  [Arith.FinT X] [Arith.FinT O] {m g : Nat} {B : Frm.BoxPar Pt X O} {pt : Pt → K} {S : Frm.Src Pt Pb X A C}
  {val : S.σ → Nat → X} (h : Frm.Ad.Pad.Degree K pt B m g) (hS : Frm.Ad.Fixed S val) {f : Nat} (hf : f ≤ g) :
  Comp.Realizes 0 (Frm.Ad.Pad.plainSums L h hS f) (Frm.Ad.Pad.plainSim L A C h)
    (Frm.Ad.vboxA (fun x => x.length ≤ f) B S)
-/
#guard_msgs in #check Frm.Ad.Pad.shares_sums
/-- info: 'Frm.Ad.Pad.shares_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.shares_sums

-- An online program run without echo over degree-g Shamir shares with pads and MACs over a finite field K realizes its ideal
-- execution under at most f ≤ g adaptive corruptions with error d/|K|. Here d caps all delivery attempts, allowed sets exceed g
-- parties, points are distinct and nonzero, maps are linear, and record values are fixed at the start.
/--
info: Frm.Ad.Pad.shares_program {K Pt Pb In Sl X O HX HY A C : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O]
  [Arith.FinT K] [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O] {m g f : Nat} {B : Frm.BoxPar Pt X O} {pt : Pt → K}
  (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (uY : List HY) {S : Frm.Src Pt Pb X A C}
  {val : S.σ → Nat → X} (h : Frm.Ad.Pad.Degree K pt B m g) (hS : Frm.Ad.Fixed S val) (hf : f ≤ g) (d : Nat) :
  Comp.Realizes (↑d * (↑(Arith.card K))⁻¹) (Frm.Ad.W.schemeA Γ ok uY (Frm.Ad.Pad.shares (Frm.Lab Sl In) h hS f d))
    ((((Frm.Ad.Pad.sharesSim (Frm.Lab Sl In) A C h d).left HX HY).right (Pt × Frm.Act Sl In ⊕ Pt)
          (Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O))).comp
      (Frm.Ad.W.simA Γ ok B A C))
    (Frm.Ad.idealA Γ ok (fun x => x.length ≤ f) B.x0 uY S)
-/
#guard_msgs in #check Frm.Ad.Pad.shares_program
/-- info: 'Frm.Ad.Pad.shares_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.shares_program

-- Under at most f ≤ g adaptive corruptions, Shamir shares of degree g with pads, linear MACs under uniform keys and dealt tags
-- from a finite set T realize the resource for verified sums with error e/|T| + d/|K|. At most e tag hand-ins, those of tags
-- that were sent included, and d delivery tests are answered, and the source keeps values fixed at the start.
/--
info: Frm.Ad.Pad.tagged_vbox {K Pt Pb L X O A C : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K O] {m g : Nat}
  {B : Frm.BoxPar Pt X O} {pt : Pt → K} {S : Frm.Src Pt Pb X A C} {val : S.σ → Nat → X} [Arith.FinT K] [Arith.FinT Pt]
  [Arith.FinT X] [Arith.FinT O] {T : Type} [Arith.FinT T] [Nonempty T] (h : Frm.Ad.Pad.Degree K pt B m g)
  (hS : Frm.Ad.Fixed S val) {f : Nat} (hf : f ≤ g) (d e : Nat) :
  Comp.Realizes (↑e * (↑(Arith.card T))⁻¹ + ↑d * (↑(Arith.card K))⁻¹) (Frm.Ad.Pad.tagged L T h hS f d e)
    (Frm.Ad.Pad.taggedSim L T A C h d e) (Frm.Ad.vboxA (fun x => x.length ≤ f) B S)
-/
#guard_msgs in #check Frm.Ad.Pad.tagged_vbox
/-- info: 'Frm.Ad.Pad.tagged_vbox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.tagged_vbox

/-! ## Adaptive corruption: consequences for schemes (Section 7) -/

-- Suppose the ideal execution on the standard source with an empty corrupt set ε-realizes F_alg. Let parties run the program
-- over a degree-d Shamir MPC layer over a field, with the ordinary dealer, records drawn in advance, sets of at least 2d+1
-- distinct parties, and up to d adaptive corruptions. Then forgery on an input never accepted has probability at most ε plus an
-- explicit reduction's EUF-CMA advantage.
/--
info: Frm.Ad.Eng.plain_cma {K Pt Pb In Sl X O HX HY Ky Out : Type} [Lean.Grind.Field K] [DecidableEq K] [Frm.Mod K X]
  [Frm.Mod K O] (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) {pt inv : Pt → K} {xs bs : List X}
  {co : List (O → K)} (d m : Nat) {V : O → Prop} (x0 : X) (h : Frm.Ad.Eng.Setup K pt inv xs bs)
  (hc : Frm.Ad.Eng.Coords K co V) (uY : List HY) {gen : Skel.Dist X} {pub : X → Pb} {D : X → Skel.Dist X}
  {mk : List Pt → Pb} {n : Nat} (F : Frm.Alg Ky Pb In Out HX HY)
  {τ :
    Comp.Simu (Frm.EA Pt In Sl ⊕ Frm.Std.SA Pt ⊕ HX) (Frm.EC Pt Pb In O ⊕ (Pb ⊕ Bool) ⊕ HY) (Frm.FA Pt In HX)
      (Frm.FC Pt Pb In Out HY)}
  {ε : Rat}
  (h' :
    Comp.Realizes ε (Frm.ideal Γ (Frm.Ad.pol ok []) x0 uY (Frm.Std.stdSrc gen pub D mk n)) τ
      (F.res (Frm.Ad.pol ok []) Γ.once uY))
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T :
    Frm.Ad.GP Pt Pb In HX HY
      ((Pt × Frm.Act Sl In ⊕ Pt) ⊕ ((Frm.Ad.Eng.EN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) ⊕ Unit) ⊕ HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O)) ⊕
        ((Frm.Ad.Eng.ED Pt (Frm.Lab Sl In) X O ⊕ Pb ⊕ Bool) ⊕ List Pt) ⊕ HY)
      (Pt × In × Out)) :
  Frm.Ad.forgeA ok Γ.once vf
      (Frm.Ad.Eng.onShares Γ ok pt inv xs d m V x0 uY (Frm.Ad.stdEarly gen pub D mk n) Frm.Ad.stdVal) T ≤
    Frm.cma F vf uY
        (Frm.Ev.toCma (τ.absorb (Frm.Ad.Eng.reduce Γ ok pt inv xs bs co d m V x0 (Frm.Std.SA Pt) (Pb ⊕ Bool) T))) +
      ε
-/
#guard_msgs in #check Frm.Ad.Eng.plain_cma
/-- info: 'Frm.Ad.Eng.plain_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.plain_cma

-- Seeded Schnorr-type signing from linear φ over a degree-d Shamir MPC layer (ordinary dealer, openings by ≥2d+1 distinct
-- parties, ≤d adaptive corruptions) forges an input never accepted with probability at most an explicit reduction's key-only
-- advantage plus qS(qH+1+qS)·pr, given hash input injective in (R,m), uniform shift-invariant nonces with Pr[φ(nonce)=r] ≤ pr,
-- qS activations, qH hash calls plus activations.
/--
info: Frm.Ad.Eng.seeded_plain {K Pt X Y In HX HY : Type} [Lean.Grind.Field K] [DecidableEq K] [Frm.Mod K X] [Frm.Mod K Y]
  {pt inv : Pt → K} (S : Frm.Sig.Sigma K X Y In HX HY) {xs bs : List X} (h : Frm.Ad.Eng.Setup K pt inv xs bs)
  (d m n : Nat) {co : List (X → K)} (hc : Frm.Ad.Eng.Coords K co fun x => True) (ok : List Pt → Prop) {uY : List HY}
  (hY : uY ≠ []) {pr : Rat} (F : S.Fit pr)
  (T :
    Skel.Prog
      ((Frm.SH Pt In HX ⊕ Pt) ⊕
        (Pt × Frm.Act Nat In ⊕ Pt) ⊕ ((Frm.Ad.Eng.EN Pt (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Sig.SA Pt) ⊕ Unit) ⊕ HX)
      ((Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Unit) ⊕
        (Unit ⊕ Option (Frm.Late.Phs Pt (Frm.Sig.Pub Pt Y) In Nat X (Y × X))) ⊕
          ((Frm.Ad.Eng.ED Pt (Frm.Lab Nat In) X (Y × X) ⊕ Option Y) ⊕ List Pt) ⊕ HY)
      (Pt × In × Y × X))
  {qH qS : Nat} (bH : Skel.Prog.Budget (Frm.Ad.tCost 1 1) T qH) (bS : Skel.Prog.Budget (Frm.Ad.tCost 0 1) T qS) :
  Frm.Ad.forgeA ok true S.vf
      (Frm.Ad.Eng.onShares (Frm.Sig.seeded S) ok pt inv xs d m (fun x => x.fst = 0) 0 uY (Frm.Sig.src S Frm.Sig.even n)
        Frm.Ad.sigVal)
      T ≤
    Frm.Sig.ko S uY
        (Frm.Sig.toKo S (Frm.Ad.pol ok []) uY n
          (Frm.Ad.Eng.reduce (Frm.Sig.seeded S) ok pt inv xs bs (Frm.Ad.Eng.sndCo Y co) d m (fun x => x.fst = 0) 0
            (Frm.Sig.SA Pt) (Option Y) T)) +
      ↑(qS * (qH + 1 + qS)) * pr
-/
#guard_msgs in #check Frm.Ad.Eng.seeded_plain
/-- info: 'Frm.Ad.Eng.seeded_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.seeded_plain

-- ECDSA with presignatures (uniform nonzero nonce r, public R = rg, shared (r⁻¹, r⁻¹x)) runs over a degree-d Shamir MPC layer
-- with the ordinary dealer, openings only among sets of at least 2d+1 distinct parties, and up to d adaptive corruptions. For
-- any verifier, forgery on an input never accepted has probability at most an explicit reduction's advantage in the
-- presignature game, with no additive error.
/--
info: Frm.Ad.Eng.ecdsa_plain {K Pt G In HX HY Sg : Type} [Lean.Grind.Field K] [DecidableEq K] [Frm.Mod K G] {pt inv : Pt → K}
  {xs bs : List (K × K)} (h : Frm.Ad.Eng.Setup K pt inv xs bs) (d m n : Nat) (u : List K) (g : G) (conv : G → K)
  (p : In → HX) (hs : HY → K) (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ [])
  (vf : Frm.Inv.Pub Pt G G → In → Sg → Skel.Prog HX HY Bool)
  (T :
    Frm.Ad.GP Pt (Frm.Inv.Pub Pt G G) In HX HY
      ((Pt × Frm.Act Nat In ⊕ Pt) ⊕ ((Frm.Ad.Eng.EN Pt (Frm.Lab Nat In) (K × K) K ⊕ Frm.Std.SA Pt) ⊕ Unit) ⊕ HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt (Frm.Inv.Pub Pt G G) In Nat (K × K) K)) ⊕
        ((Frm.Ad.Eng.ED Pt (Frm.Lab Nat In) (K × K) K ⊕ Frm.Pre.SC (Frm.Inv.Pub Pt G G) G) ⊕ List Pt) ⊕ HY)
      (Pt × In × Sg)) :
  Frm.Ad.forgeA ok true vf
      (Frm.Ad.Eng.onShares (Frm.Inv.ecdsaP conv p hs) ok pt inv xs d m (fun x => True) (0, 0) uY
        (Frm.Ad.preEarly (Frm.Inv.ecdsaTwo u g conv p hs) Frm.Inv.Pub.slot n) Frm.Ad.preVal)
      T ≤
    Frm.Pre.preEuf (Frm.Inv.ecdsaTwo u g conv p hs) vf uY
      (Frm.Pre.toPre
        ((Frm.Pre.simPre (Frm.Inv.ecdsaP conv p hs) (Frm.Ad.pol ok []) Frm.Inv.Pub.slot n Frm.Inv.simS).absorb
          (Frm.Ad.Eng.reduce (Frm.Inv.ecdsaP conv p hs) ok pt inv xs bs [fun x => x] d m (fun x => True) (0, 0)
            (Frm.Std.SA Pt) (Frm.Pre.SC (Frm.Inv.Pub Pt G G) G) T)))
-/
#guard_msgs in #check Frm.Ad.Eng.ecdsa_plain
/-- info: 'Frm.Ad.Eng.ecdsa_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.ecdsa_plain

-- For UOV/MAYO-style signing with n presignatures, degree-d Shamir shares over an extension field F of K, sets of at least 2d+1
-- distinct parties and at most d adaptive corruptions, forgery on an input never accepted has probability at most an explicit
-- reduction's EUF-CMA advantage against the single-party oil-space signer. This assumes the oil-space conditions and a right
-- inverse col on full vinegars.
/--
info: Frm.Ad.Ext.oil_ext {K F I Key Pk Sa Vn U V J Pt In : Type} [Lean.Grind.Field K] [Lean.Grind.Field F] [DecidableEq F]
  [Arith.FinT I] [Frm.Mod K U] [Frm.Mod K V] [Arith.FinT Vn] [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa]
  [Frm.Mod K Key] (B : Frm.Ad.Ext.Basis K F I) {pt inv : Pt → F} {S : Frm.Oil K Key Pk Sa Vn U V J} (hS : S.Ok)
  {col : Key → V → J → U} (hI : S.Inv col) {xs bs : List (Frm.Ad.Ext.Over B (Frm.Key.MX Sa (J → V) V Key))}
  (h : Frm.Ad.Eng.Setup F pt inv xs bs) {co : List (Frm.Ad.Ext.Over B (Sa × V) → F)}
  (hc : Frm.Ad.Eng.Coords F co fun x => True) (d m n : Nat) (ok : List Pt → Prop) {uY : List (J → K)} (hY : uY ≠ [])
  (A :
    Frm.Ad.GP Pt (Pk ⊕ List Pt) In (In × Sa) (J → K)
      ((Pt × Frm.Act Nat In ⊕ Pt) ⊕
        ((Frm.Ad.Eng.EN Pt (Frm.Lab Nat In) (Frm.Ad.Ext.Over B (Frm.Key.MX Sa (J → V) V Key))
                (Frm.Ad.Ext.Over B (Sa × V)) ⊕
              Frm.Std.SA Pt) ⊕
            Unit) ⊕
          In × Sa)
      ((Unit ⊕
          Option
            (Frm.Late.Phs Pt (Pk ⊕ List Pt) In Nat (Frm.Ad.Ext.Over B (Frm.Key.MX Sa (J → V) V Key))
              (Frm.Ad.Ext.Over B (Sa × V)))) ⊕
        ((Frm.Ad.Eng.ED Pt (Frm.Lab Nat In) (Frm.Ad.Ext.Over B (Frm.Key.MX Sa (J → V) V Key))
                (Frm.Ad.Ext.Over B (Sa × V)) ⊕
              (Pk ⊕ List Pt) ⊕ Bool) ⊕
            List Pt) ⊕
          (J → K))
      (Pt × In × Sa × V)) :
  have E := B.lift (Frm.Key.MX Sa (J → V) V Key) (Sa × V);
  have Γ := E.prg ((S.mayo col).prog K);
  Frm.Ad.forgeA ok true S.vf
      (Frm.Ad.Eng.onShares Γ ok pt inv xs d m (fun x => True) (E.ι Zero.zero) uY
        (E.src (Frm.Ad.stdEarly (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr n)) fun s g =>
        E.ι (Frm.Ad.stdVal s g))
      A ≤
    Frm.cma (S.alg Pt In) S.vf uY
      (Frm.Ev.toCma
        (((E.sim (Frm.Std.SA Pt ⊕ In × Sa) (((Pk ⊕ List Pt) ⊕ Bool) ⊕ (J → K))).comp
              (Frm.Std.simStd ((S.mayo col).prog K) (Frm.Ad.pol ok []) Sum.inr some n (Frm.Key.Mayo.sim K))).absorb
          (Frm.Ad.Eng.reduce Γ ok pt inv xs bs co d m (fun x => True) (E.ι Zero.zero) (Frm.Std.SA Pt)
            ((Pk ⊕ List Pt) ⊕ Bool) A)))
-/
#guard_msgs in #check Frm.Ad.Ext.oil_ext
/-- info: 'Frm.Ad.Ext.oil_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Ext.oil_ext

-- Take a program with K-linear maps, run with degree-d Shamir openings over a finite extension F of K, a uniform dealer, the
-- standard source and openings among at least 2d+1 distinct parties. If Exec with an empty corrupt set ε-realizes F_alg, then
-- forging on an input never accepted under up to d adaptive corruptions has probability at most an explicit reduction's EUF-CMA
-- advantage plus ε.
/--
info: Frm.Ad.Ext.ext_cma {K F I Pt Pb In Sl X O HX HY Ky Out : Type} [Lean.Grind.Field K] [Lean.Grind.Field F] [DecidableEq F]
  [Arith.FinT I] [Frm.Mod K X] [Frm.Mod K O] (B : Frm.Ad.Ext.Basis K F I) (Γ : Frm.Prg Pt Pb In Sl X O HX HY)
  (ok : List Pt → Prop) {pt inv : Pt → F} (hΓ : Frm.Key.Maps Γ (Frm.Lin K)) {xs bs : List (Frm.Ad.Ext.Over B X)}
  (h : Frm.Ad.Eng.Setup F pt inv xs bs) {co : List (Frm.Ad.Ext.Over B O → F)}
  (hc : Frm.Ad.Eng.Coords F co fun x => True) (d m : Nat) (x0 : X) (uY : List HY) {gen : Skel.Dist X} {pub : X → Pb}
  {D : X → Skel.Dist X} {mk : List Pt → Pb} {n : Nat} (G : Frm.Alg Ky Pb In Out HX HY)
  {τ :
    Comp.Simu (Frm.EA Pt In Sl ⊕ Frm.Std.SA Pt ⊕ HX) (Frm.EC Pt Pb In O ⊕ (Pb ⊕ Bool) ⊕ HY) (Frm.FA Pt In HX)
      (Frm.FC Pt Pb In Out HY)}
  {ε : Rat}
  (h' :
    Comp.Realizes ε (Frm.ideal Γ (Frm.Ad.pol ok []) x0 uY (Frm.Std.stdSrc gen pub D mk n)) τ
      (G.res (Frm.Ad.pol ok []) Γ.once uY))
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T :
    Frm.Ad.GP Pt Pb In HX HY
      ((Pt × Frm.Act Sl In ⊕ Pt) ⊕
        ((Frm.Ad.Eng.EN Pt (Frm.Lab Sl In) (Frm.Ad.Ext.Over B X) (Frm.Ad.Ext.Over B O) ⊕ Frm.Std.SA Pt) ⊕ Unit) ⊕ HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl (Frm.Ad.Ext.Over B X) (Frm.Ad.Ext.Over B O))) ⊕
        ((Frm.Ad.Eng.ED Pt (Frm.Lab Sl In) (Frm.Ad.Ext.Over B X) (Frm.Ad.Ext.Over B O) ⊕ Pb ⊕ Bool) ⊕ List Pt) ⊕ HY)
      (Pt × In × Out)) :
  have E := B.lift X O;
  Frm.Ad.forgeA ok Γ.once vf
      (Frm.Ad.Eng.onShares (E.prg Γ) ok pt inv xs d m (fun x => True) (E.ι x0) uY
        (E.src (Frm.Ad.stdEarly gen pub D mk n)) fun s g => E.ι (Frm.Ad.stdVal s g))
      T ≤
    Frm.cma G vf uY
        (Frm.Ev.toCma
          (((E.sim (Frm.Std.SA Pt ⊕ HX) ((Pb ⊕ Bool) ⊕ HY)).comp τ).absorb
            (Frm.Ad.Eng.reduce (E.prg Γ) ok pt inv xs bs co d m (fun x => True) (E.ι x0) (Frm.Std.SA Pt) (Pb ⊕ Bool)
              T))) +
      ε
-/
#guard_msgs in #check Frm.Ad.Ext.ext_cma
/-- info: 'Frm.Ad.Ext.ext_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Ext.ext_cma

-- For a linear Σ-protocol run as two-round Schnorr on degree-g Shamir shares with pads and MACs, with no delivery cap, openings
-- only among sets of more than g distinct parties, and f ≤ g adaptive corruptions: an adversary making at most d deliveries
-- forges on an input not accepted with probability at most an explicit reduction's EUF-CMA advantage plus d/|K|.
/--
info: Frm.Ad.Pad.schnorr_uncapped {K Pt X Y In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y] [Arith.FinT K]
  [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT Y] {pt : Pt → K} (S : Frm.Sig.Sigma K X Y In HX HY)
  (nz : ∀ (i : Pt), pt i ≠ 0) (inj : ∀ (i j : Pt), pt i = pt j → i = j) {f g : Nat} (hf : f ≤ g) (d n : Nat)
  (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ [])
  (T :
    Skel.Prog
      ((Frm.SH Pt In HX ⊕ Pt) ⊕
        (Pt × Frm.Act Nat In ⊕ Pt) ⊕
          ((Frm.Ad.Pad.EA Pt (Frm.Ad.Pad.Rq (Frm.Lab Nat In) (Frm.Ad.Pad.wideBox K (n + 1) g)) ⊕
                Frm.Ad.Pad.MA Pt (Frm.Lab Nat In) X (Y × X) (Frm.Std.SA Pt)) ⊕
              Unit) ⊕
            HX)
      ((Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕ Unit) ⊕
        (Unit ⊕ Option (Frm.Late.Phs Pt (Frm.Sig.Pub Pt Y) In Nat X (Y × X))) ⊕
          ((Frm.Ad.Pad.EC Pt (Frm.Ad.Pad.Rq (Frm.Lab Nat In) (Frm.Ad.Pad.wideBox K (n + 1) g))
                  (Fin (n + 1) → Option Pt → X) (Option Pt → Y × X) ⊕
                Frm.Ad.Pad.MC (n + 1) K Pt (Frm.Lab Nat In) X (Y × X) (Frm.Sig.Pub Pt Y ⊕ Bool)) ⊕
              List Pt) ⊕
            HY)
      (Pt × In × Y × X))
  (hT :
    Skel.Prog.Budget
      (Comp.advCost (Frm.SH Pt In HX ⊕ Pt) (Sum.elim (fun x => 0) (Sum.elim Frm.Ad.Pad.deliveries fun x => 0))) T d) :
  let B := Frm.Ad.Pad.wideBox K (n + 1) g;
  have h := ⋯;
  have hS := ⋯;
  Frm.Ad.forgeA ok true S.vf (Frm.Ad.W.schemeA (Frm.Sig.late S) ok uY (Frm.Ad.Pad.uncapped (Frm.Lab Nat In) h hS f)) T ≤
    Frm.cma S.alg S.vf uY
        (Frm.Ev.toCma
          ((Frm.Std.simStd (Frm.Sig.late S) (Frm.Ad.pol ok []) Frm.Sig.mkSlot some n Frm.Sig.simLate).absorb
            (Frm.Ad.toStill (Frm.Sig.late S) ok (fun x => x.length ≤ f)
              (((((Frm.Ad.Pad.sharesSim (Frm.Lab Nat In) (Frm.Std.SA Pt) (Frm.Sig.Pub Pt Y ⊕ Bool) h d).left HX
                            HY).right
                        (Pt × Frm.Act Nat In ⊕ Pt)
                        (Unit ⊕ Option (Frm.Late.Phs Pt (Frm.Sig.Pub Pt Y) In Nat X (Y × X)))).comp
                    (Frm.Ad.W.simA (Frm.Sig.late S) ok B (Frm.Std.SA Pt) (Frm.Sig.Pub Pt Y ⊕ Bool))).absorb
                T)))) +
      ↑d * (↑(Arith.card K))⁻¹
-/
#guard_msgs in #check Frm.Ad.Pad.schnorr_uncapped
/-- info: 'Frm.Ad.Pad.schnorr_uncapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.schnorr_uncapped

-- Take a one-time program over degree-d Shamir shares from the ordinary dealer, with up to d adaptive corruptions and openings
-- among at least 2d+1 distinct parties. If the ideal execution without corruption on the presignature source realizes the
-- presignature game with error ε, forgery on an input never accepted is at most that game's advantage plus ε.
/--
info: Frm.Ad.Eng.plain_pre {K Pt Pb Pp In Sl X O HX HY Out Sg : Type} [Lean.Grind.Field K] [DecidableEq K] [Frm.Mod K X]
  [Frm.Mod K O] (Γ : Frm.Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) {pt inv : Pt → K} {xs bs : List X}
  {co : List (O → K)} (d m : Nat) {V : O → Prop} (x0 : X) (h : Frm.Ad.Eng.Setup K pt inv xs bs)
  (hc : Frm.Ad.Eng.Coords K co V) (uY : List HY) (o : Γ.once = true) (F : Frm.Pre.Two X Pb Pp In Out HX HY)
  {mk : List Pt → Pp → Pb} {n : Nat}
  {τ :
    Comp.Simu (Frm.EA Pt In Sl ⊕ Frm.Std.SA Pt ⊕ HX) (Frm.EC Pt Pb In O ⊕ Frm.Pre.SC Pb Pp ⊕ HY) (Frm.Pre.QA Pt In HX)
      (Frm.Pre.QC Pt Pb Pp In Out HY)}
  {ε : Rat}
  (h' :
    Comp.Realizes ε (Frm.ideal Γ (Frm.Ad.pol ok []) x0 uY (Frm.Pre.preSrc F mk n)) τ
      (Frm.Pre.preRes F (Frm.Ad.pol ok []) uY))
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T :
    Frm.Ad.GP Pt Pb In HX HY
      ((Pt × Frm.Act Sl In ⊕ Pt) ⊕ ((Frm.Ad.Eng.EN Pt (Frm.Lab Sl In) X O ⊕ Frm.Std.SA Pt) ⊕ Unit) ⊕ HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt Pb In Sl X O)) ⊕
        ((Frm.Ad.Eng.ED Pt (Frm.Lab Sl In) X O ⊕ Frm.Pre.SC Pb Pp) ⊕ List Pt) ⊕ HY)
      (Pt × In × Sg)) :
  Frm.Ad.forgeA ok true vf (Frm.Ad.Eng.onShares Γ ok pt inv xs d m V x0 uY (Frm.Ad.preEarly F mk n) Frm.Ad.preVal) T ≤
    Frm.Pre.preEuf F vf uY
        (Frm.Pre.toPre
          (τ.absorb (Frm.Ad.Eng.reduce Γ ok pt inv xs bs co d m V x0 (Frm.Std.SA Pt) (Frm.Pre.SC Pb Pp) T))) +
      ε
-/
#guard_msgs in #check Frm.Ad.Eng.plain_pre
/-- info: 'Frm.Ad.Eng.plain_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.plain_pre

-- For Schnorr with two nonces per presignature, the ordinary dealer gives degree-d Shamir shares, up to d parties are corrupted
-- adaptively, and openings run among at least 2d+1 distinct parties named by the adversary. Forgery on an input never accepted
-- is at most the two-nonce presignature game's advantage, with no additive error.
/--
info: Frm.Ad.Eng.pair_plain {K Pt X Y In HX HY Sg : Type} [Lean.Grind.Field K] [DecidableEq K] [Frm.Mod K X] [Frm.Mod K Y]
  {pt inv : Pt → K} (S : Frm.Sig.Sigma K X Y In HX HY) (enc₂ : Y → Y → Y → In → HX) {xs bs : List (X × X)}
  (h : Frm.Ad.Eng.Setup K pt inv xs bs) (d m n : Nat) {co : List (X → K)} (hc : Frm.Ad.Eng.Coords K co fun x => True)
  (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ []) (vf : Frm.Sig.Pub2 Pt Y → In → Sg → Skel.Prog HX HY Bool)
  (T :
    Frm.Ad.GP Pt (Frm.Sig.Pub2 Pt Y) In HX HY
      ((Pt × Frm.Act Nat In ⊕ Pt) ⊕ ((Frm.Ad.Eng.EN Pt (Frm.Lab Nat In) (X × X) X ⊕ Frm.Std.SA Pt) ⊕ Unit) ⊕ HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt (Frm.Sig.Pub2 Pt Y) In Nat (X × X) X)) ⊕
        ((Frm.Ad.Eng.ED Pt (Frm.Lab Nat In) (X × X) X ⊕ Frm.Pre.SC (Frm.Sig.Pub2 Pt Y) (Y × Y)) ⊕ List Pt) ⊕ HY)
      (Pt × In × Sg)) :
  Frm.Ad.forgeA ok true vf
      (Frm.Ad.Eng.onShares (Frm.Sig.pair S enc₂) ok pt inv xs d m (fun x => True) (0, 0) uY
        (Frm.Ad.preEarly (S.two enc₂) (fun W r => Sum.inr (W, r)) n) Frm.Ad.preVal)
      T ≤
    Frm.Pre.preEuf (S.two enc₂) vf uY
      (Frm.Pre.toPre
        ((Frm.Pre.simPre (Frm.Sig.pair S enc₂) (Frm.Ad.pol ok []) (fun W r => Sum.inr (W, r)) n
              (Frm.Sig.simOne id)).absorb
          (Frm.Ad.Eng.reduce (Frm.Sig.pair S enc₂) ok pt inv xs bs co d m (fun x => True) (0, 0) (Frm.Std.SA Pt)
            (Frm.Pre.SC (Frm.Sig.Pub2 Pt Y) (Y × Y)) T)))
-/
#guard_msgs in #check Frm.Ad.Eng.pair_plain
/-- info: 'Frm.Ad.Eng.pair_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.pair_plain

-- In oil-space signing (UOV, MAYO-style), a trusted dealer prepares each slot's salt, oil columns and corrected vinegar vector
-- and deals degree-d Shamir shares. Parties open the salt, then a public linear combination, with up to d adaptive corruptions
-- and at least 2d+1 distinct openers. Forgery is at most the signer's EUF-CMA advantage.
/--
info: Frm.Ad.Eng.oil_plain {K Key Pk Sa Vn U V J Pt In : Type} [Lean.Grind.Field K] [DecidableEq K] [Frm.Mod K U]
  [Frm.Mod K V] [Arith.FinT Vn] [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key] {pt inv : Pt → K}
  {S : Frm.Oil K Key Pk Sa Vn U V J} (hS : S.Ok) {col : Key → V → J → U} (hI : S.Inv col)
  {xs bs : List (Frm.Key.MX Sa (J → V) V Key)} (h : Frm.Ad.Eng.Setup K pt inv xs bs) (d m n : Nat)
  {co : List (Sa × V → K)} (hc : Frm.Ad.Eng.Coords K co fun x => True) (ok : List Pt → Prop) {uY : List (J → K)}
  (hY : uY ≠ [])
  (A :
    Frm.Ad.GP Pt (Pk ⊕ List Pt) In (In × Sa) (J → K)
      ((Pt × Frm.Act Nat In ⊕ Pt) ⊕
        ((Frm.Ad.Eng.EN Pt (Frm.Lab Nat In) (Frm.Key.MX Sa (J → V) V Key) (Sa × V) ⊕ Frm.Std.SA Pt) ⊕ Unit) ⊕ In × Sa)
      ((Unit ⊕ Option (Frm.Late.Phs Pt (Pk ⊕ List Pt) In Nat (Frm.Key.MX Sa (J → V) V Key) (Sa × V))) ⊕
        ((Frm.Ad.Eng.ED Pt (Frm.Lab Nat In) (Frm.Key.MX Sa (J → V) V Key) (Sa × V) ⊕ (Pk ⊕ List Pt) ⊕ Bool) ⊕ List Pt) ⊕
          (J → K))
      (Pt × In × Sa × V)) :
  Frm.Ad.forgeA ok true S.vf
      (Frm.Ad.Eng.onShares ((S.mayo col).prog K) ok pt inv xs d m (fun x => True) Zero.zero uY
        (Frm.Ad.stdEarly (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr n) Frm.Ad.stdVal)
      A ≤
    Frm.cma (S.alg Pt In) S.vf uY
      (Frm.Ev.toCma
        ((Frm.Std.simStd ((S.mayo col).prog K) (Frm.Ad.pol ok []) Sum.inr some n (Frm.Key.Mayo.sim K)).absorb
          (Frm.Ad.Eng.reduce ((S.mayo col).prog K) ok pt inv xs bs co d m (fun x => True) Zero.zero (Frm.Std.SA Pt)
            ((Pk ⊕ List Pt) ⊕ Bool) A)))
-/
#guard_msgs in #check Frm.Ad.Eng.oil_plain
/-- info: 'Frm.Ad.Eng.oil_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Eng.oil_plain

-- Take two-round Schnorr-type signing on one-time slots over a standard source of n nonces, on an MPC layer with degree-g
-- Shamir shares at distinct nonzero points, pairwise pads and MACs, signing sets of more than g distinct members, at most d
-- deliveries and up to f ≤ g adaptive corruptions. Forgery on a never-accepted input is at most an explicit reduction's EUF-CMA
-- advantage plus d/|K|.
/--
info: Frm.Ad.Pad.schnorr_shares {K Pt X Y In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y] [Arith.FinT K]
  [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT Y] {pt : Pt → K} (S : Frm.Sig.Sigma K X Y In HX HY)
  (nz : ∀ (i : Pt), pt i ≠ 0) (inj : ∀ (i j : Pt), pt i = pt j → i = j) {f g : Nat} (hf : f ≤ g) (d n : Nat)
  (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ [])
  (T :
    Frm.Ad.GP Pt (Frm.Sig.Pub Pt Y) In HX HY
      ((Pt × Frm.Act Nat In ⊕ Pt) ⊕
        ((Frm.Ad.Pad.EA Pt (Frm.Ad.Pad.Rq (Frm.Lab Nat In) (Frm.Ad.Pad.wideBox K (n + 1) g)) ⊕
              Frm.Ad.Pad.MA Pt (Frm.Lab Nat In) X (Y × X) (Frm.Std.SA Pt)) ⊕
            Unit) ⊕
          HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt (Frm.Sig.Pub Pt Y) In Nat X (Y × X))) ⊕
        ((Frm.Ad.Pad.EC Pt (Frm.Ad.Pad.Rq (Frm.Lab Nat In) (Frm.Ad.Pad.wideBox K (n + 1) g))
                (Fin (n + 1) → Option Pt → X) (Option Pt → Y × X) ⊕
              Frm.Ad.Pad.MC (n + 1) K Pt (Frm.Lab Nat In) X (Y × X) (Frm.Sig.Pub Pt Y ⊕ Bool)) ⊕
            List Pt) ⊕
          HY)
      (Pt × In × Y × X)) :
  let B := Frm.Ad.Pad.wideBox K (n + 1) g;
  have h := ⋯;
  have hS := ⋯;
  Frm.Ad.forgeA ok true S.vf (Frm.Ad.W.schemeA (Frm.Sig.late S) ok uY (Frm.Ad.Pad.shares (Frm.Lab Nat In) h hS f d)) T ≤
    Frm.cma S.alg S.vf uY
        (Frm.Ev.toCma
          ((Frm.Std.simStd (Frm.Sig.late S) (Frm.Ad.pol ok []) Frm.Sig.mkSlot some n Frm.Sig.simLate).absorb
            (Frm.Ad.toStill (Frm.Sig.late S) ok (fun x => x.length ≤ f)
              (((((Frm.Ad.Pad.sharesSim (Frm.Lab Nat In) (Frm.Std.SA Pt) (Frm.Sig.Pub Pt Y ⊕ Bool) h d).left HX
                            HY).right
                        (Pt × Frm.Act Nat In ⊕ Pt)
                        (Unit ⊕ Option (Frm.Late.Phs Pt (Frm.Sig.Pub Pt Y) In Nat X (Y × X)))).comp
                    (Frm.Ad.W.simA (Frm.Sig.late S) ok B (Frm.Std.SA Pt) (Frm.Sig.Pub Pt Y ⊕ Bool))).absorb
                T)))) +
      ↑d * (↑(Arith.card K))⁻¹
-/
#guard_msgs in #check Frm.Ad.Pad.schnorr_shares
/-- info: 'Frm.Ad.Pad.schnorr_shares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.schnorr_shares

-- For the standard source with n records besides the key, the variant drawing all n record values from D(x) at the start is at
-- most as likely as the standard source, which draws each value when its set is named, to produce any event for any
-- distinguisher. The error is 0, no simulator is used, and every D qualifies, even below total probability 1.
/--
info: Frm.Ad.stdEarly_le {Pt Pb X : Type} (gen : Skel.Dist X) (pub : X → Pb) (D : X → Skel.Dist X) (mk : List Pt → Pb)
  (n : Nat) : Comp.Le 0 (Frm.Ad.stdEarly gen pub D mk n) (Frm.Std.stdSrc gen pub D mk n)
-/
#guard_msgs in #check Frm.Ad.stdEarly_le
/-- info: 'Frm.Ad.stdEarly_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.stdEarly_le

-- For any distinguisher and event, the standard source with n records is at most as likely to produce the event as the variant
-- drawing all n record values at the start, plus the probability that one of these n draws stops, which is the mean over keys
-- of 1 − (total probability of D(k))^n. No simulator is used. The error is 0 if D(k) has total probability 1 on generated keys.
/--
info: Frm.Ad.std_le_early {Pt Pb X : Type} (gen : Skel.Dist X) (pub : X → Pb) (D : X → Skel.Dist X) (mk : List Pt → Pb)
  (n : Nat) :
  Comp.Le (gen.E fun k => 1 - (D k).mass ^ n) (Frm.Std.stdSrc gen pub D mk n) (Frm.Ad.stdEarly gen pub D mk n)
-/
#guard_msgs in #check Frm.Ad.std_le_early
/-- info: 'Frm.Ad.std_le_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.std_le_early

-- For the source with presignatures and n records, the variant drawing every (pp, st) ← Pre(leaf_j(x)) at the start and showing
-- pp when the record's set is named is at most as likely to produce any event as the source drawing (pp, st) at that naming.
-- The error is 0, with no simulator; this direction alone holds, without any mass condition.
/--
info: Frm.Ad.preEarly_le {Pt Pb Pp In X Out HX HY : Type} (F : Frm.Pre.Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb)
  (n : Nat) : Comp.Le 0 (Frm.Ad.preEarly F mk n) (Frm.Pre.preSrc F mk n)
-/
#guard_msgs in #check Frm.Ad.preEarly_le
/-- info: 'Frm.Ad.preEarly_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.preEarly_le

-- If Pre has total probability 1 on generated keys, the standard source with n records, which draws record j < n when the
-- adversary first names it, realizes with error 0 and no simulator the source drawing all n records with the key at the start.
-- The bound is one-sided.
/--
info: Frm.Ad.pre_le_early {Pt Pb Pp In X Out HX HY : Type} {F : Frm.Pre.Two X Pb Pp In Out HX HY} (mk : List Pt → Pp → Pb)
  (n : Nat) (hp : ∀ (k : X) (g : Nat), F.gen.Supp k → (F.pre (F.leaf g k)).mass = 1) :
  Comp.Le 0 (Frm.Pre.preSrc F mk n) (Frm.Ad.preEarly F mk n)
-/
#guard_msgs in #check Frm.Ad.pre_le_early
/-- info: 'Frm.Ad.pre_le_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.pre_le_early

-- BLS with key x·g₂ in G₂, signatures in G₁ and check E(σ,g₂)=E(enc(pk,m),pk) runs as a one-map program on degree-g Shamir
-- shares at distinct nonzero points with pairwise pads. An adversary adaptively corrupting at most f ≤ g parties forges on an
-- input never accepted with probability at most an explicit reduction's EUF-CMA advantage.
/--
info: Frm.Ad.Pad.bls₂_shares {K Pt G₁ G₂ Gt In HX Nm : Type} [Lean.Grind.Field K] [Frm.Mod K G₁] [Frm.Mod K G₂] [Frm.Mod K Gt]
  [Arith.FinT K] [Arith.FinT Pt] [Arith.FinT G₁] {pt : Pt → K} (E : Frm.Pairing K G₁ G₂ Gt) (gen : Skel.Dist K)
  (g₂ : G₂) (enc : G₂ → In → HX) (nz : ∀ (i : Pt), pt i ≠ 0) (inj : ∀ (i j : Pt), pt i = pt j → i = j) {f g : Nat}
  (hf : f ≤ g) (once : Bool) (mk : List Pt → G₂) (ok : List Pt → Prop) {uY : List G₁} (hY : uY ≠ [])
  (T :
    Frm.Ad.GP Pt G₂ In HX G₁
      ((Pt × Frm.Act (Nm × List Pt) In ⊕ Pt) ⊕
        ((Frm.Ad.Pad.EA Pt (Frm.Ad.Pad.Rq (Frm.Lab (Nm × List Pt) In) (Frm.Ad.Pad.wideBox K 1 g)) ⊕ Frm.Std.SA Pt) ⊕
            Unit) ⊕
          HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt G₂ In (Nm × List Pt) K G₁)) ⊕
        ((Frm.Ad.Pad.EC Pt (Frm.Ad.Pad.Rq (Frm.Lab (Nm × List Pt) In) (Frm.Ad.Pad.wideBox K 1 g)) (Fin 1 → Unit → K)
                (Unit → G₁) ⊕
              G₂ ⊕ Bool) ⊕
            List Pt) ⊕
          G₁)
      (Pt × In × Option G₁)) :
  have F := Frm.Ev.bls gen g₂ enc;
  have Γ := F.prg once 0;
  let B := Frm.Ad.Pad.wideBox K 1 g;
  have h := ⋯;
  Frm.Ad.forgeA ok once (Frm.Ev.blsVf₂ E g₂ enc)
      (Frm.Ad.W.schemeA Γ ok uY (Frm.Ad.Pad.plainSums (Frm.Lab (Nm × List Pt) In) h ⋯ f)) T ≤
    Frm.cma F.alg (Frm.Ev.blsVf₂ E g₂ enc) uY
      (Frm.Ev.toCma
        ((Frm.Std.simStd Γ (Frm.Ad.pol ok []) mk (fun x => none) 0 F.sim).absorb
          (Frm.Ad.toStill Γ ok (fun x => x.length ≤ f)
            (((((Frm.Ad.Pad.plainSim (Frm.Lab (Nm × List Pt) In) (Frm.Std.SA Pt) (G₂ ⊕ Bool) h).left HX G₁).right
                      (Pt × Frm.Act (Nm × List Pt) In ⊕ Pt)
                      (Unit ⊕ Option (Frm.Late.Phs Pt G₂ In (Nm × List Pt) K G₁))).comp
                  (Frm.Ad.W.simA Γ ok B (Frm.Std.SA Pt) (G₂ ⊕ Bool))).absorb
              T))))
-/
#guard_msgs in #check Frm.Ad.Pad.bls₂_shares
/-- info: 'Frm.Ad.Pad.bls₂_shares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.bls₂_shares

-- Schnorr-type signing with linear φ opens R=φ(k), then z=k+c·x, on n uniform presignatures, using degree-g Shamir shares with
-- pads, MAC-checked deliveries capped at d and tests of tags capped at e, where the |W| − 1 tags of an honest delivery count.
-- An adversary adaptively corrupting at most f ≤ g parties forges on an unaccepted input with probability at most an explicit
-- reduction's EUF-CMA advantage plus e/|T| + d/|K|.
/--
info: Frm.Ad.Pad.schnorr_tagged {K Pt X Y In HX HY T : Type} [Lean.Grind.Field K] [Frm.Mod K X] [Frm.Mod K Y] [Arith.FinT K]
  [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT Y] [Arith.FinT T] [Nonempty T] {pt : Pt → K}
  (S : Frm.Sig.Sigma K X Y In HX HY) (nz : ∀ (i : Pt), pt i ≠ 0) (inj : ∀ (i j : Pt), pt i = pt j → i = j) {f g : Nat}
  (hf : f ≤ g) (d e n : Nat) (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ [])
  (U :
    Frm.Ad.GP Pt (Frm.Sig.Pub Pt Y) In HX HY
      ((Pt × Frm.Act Nat In ⊕ Pt) ⊕
        ((Frm.Ad.Pad.EA Pt (Frm.Ad.Pad.Rq (Frm.Lab Nat In) (Frm.Ad.Pad.wideBox K (n + 1) g)) ⊕
              Frm.Ad.Pad.GA Pt (Frm.Ad.Pad.Rq (Frm.Lab Nat In) (Frm.Ad.Pad.wideBox K (n + 1) g)) T ⊕
                Frm.Ad.Pad.MA Pt (Frm.Lab Nat In) X (Y × X) (Frm.Std.SA Pt)) ⊕
            Unit) ⊕
          HX)
      ((Unit ⊕ Option (Frm.Late.Phs Pt (Frm.Sig.Pub Pt Y) In Nat X (Y × X))) ⊕
        ((Frm.Ad.Pad.EC Pt (Frm.Ad.Pad.Rq (Frm.Lab Nat In) (Frm.Ad.Pad.wideBox K (n + 1) g))
                (Fin (n + 1) → Option Pt → X) (Option Pt → Y × X) ⊕
              (Option T ⊕ Bool) ⊕ Frm.Ad.Pad.MC (n + 1) K Pt (Frm.Lab Nat In) X (Y × X) (Frm.Sig.Pub Pt Y ⊕ Bool)) ⊕
            List Pt) ⊕
          HY)
      (Pt × In × Y × X)) :
  let B := Frm.Ad.Pad.wideBox K (n + 1) g;
  have h := ⋯;
  have hS := ⋯;
  Frm.Ad.forgeA ok true S.vf (Frm.Ad.W.schemeA (Frm.Sig.late S) ok uY (Frm.Ad.Pad.tagged (Frm.Lab Nat In) T h hS f d e))
      U ≤
    Frm.cma S.alg S.vf uY
        (Frm.Ev.toCma
          ((Frm.Std.simStd (Frm.Sig.late S) (Frm.Ad.pol ok []) Frm.Sig.mkSlot some n Frm.Sig.simLate).absorb
            (Frm.Ad.toStill (Frm.Sig.late S) ok (fun x => x.length ≤ f)
              (((((Frm.Ad.Pad.taggedSim (Frm.Lab Nat In) T (Frm.Std.SA Pt) (Frm.Sig.Pub Pt Y ⊕ Bool) h d e).left HX
                            HY).right
                        (Pt × Frm.Act Nat In ⊕ Pt)
                        (Unit ⊕ Option (Frm.Late.Phs Pt (Frm.Sig.Pub Pt Y) In Nat X (Y × X)))).comp
                    (Frm.Ad.W.simA (Frm.Sig.late S) ok B (Frm.Std.SA Pt) (Frm.Sig.Pub Pt Y ⊕ Bool))).absorb
                U)))) +
      (↑e * (↑(Arith.card T))⁻¹ + ↑d * (↑(Arith.card K))⁻¹)
-/
#guard_msgs in #check Frm.Ad.Pad.schnorr_tagged
/-- info: 'Frm.Ad.Pad.schnorr_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ad.Pad.schnorr_tagged

/-! ## The test (Section 8) -/

-- The test accepts a configuration exactly when f ≤ g < T ≤ n_h ≤ N and e ≤ N, the online variant and MPC layer form one of the
-- four allowed pairings, one-time slots meet their bounds, and echo, sum and conditional forms have no resets. Output is
-- allowed only for the quorum variant with quorum size v, where v + f ≤ T.
/--
info: Frm.Arr.valid_iff (a : Frm.Arr.Arr) :
  a.valid = true ↔ a.Defined ∧ (a.output = true → ∃ v, a.form = Frm.Arr.Form.quorum v ∧ v + a.f ≤ a.T)
-/
#guard_msgs in #check Frm.Arr.valid_iff
/-- info: 'Frm.Arr.valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.valid_iff

-- If the test accepts a configuration with one-time slots, the late variant and f + 1 = T, then it has exactly m = T holders
-- and e = 0 resets.
/--
info: Frm.Arr.late_forced {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hl : a.form = Frm.Arr.Form.late)
  (hf : a.f + 1 = a.T) : a.m = a.T ∧ a.e = 0
-/
#guard_msgs in #check Frm.Arr.late_forced
/-- info: 'Frm.Arr.late_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.late_forced

/-! ## Valid configurations realize the ideal execution (Section 8) -/

-- Let a valid configuration have a fitting program, a dealer Y realizing Sh from S with error δ, and conditional data suited to
-- conditional release. If Exec under the target acceptance rule realizes a resource F with error ε, the configuration's
-- protocol realizes F with error err + ε, where err is the cap on deliveries times the MAC error for MACs, 0 for masks, and δ
-- otherwise.
/--
info: Frm.Arr.pick {K Pb In Sl X O HX HY A C A' C' A₂ C₂ : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {δ ε : Rat} (hv : a.valid = true) (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ)
  (G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad) {S : Frm.Src (Fin a.N) Pb X A C}
  {Y : Frm.Src (Fin a.N) Pb (Fin a.N → X) A' C'}
  {τ : Comp.Simu A' C' (Frm.Lss.DN (Fin a.N) X ⊕ A) (Option (Fin a.N → X) ⊕ C)}
  (hY : Comp.Realizes δ Y τ ((Frm.Lss.deal (Frm.Arr.sh a w E) (Frm.Arr.cor a w) 0).on S))
  (hG : ∀ (h : a.form = Frm.Arr.Form.gated), a.cls.masked = true → Frm.Arr.Steerable Γ (G h).kind 0 (G h).mask S)
  {F : Comp.Res (Frm.SH (Fin a.N) In HX) (Frm.SB Pb HY) A₂ C₂}
  {ρ : Comp.Simu (Frm.EA (Fin a.N) In Sl ⊕ A ⊕ HX) (Frm.EC (Fin a.N) Pb In O ⊕ C ⊕ HY) A₂ C₂}
  (hF : Comp.Realizes ε (Frm.ideal Γ (Frm.Arr.target a w) 0 uY S) ρ F) :
  Comp.Realizes (Frm.Arr.err a E δ + ε) (Frm.Arr.build a w E Γ uY S Y τ G).R
    ((Frm.Arr.build a w E Γ uY S Y τ G).σ.comp ρ) F
-/
#guard_msgs in #check Frm.Arr.pick
/-- info: 'Frm.Arr.pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.pick

-- Take a valid configuration whose standard program fits its class and is ε-simulatable from the output, on the standard source
-- with n records besides the key, with an MPC layer realizing its Sh with error δ; under conditional release each step after
-- the first is claimed or conditional. Forgery on unaccepted inputs is at most the reduction's EUF-CMA advantage plus n·ε plus
-- the cap on deliveries times the MAC error for MACs, 0 for conditional release, which runs on ideal shares and masks, or δ.
/--
info: Frm.Arr.pick_cma {K Pb In Sl X O Out HX HY A' C' : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {δ ε : Rat} (hv : a.valid = true) (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ)
  (G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad) {F : Frm.Alg X Pb In Out HX HY}
  {D : X → Skel.Dist X} {mk : List (Fin a.N) → Pb} {idx : Sl → Option Nat} {d : Nat}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (n : Nat) (hU : uY ≠ []) (hε : 0 ≤ ε)
  (hs : Frm.Std.Shape Γ idx d) (ho : Frm.Std.OutSim Γ F D mk idx d uY sim ε)
  {Y : Frm.Src (Fin a.N) Pb (Fin a.N → X) A' C'}
  {τ : Comp.Simu A' C' (Frm.Lss.DN (Fin a.N) X ⊕ Frm.Std.SA (Fin a.N)) (Option (Fin a.N → X) ⊕ Pb ⊕ Bool)}
  (hY :
    Comp.Realizes δ Y τ ((Frm.Lss.deal (Frm.Arr.sh a w E) (Frm.Arr.cor a w) 0).on (Frm.Std.stdSrc F.gen F.pub D mk n)))
  (hG : ∀ (h : a.form = Frm.Arr.Form.gated), a.cls.masked = true → ∀ (j : Nat), 2 ≤ j → (G h).kind j ≠ Frm.Sum.Kind.sum)
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH (Fin a.N) In HX ⊕ (Frm.Arr.build a w E Γ uY (Frm.Std.stdSrc F.gen F.pub D mk n) Y τ G).A')
      (Frm.SB Pb HY ⊕ (Frm.Arr.build a w E Γ uY (Frm.Std.stdSrc F.gen F.pub D mk n) Y τ G).C') (Fin a.N × In × Out)) :
  Frm.forge (Frm.Arr.target a w) Γ.once vf (Frm.Arr.build a w E Γ uY (Frm.Std.stdSrc F.gen F.pub D mk n) Y τ G).R T ≤
    Frm.cma F vf uY
        (Frm.Ev.toCma
          (((Frm.Arr.build a w E Γ uY (Frm.Std.stdSrc F.gen F.pub D mk n) Y τ G).σ.comp
                (Frm.Std.simStd Γ (Frm.Arr.target a w) mk idx n sim)).absorb
            T)) +
      (Frm.Arr.err a E δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Arr.pick_cma
/-- info: 'Frm.Arr.pick_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.pick_cma

-- Let a valid configuration have a fitting program, a dealer Y realizing Sh from S with error δ, and conditional data suited to
-- conditional release. With at most f statically corrupt parties, its protocol realizes Exec under the target acceptance rule,
-- with error q·ε(λ) for MACs on runs of at most q deliveries, 0 for masks, and δ otherwise.
/--
info: Frm.Arr.arrangement {K Pb In Sl X O HX HY A C A' C' : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {S : Frm.Src (Fin a.N) Pb X A C} {Y : Frm.Src (Fin a.N) Pb (Fin a.N → X) A' C'}
  {τ : Comp.Simu A' C' (Frm.Lss.DN (Fin a.N) X ⊕ A) (Option (Fin a.N → X) ⊕ C)} {δ : Rat} (hv : a.valid = true)
  (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ)
  (hY : Comp.Realizes δ Y τ ((Frm.Lss.deal (Frm.Arr.sh a w E) (Frm.Arr.cor a w) 0).on S))
  (G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad)
  (hG : ∀ (h : a.form = Frm.Arr.Form.gated), a.cls.masked = true → Frm.Arr.Steerable Γ (G h).kind 0 (G h).mask S) :
  (Frm.Arr.build a w E Γ uY S Y τ G).Ok (Frm.Arr.err a E δ) (Frm.ideal Γ (Frm.Arr.target a w) 0 uY S)
-/
#guard_msgs in #check Frm.Arr.arrangement
/-- info: 'Frm.Arr.arrangement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.arrangement

-- Let a configuration satisfy Secure, meaning f ≤ g plus the variant's required layer and degree bounds, with a fitting
-- program, a dealer Y realizing Sh from S with error δ, and conditional data suited to conditional release. With at most f
-- static corruptions its protocol realizes Exec under the target acceptance rule, with error q·ε(λ) for MACs, 0 for masks, and
-- δ otherwise.
/--
info: Frm.Arr.arrangement_of_secure {K Pb In Sl X O HX HY A C A' C' : Type} [Lean.Grind.CommRing K] [Frm.Mod K X]
  [Frm.Mod K O] {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O}
  {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY} {S : Frm.Src (Fin a.N) Pb X A C}
  {Y : Frm.Src (Fin a.N) Pb (Fin a.N → X) A' C'}
  {τ : Comp.Simu A' C' (Frm.Lss.DN (Fin a.N) X ⊕ A) (Option (Fin a.N → X) ⊕ C)} {δ : Rat} (hs : a.Secure)
  (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ)
  (hY : Comp.Realizes δ Y τ ((Frm.Lss.deal (Frm.Arr.sh a w E) (Frm.Arr.cor a w) 0).on S))
  (G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad)
  (hG : ∀ (h : a.form = Frm.Arr.Form.gated), a.cls.masked = true → Frm.Arr.Steerable Γ (G h).kind 0 (G h).mask S) :
  (Frm.Arr.build a w E Γ uY S Y τ G).Ok (Frm.Arr.err a E δ) (Frm.ideal Γ (Frm.Arr.target a w) 0 uY S)
-/
#guard_msgs in #check Frm.Arr.arrangement_of_secure
/-- info: 'Frm.Arr.arrangement_of_secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.arrangement_of_secure

-- For any valid configuration and program with linear maps, the protocol over a Shamir dealer drawing uniform coefficients in a
-- finite module at each record's creation, over a dealable source, realizes the ideal execution with error 0. With MACs and
-- independent keys, the error is n·ε(λ), only for adversaries making at most n deliveries; conditional configurations need
-- masks suited to conditional release.
/--
info: Frm.Dl.arrangement_dealt {K Pb In Sl X O HX HY A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} (w : Frm.Arr.World a) (E : Frm.Arr.Env a K X O) (S : Frm.Src (Fin a.N) Pb X A C)
  (Z : Frm.Dl.Born S.init S.hon S.adv) {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY} {u : List X}
  (hv : a.valid = true) (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u)
  (hV : ∀ (lam n : Nat), a.eng = Frm.Arr.Eng.macs lam n → Frm.Mac.Indep (E.keys lam) lam)
  (G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad)
  (hG : ∀ (h : a.form = Frm.Arr.Form.gated), a.cls.masked = true → Frm.Arr.Steerable Γ (G h).kind 0 (G h).mask S)
  {uM : (h : a.form = Frm.Arr.Form.gated) → List (X × (G h).M)}
  (hM : ∀ (h : a.form = Frm.Arr.Form.gated), (uM h).Nodup ∧ ∀ (x : X × (G h).M), x ∈ uM h) :
  (Frm.Dl.onDealer w E S Z Γ uY u G uM).Ok (Frm.Arr.err a E 0) (Frm.ideal Γ (Frm.Arr.target a w) 0 uY S)
-/
#guard_msgs in #check Frm.Dl.arrangement_dealt
/-- info: 'Frm.Dl.arrangement_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.arrangement_dealt

-- In a valid configuration with conditional release, take a fitting program and conditional data suited to conditional release.
-- If a source Y′ realizes, with error δ, the resource Sh of values and masks over the source S, then the protocol with
-- conditional sums over Y′ realizes Exec(Γ, S) with error δ. Allowed sets contain at least T distinct parties.
/--
info: Frm.Arr.gated_on {K Pb In Sl X O HX HY A C A' C' : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {S : Frm.Src (Fin a.N) Pb X A C} {δ : Rat} (hv : a.valid = true) (hg : a.form = Frm.Arr.Form.gated)
  (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) (G : Frm.Arr.Gate a K In Sl X O E.pad)
  (hG : Frm.Arr.Steerable Γ G.kind 0 G.mask S) {Y' : Frm.Src (Fin a.N) Pb (Fin a.N → X × G.M) A' C'}
  {τ' : Comp.Simu A' C' (Frm.Lss.DN (Fin a.N) (X × G.M) ⊕ A) (Option (Fin a.N → X × G.M) ⊕ C)}
  (hY : Comp.Realizes δ Y' τ' (Frm.Arr.shMasks a w E S G)) :
  (Frm.Arr.gatedOn a w E Γ uY G Y' τ').Ok δ (Frm.ideal Γ (Frm.Arr.target a w) 0 uY S)
-/
#guard_msgs in #check Frm.Arr.gated_on
/-- info: 'Frm.Arr.gated_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.gated_on

-- In a valid configuration, a fitting one-time program of depth d, slot j reading the key and presignature j, is ε-simulatable
-- from the output. On the standard source with n presignatures, whose Sh is realized with error δ, forgery on an unaccepted
-- input is at most the reduction's presignature-game advantage plus n·ε plus err: the cap on deliveries times the MAC error for
-- MACs, 0 for conditional release, else δ. Conditional release runs on ideal shares and masks, and each step after the first is
-- claimed or conditional.
/--
info: Frm.Arr.pick_pre {K Pb Pp In X O Out Sg HX HY A' C' : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Nat X O HX HY}
  {uY : List HY} {δ ε : Rat} (hv : a.valid = true) (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ)
  (G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Nat X O E.pad) {F : Frm.Pre.Two X Pb Pp In Out HX HY}
  {mk : List (Fin a.N) → Pp → Pb} {d : Nat} {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} (n : Nat)
  (hU : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Pre.Shape Γ d) (ho : Frm.Pre.FinSim Γ F mk d uY sim ε)
  {Y : Frm.Src (Fin a.N) Pb (Fin a.N → X) A' C'}
  {τ : Comp.Simu A' C' (Frm.Lss.DN (Fin a.N) X ⊕ Frm.Std.SA (Fin a.N)) (Option (Fin a.N → X) ⊕ Frm.Pre.SC Pb Pp)}
  (hY : Comp.Realizes δ Y τ ((Frm.Lss.deal (Frm.Arr.sh a w E) (Frm.Arr.cor a w) 0).on (Frm.Pre.preSrc F mk n)))
  (hG : ∀ (h : a.form = Frm.Arr.Form.gated), a.cls.masked = true → ∀ (j : Nat), 2 ≤ j → (G h).kind j ≠ Frm.Sum.Kind.sum)
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH (Fin a.N) In HX ⊕ (Frm.Arr.build a w E Γ uY (Frm.Pre.preSrc F mk n) Y τ G).A')
      (Frm.SB Pb HY ⊕ (Frm.Arr.build a w E Γ uY (Frm.Pre.preSrc F mk n) Y τ G).C') (Fin a.N × In × Sg)) :
  let p := Frm.Arr.build a w E Γ uY (Frm.Pre.preSrc F mk n) Y τ G;
  Frm.forge (Frm.Arr.target a w) true vf p.R T ≤
    Frm.Pre.preEuf F vf uY (Frm.Pre.toPre ((p.σ.comp (Frm.Pre.simPre Γ (Frm.Arr.target a w) mk n sim)).absorb T)) +
      (Frm.Arr.err a E δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Arr.pick_pre
/-- info: 'Frm.Arr.pick_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.pick_pre

-- In a valid configuration with conditional release, take a fitting program of standard shape, ε-simulatable from the output,
-- each of whose steps after the first is claimed or conditional. If Y′ realizes with error δ the resource Sh of values and masks
-- over the standard source with n records, forgery on an unaccepted input is at most the EUF-CMA advantage of an explicit
-- reduction plus δ + n·ε.
/--
info: Frm.Arr.gated_cma {K Pb In Sl X O Out HX HY A' C' : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {δ ε : Rat} (hv : a.valid = true) (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ)
  (hg : a.form = Frm.Arr.Form.gated) (G : Frm.Arr.Gate a K In Sl X O E.pad)
  (hG : ∀ (j : Nat), 2 ≤ j → G.kind j ≠ Frm.Sum.Kind.sum) {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X}
  {mk : List (Fin a.N) → Pb} {idx : Sl → Option Nat} {d : Nat}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (n : Nat) (hU : uY ≠ []) (hε : 0 ≤ ε)
  (hs : Frm.Std.Shape Γ idx d) (ho : Frm.Std.OutSim Γ F D mk idx d uY sim ε)
  {Y' : Frm.Src (Fin a.N) Pb (Fin a.N → X × G.M) A' C'}
  {τ' :
    Comp.Simu A' C' (Frm.Lss.DN (Fin a.N) (X × G.M) ⊕ Frm.Std.SA (Fin a.N)) (Option (Fin a.N → X × G.M) ⊕ Pb ⊕ Bool)}
  (hY : Comp.Realizes δ Y' τ' (Frm.Arr.shMasks a w E (Frm.Std.stdSrc F.gen F.pub D mk n) G))
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH (Fin a.N) In HX ⊕ (Frm.Arr.gatedOn a w E Γ uY G Y' τ').A')
      (Frm.SB Pb HY ⊕ (Frm.Arr.gatedOn a w E Γ uY G Y' τ').C') (Fin a.N × In × Out)) :
  let p := Frm.Arr.gatedOn a w E Γ uY G Y' τ';
  Frm.forge (Frm.Arr.target a w) Γ.once vf p.R T ≤
    Frm.cma F vf uY (Frm.Ev.toCma ((p.σ.comp (Frm.Std.simStd Γ (Frm.Arr.target a w) mk idx n sim)).absorb T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Arr.gated_cma
/-- info: 'Frm.Arr.gated_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.gated_cma

-- The same for a program of presignature shape on the source with n presignatures: forgery on an unaccepted input is at most
-- the presignature-game advantage of an explicit reduction plus δ + n·ε.
/--
info: Frm.Arr.gated_pre {K Pb Pp In X O Out Sg HX HY A' C' : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Nat X O HX HY}
  {uY : List HY} {δ ε : Rat} (hv : a.valid = true) (hg : a.form = Frm.Arr.Form.gated)
  (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) (G : Frm.Arr.Gate a K In Nat X O E.pad)
  (hG : ∀ (j : Nat), 2 ≤ j → G.kind j ≠ Frm.Sum.Kind.sum) {F : Frm.Pre.Two X Pb Pp In Out HX HY}
  {mk : List (Fin a.N) → Pp → Pb} {d : Nat} {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} (n : Nat)
  (hU : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Pre.Shape Γ d) (ho : Frm.Pre.FinSim Γ F mk d uY sim ε)
  {Y' : Frm.Src (Fin a.N) Pb (Fin a.N → X × G.M) A' C'}
  {τ' :
    Comp.Simu A' C' (Frm.Lss.DN (Fin a.N) (X × G.M) ⊕ Frm.Std.SA (Fin a.N))
      (Option (Fin a.N → X × G.M) ⊕ Frm.Pre.SC Pb Pp)}
  (hY : Comp.Realizes δ Y' τ' (Frm.Arr.shMasks a w E (Frm.Pre.preSrc F mk n) G))
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog (Frm.SH (Fin a.N) In HX ⊕ (Frm.Arr.gatedOn a w E Γ uY G Y' τ').A')
      (Frm.SB Pb HY ⊕ (Frm.Arr.gatedOn a w E Γ uY G Y' τ').C') (Fin a.N × In × Sg)) :
  let p := Frm.Arr.gatedOn a w E Γ uY G Y' τ';
  Frm.forge (Frm.Arr.target a w) true vf p.R T ≤
    Frm.Pre.preEuf F vf uY (Frm.Pre.toPre ((p.σ.comp (Frm.Pre.simPre Γ (Frm.Arr.target a w) mk n sim)).absorb T)) +
      (δ + ↑n * ε)
-/
#guard_msgs in #check Frm.Arr.gated_pre
/-- info: 'Frm.Arr.gated_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.gated_pre

-- Take a valid configuration and a fitting program of standard shape, ε-simulatable from the output, on the standard source
-- with n records shared by the ideal dealer with uniform coins. Forgery on an unaccepted input is at most the EUF-CMA advantage
-- of an explicit reduction plus n·ε. MACs with independent keys add the cap on deliveries times the MAC error. Under
-- conditional release each step after the first is claimed or conditional; masked steps are in Dl.masked_dealt.
/--
info: Frm.Dl.dealt_cma {K Pb In Sl X O Out HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {a : Frm.Arr.Arr}
  (w : Frm.Arr.World a) (E : Frm.Arr.Env a K X O) {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY} {ε : Rat}
  (hv : a.valid = true) (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) {F : Frm.Alg X Pb In Out HX HY} {D : X → Skel.Dist X}
  {mk : List (Fin a.N) → Pb} {idx : Sl → Option Nat} {d : Nat}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (n : Nat) (hU : uY ≠ []) (hε : 0 ≤ ε)
  (hs : Frm.Std.Shape Γ idx d) (ho : Frm.Std.OutSim Γ F D mk idx d uY sim ε) {u : List X} (hn : u.Nodup)
  (hm : ∀ (x : X), x ∈ u) (hV : ∀ (lam n : Nat), a.eng = Frm.Arr.Eng.macs lam n → Frm.Mac.Indep (E.keys lam) lam)
  (G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad)
  (hG : ∀ (h : a.form = Frm.Arr.Form.gated), a.cls.masked = true → ∀ (j : Nat), 2 ≤ j → (G h).kind j ≠ Frm.Sum.Kind.sum)
  {uM : (h : a.form = Frm.Arr.Form.gated) → List (X × (G h).M)}
  (hM : ∀ (h : a.form = Frm.Arr.Form.gated), (uM h).Nodup ∧ ∀ (x : X × (G h).M), x ∈ uM h)
  (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog
      (Frm.SH (Fin a.N) In HX ⊕
        (Frm.Dl.onDealer w E (Frm.Std.stdSrc F.gen F.pub D mk n) (Frm.Dl.stdBorn F.gen F.pub D mk n) Γ uY u G uM).A')
      (Frm.SB Pb HY ⊕
        (Frm.Dl.onDealer w E (Frm.Std.stdSrc F.gen F.pub D mk n) (Frm.Dl.stdBorn F.gen F.pub D mk n) Γ uY u G uM).C')
      (Fin a.N × In × Out)) :
  let p := Frm.Dl.onDealer w E (Frm.Std.stdSrc F.gen F.pub D mk n) (Frm.Dl.stdBorn F.gen F.pub D mk n) Γ uY u G uM;
  Frm.forge (Frm.Arr.target a w) Γ.once vf p.R T ≤
    Frm.cma F vf uY (Frm.Ev.toCma ((p.σ.comp (Frm.Std.simStd Γ (Frm.Arr.target a w) mk idx n sim)).absorb T)) +
      (Frm.Arr.err a E 0 + ↑n * ε)
-/
#guard_msgs in #check Frm.Dl.dealt_cma
/-- info: 'Frm.Dl.dealt_cma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.dealt_cma

-- Given a valid configuration, the ordinary dealer of n presignatures, a fitting linear program of presignature shape and depth
-- d, ε-simulatable from output, and independent MAC keys, forgery on an unaccepted input is at most the reduction's
-- presignature-game advantage plus nε. MACs add the delivery cap times MAC error; quorum acceptance counts sub-quorums. Under
-- conditional release each step after the first is claimed or conditional; masked steps are in Dl.masked_pre_dealt.
/--
info: Frm.Arr.dealt_pre {K Pb Pp In X O Out Sg HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} (w : Frm.Arr.World a) (E : Frm.Arr.Env a K X O) {Γ : Frm.Prg (Fin a.N) Pb In Nat X O HX HY}
  {uY : List HY} {ε : Rat} (hv : a.valid = true) (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ)
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List (Fin a.N) → Pp → Pb} {d : Nat}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} (n : Nat) (hU : uY ≠ []) (hε : 0 ≤ ε)
  (hs : Frm.Pre.Shape Γ d) (ho : Frm.Pre.FinSim Γ F mk d uY sim ε) {u : List X} (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u)
  (hV : ∀ (lam n : Nat), a.eng = Frm.Arr.Eng.macs lam n → Frm.Mac.Indep (E.keys lam) lam)
  (G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Nat X O E.pad)
  (hG : ∀ (h : a.form = Frm.Arr.Form.gated), a.cls.masked = true → ∀ (j : Nat), 2 ≤ j → (G h).kind j ≠ Frm.Sum.Kind.sum)
  {uM : (h : a.form = Frm.Arr.Form.gated) → List (X × (G h).M)}
  (hM : ∀ (h : a.form = Frm.Arr.Form.gated), (uM h).Nodup ∧ ∀ (x : X × (G h).M), x ∈ uM h)
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog
      (Frm.SH (Fin a.N) In HX ⊕ (Frm.Dl.onDealer w E (Frm.Pre.preSrc F mk n) (Frm.Dl.preBorn F mk n) Γ uY u G uM).A')
      (Frm.SB Pb HY ⊕ (Frm.Dl.onDealer w E (Frm.Pre.preSrc F mk n) (Frm.Dl.preBorn F mk n) Γ uY u G uM).C')
      (Fin a.N × In × Sg)) :
  let p := Frm.Dl.onDealer w E (Frm.Pre.preSrc F mk n) (Frm.Dl.preBorn F mk n) Γ uY u G uM;
  Frm.forge (Frm.Arr.target a w) true vf p.R T ≤
    Frm.Pre.preEuf F vf uY (Frm.Pre.toPre ((p.σ.comp (Frm.Pre.simPre Γ (Frm.Arr.target a w) mk n sim)).absorb T)) +
      (Frm.Arr.err a E 0 + ↑n * ε)
-/
#guard_msgs in #check Frm.Arr.dealt_pre
/-- info: 'Frm.Arr.dealt_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.dealt_pre

-- Take a valid configuration with conditional release and masked steps, and a program of standard shape ε-simulatable from the
-- output of the scheme whose key carries a mask from μ. On the standard source with n records, each beside a mask from μ, on
-- the ideal dealer, forgery on an unaccepted input is at most the scheme's EUF-CMA advantage of an explicit reduction plus nε.
/--
info: Frm.Dl.masked_dealt {K Pb In Sl X₀ M O Out HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K O] {a : Frm.Arr.Arr}
  (w : Frm.Arr.World a) {uY : List HY} {ε : Rat} (hv : a.valid = true) [Frm.Mod K (X₀ × M)]
  (hg : a.form = Frm.Arr.Form.gated) (E : Frm.Arr.Env a K (X₀ × M) O) {Γ : Frm.Prg (Fin a.N) Pb In Sl (X₀ × M) O HX HY}
  (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) {F : Frm.Alg X₀ Pb In Out HX HY} {D : X₀ → Skel.Dist X₀}
  {mk : List (Fin a.N) → Pb} {idx : Sl → Option Nat} {d : Nat}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} {μ : Skel.Dist M} (hμ : μ.mass = 1) (m0 : M) (n : Nat)
  (hU : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Std.Shape Γ idx d)
  (ho : Frm.Std.OutSim Γ (Frm.Sum.padAlg F μ) (fun k => Frm.Sum.both (D k.fst) μ) mk idx d uY sim ε)
  (G : Frm.Arr.Gate a K In Sl (X₀ × M) O E.pad)
  (hG : Frm.Sum.Masked Γ G.kind (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside 0 G.mask) {u : List ((X₀ × M) × G.M)}
  (hn : u.Nodup) (hm : ∀ (x : (X₀ × M) × G.M), x ∈ u) (vf : Pb → In → Out → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog
      (Frm.SH (Fin a.N) In HX ⊕
        (Frm.Arr.gatedOn a w E Γ uY G
            (Frm.Dl.maskDealer w E
              (Frm.Sum.withMask (Frm.Std.stdSrc F.gen F.pub D mk n) (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn (Frm.Std.stdSrc F.gen F.pub D mk n) (Frm.Dl.stdBorn F.gen F.pub D mk n)
                (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside)
              G u)
            (Frm.Dl.maskSim w E
              (Frm.Sum.withMask (Frm.Std.stdSrc F.gen F.pub D mk n) (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn (Frm.Std.stdSrc F.gen F.pub D mk n) (Frm.Dl.stdBorn F.gen F.pub D mk n)
                (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside)
              G u)).A')
      (Frm.SB Pb HY ⊕
        (Frm.Arr.gatedOn a w E Γ uY G
            (Frm.Dl.maskDealer w E
              (Frm.Sum.withMask (Frm.Std.stdSrc F.gen F.pub D mk n) (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn (Frm.Std.stdSrc F.gen F.pub D mk n) (Frm.Dl.stdBorn F.gen F.pub D mk n)
                (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside)
              G u)
            (Frm.Dl.maskSim w E
              (Frm.Sum.withMask (Frm.Std.stdSrc F.gen F.pub D mk n) (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn (Frm.Std.stdSrc F.gen F.pub D mk n) (Frm.Dl.stdBorn F.gen F.pub D mk n)
                (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside)
              G u)).C')
      (Fin a.N × In × Out)) :
  let S := Frm.Sum.withMask (Frm.Std.stdSrc F.gen F.pub D mk n) (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside;
  let Z :=
    Frm.Dl.maskBorn (Frm.Std.stdSrc F.gen F.pub D mk n) (Frm.Dl.stdBorn F.gen F.pub D mk n) (Frm.Sum.each μ m0 (n + 1))
      Frm.Sum.beside;
  let p := Frm.Arr.gatedOn a w E Γ uY G (Frm.Dl.maskDealer w E S Z G u) (Frm.Dl.maskSim w E S Z G u);
  Frm.forge (Frm.Arr.target a w) Γ.once vf p.R T ≤
    Frm.cma F vf uY (Frm.Ev.toCma ((p.σ.comp (Frm.Std.simStd Γ (Frm.Arr.target a w) mk idx n sim)).absorb T)) +
      (0 + ↑n * ε)
-/
#guard_msgs in #check Frm.Dl.masked_dealt
/-- info: 'Frm.Dl.masked_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.masked_dealt

-- Take a valid configuration, a fitting program and any dealable source. If the ideal execution realizes F with error ε, the
-- protocol on the ideal dealer over this source realizes F with error ε, plus the cap on deliveries times the MAC error for MAC
-- layers with independent keys; masked conditional release must be suited to conditional release.
/--
info: Frm.Dl.dealt_then {K Pb In Sl X O HX HY A C A₂ C₂ : Type} [Lean.Grind.CommRing K] [Frm.Mod K O] {a : Frm.Arr.Arr}
  (w : Frm.Arr.World a) {uY : List HY} {ε : Rat} (hv : a.valid = true) [Frm.Mod K X] (E : Frm.Arr.Env a K X O)
  {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY} (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) (S : Frm.Src (Fin a.N) Pb X A C)
  (Z : Frm.Dl.Born S.init S.hon S.adv) {u : List X} (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u)
  (hV : ∀ (lam n : Nat), a.eng = Frm.Arr.Eng.macs lam n → Frm.Mac.Indep (E.keys lam) lam)
  (G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad)
  (hG : ∀ (h : a.form = Frm.Arr.Form.gated), a.cls.masked = true → Frm.Arr.Steerable Γ (G h).kind 0 (G h).mask S)
  {uM : (h : a.form = Frm.Arr.Form.gated) → List (X × (G h).M)}
  (hM : ∀ (h : a.form = Frm.Arr.Form.gated), (uM h).Nodup ∧ ∀ (x : X × (G h).M), x ∈ uM h)
  {F : Comp.Res (Frm.SH (Fin a.N) In HX) (Frm.SB Pb HY) A₂ C₂}
  {ρ : Comp.Simu (Frm.EA (Fin a.N) In Sl ⊕ A ⊕ HX) (Frm.EC (Fin a.N) Pb In O ⊕ C ⊕ HY) A₂ C₂}
  (hF : Comp.Realizes ε (Frm.ideal Γ (Frm.Arr.target a w) 0 uY S) ρ F) :
  have p := Frm.Dl.onDealer w E S Z Γ uY u G uM;
  Comp.Realizes (Frm.Arr.err a E 0 + ε) p.R (p.σ.comp ρ) F
-/
#guard_msgs in #check Frm.Dl.dealt_then
/-- info: 'Frm.Dl.dealt_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.dealt_then

-- Take a valid configuration on the ordinary dealer, a dealable source that does not stop, linear program maps, independent MAC
-- keys and masked programs suited to conditional release. For distinguishers with coins of total probability 1 and at most n
-- deliveries within the cap, the real system and the ideal execution with the fixed simulator differ in Pr[output 1] by at most
-- the cap on deliveries times the MAC error with MAC openings, else 0.
/--
info: Frm.Arr.two_sided_dealt {K Pb In Sl X O HX HY A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {S : Frm.Src (Fin a.N) Pb X A C} {G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad}
  (hv : a.valid = true) (Z : Frm.Dl.Born S.init S.hon S.adv) {u : List X} (hu : ∀ (x : X), x ∈ u)
  {uM : (h : a.form = Frm.Arr.Form.gated) → List (X × (G h).M)}
  (hM : ∀ (h : a.form = Frm.Arr.Form.gated) (x : X × (G h).M), x ∈ uM h) (hE : E.Total) (hU : uY ≠ [])
  (hS : Frm.Answers S) {n : Nat} (hn : Frm.Arr.Within (Frm.Arr.cap a) n) (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ)
  (hd : u.Nodup) (hd' : ∀ (h : a.form = Frm.Arr.Form.gated), (uM h).Nodup)
  (hV : ∀ (lam n : Nat), a.eng = Frm.Arr.Eng.macs lam n → Frm.Mac.Indep (E.keys lam) lam)
  (hG : ∀ (h : a.form = Frm.Arr.Form.gated), a.cls.masked = true → Frm.Arr.Steerable Γ (G h).kind 0 (G h).mask S) :
  have p := Frm.Arr.fullDealt a w E Γ uY S Z u G uM;
  ∀ (T : Skel.Prog (Frm.SH (Fin a.N) In HX ⊕ p.A') (Frm.SB Pb HY ⊕ p.C') Bool),
    Comp.Within Frm.any Frm.any p.cost n T →
      Frm.Ev.pr p.R T ≤ Frm.Ev.pr (Frm.ideal Γ (Frm.Arr.target a w) 0 uY S) (p.σ.absorb T) + Frm.Arr.err a E 0 ∧
        Frm.Ev.pr (Frm.ideal Γ (Frm.Arr.target a w) 0 uY S) (p.σ.absorb T) ≤ Frm.Ev.pr p.R T + Frm.Arr.err a E 0
-/
#guard_msgs in #check Frm.Arr.two_sided_dealt
/-- info: 'Frm.Arr.two_sided_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.two_sided_dealt

-- In a valid configuration with conditional release, on the dealer of a standard source with n presignatures and masks drawn
-- from μ, let the masked scheme be ε-simulatable from the output, its output derived from the unmasked scheme's. Then forgery
-- on an unaccepted input is at most the unmasked scheme's presignature-game advantage of an explicit reduction plus nε.
/--
info: Frm.Dl.masked_pre_dealt {K Pb Pp In X M O Out Out' Sg HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K O]
  [Frm.Mod K (X × M)] {a : Frm.Arr.Arr} (w : Frm.Arr.World a) {uY : List HY} {ε : Rat} (hv : a.valid = true)
  (hg : a.form = Frm.Arr.Form.gated) (E : Frm.Arr.Env a K (X × M) O) {Γ : Frm.Prg (Fin a.N) Pb In Nat (X × M) O HX HY}
  (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List (Fin a.N) → Pp → Pb} {d : Nat}
  {sim : Nat → List Pb → In → Out' → Skel.Prog HX HY (List O)} {μ : Skel.Dist M} (hμ : μ.mass = 1) (m0 : M) (n : Nat)
  (hU : uY ≠ []) (hε : 0 ≤ ε) (hs : Frm.Pre.Shape Γ d) {fin : X × M → Pp → X × M → In → Skel.Prog HX HY Out'}
  {ext : Pb → Pp → In → Out → Skel.Prog HX HY Out'} (ho : Frm.Pre.FinSim Γ (Frm.Sum.padTwo F μ fin) mk d uY sim ε)
  (hx : Frm.Sum.Extends F μ fin ext uY) (G : Frm.Arr.Gate a K In Nat (X × M) O E.pad)
  (hG : Frm.Sum.Masked Γ G.kind (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside 0 G.mask) {u : List ((X × M) × G.M)}
  (hn : u.Nodup) (hm : ∀ (x : (X × M) × G.M), x ∈ u) (vf : Pb → In → Sg → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog
      (Frm.SH (Fin a.N) In HX ⊕
        (Frm.Arr.gatedOn a w E Γ uY G
            (Frm.Dl.maskDealer w E (Frm.Sum.withMask (Frm.Pre.preSrc F mk n) (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn (Frm.Pre.preSrc F mk n) (Frm.Dl.preBorn F mk n) (Frm.Sum.each μ m0 (n + 1))
                Frm.Sum.beside)
              G u)
            (Frm.Dl.maskSim w E (Frm.Sum.withMask (Frm.Pre.preSrc F mk n) (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn (Frm.Pre.preSrc F mk n) (Frm.Dl.preBorn F mk n) (Frm.Sum.each μ m0 (n + 1))
                Frm.Sum.beside)
              G u)).A')
      (Frm.SB Pb HY ⊕
        (Frm.Arr.gatedOn a w E Γ uY G
            (Frm.Dl.maskDealer w E (Frm.Sum.withMask (Frm.Pre.preSrc F mk n) (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn (Frm.Pre.preSrc F mk n) (Frm.Dl.preBorn F mk n) (Frm.Sum.each μ m0 (n + 1))
                Frm.Sum.beside)
              G u)
            (Frm.Dl.maskSim w E (Frm.Sum.withMask (Frm.Pre.preSrc F mk n) (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn (Frm.Pre.preSrc F mk n) (Frm.Dl.preBorn F mk n) (Frm.Sum.each μ m0 (n + 1))
                Frm.Sum.beside)
              G u)).C')
      (Fin a.N × In × Sg)) :
  let S := Frm.Sum.withMask (Frm.Pre.preSrc F mk n) (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside;
  let Z := Frm.Dl.maskBorn (Frm.Pre.preSrc F mk n) (Frm.Dl.preBorn F mk n) (Frm.Sum.each μ m0 (n + 1)) Frm.Sum.beside;
  let p := Frm.Arr.gatedOn a w E Γ uY G (Frm.Dl.maskDealer w E S Z G u) (Frm.Dl.maskSim w E S Z G u);
  Frm.forge (Frm.Arr.target a w) true vf p.R T ≤
    Frm.Pre.preEuf F vf uY
        (Frm.Pre.toPre
          ((p.σ.comp ((Frm.Pre.simPre Γ (Frm.Arr.target a w) mk n sim).comp (Frm.Sum.extSim ext))).absorb T)) +
      (0 + ↑n * ε)
-/
#guard_msgs in #check Frm.Dl.masked_pre_dealt
/-- info: 'Frm.Dl.masked_pre_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.masked_pre_dealt

-- A valid configuration with one sum realizes the ideal execution with error 0 for any dealable source. It uses linear maps, a
-- dealer that Shamir-shares the records with uniform coefficients from a finite module, and pairwise pads.
/--
info: Frm.Dl.sum_paired {K Pb In Sl X O HX HY A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} (w : Frm.Arr.World a) (E : Frm.Arr.Env a K X O) (S : Frm.Src (Fin a.N) Pb X A C)
  (Z : Frm.Dl.Born S.init S.hon S.adv) {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY} (hv : a.valid = true)
  (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) (e : a.form = Frm.Arr.Form.sum) {u : List X} (hn : u.Nodup)
  (hm : ∀ (x : X), x ∈ u) :
  Comp.Realizes 0
    (Frm.Sum.schemeS Γ Frm.Sum.first (Frm.Arr.pol a w) uY
      (Frm.Sum.padEnginePair (Frm.Arr.sh a w E) (Frm.Sum.coOf (Frm.Arr.sh a w E)) (Frm.Arr.par a w K fun x => False)
        (Frm.Arr.Plain a) E.pad
        (Frm.Dl.dealerG (Frm.Arr.sh a w E) (Frm.Arr.cor a w) (Frm.Lss.coins K (Skel.Dist.unif u) a.deg) Z)))
    (Frm.Sum.simAll Γ Frm.Sum.first (Frm.Arr.pol a w) (Frm.Arr.par a w K fun x => False) (Frm.Arr.Plain a)
      (Skel.Dist.pure Γ.o0)
      ((Frm.Sum.padPair K (Frm.Arr.cor a w) E.pad (Frm.Lss.Dlv (Fin a.N) (Fin a.N) (Frm.Lab Sl In) X O) Bool
            ((Nat × Fin a.N ⊕ A) ⊕ Unit)
            ((Option (Fin a.N → X) ⊕ C) ⊕ List (Fin a.N × Frm.Lss.Msg (Fin a.N) (Fin a.N) (Frm.Lab Sl In) X O))).comp
        (((((Frm.Dl.simG (Fin a.N) (Frm.Arr.cor a w) (Frm.Lss.coins K (Skel.Dist.unif u) a.deg) Z.born).left Unit
                      (List (Fin a.N × Frm.Lss.Msg (Fin a.N) (Fin a.N) (Frm.Lab Sl In) X O))).left
                  Empty Empty).right
              (Frm.Lss.Dlv (Fin a.N) (Fin a.N) (Frm.Lab Sl In) X O ⊕
                Fin a.N × Frm.Sum.GReq (Fin a.N) (Frm.Lab Sl In) X O)
              (Bool ⊕ Option O)).comp
          (Frm.Sum.padSim (Frm.Arr.sh a w E) (Frm.Sum.coOf (Frm.Arr.sh a w E)) (Frm.Arr.cor a w) E.pad A C))))
    (Frm.ideal Γ (Frm.Arr.pol a w) 0 uY S)
-/
#guard_msgs in #check Frm.Dl.sum_paired
/-- info: 'Frm.Dl.sum_paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.sum_paired

-- A valid configuration with conditional release realizes the ideal execution with error 0 over a dealable source, using a
-- dealer that Shamir-shares values and masks for claims with uniform coefficients from a finite module, plus pairwise pads.
-- Either no sum step follows the first, or the source carries masks that hide later sums.
/--
info: Frm.Dl.gated_paired {K Pb In Sl X O HX HY A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} (w : Frm.Arr.World a) (E : Frm.Arr.Env a K X O) (S : Frm.Src (Fin a.N) Pb X A C)
  (Z : Frm.Dl.Born S.init S.hon S.adv) {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY} (hv : a.valid = true)
  (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) (e : a.form = Frm.Arr.Form.gated) (G : Frm.Arr.Gate a K In Sl X O E.pad)
  (hG : Frm.Arr.Steerable Γ G.kind 0 G.mask S) {u : List (X × G.M)} (hn : u.Nodup) (hm : ∀ (x : X × G.M), x ∈ u) :
  have Q := Frm.Sum.GateSets G.V G.at' (fun x => 0) (fun x => a.deg) G.set;
  Comp.Realizes 0
    (Frm.Sum.schemeS Γ G.kind (Frm.Arr.pol a w) uY
      (Frm.Sum.gateEnginePair G.V G.at' (Frm.Arr.sh a w E) (Frm.Sum.coM (Frm.Arr.sh a w E))
        (Frm.Arr.par a w K fun x => False) Q (Frm.Dl.maskDealer w E S Z G u)))
    (((((Frm.Sum.quadPairAll K (Frm.Arr.cor a w) E.pad (Nat × Fin a.N ⊕ A) (Option (Fin a.N → X × G.M) ⊕ C)).right Empty
                  Empty).left
              HX HY).right
          (Fin a.N × Frm.Sum.Act Sl In O) Unit).comp
      (Frm.Arr.gatedOn a w E Γ uY G (Frm.Dl.maskDealer w E S Z G u) (Frm.Dl.maskSim w E S Z G u)).σ)
    (Frm.ideal Γ (Frm.Arr.target a w) 0 uY S)
-/
#guard_msgs in #check Frm.Dl.gated_paired
/-- info: 'Frm.Dl.gated_paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Dl.gated_paired

/-! ## Valid configurations run (Section 8) -/

-- For a valid configuration with the explicit dealer over a dealable source that does not stop, the real system does not stop.
-- Keys, coins and pads have total probability 1, and value lists cover all of X and X×M, so values are finite. Every honest and
-- adversary call answers with total probability 1, within n deliveries within the cap under MACs.
/--
info: Frm.Arr.live_dealt {K Pb In Sl X O HX HY A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {S : Frm.Src (Fin a.N) Pb X A C} {G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad}
  (hv : a.valid = true) (Z : Frm.Dl.Born S.init S.hon S.adv) {u : List X} (hu : ∀ (x : X), x ∈ u)
  {uM : (h : a.form = Frm.Arr.Form.gated) → List (X × (G h).M)}
  (hM : ∀ (h : a.form = Frm.Arr.Form.gated) (x : X × (G h).M), x ∈ uM h) (hE : E.Total) (hU : uY ≠ [])
  (hS : Frm.Answers S) {n : Nat} (hn : Frm.Arr.Within (Frm.Arr.cap a) n) :
  have p := Frm.Arr.fullDealt a w E Γ uY S Z u G uM;
  Comp.Live p.R Frm.any Frm.anyA Frm.any p.cost n
-/
#guard_msgs in #check Frm.Arr.live_dealt
/-- info: 'Frm.Arr.live_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.live_dealt

-- Take a valid configuration on the ordinary dealer with a dealable source. Dealer draws range over all values and masks, and
-- keys, coins and pad have total mass 1. The program fits the class with linear maps and one conditional sum per mask. Then the
-- machine running fresh, approved, within-cap sessions on the dealt secrets, and stopping at a false claim, realizes the real
-- system with error 0, the network as simulator.
/--
info: Frm.Arr.complete_dealt {K Pb In Sl X O HX HY A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {S : Frm.Src (Fin a.N) Pb X A C} {G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad}
  (hv : a.valid = true) (Z : Frm.Dl.Born S.init S.hon S.adv) {u : List X} (hu : ∀ (x : X), x ∈ u)
  {uM : (h : a.form = Frm.Arr.Form.gated) → List (X × (G h).M)}
  (hM : ∀ (h : a.form = Frm.Arr.Form.gated) (x : X × (G h).M), x ∈ uM h) (hE : E.Total)
  (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ)
  (h1 : ∀ (e : a.form = Frm.Arr.Form.gated), Frm.Arr.OneGate Γ (G e).kind (G e).at') :
  Frm.Arr.Full.Serves (Frm.Arr.fullDealt a w E Γ uY S Z u G uM)
    (Frm.Arr.sessions Γ (Frm.Arr.cor a w) (Frm.Arr.rule a w E Γ G) 0 uY S)
-/
#guard_msgs in #check Frm.Arr.complete_dealt
/-- info: 'Frm.Arr.complete_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.complete_dealt

-- In a valid configuration with the ordinary dealer on the standard source, take a script that gives the key and one slot to
-- the honest members of V, approves, and calls one session of d ≥ 1 steps within the cap. Take the values of the program's
-- first d maps on a fresh key and record, which have total probability 1. The script obtains each list of values on which the
-- claims are true (every list, if no step is claimed) at least as often as it occurs there. Under conditional release, masks
-- must fit, and said computes each claim from the earlier values.
/--
info: Frm.Arr.trace_dealt {K Pb In Sl X O HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O] {a : Frm.Arr.Arr}
  {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY}
  {G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad} {s : Sl} {H W V : List (Fin a.N)}
  (hv : a.valid = true) (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) (hU : uY ≠ []) (hW : Frm.Arr.Sets a H W V) (m : In)
  {d : Nat} (hd : 0 < d) (said : List O → O)
  (hc : Frm.Arr.Within (Frm.Arr.cap a) ((Frm.honest (Frm.Arr.cor a w) V).length * (d + 1))) {gen : Skel.Dist X}
  {pub : X → Pb} {D : X → Skel.Dist X} {mk : List (Fin a.N) → Pb} {n g : Nat} (hE : E.Total)
  (h1 : ∀ (e : a.form = Frm.Arr.Form.gated), Frm.Arr.OneGate Γ (G e).kind (G e).at') (hk : gen.mass = 1) {u : List X}
  (hu : ∀ (x : X), x ∈ u) {uM : (h : a.form = Frm.Arr.Form.gated) → List (X × (G h).M)}
  (hM : ∀ (h : a.form = Frm.Arr.Form.gated) (x : X × (G h).M), x ∈ uM h) (hD : ∀ (k : X), gen.Supp k → (D k).mass = 1)
  (hg : g < n) (hs : Γ.G s = [0, g + 1]) (hH : ∀ (k : X), gen.Supp k → Γ.W s [pub k, mk H] = some H)
  (hG :
    ∀ (k : X),
      gen.Supp k → Frm.Arr.Covered G Γ { a := s, p := [pub k, mk H], m := m, W := W, V := V, d := d, said := said }) :
  Frm.Arr.ObtainsIf
    (Frm.Arr.fullDealt a w E Γ uY (Frm.Std.stdSrc gen pub D mk n) (Frm.Dl.stdBorn gen pub D mk n) u G uM)
    (Frm.Arr.session w (Frm.Arr.prepare mk g H (Frm.honest (Frm.Arr.cor a w) V)) s W V m d said)
    (Frm.Arr.values Γ uY (gen.bind fun k => Skel.Dist.map (fun x => ([pub k, mk H], Frm.Std.two k x)) (D k)) s m d)
    (Frm.Arr.Kept G said)
-/
#guard_msgs in #check Frm.Arr.trace_dealt
/-- info: 'Frm.Arr.trace_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.trace_dealt

-- If a network obtains each list of values with some property at least as often as it occurs in r, and all lists that occur in r
-- have the property, then the network obtains exactly the distribution r, with total probability 1.
/--
info: Frm.Arr.ObtainsIf.all {Pb In Sl O HX HY : Type} {a : Frm.Arr.Arr} {A C : Type}
  {p : Frm.Arr.System a Pb In Sl O HX HY A C}
  {T : Skel.Prog (Frm.Arr.AQ (Fin a.N) Pb In Sl O HX A) (Frm.Arr.AB Pb O HY C) (List O)} {r : Skel.Dist (List O)}
  {ok : List O → Prop} (h : Frm.Arr.ObtainsIf p T r ok) (k : ∀ (vs : List O), r.Supp vs → ok vs) : Frm.Arr.Obtains p T r
-/
#guard_msgs in #check Frm.Arr.ObtainsIf.all
/-- info: 'Frm.Arr.ObtainsIf.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.ObtainsIf.all

/-! ## Conditions (Section 8) -/

-- The Boolean configuration test holds exactly when Secure and Rest hold. Secure is f ≤ g, the matching MAC layer with its
-- degree bound, and n_h+f+e < 2T (or 2T′) on one-time slots in late variants. Rest is T ≤ n_h ≤ N, e ≤ N, λ > 0, and the
-- per-variant conditions on e, depth, T′, 2g+1 ≤ T and output. No security property is proved.
/--
info: Frm.Arr.valid_split (a : Frm.Arr.Arr) : a.valid = true ↔ a.Secure ∧ a.Rest
-/
#guard_msgs in #check Frm.Arr.valid_split
/-- info: 'Frm.Arr.valid_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.valid_split

-- For a Secure configuration in sum or conditional-release form with f < T, take a reusable-slot program whose one-time variant
-- fits the configuration (and is suited to conditional release when masked). The built system realizes that program's ideal
-- execution with error δ (the dealer's error, pads) or 0 (conditional release). Its simulator binds each slot to one input,
-- accepted under the one-time rule.
/--
info: Frm.Arr.sums_reusable {Pb In Sl X O HX HY A C A' C' K : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {E : Frm.Arr.Env a K X O} {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {S : Frm.Src (Fin a.N) Pb X A C} {Y : Frm.Src (Fin a.N) Pb (Fin a.N → X) A' C'}
  {τ : Comp.Simu A' C' (Frm.Lss.DN (Fin a.N) X ⊕ A) (Option (Fin a.N → X) ⊕ C)} {δ : Rat} (hs : a.Secure)
  (hf : a.form = Frm.Arr.Form.sum ∨ a.form = Frm.Arr.Form.gated) (hT : a.f < a.T) (ho : Γ.once = false)
  (hΓ : Frm.Arr.Fits a K (Frm.Lin K) { once := true, G := Γ.G, W := Γ.W, next := Γ.next, o0 := Γ.o0 })
  (hY : Comp.Realizes δ Y τ ((Frm.Lss.deal (Frm.Arr.sh a w E) (Frm.Arr.cor a w) 0).on S))
  (G : a.form = Frm.Arr.Form.gated → Frm.Arr.Gate a K In Sl X O E.pad)
  (hG :
    ∀ (h : a.form = Frm.Arr.Form.gated),
      a.cls.masked = true →
        Frm.Arr.Steerable { once := true, G := Γ.G, W := Γ.W, next := Γ.next, o0 := Γ.o0 } (G h).kind 0 (G h).mask S) :
  have p := Frm.Arr.build a w E Γ uY S Y τ G;
  Comp.Realizes (Frm.Arr.err a E δ) p.R (p.σ.comp (Frm.Arr.spend (Frm.Arr.pol a w) Pb Sl O HX HY A C))
    (Frm.ideal Γ (Frm.Arr.target a w) 0 uY S)
-/
#guard_msgs in #check Frm.Arr.sums_reusable
/-- info: 'Frm.Arr.sums_reusable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.sums_reusable

-- For a valid configuration and any static corrupt set of at most f parties, every duplicate-free set of at least T parties has
-- an honest member. If the online variant delivers by quorums of size v, every duplicate-free set of at least v parties also
-- has an honest member. This is a counting fact, with no adversary or bound.
/--
info: Frm.Arr.has_honest {a : Frm.Arr.Arr} (w : Frm.Arr.World a) (hv : a.valid = true) {W : List (Fin a.N)} :
  (Frm.Arr.Big a W → Frm.honest (Frm.Arr.cor a w) W ≠ []) ∧
    ∀ (v : Nat) (V : List (Fin a.N)),
      a.form = Frm.Arr.Form.quorum v → Frm.Quo.atLeast v W V → Frm.honest (Frm.Arr.cor a w) V ≠ []
-/
#guard_msgs in #check Frm.Arr.has_honest
/-- info: 'Frm.Arr.has_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.has_honest

/-! ## Combination with extensions (Section 8) -/

-- Given a valid adaptive configuration over a field, points, a spanning basis and functionals separating outputs in V, with at
-- most deg adaptive corruptions the echo protocol over degree-deg Shamir openings, uniformly dealt on the first g records with
-- values fixed at the start, opening only linear maps on those records into V, realizes the ideal execution with error 0.
/--
info: Frm.Arr.adaptive_dealt {K Pb In Sl X O HX HY A C : Type} [Lean.Grind.Field K] [DecidableEq K] [Frm.Mod K X]
  [Frm.Mod K O] {a : Frm.Arr.Arr} (hv : a.validAdaptive = true) (E : Frm.Arr.Env a K X O)
  (Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY) (uY : List HY) (g : Nat) {V : O → Prop} {co : List (O → K)}
  (hs : Frm.Arr.Separates K V co) {xs bs : List X} (h : Frm.Ad.Eng.Setup K E.pt E.inv xs bs)
  {S : Frm.Src (Fin a.N) Pb X A C} {val : S.σ → Nat → X} (hS : Frm.Ad.Fixed S val) :
  Comp.Realizes 0
    (Frm.Ad.schemeA Γ (Frm.Arr.Big a) uY
      (Frm.Ad.Eng.plain (Frm.Ad.Eng.shamir X O E.pt E.inv a.deg g) (Frm.Arr.parA a K g V)
        (Frm.Ad.Eng.uniform xs E.pt a.deg g) S val))
    ((((Frm.Ad.Eng.sim (Frm.Ad.Eng.shamir X O E.pt E.inv a.deg g) (Frm.Ad.Eng.solveK bs co g)
                  (Frm.Ad.Eng.uniform xs E.pt a.deg g) A C).left
              HX HY).right
          (Fin a.N × Frm.Act Sl In ⊕ Fin a.N) (Unit ⊕ Option (Frm.Late.Phs (Fin a.N) Pb In Sl X O))).comp
      (Frm.Ad.simA Γ (Frm.Arr.Big a) (Frm.Arr.parA a K g V) A C))
    (Frm.Ad.idealA Γ (Frm.Arr.Big a) (fun x => x.length ≤ a.deg) 0 uY S)
-/
#guard_msgs in #check Frm.Arr.adaptive_dealt
/-- info: 'Frm.Arr.adaptive_dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.adaptive_dealt

-- Take a valid configuration with static corruptions and a program with linear maps and echo value 0. If an MPC layer
-- δ-realizes the resource for openings on S for linear maps among sets of at least T distinct parties, the echo or late-set
-- protocol realizes, with error δ, the ideal execution on S extended by input-free published openings Z.
/--
info: Frm.Arr.published_on {K Pb In Sl X O HX HY A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {uY : List HY} {δ : Rat} {S : Frm.Src (Fin a.N) Pb X A C}
  (hv : a.valid = true) {Γ : Frm.Prg (Fin a.N) (Pb × Option O) In Sl X O HX HY} (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ)
  (Z : Frm.Pub.Par X O)
  {l :
    Frm.Arr.Pack (Frm.BH (Fin a.N) (Frm.Lab Sl In ⊕ Nat) X O) (Frm.BB Pb O)
      (Frm.BN (Fin a.N) (Frm.Lab Sl In ⊕ Nat) X O ⊕ A) (Frm.BD (Fin a.N) (Frm.Lab Sl In ⊕ Nat) X O ⊕ C)}
  (hl : l.Ok δ ((Frm.box (Frm.Arr.par a w K (Frm.Arr.Big a))).on S)) :
  (Frm.Arr.formOn a w Γ uY (Frm.Arr.par a w K (Frm.Arr.Big a))
        { A' := Fin a.N × Frm.Pub.Act (Fin a.N) ⊕ l.A', C' := Unit ⊕ l.C',
          R := (Frm.Pub.publish Z (Frm.Arr.par a w K (Frm.Arr.Big a))).on l.R,
          σ :=
            (l.σ.right (Fin a.N × Frm.Pub.Act (Fin a.N)) Unit).comp
              (Frm.Pub.sim Z (Frm.Arr.par a w K (Frm.Arr.Big a)) A C) }).Ok
    δ (Frm.ideal Γ (Frm.Arr.pol a w) 0 uY ((Frm.Pub.shown Z 0).on S))
-/
#guard_msgs in #check Frm.Arr.published_on
/-- info: 'Frm.Arr.published_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.published_on

-- Take a valid configuration with static corruptions and a program with affine maps and echo value 0. If an MPC layer
-- δ-realizes the resource for openings on S for linear maps among sets of at least T distinct parties, the echo or late-set
-- protocol, opening each linear part and adding φ(0), realizes the ideal execution on S with error δ.
/--
info: Frm.Arr.affine_on {K Pb In Sl X O HX HY A C : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} {w : Frm.Arr.World a} {uY : List HY} {δ : Rat} {S : Frm.Src (Fin a.N) Pb X A C}
  (hv : a.valid = true) {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY} (hΓ : Frm.Arr.Fits a K (Frm.Key.Aff K) Γ)
  {l :
    Frm.Arr.Pack (Frm.BH (Fin a.N) (Frm.Req (Fin a.N) (Frm.Lab Sl In) X O) X O) (Frm.BB Pb O)
      (Frm.BN (Fin a.N) (Frm.Req (Fin a.N) (Frm.Lab Sl In) X O) X O ⊕ A)
      (Frm.BD (Fin a.N) (Frm.Req (Fin a.N) (Frm.Lab Sl In) X O) X O ⊕ C)}
  (hl : l.Ok δ ((Frm.box (Frm.Arr.par a w K (Frm.Arr.Big a))).on S)) :
  (Frm.Arr.formOn a w Γ uY (Frm.Key.affBox K (Frm.Arr.cor a w) (Frm.Arr.Big a))
        { A' := Empty ⊕ l.A', C' := Empty ⊕ l.C', R := (Frm.Key.affine K).on l.R,
          σ := (l.σ.right Empty Empty).comp (Frm.Key.simAff K A C) }).Ok
    (δ + 0) (Frm.ideal Γ (Frm.Arr.pol a w) 0 uY S)
-/
#guard_msgs in #check Frm.Arr.affine_on
/-- info: 'Frm.Arr.affine_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.affine_on

/-! ## Consequences for schemes (Section 8) -/

-- For every valid one-time, non-conditional configuration not of depth one, threshold signing for a linear Σ-protocol (open
-- φ(k), then k+c·x) over the standard source with n uniform nonces realizes the signing oracle. Error: δ over a dealer
-- δ-realizing the Shamir dealer; 0 over the uniform dealer on finite X, given dealability; n′·ε(λ) under MACs capped at n′
-- deliveries, with independent keys.
/--
info: Frm.Arr.sigma_pick {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ Frm.Arr.Form.gated)
  (w : Frm.Arr.World a) (n : Nat) {K X Y In HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (E : Frm.Arr.Env a K X (Y × X)) (hd : a.cls.depthOne = false) {uY : List HY}
  (hU : uY ≠ []) :
  Frm.Arr.Gives a hf w E (Frm.Sig.late S) uY
    (Frm.Std.stdSrc S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n) 0
    (Frm.Std.simStd (Frm.Sig.late S) (Frm.Arr.target a w) Frm.Sig.mkSlot some n Frm.Sig.simLate)
    (S.alg.res (Frm.Arr.target a w) true uY)
-/
#guard_msgs in #check Frm.Arr.sigma_pick
/-- info: 'Frm.Arr.sigma_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.sigma_pick

-- For a valid one-time configuration, neither conditional nor of depth one, with v₀ = 0 and a nonempty hash range, the
-- threshold selection signature over a source with n presignature records realizes the game with presignatures. The error is δ
-- over a dealer δ-realizing the Shamir dealer, and 0 over the uniform dealer on dealable records. MACs capped at c deliveries,
-- with independent keys for the uniform dealer, give c·ε(λ) instead.
/--
info: Frm.Arr.sel_pick {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ Frm.Arr.Form.gated)
  (w : Frm.Arr.World a) (n : Nat) {K Pk Pp In I V Ch HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K V]
  (hd : a.cls.depthOne = false) (S : Frm.Pre.Sel Pk Pp In I V Ch HX HY) (h0 : S.v0 = 0)
  (E : Frm.Arr.Env a K (I → V) (I → V)) {uY : List HY} (hU : uY ≠ []) :
  Frm.Arr.Gives a hf w E (S.prg (Fin a.N)) uY (Frm.Pre.preSrc (S.two (Fin a.N)) Frm.Pre.mkS n) 0
    (Frm.Pre.simPre (S.prg (Fin a.N)) (Frm.Arr.target a w) Frm.Pre.mkS n Frm.Pre.selSim)
    (Frm.Pre.preRes (S.two (Fin a.N)) (Frm.Arr.target a w) uY)
-/
#guard_msgs in #check Frm.Arr.sel_pick
/-- info: 'Frm.Arr.sel_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.sel_pick

-- In every valid one-time non-conditional configuration with nonempty hash range, threshold ECDSA over n presignature records
-- (r⁻¹, r⁻¹x), R = rg, with x and r uniform nonzero and s = h·r⁻¹ + conv(R)·r⁻¹x, realizes the presignature game, also for each
-- fixed key. The error is δ over a δ-realizing Shamir dealer and 0 over a dealable uniform dealer. With MACs capped at c
-- deliveries, the error is c·ε(λ) instead, given independent keys for the uniform dealer.
/--
info: Frm.Arr.ecdsa_pre_pick {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true)
  (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a) (n : Nat) {K G In HX HY : Type} [Lean.Grind.Field K]
  [Frm.Mod K G] (E : Frm.Arr.Env a K (K × K) K) {uY : List HY} (hU : uY ≠ []) (u : List K) (g : G) (conv : G → K)
  (pt : In → HX) (hs : HY → K) :
  have F := Frm.Inv.ecdsaTwo u g conv pt hs;
  Frm.Arr.Gives a hf w E (Frm.Inv.ecdsaP conv pt hs) uY (Frm.Pre.preSrc F Frm.Inv.Pub.slot n) 0
      (Frm.Pre.simPre (Frm.Inv.ecdsaP conv pt hs) (Frm.Arr.target a w) Frm.Inv.Pub.slot n Frm.Inv.simS)
      (Frm.Pre.preRes F (Frm.Arr.target a w) uY) ∧
    ∀ (k : K × K),
      F.gen.Supp k →
        Frm.Arr.Gives a hf w E (Frm.Inv.ecdsaP conv pt hs) uY (Frm.Pre.preSrc (F.at k) Frm.Inv.Pub.slot n) (↑n * 0)
          (Frm.Pre.simPre (Frm.Inv.ecdsaP conv pt hs) (Frm.Arr.target a w) Frm.Inv.Pub.slot n Frm.Inv.simS)
          (Frm.Pre.preRes (F.at k) (Frm.Arr.target a w) uY)
-/
#guard_msgs in #check Frm.Arr.ecdsa_pre_pick
/-- info: 'Frm.Arr.ecdsa_pre_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.ecdsa_pre_pick

-- Let P be quadratic, the oil map linear into P's zero set, and col invert A(v) when onto. In valid one-time configurations of
-- depth above one without conditional release, the protocol realizes the salted UOV signer on accepted inputs with error δ over
-- a dealer δ-realizing Shamir-shared standard presignatures, 0 over the ordinary dealer, and q·ε(λ) with MACs.
/--
info: Frm.Oil.oil_pick {K Key Pk Sa Vn U V J In : Type} [Lean.Grind.CommRing K] [Frm.Mod K U] [Frm.Mod K V] [Arith.FinT Vn]
  [Arith.FinT U] [Arith.FinT J] [Frm.Mod K Sa] [Frm.Mod K Key] {S : Frm.Oil K Key Pk Sa Vn U V J} (h : S.Ok)
  {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ Frm.Arr.Form.gated)
  (w : Frm.Arr.World a) (n : Nat) (hd : a.cls.depthOne = false) {col : Key → V → J → U} (hc : S.Inv col)
  (E : Frm.Arr.Env a K (Frm.Key.MX Sa (J → V) V Key) (Sa × V)) {uY : List (J → K)} (hY : uY ≠ []) :
  Frm.Arr.Gives a hf w E ((S.mayo col).prog K) uY
    (Frm.Std.stdSrc (S.alg (Fin a.N) In).gen (S.alg (Fin a.N) In).pub ((S.mayo col).slot K) Sum.inr n) 0
    (Frm.Std.simStd ((S.mayo col).prog K) (Frm.Arr.target a w) Sum.inr some n (Frm.Key.Mayo.sim K))
    ((S.alg (Fin a.N) In).res (Frm.Arr.target a w) true uY)
-/
#guard_msgs in #check Frm.Oil.oil_pick
/-- info: 'Frm.Oil.oil_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Oil.oil_pick

-- In every valid configuration except conditional release, threshold evaluation opening one linear map φ(x) of the key, chosen
-- by a hash program, realizes the scheme as an oracle (form (a)). The error is δ for a dealer δ-realizing the Shamir dealer on
-- the key-only source, 0 for uniform Shamir coefficients over a finite module, and q·ε_λ with independent MAC keys.
/--
info: Frm.Arr.eval_gives {K Pb In Nm X O Out HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} (hv : a.valid = true) (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a)
  (E : Frm.Arr.Env a K X O) (L : Frm.Ev.Lev X Pb In O Out HX HY) (hL : L.Linear K) (mk : List (Fin a.N) → Pb)
  {uY : List HY} (hU : uY ≠ []) :
  Frm.Arr.Gives a hf w E (L.prg a.cls.once 0) uY (Frm.Std.stdSrc L.gen L.pub (fun x => Skel.Dist.pure 0) mk 0) 0
    (Frm.Std.simStd (L.prg a.cls.once 0) (Frm.Arr.target a w) mk (fun x => none) 0 L.sim)
    (L.alg.res (Frm.Arr.target a w) a.cls.once uY)
-/
#guard_msgs in #check Frm.Arr.eval_gives
/-- info: 'Frm.Arr.eval_gives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.eval_gives

-- In every valid one-time configuration except conditional release, two-nonce Schnorr over n presignature records realizes the
-- scheme with presignatures. Nonces d, e are uniform on a list, φ(d), φ(e) are public, and it opens z = d + c(ρ)e + c(h)x.
-- Error: δ for a δ-realizing Shamir dealer, 0 for uniform coefficients over finite X×X, the cap on deliveries times ε_λ for
-- MACs capping deliveries (independent keys).
/--
info: Frm.Arr.pair_pick {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ Frm.Arr.Form.gated)
  (w : Frm.Arr.World a) (n : Nat) {K X Y In HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) (enc₂ : Y → Y → Y → In → HX) (E : Frm.Arr.Env a K (X × X) X) {uY : List HY}
  (hU : uY ≠ []) :
  Frm.Arr.Gives a hf w E (Frm.Sig.pair S enc₂) uY (Frm.Pre.preSrc (S.two enc₂) (fun W r => Sum.inr (W, r)) n) 0
    (Frm.Pre.simPre (Frm.Sig.pair S enc₂) (Frm.Arr.target a w) (fun W r => Sum.inr (W, r)) n (Frm.Sig.simOne id))
    (Frm.Pre.preRes (S.two enc₂) (Frm.Arr.target a w) uY)
-/
#guard_msgs in #check Frm.Arr.pair_pick
/-- info: 'Frm.Arr.pair_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.pair_pick

-- In a valid one-time configuration other than conditional release, threshold lattice decryption realizes F_alg. It uses a
-- linear decryption map, n noise records Σuᵢβᵢ with each uᵢ uniform over B integers, and a guard accepting only noise
-- coefficients at most b. The error is n·|bs|·b/B + δ, with δ the dealer's error (0 for an ordinary dealer), or c·ε_λ under
-- MACs capped at c deliveries.
/--
info: Frm.Arr.lat_pick {K S O Ct M Pr Pb HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K O] [Frm.Mod K S] {a : Frm.Arr.Arr}
  (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a) (n : Nat)
  (L : Frm.Ev.Lat S O Ct M Pr Pb HX HY) (hL : Frm.Ev.Lat.Linear K L) (hs : (Frm.Ev.Lat.gev K L).Sound)
  (who : Pb → Option (List (Fin a.N))) (mk : List (Fin a.N) → Pb) (E : Frm.Arr.Env a K (S × O) O) {uY : List HY}
  (hU : uY ≠ []) :
  have N := Frm.Ev.Lat.gev K L;
  Frm.Arr.Gives a hf w E (N.prg who 0) uY (N.src mk n) (↑n * (↑L.bs.length * (↑L.b / ↑L.B)))
    (Frm.Std.simStd (N.prg who 0) (Frm.Arr.target a w) mk some n N.sim) (N.alg.res (Frm.Arr.target a w) true uY)
-/
#guard_msgs in #check Frm.Arr.lat_pick
/-- info: 'Frm.Arr.lat_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.lat_pick

-- For two-round Schnorr with linear φ over a field F, the ordinary dealer Shamir-shares key and m nonces with degree f, λ MAC
-- tags per party and pads over the shared values. With at most f corrupt parties, opening sets of at least f+1 distinct
-- parties, and the MPC layer stopping after n deliveries, forgery is at most the reduction's EUF-CMA advantage plus n·|F|^(−λ).
/--
info: Frm.Mac.Vs.schnorr_ordinary {Pt X : Type} {lam : Nat} {F Y In HX HY : Type} [Lean.Grind.Field F] [Frm.Mod F X]
  [Frm.Mod F Y] (G : Frm.Sig.Sigma F X Y In HX HY) (P : Frm.Pol Pt) (m n : Nat) {uY : List HY} {f : Nat}
  {pt inv : Pt → F} {Q : List Pt → Prop} (U : Frm.Mac.Vs.Lists Pt F X (Y × X) lam (m + 1)) (hY : uY ≠ [])
  {bad : List Pt} (h : Frm.Dl.Few f pt inv bad P.cor) (hQ : ∀ (W : List Pt), Q W → Frm.Dl.Big (f + 1) W)
  (T :
    Skel.Prog
      (Frm.SH Pt In HX ⊕
        Pt × Frm.Act Nat In ⊕
          (Frm.Mac.Vs.VQ Pt (Frm.Lab Nat In) X (Y × X) lam ⊕
              ((Frm.Lss.Dlv Pt Pt (Frm.Req Pt (Frm.Lab Nat In) X (Y × X)) (Frm.Mac.Vs.Au Pt lam X)
                      (Frm.Mac.Vs.Au Pt lam (Y × X)) ⊕
                    Pt ×
                      Frm.Sum.GReq Pt (Frm.Req Pt (Frm.Lab Nat In) X (Y × X)) (Frm.Mac.Vs.Au Pt lam X)
                        (Frm.Mac.Vs.Au Pt lam (Y × X))) ⊕
                  ((Nat × Pt ⊕ Frm.Std.SA Pt) ⊕ Unit) ⊕
                    Frm.Sum.Naming Pt (Frm.Req Pt (Frm.Lab Nat In) X (Y × X)) (Frm.Mac.Vs.Au Pt lam X)
                      (Frm.Mac.Vs.Au Pt lam (Y × X))) ⊕
                Unit) ⊕
            HX)
      (Frm.SB (Frm.Sig.Pub Pt Y) HY ⊕
        Unit ⊕
          (Frm.Mac.Vs.VA F X lam ⊕
              ((Bool ⊕ Option (Frm.Mac.Vs.Au Pt lam (Y × X))) ⊕
                  ((Option (Pt → Frm.Mac.Vs.Au Pt lam X) ⊕ Frm.Sig.Pub Pt Y ⊕ Bool) ⊕
                      List
                        (Pt ×
                          Frm.Lss.Msg Pt Pt (Frm.Req Pt (Frm.Lab Nat In) X (Y × X)) (Frm.Mac.Vs.Au Pt lam X)
                            (Frm.Mac.Vs.Au Pt lam (Y × X)))) ⊕
                    Unit) ⊕
                List (Pt × Frm.Req Pt (Frm.Lab Nat In) X (Y × X))) ⊕
            HY)
      (Pt × In × Y × X)) :
  Frm.forge P true G.vf (Frm.Mac.Vs.twoOrdinary G P m n uY f pt inv Q U) T ≤
    Frm.cma G.alg G.vf uY (Frm.Ev.toCma ((Frm.Mac.Vs.twoSimO G P m n f pt inv Q U bad).absorb T)) +
      (↑n * (↑U.fld.length)⁻¹ ^ lam + 0)
-/
#guard_msgs in #check Frm.Mac.Vs.schnorr_ordinary
/-- info: 'Frm.Mac.Vs.schnorr_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Mac.Vs.schnorr_ordinary

-- Let a system realize the oracle of a scheme F with error δ. Let ev be an algorithm on F's keys whose outputs, read through a
-- map back, are distributed as those of F. Then for any verifier on the outputs of ev, forgery on an unaccepted input has
-- probability at most δ plus an explicit reduction's EUF-CMA advantage against ev.
/--
info: Frm.Ev.realizes_cma_wide {Pt Pb In K Out Sg HX HY A C : Type} {δ : Rat} (P : Frm.Pol Pt) (once : Bool)
  (F : Frm.Alg K Pb In Out HX HY) (ev : K → In → Skel.Prog HX HY Sg) (back : Sg → Out) {uY : List HY}
  (hb :
    ∀ (k : K) (m : In) (τ : Skel.Table HX HY) (G : Out × Skel.Table HX HY → Rat),
      (Skel.Prog.run (Skel.lazy uY) (F.eval k m) τ).E G =
        (Skel.Prog.run (Skel.lazy uY) (ev k m) τ).E fun r => G (back r.fst, r.snd))
  (vf : Pb → In → Sg → Skel.Prog HX HY Bool) {R : Comp.Res (Frm.SH Pt In HX) (Frm.SB Pb HY) A C}
  {σ : Comp.Simu A C (Frm.FA Pt In HX) (Frm.FC Pt Pb In Out HY)} (h : Comp.Realizes δ R σ (F.res P once uY))
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ A) (Frm.SB Pb HY ⊕ C) (Pt × In × Sg)) :
  Frm.forge P once vf R T ≤
    Frm.cma { gen := F.gen, pub := F.pub, eval := ev } vf uY
        (Frm.Ev.toCma ((σ.comp (Frm.narrow Pt Pb In HX HY back)).absorb T)) +
      δ
-/
#guard_msgs in #check Frm.Ev.realizes_cma_wide
/-- info: 'Frm.Ev.realizes_cma_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Ev.realizes_cma_wide

-- Let L·g = 0 in a group G, and let a system realize with error δ the Schnorr signing oracle on the points P with L·P = 0, with
-- scalars modulo L. Then forgery under the test κ·z·g = κ·(R + c·pk), with R anywhere in G and any factor κ, has probability
-- at most δ plus an explicit reduction's EUF-CMA advantage against EdDSA with uniform nonces and this test.
/--
info: Frm.Sig.eddsa_wide {G In HX HY Pt A C : Type} [Frm.Mod Int G] {L : Nat} [NeZero L] (g : G)
  (hg : Frm.Mod.smul (↑L) g = 0) (gen : Skel.Dist (Fin L)) (enc : G → G → In → HX) (chal : HY → Int) (κ : Int) {δ : Rat}
  (P : Frm.Pol Pt) (once : Bool) {uY : List HY}
  {R : Comp.Res (Frm.SH Pt In HX) (Frm.SB (Frm.Sig.Pub Pt (Frm.Sig.Tors G L)) HY) A C}
  {σ :
    Comp.Simu A C (Frm.FA Pt In HX)
      (Frm.FC Pt (Frm.Sig.Pub Pt (Frm.Sig.Tors G L)) In (Frm.Sig.Tors G L × Arith.ZP L) HY)}
  (h : Comp.Realizes δ R σ ((Frm.Sig.eddsaSub g hg gen enc chal).alg.res P once uY))
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ A) (Frm.SB (Frm.Sig.Pub Pt (Frm.Sig.Tors G L)) HY ⊕ C) (Pt × In × G × Fin L)) :
  Frm.forge P once (Frm.Sig.eddsaVf g enc chal κ) R T ≤
    Frm.cma (Frm.Sig.eddsaAlg g hg gen enc chal Pt) (Frm.Sig.eddsaVf g enc chal κ) uY
        (Frm.Ev.toCma ((σ.comp (Frm.narrow Pt (Frm.Sig.Pub Pt (Frm.Sig.Tors G L)) In HX HY Frm.Sig.toSub)).absorb T)) +
      δ
-/
#guard_msgs in #check Frm.Sig.eddsa_wide
/-- info: 'Frm.Sig.eddsa_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.eddsa_wide

-- Against any system, forgery under the EdDSA test without cofactor, with R anywhere in G, has probability at most that of
-- forgery under the Schnorr test on the points P with L·P = 0, by the same adversary with its output read as such a point.
/--
info: Frm.Sig.eddsa_sub {G In HX HY Pt A C : Type} [Frm.Mod Int G] {L : Nat} [NeZero L] (g : G) (hg : Frm.Mod.smul (↑L) g = 0)
  (gen : Skel.Dist (Fin L)) (enc : G → G → In → HX) (chal : HY → Int) (P : Frm.Pol Pt) (once : Bool)
  (R : Comp.Res (Frm.SH Pt In HX) (Frm.SB (Frm.Sig.Pub Pt (Frm.Sig.Tors G L)) HY) A C)
  (T : Skel.Prog (Frm.SH Pt In HX ⊕ A) (Frm.SB (Frm.Sig.Pub Pt (Frm.Sig.Tors G L)) HY ⊕ C) (Pt × In × G × Fin L)) :
  Frm.forge P once (Frm.Sig.eddsaVf g enc chal 1) R T ≤
    Frm.forge P once (Frm.Sig.eddsaSub g hg gen enc chal).vf R
      (Skel.Prog.map (fun x => (x.fst, x.snd.fst, Frm.Sig.toSub x.snd.snd)) T)
-/
#guard_msgs in #check Frm.Sig.eddsa_sub
/-- info: 'Frm.Sig.eddsa_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Sig.eddsa_sub

-- For EdDSA with a prime L, in each valid one-time configuration not of depth one and without conditional release, on the
-- ordinary dealer with distinct nonzero points modulo L and finitely many points P with L·P = 0, forgery with R anywhere in G
-- and any factor κ in the test is at most an explicit reduction's EUF-CMA advantage, plus q·L^(−λ) when MACs are used.
/--
info: Frm.Arr.eddsa_field {G In HX HY : Type} [Frm.Mod Int G] {L : Nat} [NeZero L] [Arith.PrimeMod L] (g : G)
  (hg : Frm.Mod.smul (↑L) g = 0) (gen : Skel.Dist (Fin L)) (enc : G → G → In → HX) (chal : HY → Int) (κ : Int)
  {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ Frm.Arr.Form.gated)
  (hd : a.cls.depthOne = false) (w : Frm.Arr.World a) (n : Nat) {pt : Fin a.N → Arith.ZP L}
  (h0 : ∀ (i : Fin a.N), pt i ≠ 0) (h1 : ∀ (i j : Fin a.N), i ≠ j → pt i ≠ pt j)
  {uO : List (Frm.Sig.Tors G L × Arith.ZP L)} (hO : Frm.Arr.Lists uO) {uY : List HY} (hU : uY ≠ [])
  (T :
    Skel.Prog
      (Frm.SH (Fin a.N) In HX ⊕
        (Frm.Dl.onDealer w (Frm.Arr.fieldEnv a pt h0 h1 ⋯ ⋯ ⋯ (Skel.Dist.pure (fun x => none, none)))
            (Frm.Std.stdSrc (Frm.Sig.eddsaSub g hg gen enc chal).gen (Frm.Sig.eddsaSub g hg gen enc chal).alg.pub
              (fun x => Skel.Dist.unif (Frm.Sig.eddsaSub g hg gen enc chal).uX) Frm.Sig.mkSlot n)
            (Frm.Dl.stdBorn (Frm.Sig.eddsaSub g hg gen enc chal).gen (Frm.Sig.eddsaSub g hg gen enc chal).alg.pub
              (fun x => Skel.Dist.unif (Frm.Sig.eddsaSub g hg gen enc chal).uX) Frm.Sig.mkSlot n)
            (Frm.Sig.late (Frm.Sig.eddsaSub g hg gen enc chal)) uY (List.finRange L) (fun e => ⋯.elim) fun e =>
            ⋯.elim).A')
      (Frm.SB (Frm.Sig.Pub (Fin a.N) (Frm.Sig.Tors G L)) HY ⊕
        (Frm.Dl.onDealer w (Frm.Arr.fieldEnv a pt h0 h1 ⋯ ⋯ ⋯ (Skel.Dist.pure (fun x => none, none)))
            (Frm.Std.stdSrc (Frm.Sig.eddsaSub g hg gen enc chal).gen (Frm.Sig.eddsaSub g hg gen enc chal).alg.pub
              (fun x => Skel.Dist.unif (Frm.Sig.eddsaSub g hg gen enc chal).uX) Frm.Sig.mkSlot n)
            (Frm.Dl.stdBorn (Frm.Sig.eddsaSub g hg gen enc chal).gen (Frm.Sig.eddsaSub g hg gen enc chal).alg.pub
              (fun x => Skel.Dist.unif (Frm.Sig.eddsaSub g hg gen enc chal).uX) Frm.Sig.mkSlot n)
            (Frm.Sig.late (Frm.Sig.eddsaSub g hg gen enc chal)) uY (List.finRange L) (fun e => ⋯.elim) fun e =>
            ⋯.elim).C')
      (Fin a.N × In × G × Fin L)) :
  let S := Frm.Sig.eddsaSub g hg gen enc chal;
  let u := List.finRange L;
  let E := Frm.Arr.fieldEnv a pt h0 h1 ⋯ ⋯ ⋯ (Skel.Dist.pure (fun x => none, none));
  let p :=
    Frm.Dl.onDealer w E (Frm.Std.stdSrc S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n)
      (Frm.Dl.stdBorn S.gen S.alg.pub (fun x => Skel.Dist.unif S.uX) Frm.Sig.mkSlot n) (Frm.Sig.late S) uY u
      (fun e => ⋯.elim) fun e => ⋯.elim;
  Frm.forge (Frm.Arr.target a w) true (Frm.Sig.eddsaVf g enc chal κ) p.R T ≤
    Frm.cma (Frm.Sig.eddsaAlg g hg gen enc chal (Fin a.N)) (Frm.Sig.eddsaVf g enc chal κ) uY
        (Frm.Ev.toCma
          (((p.σ.comp (Frm.Std.simStd (Frm.Sig.late S) (Frm.Arr.target a w) Frm.Sig.mkSlot some n Frm.Sig.simLate)).comp
                (Frm.narrow (Fin a.N) (Frm.Sig.Pub (Fin a.N) (Frm.Sig.Tors G L)) In HX HY Frm.Sig.toSub)).absorb
            T)) +
      match a.eng with
      | Frm.Arr.Eng.macs lam q => ↑q * (↑L)⁻¹ ^ lam
      | x => 0
-/
#guard_msgs in #check Frm.Arr.eddsa_field
/-- info: 'Frm.Arr.eddsa_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.eddsa_field

-- The same for two-round EdDSA over verified sums on the ordinary dealer, with at most f corrupt parties, sets of at least f+1
-- distinct parties and n deliveries: forgery is at most the reduction's EUF-CMA advantage plus n·L^(−λ), where L is the
-- length of the list of all scalars.
/--
info: Frm.Arr.eddsa_two {G In HX HY : Type} [Frm.Mod Int G] {L : Nat} [NeZero L] [Arith.PrimeMod L] (g : G)
  (hg : Frm.Mod.smul (↑L) g = 0) (gen : Skel.Dist (Fin L)) (enc : G → G → In → HX) (chal : HY → Int) (κ : Int)
  {Pt : Type} {lam : Nat} (P : Frm.Pol Pt) (m n : Nat) {uY : List HY} {f : Nat} {pt inv : Pt → Arith.ZP L}
  {Q : List Pt → Prop} (U : Frm.Mac.Vs.Lists Pt (Arith.ZP L) (Arith.ZP L) (Frm.Sig.Tors G L × Arith.ZP L) lam (m + 1))
  (hY : uY ≠ []) {bad : List Pt} (h : Frm.Dl.Few f pt inv bad P.cor) (hQ : ∀ (W : List Pt), Q W → Frm.Dl.Big (f + 1) W)
  (T :
    Skel.Prog
      (Frm.SH Pt In HX ⊕
        Pt × Frm.Act Nat In ⊕
          (Frm.Mac.Vs.VQ Pt (Frm.Lab Nat In) (Arith.ZP L) (Frm.Sig.Tors G L × Arith.ZP L) lam ⊕
              ((Frm.Lss.Dlv Pt Pt (Frm.Req Pt (Frm.Lab Nat In) (Arith.ZP L) (Frm.Sig.Tors G L × Arith.ZP L))
                      (Frm.Mac.Vs.Au Pt lam (Arith.ZP L)) (Frm.Mac.Vs.Au Pt lam (Frm.Sig.Tors G L × Arith.ZP L)) ⊕
                    Pt ×
                      Frm.Sum.GReq Pt (Frm.Req Pt (Frm.Lab Nat In) (Arith.ZP L) (Frm.Sig.Tors G L × Arith.ZP L))
                        (Frm.Mac.Vs.Au Pt lam (Arith.ZP L)) (Frm.Mac.Vs.Au Pt lam (Frm.Sig.Tors G L × Arith.ZP L))) ⊕
                  ((Nat × Pt ⊕ Frm.Std.SA Pt) ⊕ Unit) ⊕
                    Frm.Sum.Naming Pt (Frm.Req Pt (Frm.Lab Nat In) (Arith.ZP L) (Frm.Sig.Tors G L × Arith.ZP L))
                      (Frm.Mac.Vs.Au Pt lam (Arith.ZP L)) (Frm.Mac.Vs.Au Pt lam (Frm.Sig.Tors G L × Arith.ZP L))) ⊕
                Unit) ⊕
            HX)
      (Frm.SB (Frm.Sig.Pub Pt (Frm.Sig.Tors G L)) HY ⊕
        Unit ⊕
          (Frm.Mac.Vs.VA (Arith.ZP L) (Arith.ZP L) lam ⊕
              ((Bool ⊕ Option (Frm.Mac.Vs.Au Pt lam (Frm.Sig.Tors G L × Arith.ZP L))) ⊕
                  ((Option (Pt → Frm.Mac.Vs.Au Pt lam (Arith.ZP L)) ⊕ Frm.Sig.Pub Pt (Frm.Sig.Tors G L) ⊕ Bool) ⊕
                      List
                        (Pt ×
                          Frm.Lss.Msg Pt Pt (Frm.Req Pt (Frm.Lab Nat In) (Arith.ZP L) (Frm.Sig.Tors G L × Arith.ZP L))
                            (Frm.Mac.Vs.Au Pt lam (Arith.ZP L))
                            (Frm.Mac.Vs.Au Pt lam (Frm.Sig.Tors G L × Arith.ZP L)))) ⊕
                    Unit) ⊕
                List (Pt × Frm.Req Pt (Frm.Lab Nat In) (Arith.ZP L) (Frm.Sig.Tors G L × Arith.ZP L))) ⊕
            HY)
      (Pt × In × G × Fin L)) :
  have S := Frm.Sig.eddsaSub g hg gen enc chal;
  Frm.forge P true (Frm.Sig.eddsaVf g enc chal κ) (Frm.Mac.Vs.twoOrdinary S P m n uY f pt inv Q U) T ≤
    Frm.cma (Frm.Sig.eddsaAlg g hg gen enc chal Pt) (Frm.Sig.eddsaVf g enc chal κ) uY
        (Frm.Ev.toCma
          (((Frm.Mac.Vs.twoSimO S P m n f pt inv Q U bad).comp
                (Frm.narrow Pt (Frm.Sig.Pub Pt (Frm.Sig.Tors G L)) In HX HY Frm.Sig.toSub)).absorb
            T)) +
      ↑n * (↑U.fld.length)⁻¹ ^ lam
-/
#guard_msgs in #check Frm.Arr.eddsa_two
/-- info: 'Frm.Arr.eddsa_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.eddsa_two

-- For a valid one-time configuration, neither conditional nor of depth one, with u listing K once and g₂ ≠ 0, two-round
-- threshold BBS on presignatures (ρ, ρx, e, s) realizes the oracle for ((x+e)⁻¹B(m,H(m),s), e, s) on accepted inputs, also for
-- each fixed key, with the MPC layer's error, over a δ-realizing Shamir dealer or the concrete one (δ = 0).
/--
info: Frm.Arr.bbs_std_pick {K G G₂ In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {a : Frm.Arr.Arr}
  (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a) (n : Nat)
  (E : Frm.Arr.Env a K (Frm.Inv.V K) (Frm.Inv.W K G)) {uY : List HY} (hU : uY ≠ []) {u : List K} (pt : In → HX)
  (hu : Frm.Inv.All u) {g₂ : G₂} (hg : g₂ ≠ 0) (hd : a.cls.depthOne = false) (B : In → HY → K → G) :
  Frm.Arr.GivesStd hf w n E (Frm.Inv.bbs u g₂ pt B) (fun x => x.fst) uY 0
-/
#guard_msgs in #check Frm.Arr.bbs_std_pick
/-- info: 'Frm.Arr.bbs_std_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.bbs_std_pick

-- For a valid one-time configuration without conditional release, one-round threshold BBS+ on presignatures (e, s, (x+e)⁻¹,
-- (x+e)⁻¹s) realizes the oracle for ((x+e)⁻¹(B(m, the hash of m)+sH), e, s) on accepted inputs, also for each fixed key. The
-- error is the MPC layer's (δ, or the cap on deliveries times the MAC error with MACs), over a δ-realizing Shamir dealer or the
-- concrete one (δ = 0).
/--
info: Frm.Arr.bbsOne_std_pick {K G G₂ In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {a : Frm.Arr.Arr}
  (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a) (n : Nat)
  (E : Frm.Arr.Env a K (Frm.Inv.V K) (Frm.Inv.W K G)) {uY : List HY} (hU : uY ≠ []) {u : List K} (pt : In → HX)
  (g₂ : G₂) (B : In → HY → G) (H : G) : Frm.Arr.GivesStd hf w n E (Frm.Inv.bbsPlus u g₂ pt B H) (fun x => x.fst) uY 0
-/
#guard_msgs in #check Frm.Arr.bbsOne_std_pick
/-- info: 'Frm.Arr.bbsOne_std_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.bbsOne_std_pick

-- For a valid one-time configuration without conditional release, with u listing K once and g₂ ≠ 0, one-round threshold
-- Boneh–Boyen/Dodis–Yampolskiy on presignatures (ρ, ρx) opens (ρ(x+sc), ρg) and realizes the oracle for (x+sc(m,H(m)))⁻¹g on
-- accepted inputs, also for each fixed key, with the MPC layer's error, over a δ-realizing Shamir dealer or the concrete one (δ
-- = 0).
/--
info: Frm.Arr.bb_std_pick {K G G₂ In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {a : Frm.Arr.Arr}
  (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a) (n : Nat)
  (E : Frm.Arr.Env a K (Frm.Inv.V K) (Frm.Inv.W K G)) {uY : List HY} (hU : uY ≠ []) {u : List K} (pt : In → HX)
  (hu : Frm.Inv.All u) {g₂ : G₂} (hg : g₂ ≠ 0) (g : G) (sc : In → HY → K) :
  Frm.Arr.GivesStd hf w n E (Frm.Inv.bb u g₂ pt g sc) (fun x => x.fst) uY 0
-/
#guard_msgs in #check Frm.Arr.bb_std_pick
/-- info: 'Frm.Arr.bb_std_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.bb_std_pick

-- Threshold LMS, n one-time records, dealer of uniform Shamir sharings (filler 0, coefficients uniform over all tables); valid
-- one-time configuration not of depth one, without conditional release: forgery on an unaccepted input is at most a reduction's
-- advantage in the LMS game where the adversary picks each signature's leaf, once per leaf, plus the cap on deliveries times
-- ε(λ) for MACs with independent keys, else 0. The verifier is arbitrary and the same in both games.
/--
info: Frm.Pre.Lms.dealt {h p w : Nat} {V In HX HY : Type} (L : Frm.Pre.Lms h p w V In HX HY)
  (ver : Frm.Pre.Lms.Ver h p V In HX HY) {K : Type} [Lean.Grind.CommRing K] [Frm.Mod K V] {a : Frm.Arr.Arr}
  (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ Frm.Arr.Form.gated) (hd : a.cls.depthOne = false)
  (W : Frm.Arr.World a) (n : Nat) (h0 : L.v0 = 0) (E : Frm.Arr.Env a K (Frm.Pre.Pl h p w → V) (Frm.Pre.Pl h p w → V))
  {uY : List HY} (hY : uY ≠ []) {u : List (Frm.Pre.Pl h p w → V)} (hn : u.Nodup)
  (hm : ∀ (x : Frm.Pre.Pl h p w → V), x ∈ u)
  (hV : ∀ (lam n : Nat), a.eng = Frm.Arr.Eng.macs lam n → Frm.Mac.Indep (E.keys lam) lam)
  (T :
    Skel.Prog
      (Frm.SH (Fin a.N) In HX ⊕
        (Frm.Dl.onDealer W E (L.sel.src (Fin a.N) n) (Frm.Dl.preBorn (L.sel.two (Fin a.N)) Frm.Pre.mkS n)
            (L.sel.prg (Fin a.N)) uY u (fun e => ⋯.elim) fun e => ⋯.elim).A')
      (Frm.SB (Frm.Pre.SPb (Fin a.N) V V) HY ⊕
        (Frm.Dl.onDealer W E (L.sel.src (Fin a.N) n) (Frm.Dl.preBorn (L.sel.two (Fin a.N)) Frm.Pre.mkS n)
            (L.sel.prg (Fin a.N)) uY u (fun e => ⋯.elim) fun e => ⋯.elim).C')
      (Fin a.N × In × Frm.Pre.LSig h p V)) :
  let s :=
    Frm.Dl.onDealer W E (L.sel.src (Fin a.N) n) (Frm.Dl.preBorn (L.sel.two (Fin a.N)) Frm.Pre.mkS n)
      (L.sel.prg (Fin a.N)) uY u (fun e => ⋯.elim) fun e => ⋯.elim;
  Frm.forge (Frm.Arr.target a W) true (Frm.Pre.Lms.vf ver) s.R T ≤
    L.euf ver uY
        (L.toEuf
          (Frm.Pre.toPre
            ((s.σ.comp (Frm.Pre.simPre (L.sel.prg (Fin a.N)) (Frm.Arr.target a W) Frm.Pre.mkS n Frm.Pre.selSim)).absorb
              T))) +
      (Frm.Arr.err a E 0 + 0)
-/
#guard_msgs in #check Frm.Pre.Lms.dealt
/-- info: 'Frm.Pre.Lms.dealt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Pre.Lms.dealt

-- Fix a valid configuration other than conditional release, a standard program ε-simulatable from the output, and a key k in
-- Gen's support. On the standard source fixed at k with n records, the protocol realizes F_alg at k with error δ+nε over any
-- dealer δ-realizing the ideal one; over the ordinary dealer and finite X, nε. MAC layers replace δ by the cap on deliveries
-- times the MAC error.
/--
info: Frm.Arr.gives_key {K Pb In Sl X O Out HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} (hv : a.valid = true) (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a)
  (E : Frm.Arr.Env a K X O) {uY : List HY} {ε : Rat} (n : Nat) (hU : uY ≠ []) (hε : 0 ≤ ε) {k : X}
  {Γ : Frm.Prg (Fin a.N) Pb In Sl X O HX HY} (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ) {F : Frm.Alg X Pb In Out HX HY}
  {D : X → Skel.Dist X} {mk : List (Fin a.N) → Pb} {idx : Sl → Option Nat} {d : Nat}
  {sim : Sl → List Pb → In → Out → Skel.Prog HX HY (List O)} (hs : Frm.Std.Shape Γ idx d)
  (ho : Frm.Std.OutSim Γ F D mk idx d uY sim ε) (hk : F.gen.Supp k) :
  Frm.Arr.Gives a hf w E Γ uY (Frm.Std.stdSrc (Skel.Dist.pure k) F.pub D mk n) (↑n * ε)
    (Frm.Std.simStd Γ (Frm.Arr.target a w) mk idx n sim) ((F.at k).res (Frm.Arr.target a w) Γ.once uY)
-/
#guard_msgs in #check Frm.Arr.gives_key
/-- info: 'Frm.Arr.gives_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.gives_key

-- Fix a valid configuration other than conditional release, an ε-simulatable one-time program with slot d naming the key and
-- record d+1, and a key k in Gen's support. On the presignature source fixed at k with n records, the protocol realizes the
-- scheme with presignatures at k with error δ+nε over a δ-realizing dealer; nε over the ordinary dealer for finite X; MAC
-- layers use the cap on deliveries times the MAC error for δ.
/--
info: Frm.Arr.gives_pre_key {K Pb Pp In X O Out HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K O]
  {a : Frm.Arr.Arr} (hv : a.valid = true) (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a)
  (E : Frm.Arr.Env a K X O) {uY : List HY} {ε : Rat} (n : Nat) (hU : uY ≠ []) (hε : 0 ≤ ε) {k : X}
  {Γ : Frm.Prg (Fin a.N) Pb In Nat X O HX HY} (hΓ : Frm.Arr.Fits a K (Frm.Lin K) Γ)
  {F : Frm.Pre.Two X Pb Pp In Out HX HY} {mk : List (Fin a.N) → Pp → Pb} {d : Nat}
  {sim : Nat → List Pb → In → Out → Skel.Prog HX HY (List O)} (hs : Frm.Pre.Shape Γ d)
  (ho : Frm.Pre.FinSim Γ F mk d uY sim ε) (hk : F.gen.Supp k) :
  Frm.Arr.Gives a hf w E Γ uY (Frm.Pre.preSrc (F.at k) mk n) (↑n * ε) (Frm.Pre.simPre Γ (Frm.Arr.target a w) mk n sim)
    (Frm.Pre.preRes (F.at k) (Frm.Arr.target a w) uY)
-/
#guard_msgs in #check Frm.Arr.gives_pre_key
/-- info: 'Frm.Arr.gives_pre_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.gives_pre_key

-- For Schnorr with published commitment φ(k₁) and second nonce k₂, in a valid one-time configuration of depth other than one,
-- run as the echo or late-set protocol over a layer δ-realizing F_open. If the adversary makes at most q hash calls and
-- activations, s of them activations, forgery on an unaccepted input is at most key-only forgery + s(q+1+s)pr + δ.
/--
info: Frm.Arr.seed_on {K X Y In HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true)
  (hd : a.cls.depthOne = false) (w : Frm.Arr.World a) (n : Nat) {uY : List HY} (hU : uY ≠ []) {pr δ : Rat}
  (F : S.Fit pr)
  {l :
    Frm.Arr.Pack (Frm.BH (Fin a.N) (Frm.Lab Nat In) X (Y × X)) (Frm.BB (Frm.Sig.Pub (Fin a.N) Y) (Y × X))
      (Frm.BN (Fin a.N) (Frm.Lab Nat In) X (Y × X) ⊕ Frm.Sig.SA (Fin a.N))
      (Frm.BD (Fin a.N) (Frm.Lab Nat In) X (Y × X) ⊕ Option Y)}
  (hl : l.Ok δ ((Frm.box (Frm.Arr.par a w K (Frm.Arr.Big a))).on (Frm.Sig.src S Frm.Sig.even n)))
  (T :
    Skel.Prog
      (Frm.SH (Fin a.N) In HX ⊕ (Frm.Arr.formOn a w (Frm.Sig.seeded S) uY (Frm.Arr.par a w K (Frm.Arr.Big a)) l).A')
      (Frm.SB (Frm.Sig.Pub (Fin a.N) Y) HY ⊕
        (Frm.Arr.formOn a w (Frm.Sig.seeded S) uY (Frm.Arr.par a w K (Frm.Arr.Big a)) l).C')
      (Fin a.N × In × Y × X))
  {q s : Nat} :
  let p := Frm.Arr.formOn a w (Frm.Sig.seeded S) uY (Frm.Arr.par a w K (Frm.Arr.Big a)) l;
  have c := Frm.Arr.weighOn a w (Frm.Sig.seeded S) uY (Frm.Arr.par a w K (Frm.Arr.Big a)) l;
  Skel.Prog.Budget (Frm.Arr.hashes (c 1 1)) T q →
    Skel.Prog.Budget (Sum.elim (fun x => 0) (c 1 0)) T s →
      Frm.forge (Frm.Arr.pol a w) true S.vf p.R T ≤
        Frm.Sig.ko S uY (Frm.Sig.toKo S (Frm.Arr.pol a w) uY n (p.σ.absorb T)) + ↑(s * (q + 1 + s)) * pr + δ
-/
#guard_msgs in #check Frm.Arr.seed_on
/-- info: 'Frm.Arr.seed_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.seed_on

-- For a valid one-time configuration of depth above one, MAC openings whose layer stops after k deliveries with independent
-- keys, and the ordinary dealer, threshold Σ-signing with masked seeded nonces is forged with probability at most an explicit
-- reduction's key-only forgery plus s(q+1+s)·pr + k·ε(λ), where q bounds hash queries, s activations, and pr the mask hitting a
-- commitment.
/--
info: Frm.Arr.seed_macs {K X Y In HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y]
  (S : Frm.Sig.Sigma K X Y In HX HY) {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true)
  (hd : a.cls.depthOne = false) (w : Frm.Arr.World a) (E : Frm.Arr.Env a K X (Y × X)) {lam k : Nat}
  (he : a.eng = Frm.Arr.Eng.macs lam k) (hV : Frm.Mac.Indep (E.keys lam) lam) (n : Nat) {uY : List HY} (hU : uY ≠ [])
  {pr : Rat} (F : S.Fit pr) {u : List X} (hn : u.Nodup) (hm : ∀ (x : X), x ∈ u)
  (T :
    Skel.Prog
      (Frm.SH (Fin a.N) In HX ⊕
        (Frm.Dl.macsDealt w E (Frm.Sig.src S Frm.Sig.even n) (Frm.Dl.sigBorn S Frm.Sig.even n) (Frm.Sig.seeded S) uY u
            lam k).A')
      (Frm.SB (Frm.Sig.Pub (Fin a.N) Y) HY ⊕
        (Frm.Dl.macsDealt w E (Frm.Sig.src S Frm.Sig.even n) (Frm.Dl.sigBorn S Frm.Sig.even n) (Frm.Sig.seeded S) uY u
            lam k).C')
      (Fin a.N × In × Y × X))
  {q s : Nat} :
  let p :=
    Frm.Dl.macsDealt w E (Frm.Sig.src S Frm.Sig.even n) (Frm.Dl.sigBorn S Frm.Sig.even n) (Frm.Sig.seeded S) uY u lam k;
  have c :=
    Frm.Arr.weighOn a w (Frm.Sig.seeded S) uY (Frm.Arr.par a w K (Frm.Arr.Big a))
      { A' := Frm.Mac.EA (Fin a.N) (Fin a.N) (Frm.Lab Nat In) X (Y × X) (Nat × Fin a.N ⊕ Frm.Sig.SA (Fin a.N)),
        C' :=
          Frm.Mac.EC (Fin a.N) (Fin a.N) (Frm.Lab Nat In) X (Y × X) (Frm.Mac.Peek (Fin a.N) (Fin a.N) K X ⊕ Option Y),
        R :=
          Frm.Mac.engine (Frm.Arr.sh a w E) (Frm.Arr.par a w K (Frm.Arr.Big a)) lam k
            (Frm.Mac.dealer (Frm.Arr.sh a w E) (Frm.Arr.cor a w) (E.keys lam)
              (Frm.Mac.dealLaw (Frm.Lss.coins K (Skel.Dist.unif u) a.deg)
                (Frm.Mac.betaLaw K (List.finRange a.N) (List.finRange a.N) u lam))
              (Frm.Dl.sigBorn S Frm.Sig.even n)),
        σ :=
          (((Frm.Mac.dealSim (Frm.Arr.sh a w E) (Frm.Arr.cor a w) (E.keys lam)
                        (Frm.Mac.dealLaw (Frm.Lss.coins K (Skel.Dist.unif u) a.deg)
                          (Frm.Mac.betaLaw K (List.finRange a.N) (List.finRange a.N) u lam))
                        (Frm.Dl.sigBorn S Frm.Sig.even n).born).left
                    Unit (List (Fin a.N × Frm.Mac.Msg (Fin a.N) (Fin a.N) (Frm.Lab Nat In) X (Y × X)))).right
                (Frm.Mac.Dlv (Fin a.N) (Fin a.N) (Frm.Lab Nat In) X (Y × X)) Bool).comp
            (Frm.Mac.sim (Frm.Arr.sh a w E) (Frm.Arr.cor a w) lam k (fun x => none, none) (Frm.Sig.SA (Fin a.N))
              (Option Y)) };
  Skel.Prog.Budget (Frm.Arr.hashes (c 1 1)) T q →
    Skel.Prog.Budget (Sum.elim (fun x => 0) (c 1 0)) T s →
      Frm.forge (Frm.Arr.pol a w) true S.vf p.R T ≤
        Frm.Sig.ko S uY (Frm.Sig.toKo S (Frm.Arr.pol a w) uY n (p.σ.absorb T)) + ↑(s * (q + 1 + s)) * pr +
          ↑k * E.eps lam
-/
#guard_msgs in #check Frm.Arr.seed_macs
/-- info: 'Frm.Arr.seed_macs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.seed_macs

-- Take a valid one-time configuration of depth above one without conditional release, a nonempty hash range, and at most t
-- nonces of nz u per value of r. Threshold ECDSA on the standard source with n nonces then realizes the oracle drawing k
-- uniformly from nonces with r, s ≠ 0, also for each fixed key. The error is 2nt/|nz u| plus δ for a dealer realizing with
-- error δ, or 0 for the ordinary dealer; MAC openings with ℓ deliveries replace δ by ℓ·ε(λ).
/--
info: Frm.Arr.ecdsaStd_pick {K G In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] {a : Frm.Arr.Arr} (hv : a.valid = true)
  (ho : a.cls.once = true) (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a) (n : Nat)
  (E : Frm.Arr.Env a K (Frm.Inv.V K) (Frm.Inv.W K G)) {uY : List HY} (hU : uY ≠ []) {u : List K} (pt : In → HX)
  (hd : a.cls.depthOne = false) (g : G) (conv : G → K) (hs : HY → K) {t : Nat} (ht : Frm.Inv.Fibres u g conv t) :
  Frm.Arr.GivesStd hf w n E (Frm.Inv.ecdsaStd u g conv pt hs) (fun x => x.fst) uY (2 * Frm.Inv.slotErr u t)
-/
#guard_msgs in #check Frm.Arr.ecdsaStd_pick
/-- info: 'Frm.Arr.ecdsaStd_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.ecdsaStd_pick

-- In every valid one-time configuration without conditional release, threshold Boneh–Boyen signing on the standard source with
-- n slots (x, y uniform nonzero, g₂ ≠ 0) realizes the signing oracle that redraws t until x+ty+h ≠ 0. This holds for any
-- realizing dealer, the ordinary dealer, and each fixed key. The error is n/|K| plus δ (the dealer's error, 0 for the ordinary
-- dealer), or k·ε(λ) for MAC openings capped at k deliveries.
/--
info: Frm.Arr.bbStd_std_pick {K G G₂ In HX HY : Type} [Lean.Grind.Field K] [Frm.Mod K G] [Frm.Mod K G₂] {a : Frm.Arr.Arr}
  (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a) (n : Nat)
  (E : Frm.Arr.Env a K (Frm.Inv.V K) (Frm.Inv.W K G)) {uY : List HY} (hU : uY ≠ []) {u : List K} (pt : In → HX)
  (hu : Frm.Inv.All u) {g₂ : G₂} (hg : g₂ ≠ 0) (g : G) (sc : In → HY → K) :
  Frm.Arr.GivesStd hf w n E (Frm.Inv.bbStd u g₂ pt g sc) (fun v => (v.fst, v.snd.fst)) uY (↑u.length)⁻¹
-/
#guard_msgs in #check Frm.Arr.bbStd_std_pick
/-- info: 'Frm.Arr.bbStd_std_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.bbStd_std_pick

-- Take a valid one-time configuration without conditional release, the ordinary dealer (independent MAC keys if MACs are used),
-- decryption linear in the key, and a standard source with n flooding noises over ℓ generators. Lattice decryption with any
-- guard realizes F_alg one-sidedly, with error the configuration's error plus n·ℓ·b/B plus the probability that the adversary
-- with the simulators, against an unchecked oracle, passes the guard on a ciphertext whose noise is not b-small.
/--
info: Frm.Arr.lat_guarded {K S O Ct M Pr Pb HX HY : Type} [Lean.Grind.CommRing K] [Frm.Mod K O] [Frm.Mod K S]
  {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ Frm.Arr.Form.gated)
  (w : Frm.Arr.World a) (n : Nat) (L : Frm.Ev.Lat S O Ct M Pr Pb HX HY) (hL : Frm.Ev.Lat.Linear K L)
  (who : Pb → Option (List (Fin a.N))) (mk : List (Fin a.N) → Pb) (E : Frm.Arr.Env a K (S × O) O) {uY : List HY}
  (hU : uY ≠ []) {u : List (S × O)} (hn : u.Nodup) (hm : ∀ (x : S × O), x ∈ u)
  (hV : ∀ (lam n : Nat), a.eng = Frm.Arr.Eng.macs lam n → Frm.Mac.Indep (E.keys lam) lam) {α : Type} :
  have N := Frm.Ev.Lat.gev K L;
  have p :=
    Frm.Dl.onDealer w E (N.src mk n) (Frm.Dl.stdBorn N.gen N.pub (fun x => N.noise) mk n) (N.prg who 0) uY u
      (fun e => ⋯.elim) fun e => ⋯.elim;
  ∀ (T : Skel.Prog (Frm.SH (Fin a.N) (Ct × O × Pr) HX ⊕ p.A') (Frm.SB Pb HY ⊕ p.C') α),
    have T' := (Frm.Std.simStd (N.prg who 0) (Frm.Arr.target a w) mk some n N.sim).absorb (p.σ.absorb T);
    Skel.Close (Frm.Arr.err a E 0 + ↑n * L.err + Frm.Std.unsound N.alg uY (Frm.Std.Passes N.good) (Frm.Std.toAsk T'))
      (T.out p.R.sys) (T'.out (N.alg.res (Frm.Arr.target a w) true uY).sys)
-/
#guard_msgs in #check Frm.Arr.lat_guarded
/-- info: 'Frm.Arr.lat_guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.lat_guarded

-- For a valid one-time configuration without conditional release on the ordinary dealer (finite values, independent MAC keys),
-- linear lattice decryption under any guard is F_alg up to the configuration's error plus n·ℓ·b/B, one-sidedly, for each
-- distinguisher that reads the key pk at a party and, whatever the other answers are, has honest parties approve only inputs in
-- U(pk), if these inputs are good for each key with public key pk.
/--
info: Frm.Arr.lat_within {K S O Ct M Pr Pb HX HY : Type} {a : Frm.Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true)
  (hf : a.form ≠ Frm.Arr.Form.gated) (w : Frm.Arr.World a) [Lean.Grind.CommRing K] [Frm.Mod K O] [Frm.Mod K S] (n : Nat)
  (L : Frm.Ev.Lat S O Ct M Pr Pb HX HY) (hL : Frm.Ev.Lat.Linear K L) (who : Pb → Option (List (Fin a.N)))
  (mk : List (Fin a.N) → Pb) (E : Frm.Arr.Env a K (S × O) O) {uY : List HY} (hU : uY ≠ []) {u : List (S × O)}
  (hn : u.Nodup) (hm : ∀ (x : S × O), x ∈ u)
  (hV : ∀ (lam n : Nat), a.eng = Frm.Arr.Eng.macs lam n → Frm.Mac.Indep (E.keys lam) lam) {U : Pb → Ct × O × Pr → Prop}
  {α : Type} :
  have N := Frm.Ev.Lat.gev K L;
  have p :=
    Frm.Dl.onDealer w E (N.src mk n) (Frm.Dl.stdBorn N.gen N.pub (fun x => N.noise) mk n) (N.prg who 0) uY u
      (fun e => ⋯.elim) fun e => ⋯.elim;
  (∀ (k : S × O) (c : Ct × O × Pr), N.gen.Supp k → U (N.pub k) c → N.good k c) →
    ∀ (T : Skel.Prog (Frm.SH (Fin a.N) (Ct × O × Pr) HX ⊕ p.A') (Frm.SB Pb HY ⊕ p.C') α),
      (∀ (y : Pb), Frm.Std.Within (Frm.Arr.target a w) (U y) y T) →
        Skel.Close (Frm.Arr.err a E 0 + ↑n * L.err) (T.out p.R.sys)
          (((Frm.Std.simStd (N.prg who 0) (Frm.Arr.target a w) mk some n N.sim).absorb (p.σ.absorb T)).out
            (N.alg.res (Frm.Arr.target a w) true uY).sys)
-/
#guard_msgs in #check Frm.Arr.lat_within
/-- info: 'Frm.Arr.lat_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Arr.lat_within

-- Threshold ECDSA with presignature R = r·g and k = r⁻¹ runs over a finite field K on the masked dealer in any valid
-- configuration with conditional release. It opens 0, then hs(m)k + t and conv(R)·kx − t for a uniform mask t, the last under
-- conditional release. Its forgery probability is at most the presignature-game advantage of the composed simulator reduction,
-- without loss.
/--
info: Frm.Inv.ecdsa_masked {K G In HX HY Sg : Type} [Lean.Grind.Field K] [Frm.Mod K G] {u : List K} (g : G) (conv : G → K)
  (pt : In → HX) (hs : HY → K) (n : Nat) (hu : Frm.Arr.Lists u) {a : Frm.Arr.Arr} (hv : a.valid = true)
  (hg : a.form = Frm.Arr.Form.gated) (hd : a.cls.depthOne = false) (w : Frm.Arr.World a)
  (E : Frm.Arr.Env a K ((K × K) × K) K) (Q : Frm.Arr.Gate a K In Nat ((K × K) × K) K E.pad)
  (hk : Q.kind = Frm.Sum.twoSums) (hm : Q.mask = Skel.Dist.unif u) {l : List (((K × K) × K) × Q.M)}
  (hl : Frm.Arr.Lists l) {uY : List HY} (hU : uY ≠ []) (vf : Frm.Inv.Pub (Fin a.N) G G → In → Sg → Skel.Prog HX HY Bool)
  (T :
    Skel.Prog
      (Frm.SH (Fin a.N) In HX ⊕
        (Frm.Arr.gatedOn a w E (Frm.Inv.ecdsaM conv pt hs n) uY Q
            (Frm.Dl.maskDealer w E
              (Frm.Sum.withMask (Frm.Pre.preSrc (Frm.Inv.ecdsaTwo u g conv pt hs) Frm.Inv.Pub.slot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn (Frm.Pre.preSrc (Frm.Inv.ecdsaTwo u g conv pt hs) Frm.Inv.Pub.slot n)
                (Frm.Dl.preBorn (Frm.Inv.ecdsaTwo u g conv pt hs) Frm.Inv.Pub.slot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              Q l)
            (Frm.Dl.maskSim w E
              (Frm.Sum.withMask (Frm.Pre.preSrc (Frm.Inv.ecdsaTwo u g conv pt hs) Frm.Inv.Pub.slot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn (Frm.Pre.preSrc (Frm.Inv.ecdsaTwo u g conv pt hs) Frm.Inv.Pub.slot n)
                (Frm.Dl.preBorn (Frm.Inv.ecdsaTwo u g conv pt hs) Frm.Inv.Pub.slot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              Q l)).A')
      (Frm.SB (Frm.Inv.Pub (Fin a.N) G G) HY ⊕
        (Frm.Arr.gatedOn a w E (Frm.Inv.ecdsaM conv pt hs n) uY Q
            (Frm.Dl.maskDealer w E
              (Frm.Sum.withMask (Frm.Pre.preSrc (Frm.Inv.ecdsaTwo u g conv pt hs) Frm.Inv.Pub.slot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn (Frm.Pre.preSrc (Frm.Inv.ecdsaTwo u g conv pt hs) Frm.Inv.Pub.slot n)
                (Frm.Dl.preBorn (Frm.Inv.ecdsaTwo u g conv pt hs) Frm.Inv.Pub.slot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              Q l)
            (Frm.Dl.maskSim w E
              (Frm.Sum.withMask (Frm.Pre.preSrc (Frm.Inv.ecdsaTwo u g conv pt hs) Frm.Inv.Pub.slot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              (Frm.Dl.maskBorn (Frm.Pre.preSrc (Frm.Inv.ecdsaTwo u g conv pt hs) Frm.Inv.Pub.slot n)
                (Frm.Dl.preBorn (Frm.Inv.ecdsaTwo u g conv pt hs) Frm.Inv.Pub.slot n)
                (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside)
              Q l)).C')
      (Fin a.N × In × Sg)) :
  let F := Frm.Inv.ecdsaTwo u g conv pt hs;
  let S :=
    Frm.Sum.withMask (Frm.Pre.preSrc F Frm.Inv.Pub.slot n) (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside;
  let Z :=
    Frm.Dl.maskBorn (Frm.Pre.preSrc F Frm.Inv.Pub.slot n) (Frm.Dl.preBorn F Frm.Inv.Pub.slot n)
      (Frm.Sum.each (Skel.Dist.unif u) 0 (n + 1)) Frm.Sum.beside;
  let p :=
    Frm.Arr.gatedOn a w E (Frm.Inv.ecdsaM conv pt hs n) uY Q (Frm.Dl.maskDealer w E S Z Q l)
      (Frm.Dl.maskSim w E S Z Q l);
  Frm.forge (Frm.Arr.target a w) true vf p.R T ≤
    Frm.Pre.preEuf F vf uY
      (Frm.Pre.toPre
        ((p.σ.comp
              ((Frm.Pre.simPre (Frm.Inv.ecdsaM conv pt hs n) (Frm.Arr.target a w) Frm.Inv.Pub.slot n Frm.Inv.simM).comp
                (Frm.Sum.extSim (Frm.Inv.extM u)))).absorb
          T))
-/
#guard_msgs in #check Frm.Inv.ecdsa_masked
/-- info: 'Frm.Inv.ecdsa_masked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Frm.Inv.ecdsa_masked

import Model.AR.Hot
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
open MM.Share (groups)
variable {K : Kem1}

structure AtRest (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (P : RProc K) (u : Msg) (ρ : Rec K) : Prop where
  core : Core c s x P u ρ
  anc : Anc σ P
  sent : P.round = 2 ∨ ∃ m hs, Sent c s x P m hs ρ ∧ Sealed c.U x P ∧ (look σ.recs (x.1.name P.sk)).isSome

theorem la_nf {c : Cx} {s : RWorld K} {x : SB K} {P : RProc K} (st : Static c s x P) : ¬ Corrupted c.U P.p := fun q => by
  have a := st.slot.2; rw [show (c.U.com P.p.1).cor P.p.2 = true from q] at a; cases a

def StWriteK (K : Kem1) : Prop := ∀ (c : Cx) (s : RWorld K) x σ z (h : Nat) P u ρ cs xr sum rc th ok e, RInv c s x σ z →
  s.procs[h]? = some P → AtRest c s x σ P u ρ → P.hd.kind = .keygen → P.cs = some cs → cs.length = 25 → Got c x P xr sum rc th →
  EchoOk c x P P.th .T P.sent (88, groups (P.at c.U).f 2048 + 86) xr ok e →
  KeyTie
    ⟨(valV (P.at c.U).G e (88, groups (P.at c.U).f 2048 + 86)).p,
      (valV (P.at c.U).G e (88, groups (P.at c.U).f 2048 + 86)).q.drop (groups (P.at c.U).f 2048)⟩ (cs.getD 22 .nil).sum (tieOf (cs.getD 23 .nil).word) →
  Tri c (Lost c.U) (rwrite c.U s h { P with cs := some (cs ++ [bare xr.x.com]), th := th } ρ.rid (keyOf c P cs e) (cs.getD 22 .nil).sum)
    (sWrite c.cd c.U c.cap c.nk c.cm σ h (eraseP { P with cs := some (cs ++ [bare xr.x.com]), th := th }) ρ.rid (cs ++ [bare xr.x.com])
      (keyOf c P cs e) ⟨bare xr.x.com, { xr.x.prv with ok := ok }⟩) x z (Rel c)
def StWriteR (K : Kem1) : Prop := ∀ (c : Cx) (s : RWorld K) x σ z (h : Nat) P u ρ xr sum rc th wd ok sd ω o cs fst k, RInv c s x σ z →
  s.procs[h]? = some P → AtRest c s x σ P u ρ → P.hd.kind = .reshare → P.hd.kh = some k → Took c x P ρ.rid xr sum rc th wd ok sd ω →
  (stepOf c P ω (inner P xr rc wd ok)).1 = .pass o cs fst →
  Tri c (Lost c.U)
    (rwrite c.U s h { P with th := th, t := (stepOf c P ω (inner P xr rc wd ok)).2, cs := some cs, out := o } ρ.rid k (cs.getD 2 .nil).sum)
    (sWrite c.cd c.U c.cap c.nk c.cm σ h (eraseP { P with th := th, t := (stepOf c P ω (inner P xr rc wd ok)).2, cs := some cs, out := o })
      ρ.rid cs k (inner P xr rc wd ok)) x z (Rel c)
noncomputable def readyOf (c : Cx) (P : RProc K) (cs : List Common) (cm : Common) (th : Y) (e : Id → Vec) : RProc K :=
  { P with cs := some (cs ++ [cm]), th := th, st := readLong ptP (P.at c.U).f (P.at c.U).G (fun j => (e j).p) 3840
           wh := readLong ptQ (P.at c.U).f (P.at c.U).G (fun j => (e j).q) (2048 * P.hd.K), unused := (c.U.par P.hd).codes cs
           phases := [], psk := [] }
def StReady (K : Kem1) : Prop := ∀ (c : Cx) (s : RWorld K) x σ z (h : Nat) P u ρ cs xr sum rc th ok e, RInv c s x σ z →
  s.procs[h]? = some P → AtRest c s x σ P u ρ → P.hd.kind = .batch → P.cs = some cs → cs.length = (c.U.par P.hd).k + 8 → Got c x P xr sum rc th →
  EchoOk c x P P.th .loaded P.sent (groups (P.at c.U).f 3840, groups (P.at c.U).f (2048 * P.hd.K)) xr ok e →
  let N := readyOf c P cs (bare xr.x.com) th e
  Tri c (Lost c.U) (still (s.put h N)) ((once σ ρ.rid P.i ⟨bare xr.x.com, { xr.x.prv with ok := ok }⟩).bind fun σ =>
    .ret (.quiet, { σ with w := σ.w.put h (eraseP N) })) x z (Rel c)
def StMark (K : Kem1) : Prop := ∀ (c : Cx) (s : RWorld K) x σ z (h : Nat) P u ρ xr sum rc th ok e k, RInv c s x σ z →
  s.procs[h]? = some P → AtRest c s x σ P u ρ → ρ.x = none → 3 ≤ P.round → Got c x P xr sum rc th →
  EchoOk c x P P.th .stored .nil (0, 0) xr ok e → P.key = some k →
  Tri c (Lost c.U) (.ret (.report P.p.1 P.th k P.name, { s.put h { P with dead := true } with marks := (P.p, P.th) :: s.marks }))
    (M.bind (if (ρ.rid, P.i) ∈ σ.marked then .ret σ else (idl (.reply (σ.proc ρ.rid P.i) ⟨bare xr.x.com, { xr.x.prv with ok := ok }⟩)).bind
        fun _ => .ret { σ with marked := (ρ.rid, P.i) :: σ.marked }) fun σ =>
      .ret (.report P.p.1 P.th k P.name,
        { σ with w := { σ.w.put h (eraseP { P with dead := true }) with marks := (P.p, P.th) :: σ.w.marks } })) x z (Rel c)

end E2E.AR

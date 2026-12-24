import Model.TR.AvV
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K]

noncomputable def newP (c : Cx) (σ : Sh K) (rid : Y) (P : RProc K) : Proc :=
  { p := partyI c σ rid P, hd := (σ.rid c.cap P.hd P.name rid).hd, name := termOf σ.names P.name, i := P.i, key := P.hd.kh
    link := fun _ => true, run := some (σ.num rid, fun _ => σ.num rid) }
noncomputable def badCalls (U : Setup) (P : RProc K) : List (Nat × Lab × Id × Id) :=
  (fcalls (U.par P.hd) P.i P.pk P.rk).filter fun e => (U.par P.hd).C (far P.i e)
structure JPre (c : Cx) (x : SB K) (σ : Sh K) (z : RW K) (P : RProc K) (rid : Y) (ω : Om) (p : Pin) (t : RunSt) : Prop where
  same : Same x z
  place : P.i ∈ (c.U.par P.hd).places ∧ (c.U.par P.hd).C P.i = false
  read : ∀ e ∈ badCalls c.U P, ∀ m, (ans x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2)).isSome ∧
    (readable (gkey x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2)) = true ∨
      gkey x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2) ∉ z.used ∨
      gkey x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2) ∈ z.known)
  new : look σ.hs (rid, P.i) = none
  eng : z.w.2.2.2[σ.num rid]? = some (some (c.U.par P.hd, ω, p, t)) ∧ t.join P.i = none
  idx : z.w.1.runs.idxOf? (σ.rid c.cap P.hd P.name rid) = some (σ.num rid)
  free : ¬ Taken z.w.1 (σ.rid c.cap P.hd P.name rid) P.i
  slot : (partyI c σ rid P).2.val < ((wide c.U c.cap).com (partyI c σ rid P).1).N ∧
    ((wide c.U c.cap).com (partyI c σ rid P).1).cor (partyI c σ rid P).2 = false
  admit : Admit (wide c.U c.cap) z.w.1 (partyI c σ rid P) (σ.rid c.cap P.hd P.name rid).hd (termOf σ.names P.name)
  pos : P.i = if P.hd.kind = .reshare ∧ (partyI c σ rid P).1 = (σ.rid c.cap P.hd P.name rid).hd.newDesc then newId (partyI c σ rid P).2
    else oldId (partyI c σ rid P).2
  kh : (P.hd.kind = .keygen → P.name = none) ∧ (P.hd.kind ≠ .keygen → P.hd.kh.isSome)
  quiet : z.w.1.okRun = []
  src : if Old P then ∃ d', z.w.1.disk (partyI c σ rid P) = some d' ∧ d'.link = (fun _ => true) ∧
    P.share = (if P.i ∈ (c.U.par P.hd).S then z.w.2.1.disk (partyI c σ rid P) else .nil) else P.share = .nil
structure JoinEff (c : Cx) (x : SB K) (σ : Sh K) (z : RW K) (P : RProc K) (rid : Y) (ω : Om) (p : Pin) (t : RunSt) (σ' : Sh K) (v : RW K) :
    Prop where
  sh : σ' = { σ with hs := ((rid, P.i), z.w.1.procs.length) :: σ.hs }
  rest : v.x = z.x ∧ v.used = z.used ∧ v.Γ = z.Γ
  known : (∀ k ∈ z.known, k ∈ v.known) ∧ ∀ k ∈ v.known, k ∈ z.known ∨ ∃ e ∈ badCalls c.U P, ∃ m,
    k = gkey x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2) ∧ readable k = false
  world : ∃ kn ω' p', Fetched x.1 rid (badCalls c.U P) kn ∧
    v.w = ({ z.w.1 with procs := z.w.1.procs ++ [newP c σ rid P] }, { z.w.2.1 with key := upd2 z.w.2.1.key (σ.num rid) P.i P.share },
      z.w.2.2.1, z.w.2.2.2.set (σ.num rid) (some (c.U.par P.hd, ω', p',
        { t with join := upd t.join P.i (some ⟨fun _ => true, kn, P.share⟩), tr := upd t.tr P.i [] }))) ∧
    Agree P.i ω p t ω' p' { t with join := upd t.join P.i (some ⟨fun _ => true, kn, P.share⟩), tr := upd t.tr P.i [] } ∧
    p'.b = p.b ∧ ∀ y, Reads P.i (fun _ => .inl ()) y → p'.s y = true

end E2E.TR

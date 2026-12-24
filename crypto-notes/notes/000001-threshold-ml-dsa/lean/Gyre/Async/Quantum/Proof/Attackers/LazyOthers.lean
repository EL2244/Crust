import Gyre.Async.Quantum.Proof.Attackers.LazyOthersCalc
open Gyre.Async.Hashed Common Quantum
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type}
variable {ok : Sd L → Prop} {c : C L} {μ₀ μ u w n ℓ : ℕ} {o : ((i : ι) → X i) → C L} {x : Proc ℕ (V L)} {s : Sd L}
section
variable (h : Rds ok c μ₀ μ o)
include h
theorem rd_join (F : Faults) {pid} (hl : short ℓ (.loc pid (.join s))) : Rd (ℓ * 2) fun t => (tab c (o t)).actJoin F x s := by
  refine Rd.bind₀ fun j _ => ?_
  have e : Rd (ℓ * 2) fun t => (tab c (o t)).shareFor F x s j := by
    unfold Ctx.shareFor
    cases ho : s.out with
    | none => exact Rd.const _
    | some q =>
      have r : Rd (ℓ * 2) fun t => (tab c (o t)).readShare x.party q j := by
        unfold Ctx.readShare
        cases hy : q.body.slots[j - 1]? with
        | none => exact Rd.const _
        | some y =>
          cases y with
          | shown z => exact Rd.of_all fun _ _ => rfl
          | encrypted r z =>
            have a := List.all_eq_true.1 (by simpa only [short, ho, Option.all_some] using hl) _ (List.mem_of_getElem? hy)
            exact (Rd.map (L := z.zipIdx) (fun y _ => (h.pad x.party q.sid j r y.2).comp fun a => y.1 - a)
              (by simpa using a)).comp some
      exact r.comp (Option.filter fun sh => (F .joinUnheld || x.has (.holds q)) && (F .joinAnyShare || c.sharePass F q j sh) &&
        (F .signBlank || decide (s.hd.kind ≠ .sign) || q.body.key.isSome))
  exact e.factor fun t t' e => by simp only [e]; rfl
theorem rd_ack (hx : Held ok x) : Rd (3 * 2) fun t => (tab c (o t)).actAck .none x s :=
  Rd.bind₀ fun j _ => Rd.bind₀ fun v hv =>
    (Rd.map (L := v.zipIdx) (fun y _ => (h.pad x.party s j x.life y.2).comp fun a => y.1 + a)
      (by simpa using hx.decoded s v hv)).comp fun z => if binaryOpenings v then Ctx.signObj x s (.ack s x.life z) else none
theorem rd_calc (hs : ∀ s, ok s → Sized c u w s) (hx : Held ok x) (au a) :
    Rd (w * 127 + 128 * μ₀) fun t => (tab c (o t)).actCalc .none au x a := by
  cases a with
  | toKings s st => exact Rd.of_all fun _ _ => (toKings_tab ..).trans (toKings_tab ..).symm
  | showPts s st => exact Rd.of_all fun _ _ => (showPts_tab ..).trans (showPts_tab ..).symm
  | kingSum s st => exact Rd.of_all fun _ _ => (kingSum_tab ..).trans (kingSum_tab ..).symm
  | digestEcho s st => exact Rd.of_all fun _ _ => (digestEcho_tab ..).trans (digestEcho_tab ..).symm
  | proofEcho s st run j => exact Rd.of_all fun _ _ => (proofEcho_tab ..).trans (proofEcho_tab ..).symm
  | part s st => exact (rd_part h hs hx st).mono (by omega)
  | check s st => exact (rd_check h hx st).mono (by omega)
  | take s st js => exact (rd_take h st js).mono (by omega)
  | endsShow s st run j => exact (rd_endsShow h hx st run j).mono (by omega)
  | mulKing s st js m => exact (rd_mulKing h hs hx st js m).mono (by omega)
  | mulSend s st salts => exact (rd_mulSend h hx st salts).mono (by omega)
  | _ => exact Rd.of_all fun _ _ => rfl
variable {D : ((i : ι) → X i) → Digs ℕ (V L)} (hD : RdD D)
include hD
theorem rd_realSend (hs : ∀ s, ok s → Sized c u w s) (hx : Held ok x) (st salts) :
    Rd (128 + 2 * μ₀) fun t => mulSend (D t) (tab c (o t)) x s st salts := by
  simp only [mulSend, gate_tab, myPt_tab, colsOn_tab, masksOn_tab, wires_tab, stepVals_tab, shapes_tab]
  refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := c.gate .none x s st 2) fun pub _ => ?_
  let cols := c.colsOn .none s pub st y.1 (c.myPt x s); let ms := c.masksOn .none s pub st y.1 (c.myPt x s)
  let ts (ω : ℕ → V L) := (List.range (s.f + 1)).map fun g => ms.getD g 0 + weighted ω (cols.map fun col => col.getD g 0)
  let pf (t) (hs) (ω : ℕ → V L) : Proof ℕ (V L) :=
    ⟨none, hs, ts ω, (o t).mulMasked s (c.shapes .none s pub.deals) pub st y.1 hs (ts ω) (c.wires .none s pub (c.myPt x s))⟩
  let hd (t) := s.positions.map fun k => (([] : List (V L)), (D t).vec s st y.1 k (Ctx.vecFor cols ms k, salts.getD (k - 1) 0))
  have a : Rd (128 * 1) hd := Rd.map (fun k _ => (hD.vec s st y.1 k _).comp fun v => (([] : List (V L)), v))
    (by simpa [Sid.positions] using (hs s (hx.live hy)).n)
  have e : Rd (128 * 1 + (μ₀ + μ₀)) fun t => pf t (hd t) ((o t).weight s pub.deals st y.1 (hd t)) :=
    Rd.app (fun t hs => pf t hs ((o t).weight s pub.deals st y.1 hs)) a fun t₀ =>
      Rd.app (fun t ω => pf t (hd t₀) ω) (h.weight s pub.deals st y.1 (hd t₀)) fun t₁ =>
        (h.mulMasked s _ pub st y.1 (hd t₀) _ _ (hx.live hy)).comp fun v => (⟨none, hd t₀, _, v⟩ : Proof ℕ (V L))
  refine (e.comp fun pf => if x.has (.fellBack s) && !x.provedIn s st 2 then
    some ({ facts := .used s st 2 pub :: .proved s st 2 y.1 pf ::
      if c.stepVals .none s pub st (c.myPt x s) = [] then (if (x.openedAt s st).isNone then [.opened s st []] else []) else
        toAll s y.1 (fun k => .mulVec st (Ctx.vecFor cols ms k) (salts.getD (k - 1) 0)) ++
          toAll s y.1 fun _ => .proof st pf } : Res ℕ (V L)) else none).mono (by omega)
theorem rd_realTake (st k ds m j) : Rd (1 + μ₀) fun t => takeVec (D t) (tab c (o t)) x s st k ds m j := by
  refine Rd.bind₀ fun pay _ => ?_
  cases pay with
  | mulVec _ xs salt =>
    refine Rd.bind₀ fun pf _ => ((hD.vec s st j k (xs, salt)).pair (h.weight s ds st j pf.hashes)).factor fun t t' e => ?_
    have w (t) : (tab c (o t)).weight = (o t).weight := rfl
    simp only [w, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  | _ => exact Rd.const _
theorem rd_realKing (hs : ∀ s, ok s → Sized c u w s) (hx : Held ok x) (st js m) :
    Rd (128 * (1 + μ₀)) fun t => mulKing (D t) (tab c (o t)) x s st js m := by
  simp only [mulKing, mulOn_tab]
  refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := c.mulOn .none x s st 2) fun pub _ => ?_
  have w (t) : (tab c (o t)).I = c.I := rfl
  simp only [w]
  refine rd_tested fun hb => rd_mapM (l := js)
    (fun j _ => (rd_realTake (x := x) (s := s) h hD st y.1 pub.deals m j).comp (Option.map fun z => (j, z))) ?_
  have := (hs s (hx.live hy)).f
  have e : js.length = 2 * s.f + 1 := of_decide_eq_true (Bool.and_eq_true_iff.1 hb).2
  omega
end
variable (L)
theorem others : Others L := fun _ _ ok c o u w μ₀ μ h hs _ _ au x pid b ℓ hx hb hl => by
  refine ⟨?_, fun s st e => ?_⟩
  · cases b with
    | deal a => exact (hb rfl).elim
    | arith a => exact (rd_calc h hs hx au a).mono (by omega)
    | attempts a => exact Rd.of_all fun _ _ => (attempt_tab c _ x au a).trans (attempt_tab c _ x au a).symm
    | out a =>
      cases a with
      | give s j => exact Rd.of_all fun _ _ => (give_tab ..).trans (give_tab ..).symm
      | ack s => exact (rd_ack h hx).mono (by omega)
      | _ => exact Rd.of_all fun _ _ => rfl
    | join s => exact (rd_join h _ hl).mono (by omega)
    | _ => exact Rd.of_all fun _ _ => rfl
  · rcases e with rfl | rfl
    · exact fun _ _ => (toKings_tab ..).trans (toKings_tab ..).symm
    · exact fun _ _ => (showPts_tab ..).trans (showPts_tab ..).symm
theorem realMul : RealMul L := fun _ _ _ _ _ _ _ _ _ h hs _ _ _ hD _ _ st hx =>
  ⟨fun salts => rd_realSend h hD hs hx st salts, fun js m => rd_realKing h hD hs hx st js m⟩
end Gyre.Async.Quantum.Lazy

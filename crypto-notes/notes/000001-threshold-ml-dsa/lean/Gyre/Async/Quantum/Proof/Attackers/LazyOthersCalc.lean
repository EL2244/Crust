import Gyre.Async.Quantum.Proof.Attackers.LazyOthersTab
open Common Quantum
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type}
variable {ok : Sd L → Prop} {c : C L} {μ₀ μ u w n : ℕ} {o : ((i : ι) → X i) → C L} {x : Proc ℕ (V L)} {s : Sd L}

theorem Held.live (hx : Held ok x) {y} (e : c.live x s = some y) : ok s := by
  unfold Ctx.live at e
  split at e
  exacts [hx.joined s y e, nomatch e]
theorem rd_mapM {α β : Type} {f : ((i : ι) → X i) → α → Option β} {l : List α} {k : ℕ} (h : ∀ a ∈ l, Rd n fun t => f t a)
    (hl : l.length ≤ k) : Rd (k * n) fun t => l.mapM (f t) :=
  Rd.list h hl fun t t' e => by
    clear h hl
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.mapM_cons, e a (by simp), ih fun b hb => e b (by simp [hb])]
theorem rd_tested {α β : Type} {a : ((i : ι) → X i) → Option α} {b : Bool} {g : α → β} (h : b = true → Rd n a) :
    Rd n fun t => (a t).bind fun z => if b then some (g z) else none := by
  cases b
  · exact Rd.of_all fun t t' => by cases a t <;> cases a t' <;> rfl
  · exact (h rfl).comp fun v => v.bind fun z => if true then some (g z) else none
variable (h : Rds ok c μ₀ μ o)
include h

theorem rd_part (hs : ∀ s, ok s → Sized c u w s) (hx : Held ok x) (st) : Rd (w * 127) fun t => (tab c (o t)).actPart .none x s st := by
  simp only [Ctx.actPart, gate_tab]
  refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := c.gate .none x s st 1) fun pub _ => ?_
  have z := hs s (hx.live hy)
  by_cases hm : c.modeOn .none s pub st = .mul
  swap
  · exact Rd.of_all fun t t' => by simp only [modeOn_tab, hm, decide_false, Bool.false_and, Bool.false_eq_true, if_false]
  let xs := c.stepVals .none s pub st (c.myPt x s); let ds := Ctx.dealersOn .none s pub
  let key (i l : ℕ) := (Ctx.keyHere .none x s pub y.1 (i, l)).getD 0
  have pads : ∀ v ∈ List.range xs.length, Rd (127 * 1) fun t =>
      (padPairs .none s.f ds (kingOf ds v) y.1).map ((tab c (o t)).padAt .none s st key y.1 v) := fun v _ =>
    Rd.map (fun p _ => Rd.ite (fun _ => h.strm _ _ _ _ _ _) fun _ => (h.strm _ _ _ _ _ _).comp fun a => -a) (by
      have := z.f
      simp only [padPairs, groupIn, groupOf, List.length_map]
      refine (List.length_filter_le _ _).trans ?_
      split <;> simp <;> omega)
  refine Rd.list pads (by simpa using z.step pub st _ hm) fun t t' e => ?_
  have same (k) : (tab c (o t)).partVals .none s st ds k y.1 xs key = (tab c (o t')).partVals .none s st ds k y.1 xs key := by
    refine List.map_congr_left fun v hv => ?_
    obtain ⟨hv, hk⟩ := List.mem_filter.1 hv
    have := e v hv
    rw [of_decide_eq_true hk] at this
    rw [this]; rfl
  simp only [stepVals_tab, myPt_tab, modeOn_tab]
  exact by simp only [xs, ds, key] at same; simp only [same]; rfl
theorem rd_check (hx : Held ok x) (st) : Rd (μ₀ + μ₀) fun t => (tab c (o t)).actCheck .none x s st := by
  simp only [Ctx.actCheck, mulOn_tab]
  refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := c.mulOn .none x s st 1) fun pub _ =>
    Rd.bind₀ (o := x.heldDigest s st) fun dg _ => ?_
  let η := c.shapeOn .none s pub; let xs := c.stepVals .none s pub st (c.myPt x s); let ws := c.wires .none s pub (c.myPt x s)
  let pt (ω : ℕ → V L) := weighted ω xs + ((List.range' 1 s.f).map fun i => (y.1 : V L) ^ i * ws (c.circ.nu s η st i)).sum
  have e : Rd (μ₀ + μ₀) fun t => (tab c (o t)).checkOn .none s pub st y.1 dg (c.myPt x s) := by
    simp only [Ctx.checkOn, Ctx.chkOn, wires_tab, stepVals_tab]
    exact Rd.app (fun t (ω : ℕ → V L) => (⟨some dg, [], [pt ω], if η.proved then (o t).chkMasked s η pub st y.1 dg (pt ω) ws
        else []⟩ : Proof ℕ (V L))) (h.digestW dg) fun t₀ =>
      (h.chkMasked s η pub st y.1 dg (pt ((o t₀).digestW dg)) ws (hx.live hy)).comp fun m =>
        (⟨some dg, [], [pt ((o t₀).digestW dg)], if η.proved then m else []⟩ : Proof ℕ (V L))
  exact e.comp fun pf => if false || !x.provedIn s st 1 then
    some ({ facts := .proved s st 1 y.1 pf :: toAll s y.1 fun _ => .check st pf } : Res ℕ (V L)) else none
theorem rd_take (st js) : Rd μ₀ fun t => (tab c (o t)).actTake .none x s st js := by
  simp only [Ctx.actTake, mulOn_tab]
  refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := c.mulOn .none x s st 1) fun pub _ =>
    Rd.bind₀ (o := x.heldDigest s st) fun dg _ => (h.digestW dg).factor fun t t' e => ?_
  have w (t) : (tab c (o t)).digestW (Ctx.weighed .none dg) = (o t).digestW dg := rfl
  simp only [w, e]
  rfl
theorem rd_endsShow (hx : Held ok x) (st run j) : Rd (3 * μ₀) fun t => (tab c (o t)).actEndsShow .none x s st run j := by
  simp only [Ctx.actEndsShow, mulOn_tab]
  refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := c.mulOn .none x s st run) fun pub _ =>
    Rd.bind₀ (o := x.heldProof s st run j) fun pf _ => ?_
  have e : Rd (3 * μ₀) fun t => (tab c (o t)).endsOn .none s pub st run j pf (c.myPt x s) := by
    simp only [Ctx.endsOn, wires_tab]
    let ws := c.wires .none s pub (c.myPt x s)
    exact Rd.ite
      (fun _ => Rd.map (fun k _ => (h.chkForms s (c.shapeOn .none s pub) pub st j pf k (hx.live hy)).comp fun φ => φ.ev ws) (by simp))
      fun _ => Rd.map (fun k _ => (h.mulForms s (c.shapes .none s pub.deals) pub st j pf k (hx.live hy)).comp fun φ => φ.ev ws)
        (by simp)
  refine e.factor fun t t' e => ?_
  have w (t) : (tab c (o t)).endsOn .none s pub st run (if Faults.none .endsAnyPosition then 1 else j) pf ((tab c (o t)).myPt x s) =
    (tab c (o t)).endsOn .none s pub st run j pf (c.myPt x s) := rfl
  simp only [w, e]
theorem rd_takeVec (st k D m j) : Rd μ₀ fun t => (tab c (o t)).takeVec .none x s st k D m j := by
  refine Rd.bind₀ fun pay _ => ?_
  cases pay with
  | mulVec _ xs salt =>
    refine Rd.bind₀ fun pf _ => (h.weight s D st j pf.hashes).factor fun t t' e => ?_
    have w (t) : (tab c (o t)).weight = (o t).weight := rfl
    simp only [w, e]
  | _ => exact Rd.const _
theorem rd_mulKing (hs : ∀ s, ok s → Sized c u w s) (hx : Held ok x) (st js m) :
    Rd (128 * μ₀) fun t => (tab c (o t)).actMulKing .none x s st js m := by
  simp only [Ctx.actMulKing, mulOn_tab]
  refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := c.mulOn .none x s st 2) fun pub _ => ?_
  have w (t) : (tab c (o t)).I = c.I := rfl
  simp only [w]
  refine rd_tested fun hb => rd_mapM (l := js)
    (fun j _ => (rd_takeVec (x := x) (s := s) h st y.1 pub.deals m j).comp (Option.map fun z => (j, z))) ?_
  have := (hs s (hx.live hy)).f
  have e : js.length = 2 * s.f + 1 := of_decide_eq_true (Bool.and_eq_true_iff.1 hb).2
  omega
theorem rd_mkProof (hk : ok s) (ys pub st j cols ms ws salts) :
    Rd (μ₀ + μ₀) fun t => (tab c (o t)).mkProof s ys pub st j cols ms ws salts :=
  Rd.app (fun t (ω : ℕ → V L) => let hs := s.positions.map fun k => (Ctx.vecFor cols ms k, salts.getD (k - 1) 0)
      let ts := (List.range (s.f + 1)).map fun g => ms.getD g 0 + weighted ω (cols.map fun col => col.getD g 0)
      (⟨none, hs, ts, (o t).mulMasked s ys pub st j hs ts ws⟩ : Proof ℕ (V L)))
    (h.weight s pub.deals st j _) fun _ => (h.mulMasked s ys pub st j _ _ ws hk).comp fun v => (⟨none, _, _, v⟩ : Proof ℕ (V L))
theorem rd_mulSend (hx : Held ok x) (st salts) : Rd (μ₀ + μ₀) fun t => (tab c (o t)).actMulSend .none x s st salts := by
  simp only [Ctx.actMulSend, gate_tab]
  refine Rd.bind₀ (o := c.live x s) fun y hy => Rd.bind₀ (o := c.gate .none x s st 2) fun pub _ => ?_
  refine (rd_mkProof h (hx.live hy) (c.shapes .none s pub.deals) pub st y.1 (c.colsOn .none s pub st y.1 (c.myPt x s))
    (c.masksOn .none s pub st y.1 (c.myPt x s)) (c.wires .none s pub (c.myPt x s)) salts).factor fun t t' e => ?_
  have z (f) : Faults.none f = false := rfl
  simp only [z, Bool.false_eq_true, if_false, myPt_tab, stepVals_tab, colsOn_tab, masksOn_tab, wires_tab, shapes_tab, e]
end Gyre.Async.Quantum.Lazy

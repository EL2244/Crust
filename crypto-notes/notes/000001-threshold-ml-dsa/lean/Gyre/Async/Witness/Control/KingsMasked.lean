import Gyre.Async.Witness.Control.KingsList
import Gyre.Async.Witness.Control.KingsRun

namespace Gyre.Async

namespace Control

namespace Kings

open Gyre.Async.Wit

def circH : Circ Z Z ℕ :=
  { circL with
    rows := fun s prev => if prev = [] ∧ s.hd.kind = .keygen then 15 else circ.rows s prev
    prods := fun _ _ _ _ => [(one (.a 1 0 1), one (.a 1 0 0), one (.a 1 1 1)), (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩),
      (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (one (.a 1 0 1), one (.a 1 0 1), one (.a 1 2 1))] }

def maskH (η : Shape) (j k : ℕ) : (Wire → Z) →ₗ[Z] Z :=
  if η.proved then LinearMap.proj (Wire.a 1 (5 + 2 * j + k / 2) (k % 2)) else 0

def factorH (w : ℕ → Z) : (Wire → Z) →ₗ[Z] Z :=
  w 0 • LinearMap.proj (Wire.a 1 0 0) + w 3 • LinearMap.proj (Wire.a 1 0 1)

def maskedH (η : Shape) (j : ℕ) (dg : Digest ℕ Z) (x : Wire → Z) : List Z :=
  [maskH η j 0 x * maskH η j 1 x - maskH η j 2 x,
    (2 * x (.a 1 0 1) - maskH η j 0 x) * (2 * factorH (weights dg.sums) x - maskH η j 1 x) - maskH η j 3 x]

def weightsOf (pf : Proof ℕ Z) : ℕ → Z := weights ((pf.dg.map (·.sums)).getD [])

def zeta (j : ℕ) (pf : Proof ℕ Z) : Z :=
  let z := pf.ts.headD 0 + 3 * pf.masked.getD 0 0 + 5 * pf.masked.getD 1 0 + 7 * weightsOf pf 1 + (j : Z)
  if z * z * z = 1 then 2 else z * z * z

def endsH (η : Shape) (j : ℕ) (pf : Proof ℕ Z) : ℕ → Form Z Z Wire
  | 0 => ⟨(1 - zeta j pf) • maskH η j 0 + zeta j pf • LinearMap.proj (Wire.a 1 0 1), 0⟩
  | 1 => ⟨(1 - zeta j pf) • maskH η j 1 + zeta j pf • factorH (weightsOf pf), 0⟩
  | _ =>
    let ζ := zeta j pf
    ⟨(51 * (ζ - 1) * (ζ - 2)) • maskH η j 2 + (51 * ζ * (ζ - 1)) • maskH η j 3 +
      (ζ * (2 - ζ)) • (weightsOf pf 0 • LinearMap.proj (Wire.a 1 1 1) + weightsOf pf 3 • LinearMap.proj (Wire.a 1 2 1) -
        (j : Z) • LinearMap.proj (Wire.a 1 3 0)),
      51 * (ζ - 1) * (ζ - 2) * pf.masked.getD 0 0 + 51 * ζ * (ζ - 1) * pf.masked.getD 1 0 + ζ * (2 - ζ) * pf.ts.headD 0⟩

def ctxH : Ctx Z Z ℕ :=
  { ctxL with
    strm := fun s b i l k u => ctx.strm s b i l k u * ctx.strm s b i l k u * ctx.strm s b i l k u
    forms := fun s _ prev _ _ _ _ => if prev = [] ∧ 0 < s.chunks then ⟨LinearMap.proj (Val.opn 0), 0⟩ else ⟨0, 0⟩
    chkMasked := fun _ η _ _ j dg _ x => maskedH η j dg x
    chkForms := fun _ η _ _ j pf => endsH η j pf
    circ := circH }

theorem inRows_H {s : Sd} {ys : List Shape} {b : ℕ} {w : Wire} (h : ctx.InRows s ys b w) : ctxH.InRows s ys b w := by
  obtain ⟨r, g, y, e, h1, h2, h3, h4⟩ := h
  refine ⟨r, g, y, e, h1, h2, ?_, h4⟩
  show r < if ys.take (b - 1) = [] ∧ s.hd.kind = .keygen then 15 else circ.rows s (ys.take (b - 1))
  split
  · next k =>
    have : r < 7 := by simpa only [ctx, circ, k.1, k.2] using h3
    omega
  · exact h3

theorem readsM_H {s : Sd} {ys : List Shape} : ctxH.readsM s ys = ctxL.readsM s ys := by
  show decide (ys.length = if (if ys.take 2 = [] ∧ s.hd.kind = .keygen then 15 else circ.rows s (ys.take 2)) = 0 then 2
    else 3) = decide (ys.length = if circ.rows s (ys.take 2) = 0 then 2 else 3)
  by_cases k : ys.take 2 = [] ∧ s.hd.kind = .keygen
  · simp [circ, k.1, k.2]
  · rw [if_neg k]

theorem useIn_H {s : Sd} {ys : List Shape} {v : List (Step × List Z)} {u : MulUse} (h : ctxH.UseIn s ys v u) :
    ctxL.UseIn s ys v u := by
  cases u with
  | zero k col g i => exact ⟨h.1, readsM_H.symm.trans h.2.1, h.2.2⟩
  | mu k j g => exact ⟨h.1, readsM_H.symm.trans h.2.1, h.2.2⟩
  | nu k i => exact h

theorem mulFresh_H : ∀ s ys vals vals' u u', ctxH.UseIn s ys vals u → ctxH.UseIn s ys vals' u' →
    (∃ b, Ctx.UseFrom u b ∧ ctxH.InRows s ys b (ctxH.useWire s ys u)) ∧
      (ctxH.useWire s ys u = ctxH.useWire s ys u' → u = u') := by
  intro s ys vals vals' u u' hu hu'
  have e : ∀ u, ctxH.useWire s ys u = ctxL.useWire s ys u := fun u => by cases u <;> rfl
  obtain ⟨⟨b, hb, hr⟩, h⟩ := goodL_mulFresh s ys vals vals' u u' (useIn_H hu) (useIn_H hu')
  rw [e u, e u']
  exact ⟨⟨b, hb, inRows_H hr⟩, h⟩

theorem oneUse_H : ∀ s η V, ∃ role, ctxH.OneUse s η V role := by
  intro s η V
  refine ⟨roleOf s, fun hk r _ w hw => ?_, fun k hk hr => ?_, fun hs _ k hk => ⟨fun g hg => ?_, fun hg => ?_,
    fun _ _ _ _ _ _ => rfl⟩, Role.onPacks_of_unread fun _ _ => rfl⟩
  · simp only [ctxH, circH, circL, circ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only [roleOf, hk]
  · have hg : s.hd.kind = .keygen := by
      by_contra h
      simp only [ctxH, circH, circL, circ, h, if_false] at hk
      omega
    have hk0 : k = 0 := by simp only [ctxH, circH, circL, circ, hg, if_true] at hk; omega
    have hf : s.f = 1 := (of_decide_eq_true hr).2.1
    subst hk0
    rw [if_pos (show ctxH.circ.mode s η 0 = .mul by simp only [ctxH, circH, circL, circ, hf, if_true])]
    have hx : ∀ r g, r < 3 → (one (.a 1 r g)).Serves (roleOf s) .secret := fun r g hr =>
      serves_one (by simp only [roleOf, hg]; rw [if_neg (by omega), if_neg (by omega)])
    have h0 : (⟨0, 0⟩ : Form Z Z Wire).Serves (roleOf s) .secret := fun _ _ _ _ => rfl
    refine ⟨fun i hi => ?_, List.forall_mem_cons.2 ⟨⟨.secret, trivial, hx 0 1 (by omega), hx 0 0 (by omega),
      hx 1 1 (by omega)⟩, List.forall_mem_cons.2 ⟨⟨.secret, trivial, h0, h0, h0⟩, List.forall_mem_cons.2
        ⟨⟨.secret, trivial, h0, h0, h0⟩, List.forall_mem_singleton.2 ⟨.secret, trivial, hx 0 1 (by omega),
          hx 0 1 (by omega), hx 2 1 (by omega)⟩⟩⟩⟩⟩
    have hi1 : i = 1 := by rw [hf] at hi; simpa using hi
    subst hi1
    simp only [ctxH, circH, circL, circ, roleOf, hg, if_true]
  · have hg1 := List.mem_range'_1.1 hg
    cases hkind : s.hd.kind with
    | sign => exact absurd hkind hs
    | keygen =>
      have h3 : 4 + k ≠ 3 := by omega
      have h4 : 4 ≤ 4 + k := by omega
      have e1 : 4 + k - 4 = k := by omega
      have e2 : g - 1 + 1 = g := by omega
      simp only [Ctx.coefWire, ctxH, circH, circL, circ, hkind, if_true, roleOf, h3, h4, if_false, e1, e2]
    | reshare =>
      have hk0 : k = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk
      have e2 : g - 1 + 1 = g := by omega
      simp only [Ctx.coefWire, ctxH, circH, circL, circ, hkind, reduceCtorEq, if_false, roleOf, hk0, e2]
  · match k with
    | 0 => exact serves_one (w := .a 1 1 1) (by simp [roleOf, hg])
    | 1 => exact serves_one (w := .a 1 1 0) (by simp [roleOf, hg])
    | k + 2 => exact serves_one (w := .a 1 2 0) (by simp [roleOf, hg])

theorem g_at (a b F G ζ : Z) : ((1 - ζ) * a + ζ * F) * ((1 - ζ) * b + ζ * G) =
    51 * (ζ - 1) * (ζ - 2) * (a * b) + 51 * ζ * (ζ - 1) * ((2 * F - a) * (2 * G - b)) + ζ * (2 - ζ) * (F * G) := by
  have h : (101 : Z) = 0 := by decide
  linear_combination (-(((1 - ζ) * a + ζ * F) * ((1 - ζ) * b + ζ * G) + ζ * (ζ - 2) * (F * G))) * h

theorem goodH : ctxH.Good :=
  { good with
    complete := by
      intro s i prev N roots x h
      by_cases hs : prev = [] ∧ 0 < s.chunks
      · simpa [ctxH, hs, Form.ev] using (h hs.1 0 hs.2).1
      · simp [ctxH, hs, Form.ev]
    forms_dealt := by
      intro s i prev N roots ms j x y h
      simp only [ctxH]
      split
      · next hs => exact h _ (by simp [Ctx.layout, hs.1, hs.2])
      · rfl
    chkComplete := by
      intro s η pub k j dg x h hp
      have hf : s.f = 1 := f_of_mul (η := η) (k := k) h
      simp [Ctx.endsMeet, Ctx.chkEnds, Ctx.mkCheck, Ctx.chkPoint, Ctx.preVals, weighted, onFirst, ctxH, ctxL, circH,
        circL, ctx, circ, hf, hp, endsH, one, Form.ev, List.range_succ, maskedH, factorH, weightsOf]
      generalize zeta j _ = ζ
      linear_combination g_at (maskH η j 0 x) (maskH η j 1 x) (x (.a 1 0 1))
        (weights dg.sums 0 * x (.a 1 0 0) + weights dg.sums 3 * x (.a 1 0 1)) ζ
    mulComplete := goodL.mulComplete
    mulFresh := Ctx.mulFresh_of_wires mulFresh_H
    attemptIn := fun s η r hr w hw => inRows_H (good_attemptIn s η r hr w hw)
    coefFresh := Ctx.coefFresh_of_wires fun s η vals hs hg k hk g hg' =>
      ⟨inRows_H (good_coefFresh s η vals hs hg k hk g hg').1, (good_coefFresh s η vals hs hg k hk g hg').2⟩
    oneUse := oneUse_H }

theorem preFreeH : PreFree ctxH := preFree

def hdH : Header ℕ Z := ctxH.mkHeader sid 1 [] [2] (keys 3) []

def openingH : List (St → List Ac) :=
  opening (each fun a =>
    [fromOne a (.deal hdH (Ctx.keyOf (keys 3) (a + 2)) (ctxH.mkItem sid 1 [] [2] (keys 3) [] (a + 2)))])

def unprovedH : List (St → List Ac) :=
  openingH ++ [fun σ => each fun a => testBy σ a [1, 2, 3, 4]] ++ holding fun σ => (1, oneSays hdH [2, 3] σ) :: lastOf σ

def provedH : List (St → List Ac) :=
  openingH ++ [fun σ => each fun a => fromOne a (.stmt (oneSays hdH [2, 3] σ)) :: testBy σ a [1, 2, 3, 4],
    fun _ => each fun a => [dl a (.state sid 1)]] ++ holding lastOf

def summingH : List (St → List Ac) :=
  [fun _ => (each fun a => [kg a .part]) ++ [0, 1].map fun a => fromOne a (.part (.pre 0) [0]),
    fun _ => [kg 0 .kingSum, kg 1 .kingSum]]

def onHeldDeal (σ : St) (p : Stmts ℕ Z → Bool) : Bool :=
  (σ.procs[0]?).any fun x => (Ctx.gateDeal Faults.none x sid 1).any p

def wireH (D : Stmts ℕ Z) (j r g : ℕ) : Z := ctxH.wires Faults.none sid (pubOn D) (ctxH.truePt sid j) (.a 1 r g)

def pointH (D : Stmts ℕ Z) (j v : ℕ) : Z :=
  (ctxH.stepVals Faults.none sid (pubOn D) (.pre 0) (ctxH.truePt sid j)).getD v 0

def fromPosition {α : Type} (σ : St) (h : ℕ) (p : Pay ℕ Z → Option α) : Option α :=
  σ.net.findSome? fun y => match y.x.2 with
    | .frame fr => if y.x.1 = 3 ∧ fr.sid = sid ∧ fr.src = h then p fr.pay else none
    | _ => none

end Kings

end Control

end Gyre.Async

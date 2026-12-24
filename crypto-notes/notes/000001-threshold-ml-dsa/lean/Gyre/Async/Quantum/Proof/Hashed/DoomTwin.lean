import Gyre.Async.Quantum.Proof.Hashed.DoomPlan
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async Gyre.Async.Ctx Gyre.Async.Luck Gyre.Async.Hiding Gyre.Async.Whole
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c c' d : Ctx K A P} {s : Sid P A} {Ds Ds' : List (Stmts P A)}

theorem shapes_take (c : Ctx K A P) (s : Sid P A) (Ds : List (Stmts P A)) (k : ℕ) :
    c.shapes .none s (Ds.take k) = (c.shapes .none s Ds).take k := by
  refine List.ext_getElem? fun n => ?_
  simp only [Ctx.shapes, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_take]
  split_ifs <;> rfl
def withLater (c d : Ctx K A P) : Ctx K A P :=
  { c with
    digestW := d.digestW, chkMasked := d.chkMasked, chkForms := d.chkForms, weight := d.weight
    mulMasked := d.mulMasked, mulForms := d.mulForms }
abbrev re (c o : Ctx K A P) : Ctx K A P := { Rename.withCalls c o with dealTag := o.dealTag }
theorem serves_re (c o : Ctx K A P) (F s η msg L V) : ∀ k, (re c o).serves F s η msg L V k = c.serves F s η msg L V k
  | 0 => rfl
  | k + 1 => by simp only [Ctx.serves, serves_re c o F s η msg L V k]; rfl
theorem needs_re (c o : Ctx K A P) (F s η msg look st) : (re c o).needs F s η msg look st = c.needs F s η msg look st := by
  have : ∀ V, (re c o).servedBy F s η msg V st = c.servedBy F s η msg V st := fun V => by
    simp only [Ctx.servedBy, serves_re]; rfl
  simp only [Ctx.needs, this]; rfl
attribute [local semireducible] Ctx.wire
namespace Twin
variable (h : Twin c c' s Ds Ds')
include h
theorem length : Ds'.length = Ds.length := by simpa [Ctx.shapes] using congrArg List.length h.shapes
theorem take (k : ℕ) : Twin c c' s (Ds.take k) (Ds'.take k) :=
  ⟨h.same, by rw [shapes_take, shapes_take, h.shapes], fun k' x ms acks vals => by
    rw [List.take_take, List.take_take]; exact h.wires ..⟩
theorem head (hne : Ds ≠ []) : Twin c c' s [Ds.headD []] [Ds'.headD []] := by
  have hl := h.length
  have := h.take 1
  cases Ds with
  | nil => exact absurd rfl hne
  | cons D Ds =>
    cases Ds' with
    | nil => cases hl
    | cons D' Ds' => exact this
theorem left (e : d = withLater c d) : Twin d c' s Ds Ds' :=
  ⟨by rw [e]; exact h.same, by rw [e]; exact h.shapes, fun k x ms acks vals => by rw [e]; exact h.wires ..⟩
theorem circ : c'.circ = c.circ := by rw [h.same]; rfl
theorem half : Whole.half c' = Whole.half c := by rw [h.same]; rfl
theorem all (x ms acks vals) : c'.wires .none s ⟨Ds', ms, acks, vals⟩ (c'.truePt s x) =
    c.wires .none s ⟨Ds, ms, acks, vals⟩ (c.truePt s x) := by
  have := h.wires Ds.length x ms acks vals
  rwa [List.take_length, ← h.length, List.take_length] at this
theorem vals (x ms acks vals st) : c'.stepVals .none s ⟨Ds', ms, acks, vals⟩ st (c'.truePt s x) =
    c.stepVals .none s ⟨Ds, ms, acks, vals⟩ st (c.truePt s x) := by
  have e1 : c'.preVals = c.preVals := by rw [h.same]; rfl
  have e2 (η st y) : c'.reshareVals .none s η ⟨Ds', ms, acks, vals⟩ st y = c.reshareVals .none s η ⟨Ds, ms, acks, vals⟩ st y := by
    rw [h.same]; rfl
  cases st <;> simp only [Ctx.stepVals, Ctx.shapeOn, h.shapes, h.all, e1, e2, h.circ, Pub.msg]
theorem listOf : Whole.listOf c' = Whole.listOf c := by rw [h.same]; rfl
end Twin

section One
variable {D D' : Stmts P A} (h : Twin c c' s [D] [D'])
include h
theorem Twin.shape : c'.shape .none s 1 D' = c.shape .none s 1 D := by
  simpa [Ctx.shapes] using h.shapes
theorem Twin.needsOn (ms vals st) : c'.needsOn .none s D' ms vals st = c.needsOn .none s D ms vals st := by
  have e (F s η msg look st) : c'.needs F s η msg look st = c.needs F s η msg look st := by
    rw [h.same]; exact needs_re ..
  simp only [Ctx.needsOn, h.shape, e]
theorem Twin.trueOpen {ms acks st xs} (t : c.TrueOpen .none s D ms acks st xs) : c'.TrueOpen .none s D' ms acks st xs := by
  induction t with
  | mk h1 h2 _ h4 ih => exact .mk ((h.needsOn ..).trans h1) h2 ih (h4.trans (congrArg _ (h.vals ..).symm))
theorem Twin.mulTrue {st vals} (t : c.MulTrue s D st vals) : c'.MulTrue s D' st vals := by
  have e : c'.mode = c.mode := by rw [h.same]; rfl
  exact ⟨(h.needsOn ..).trans t.1, fun y hy => h.trueOpen (t.2.1 y hy), by rw [e, h.shape]; exact t.2.2⟩
end One

variable {L : Type} [Field L] [Fintype L] [DecidableEq L] [Algebra L A]
theorem Twin.sums {dg : Digest P A} {D' n} {θ : Fin n → L} (h : Twin c c' dg.sid [dg.deal] [D'])
    (t : (withDigest c n θ).LuckySums dg) : (withDigest c' n θ).LuckySums { dg with deal := D' } := by
  have h' : Twin (withDigest c n θ) (withDigest c' n θ) dg.sid [dg.deal] [D'] :=
    ⟨by rw [h.same]; rfl, h.shapes, h.wires⟩
  obtain ⟨vals, t1, t2⟩ := t
  refine ⟨vals, h'.mulTrue t1, ?_⟩
  rw [h'.vals]
  exact t2
section Check
variable {dg dg' : Digest P A} (h : Twin c c' s [dg.deal] [dg'.deal]) (hw : c'.digestW dg' = c.digestW dg)
  {st : Step} {j m : ℕ} {u : A} {mk : ℕ → Wire} {v : List A} {r : Fin m → L}
include h hw
theorem Twin.own (vals) : Own.x c' s j dg' vals = Own.x c s j dg vals ∧ Own.xb c' s st j dg' vals = Own.xb c s st j dg vals ∧
    Own.yb c' s st j dg' vals = Own.yb c s st j dg vals ∧ Own.S0 c' s st j dg' vals u = Own.S0 c s st j dg vals u ∧
    Own.shown c' s j dg' vals mk v = Own.shown c s j dg vals mk v := by
  have e1 : Own.x c' s j dg' vals = Own.x c s j dg vals := h.all ..
  have e2 : Chk.η c' s dg' = Chk.η c s dg := h.shape
  have e3 : digestWeights c' (some dg') = digestWeights c (some dg) := hw
  refine ⟨e1, funext fun t => ?_, funext fun t => ?_, ?_, funext fun t => ?_⟩
  · simp only [Own.xb, e1, e2, e3, h.listOf]
  · simp only [Own.yb, e1, e2, h.listOf]
  · simp only [Own.S0, chkSum, e1, e2, e3, h.listOf, h.circ, Chk.pub]
  · simp only [Own.shown, e1]
theorem Twin.round {k z} (t : Own.Round c s st j dg u mk v r k z) : Own.Round c' s st j dg' u mk v r k z := by
  obtain ⟨vals, t1, t2⟩ := t
  obtain ⟨-, e2, e3, e4, e5⟩ := h.own hw (st := st) (j := j) (u := u) (mk := mk) (v := v) vals
  exact ⟨vals, h.mulTrue t1, by rw [e2, e3, e4, e5, h.half]; exact t2⟩
theorem Twin.end {ζ} (t : Own.End c s st j dg u mk v r ζ) : Own.End c' s st j dg' u mk v r ζ := by
  obtain ⟨vals, t1, t2⟩ := t
  obtain ⟨e1, e2, e3, e4, e5⟩ := h.own hw (st := st) (j := j) (u := u) (mk := mk) (v := v) vals
  exact ⟨vals, h.mulTrue t1, by rw [e1, e2, e3, e4, e5, h.half]; exact t2⟩
end Check
section Vec
variable (h : Twin c c' s Ds Ds') (hne : Ds ≠ []) {st : Step} {j m : ℕ} {w ω : ℕ → A} {ts v : List A} {mk : ℕ → Wire}
  {r : Fin m → L}
include h
theorem Twin.mul (vals) : Mul.x c' s Ds' j vals = Mul.x c s Ds j vals ∧ Mul.cols c' s Ds' st j vals = Mul.cols c s Ds st j vals ∧
    Mul.ms c' s Ds' st j vals = Mul.ms c s Ds st j vals ∧ (∀ w, Mul.U c' s Ds' st j vals w = Mul.U c s Ds st j vals w) ∧
    (∀ w ω, Mul.err c' s Ds' st j vals w ω ts = Mul.err c s Ds st j vals w ω ts) ∧
    Mul.xb c' s Ds' st j vals w ω = Mul.xb c s Ds st j vals w ω ∧ Mul.yb c' s Ds' st j vals = Mul.yb c s Ds st j vals ∧
    Mul.S0 c' s Ds' st j vals w ω ts m = Mul.S0 c s Ds st j vals w ω ts m ∧
    Mul.shown c' s Ds' j vals mk v = Mul.shown c s Ds j vals mk v := by
  have a1 : c'.mulCols = c.mulCols := by rw [h.same]; rfl
  have a2 : c'.mulMasks = c.mulMasks := by rw [h.same]; rfl
  have e1 : Mul.x c' s Ds' j vals = Mul.x c s Ds j vals := h.all ..
  have e2 : Mul.cols c' s Ds' st j vals = Mul.cols c s Ds st j vals := by
    simp only [Mul.cols, Ctx.colsOn, Mul.pub, h.shapes, h.all, h.vals, a1]
  have e3 : Mul.ms c' s Ds' st j vals = Mul.ms c s Ds st j vals := by
    simp only [Mul.ms, Ctx.masksOn, Mul.pub, h.shapes, h.all, a2]
  have e4 (w) : Mul.U c' s Ds' st j vals w = Mul.U c s Ds st j vals w := by simp only [Mul.U, e2, e3]
  have e5 (w ω) : Mul.err c' s Ds' st j vals w ω ts = Mul.err c s Ds st j vals w ω ts := by simp only [Mul.err, e4]
  have e6 : Mul.xb c' s Ds' st j vals w ω = Mul.xb c s Ds st j vals w ω :=
    funext fun t => by simp only [Mul.xb, Mul.list, e1, h.shapes, h.listOf]
  have e7 : Mul.yb c' s Ds' st j vals = Mul.yb c s Ds st j vals :=
    funext fun t => by simp only [Mul.yb, Mul.list, e1, h.shapes, h.listOf]
  exact ⟨e1, e2, e3, e4, e5, e6, e7, by simp only [Mul.S0, e5, e6, e7], funext fun t => by simp only [Mul.shown, e1]⟩
include hne
theorem Twin.king {n hs} {χ : Fin (n + 1) → L} (t : Mul.King c s Ds st j hs χ) : Mul.King c' s Ds' st j hs χ := by
  obtain ⟨vals, t1, t2⟩ := t
  obtain ⟨-, e2, e3, e4, -⟩ := h.mul (st := st) (j := j) (m := 0) (w := 0) (ω := 0) (ts := []) (v := []) (mk := fun _ => .key 0) vals
  exact ⟨vals, (h.head hne).mulTrue t1, by rw [e2, e3, e4]; exact t2⟩
theorem Twin.omega {n} {ρ : Fin n → L} (t : Mul.Omega c s Ds st j w ts ρ) : Mul.Omega c' s Ds' st j w ts ρ := by
  obtain ⟨vals, t1, t2⟩ := t
  obtain ⟨-, -, -, e4, e5, -⟩ := h.mul (st := st) (j := j) (m := 0) (w := 0) (ω := 0) (ts := ts) (v := []) (mk := fun _ => .key 0) vals
  exact ⟨vals, (h.head hne).mulTrue t1, by rw [e4, e5]; exact t2⟩
theorem Twin.roundM {k z} (t : Mul.Round c s Ds st j w ω ts mk v r k z) : Mul.Round c' s Ds' st j w ω ts mk v r k z := by
  obtain ⟨vals, t1, t2⟩ := t
  obtain ⟨-, -, -, -, -, e6, e7, e8, e9⟩ := h.mul (st := st) (j := j) (m := m) (w := w) (ω := ω) (ts := ts) (v := v) (mk := mk) vals
  exact ⟨vals, (h.head hne).mulTrue t1, by rw [e6, e7, e8, e9, h.half]; exact t2⟩
theorem Twin.endM {ζ} (t : Mul.End c s Ds st j w ω ts mk v r ζ) : Mul.End c' s Ds' st j w ω ts mk v r ζ := by
  obtain ⟨vals, t1, t2⟩ := t
  obtain ⟨e1, -, -, -, -, e6, e7, e8, e9⟩ := h.mul (st := st) (j := j) (m := m) (w := w) (ω := ω) (ts := ts) (v := v) (mk := mk) vals
  exact ⟨vals, (h.head hne).mulTrue t1, by rw [e1, e6, e7, e8, e9, h.half]; exact t2⟩
end Vec
end Gyre.Async.Hashed.Doom

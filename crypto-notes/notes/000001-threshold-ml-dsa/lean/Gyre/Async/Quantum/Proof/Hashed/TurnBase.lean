import Gyre.Async.Proof.Digests.Deal
import Gyre.Async.Quantum.Proof.Hashed.Open
open Gyre.Async.Rename
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Turn
open Gyre.Async Gyre.Async.Ctx Function
open Gyre.Async.Rename (withCalls)
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

structure Reads (O : Opn P A) (c c' : Ctx K A P) (au au' : P → Signed P A → Bool) (x : Proc P A) : Prop where
  live : ∀ s, c'.live (O.proc x) s = c.live x s
  frame : ∀ s h nm, (O.proc x).frame s h nm = (x.frame s h nm).map (O.pay s h)
  firstHd : ∀ s b i, (O.proc x).firstHd s b i = (x.firstHd s b i).map O.hd
  dealtHd : ∀ s b, (O.proc x).dealtHd s b = (x.dealtHd s b).map O.hd
  goodOn : ∀ s i H, (O.proc x).goodOn s i (O.hd H) = x.goodOn s i H
  ptsOn : ∀ s i H, (O.proc x).ptsOn s i (O.hd H) = x.ptsOn s i H
  counted : ∀ s b i, countedHere .none (O.proc x) s b i = (countedHere .none x s b i).map O.hd
  prevFor : ∀ s b, c'.prevFor .none (O.proc x) s b = c.prevFor .none x s b
  madeTo : ∀ s j l nm, (O.proc x).madeTo s j l nm = x.madeTo s j l nm
  firstGood : ∀ s l i H, firstGood .none au' (O.proc x) s l i (O.hd H) = (firstGood .none au x s l i H).map O.stmt
  goodCount : ∀ s j i H, goodCount .none au' (O.proc x) s j i (O.hd H) = goodCount .none au x s j i H
  failed : ∀ s b i q, (O.proc x).has (.failed s b i q) = x.has (.failed s b i q)
  complaint : ∀ s b i H l, complaintOf .none (O.proc x) s b i (O.hd H) l = (complaintOf .none x s b i H l).map (·.map O.S)
  fell : ∀ s, (O.proc x).has (.fellBack s) = x.has (.fellBack s)
  king : ∀ s st run, (O.proc x).has (.king s st run) = x.has (.king s st run)
  provedIn : ∀ s st run, (O.proc x).provedIn s st run = x.provedIn s st run
  openedAt : ∀ s st, (O.proc x).openedAt s st = x.openedAt s st
  gate : ∀ s st run, c'.gate .none (O.proc x) s st run = (c.gate .none x s st run).map O.pub
  mulOn : ∀ s st run, c'.mulOn .none (O.proc x) s st run = (c.mulOn .none x s st run).map O.pub
  stands : ∀ s st run j, stands .none (O.proc x) s st run j = (stands .none x s st run j).map (O.pf s st run j)
  shapes : ∀ s ds, c'.shapes .none s (ds.map O.sts) = c.shapes .none s ds
  wires : ∀ s y, c'.wires .none s (O.pub y) (c'.myPt (O.proc x) s) = c.wires .none s y (c.myPt x s)
  stepVals : ∀ s y st, c'.stepVals .none s (O.pub y) st (c'.myPt (O.proc x) s) = c.stepVals .none s y st (c.myPt x s)

variable {O : Opn P A} {c c' : Ctx K A P} {D : Digs P A} {x : Proc P A} {way : Way A}
theorem when_map {α β : Type} {p q : Prop} [Decidable p] [Decidable q] {f : α → β} {a : β} {b : α} (h : p ↔ q)
    (e : q → a = f b) : (if p then some a else none) = (if q then some b else none).map f := DA.ite_map' h e
theorem toPosition_fact {s : Sid P A} {j : ℕ} {q : P} (hj : Mv.position q s = j) (l : ℕ) (y : Pay P A) :
    O.fact q (toPosition s j l y) = toPosition s j l (O.pay s j y) := by
  unfold toPosition; split_ifs <;> simp only [Opn.fact, hj]
theorem toAll_fact {s : Sid P A} {j : ℕ} {q : P} (hj : Mv.position q s = j) (y : ℕ → Pay P A) :
    (toAll s j y).map (O.fact q) = toAll s j fun l => O.pay s j (y l) := by
  simp only [toAll, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [comp_apply]
  split_ifs <;> simp only [Opn.fact, hj]
@[simp] theorem hd_b (H : Header P A) : (O.hd H).b = H.b := rfl
@[simp] theorem hd_prev (H : Header P A) : (O.hd H).prev = H.prev := rfl
@[simp] theorem hd_N (H : Header P A) : (O.hd H).N = H.N := rfl
theorem hd_roots (H : Header P A) : (O.hd H).roots = H.roots.map O.G := rfl

variable (R : O.Rel c c')
include R
theorem hd_inj : Injective O.hd := fun H H' h => by
  cases H; cases H'
  simp only [Opn.hd, Header.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1, List.map_injective_iff.2 R.inj h.2.2.1, h.2.2.2⟩
theorem rootOf_hd (H : Header P A) (l : ℕ) : rootOf (O.hd H) l = O.G (rootOf H l) := by
  simp only [rootOf, Opn.hd, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases H.roots[l - 1]? with
  | none => exact R.nil.symm
  | some r => rfl
theorem I_eq : c'.I = c.I := by rw [R.same]; rfl
theorem circ_eq : c'.circ = c.circ := by rw [R.same]; rfl
theorem layout_eq : c'.layout = c.layout := by rw [R.same]; rfl
theorem itemVals_eq : c'.itemVals = c.itemVals := by rw [R.same]; rfl
theorem evalAt_eq : c'.evalAt = c.evalAt := by rw [R.same]; rfl
theorem mkRoot_eq : c'.mkRoot = c.mkRoot := by rw [R.same]; rfl
theorem keyFrom_eq : c'.keyFrom = c.keyFrom := by rw [R.same]; rfl
theorem itemFrom_eq (s i H) : c'.itemFrom s i (O.hd H) = c.itemFrom s i H := by rw [R.same]; rfl
theorem mulCols_eq : c'.mulCols = c.mulCols := by rw [R.same]; rfl
theorem mulMasks_eq : c'.mulMasks = c.mulMasks := by rw [R.same]; rfl
theorem stream_eq : c'.stream = c.stream := by funext s b i l k u; simp only [stream, R.strm]
theorem strPt_eq : c'.strPt = c.strPt := by funext s i prev ks v l; simp only [strPt, stream_eq R]
theorem freePt_eq : c'.freePt = c.freePt := by funext s i prev N ks v l; simp only [freePt, strPt_eq R, I_eq R]
theorem dealTot_eq : c'.dealTot = c.dealTot := by
  funext s i prev N ks sh v; cases v <;> simp only [dealTot, freePt_eq R]
theorem dealPt_eq : c'.dealPt = c.dealPt := by
  funext s i prev N ks sh v l; simp only [dealPt, freePt_eq R, dealTot_eq R, strPt_eq R, I_eq R]
theorem mkItem_eq : c'.mkItem = c.mkItem := by
  funext s i prev N ks sh l; simp only [mkItem, itemVals_eq R, dealPt_eq R, strPt_eq R]
theorem itemAt_eq : c'.itemAt = c.itemAt := by
  funext s i prev N l it v; simp only [itemAt, itemVals_eq R]
theorem ptFrom_eq (s i H) : c'.ptFrom s i (O.hd H) = c.ptFrom s i H := by
  funext l k it v; simp only [ptFrom, itemAt_eq R, stream_eq R, hd_b, hd_prev, hd_N]
theorem goodFacts_eq (q s i H j k it) : c'.goodFacts s i (O.hd H) j k it = (c.goodFacts s i H j k it).map (O.fact q) := by
  simp only [goodFacts, List.map_cons, List.map_nil, Opn.fact, ptFrom_eq R, layout_eq R, hd_prev]
theorem cols_eq : c'.cols = c.cols := by rw [R.same]; rfl
theorem total_eq : c'.total = c.total := by
  funext W s prev x; simp only [total, colVals, cols_eq R]
theorem slice_eq : c'.slice = c.slice := by
  funext s prev x h; simp only [slice, colVals, cols_eq R]
theorem sliceOk_eq (s i H l) : c'.sliceOk s i (O.hd H) l = c.sliceOk s i H l := by rw [R.same]; rfl
theorem totalAt_eq : c'.totalAt = c.totalAt := by rw [R.same]; rfl
theorem weighs_eq (s i H) : c'.weighs s i (O.hd H) = c.weighs s i H := by
  rw [weighs, hd_roots, ← List.map_take]; exact R.colW ..
theorem score_eq (s i H) : c'.score s i (O.hd H) = c.score s i H := by
  funext tot; rw [score, hd_roots]; exact congrArg (weighted · tot) (R.coefW ..)
theorem atPosition_eq : c'.atPosition = c.atPosition := by rw [R.same]; rfl
theorem agree_eq {s i H l h k} (hk : (way.leaf l h).getLast? = some (D.leaf (keyLeaf s H.b i l k) 0) ↔
      (rootOf (O.hd H) l)[s.m]? = some (keyLeaf s H.b i l k))
    (ht : c.totalAt s i (O.hd H) l = some (way.total l)) :
    c'.agree s i (O.hd H) l k = agree D c way s i H l h k := by
  rw [Bool.eq_iff_iff]
  simp only [Ctx.agree, agree, scored, totalAt_eq R, ht, Option.any_some, score_eq R, weighs_eq R, total_eq R,
    stream_eq R, evalAt_eq R, Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr hk.symm Iff.rfl
theorem pass_eq (S : Sound c D O) {s i H l key item} (h : l ∈ s.members →
      O.G (rootOn D s H.b i l (c.mkRoot s i H.prev H.N l key item)) = c.mkRoot s i H.prev H.N l key item)
    (hr : rooted D c way s i H l) (hT : way.total l = c.total (c.weighs s i H) s H.prev (c.itemAt s i H.prev H.N l item))
    (ht : l ∈ s.members → l ≠ i → c.totalAt s i (O.hd H) l = some (way.total l)) :
    c'.pass s i (O.hd H) l key item = pass D c way s i H l key item := by
  rw [Bool.eq_iff_iff]
  simp only [Ctx.pass, pass, Ctx.totalOk, Ctx.agree, scored, hr, mkRoot_eq R, rootOf_hd R, hd_roots, R.forms,
    ptFrom_eq R, itemVals_eq R, evalAt_eq R, itemAt_eq R, score_eq R, weighs_eq R, total_eq R, stream_eq R,
    totalAt_eq R, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨fun ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, _, a4⟩, b⟩, n⟩, r⟩, e⟩, m⟩ => ?_, fun ⟨⟨⟨⟨⟨⟨⟨_, a2⟩, a4⟩, b⟩, n⟩, r⟩, e⟩, m⟩ => ?_⟩
  · rw [ht b.2.1 b.1] at a4
    exact ⟨⟨⟨⟨⟨⟨⟨hT, a2⟩, of_decide_eq_true a4⟩, b⟩, n⟩, S.root _ _ _ _ _ _ _ _ b.2.1 r⟩, e⟩, m⟩
  · have r' : O.G (rootOf H l) = c.mkRoot s i H.prev H.N l key item := r ▸ h b.2.1
    refine ⟨⟨⟨⟨⟨⟨⟨hT ▸ ht b.2.1 b.1, a2⟩, ?_, ?_⟩, b⟩, n⟩, r'⟩, e⟩, m⟩
    · rw [r', mkRoot, List.getElem?_append_right (by simp [Sid.m])]
      simp only [List.length_map, Sid.m, Nat.sub_self]
      rfl
    · rw [ht b.2.1 b.1]
      exact decide_eq_true a4
omit R in
theorem leads_spec {s i H l} {z : Leaf P A} (h : leads D way s i H l z) : (l ∈ s.members ∧ l ≠ i ∧ z.h ∈ s.members) ∧
    z.sid = s ∧ z.b.unpair.1 = H.b ∧ z.i = i ∧ z.l = l ∧ z.frag = [] := by
  simp only [leads, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1
omit R in
theorem valid_spec {s i H l h} {lf : Leaf P A} (hv : valid D c way s i H l h lf) : lf.h = h ∧
    leads D way s i H l (stub D lf) ∧ c.sliceOk s i H l lf.frag ∧ rooted D c way s i H l ∧
      weighCols (c.weighs s i H) lf.frag = evalCol (way.total l) h := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨hv.1.1.1.1, hv.1.1.1.2, hv.1.1.2, hv.1.2, hv.2⟩
omit R in
theorem valid_h {s i H l h} {lf : Leaf P A} (hv : valid D c way s i H l h lf) : lf.h = h := (valid_spec hv).1
omit R in
theorem valid_names {s i H l h} {lf : Leaf P A} (hv : valid D c way s i H l h lf) :
    (l ∈ s.members ∧ l ≠ i ∧ h ∈ s.members) ∧ lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.l = l ∧ lf.h = h := by
  obtain ⟨rfl, h1, -⟩ := valid_spec hv
  obtain ⟨a, b1, b2, b3, b4, -⟩ := leads_spec h1
  exact ⟨a, b1, by simpa [stub] using b2, b3, b4, rfl⟩
theorem leafOk_of {s i H l h} {lf : Leaf P A} (hv : valid D c way s i H l h lf) (hl : leafAt s (O.hd H) l h = some lf)
    (ht : c.totalAt s i (O.hd H) l = some (way.total l)) : c'.leafOk .none s i (O.hd H) l h lf := by
  simp only [leafOk, stubOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, sliceOk_eq R,
    totalAt_eq R, ht, Option.any_some, weighs_eq R]
  exact ⟨⟨⟨⟨(valid_names hv).1, hl⟩, (valid_names hv).2⟩, (valid_spec hv).2.2.1⟩, (valid_spec hv).2.2.2.2⟩
omit R in
theorem leafOk_at {s i H l h} {lf : Leaf P A} (e : c.leafOk .none s i H l h lf) : leafAt s H l h = some lf ∧ lf.h = h := by
  simp only [leafOk, stubOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at e
  exact ⟨e.1.1.1.2, e.1.1.2.2.2.2.2⟩
omit R in
theorem places_len {s : Sid P A} {lvs : List (Leaf P A)} (h : placesOk .none s lvs) : lvs.length = s.f + 1 := by
  simp only [placesOk, Faults.none, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, if_false] at h
  exact h.2
end Gyre.Async.Hashed.Turn

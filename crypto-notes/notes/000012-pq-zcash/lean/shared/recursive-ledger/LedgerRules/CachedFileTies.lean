import LedgerRules.CachedGlueNatural
import LedgerRules.HistoryBehindPort
import LedgerRules.QuadSlotBytes
/-! The circuits as relations (two of them are a child's verifier alone, one is V without the child); the hash ties between a circuit and its glue. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.CachedHistory
open CompiledCircuits List Safe
def frow {W N B} (v : Vars W N B) (j : Nat) : Row W N B := ⟨[v.w (1 + j)], [v.n j], [v.b j], []⟩
def hR (sv : Bool) : Rel Ck := ⟨fun _ _ => [], fun A v => A.H (if sv then 1042 else 1040) (wordsQuad A (v.w 0) ((range 8).map (frow v))), fun A v => wordsQuad A (v.w 0) ((range 8).map (frow v))⟩
def oR (P : Par) (d R : Nat) : Rel Ck := let u := cutQuad P false true d 8 R
  { u.R with out := fun A v => let i := u.inp v; A.H 1041 (i.1.D A :: i.1.anc :: A.n i.2.e :: (u.port A i).tail), port := fun _ _ => [] }
/-- the glue's opening with whole words; its ports show the words that hold be -/
def opnR (t : Nat) : Rel Ck := ⟨fun _ _ => [], fun _ v => v.w 0, fun A v => A.H t ((if t = 1041 then [v.w 1, v.w 2, A.n (v.n 1)] else [v.w 1]) ++ (range 8).flatMap fun j => [v.w (10 + 12 * j), v.w (11 + 12 * j)]) :: (range 8).map fun j => v.w (11 + 12 * j)⟩
theorem h_nat (sv) : (hR sv).Natural := fun {_ _ _ _ _ _ f A A'} h v =>
  have e : (wordsQuad A (v.w 0) ((range 8).map (frow v))).map f.w = wordsQuad A' ((after f v).w 0) ((range 8).map (frow (after f v))) := by
    simp only [wordsQuad, map_cons, map_flatMap, flatMap_map, map_nil, h.n2, h.bits]; rfl
  ⟨rfl, (congrArg _ e.symm).trans (h.H ..).symm, e.symm⟩
theorem o_nat {P d R} (n : P.vt.Nat) : (oR P d R).Natural := fun {_ _ _ _ _ _ f A A'} h v =>
  have k := cutQuad_ok (two := false) (cv := true) (d := d) (m := 8) (R := R) (o := opsB 0 .z) n
  ⟨(k.natural h v).1, by simp only [oR, h.H, map_cons, h.n, map_tail, k.hom h, words_hom h, h.cN]; rw [show (cutQuad P false true d 8 R).inp (after f v) = _ from (Tr.vin.map_ofVars _ v f).symm]; rfl, rfl⟩
theorem opn_nat (t) : (opnR t).Natural := fun h v => ⟨rfl, rfl, by simp only [opnR]; split <;> simp only [map_cons, map_nil, map_append, map_flatMap, map_map, h.H, h.n] <;> rfl⟩
variable {W : Type} [DecidableEq W] {o : Ops W} {D : List (Call W)} {v : Vars W U Bool} (hn : Safe.NumInj o) {P cv d dp}
theorem pairs {α β} {f g : α → W} {f' g' : β → W} : ∀ {l : List α} {r : List β}, (l.flatMap fun a => [f a, g a]) = (r.flatMap fun b => [f' b, g' b]) → l.map (fun a => (f a, g a)) = r.map fun b => (f' b, g' b)
  | [], [], _ => rfl | [], _ :: _, e => nomatch e | _ :: _, [], e => nomatch e
  | _ :: _, _ :: _, e => by simp only [flatMap_cons, cons_append, nil_append, cons.injEq] at e; rw [map_cons, map_cons, e.1, e.2.1, pairs e.2.2]
include hn
theorem tie {h} {ports : Rows W} (e : pws (val o) v = (wordsQuad (val o) h ports).tail) : ports.map (fun r => (r.w (val o) 0, r.n (val o) 0, r.b (val o) 0)) = (range 8).map fun j => (v.w (10 + 12 * j), v.n (10 + 12 * j), v.b (10 + 12 * j)) := by
  have e := pairs e
  refine ext_getElem (by simpa using (congrArg length e).symm) fun i a b => ?_
  have q := getElem_of_eq e (i := i) (by simpa using b)
  simp only [getElem_map, Prod.mk.injEq] at q ⊢
  have u := hn.pk q.2
  exact ⟨q.1.symm, u.1.symm, by have := u.2.1; revert this; cases v.b _ <;> cases Row.b .. <;> first | exact fun _ => rfl | exact fun z => absurd (show (_ : U) = _ from z) (by simp [val, ofBits])⟩
variable (nc : NC o.H (zero o) D)
include nc
/-- a child-verifier circuit and the glue of hs, hv show one word: the same hr and ports -/
theorem hs_tie {t} {u : Vars W U Bool} (a : (t, v.w 1 :: pws (val o) v) ∈ D) (b : (t, wordsQuad (val o) (u.w 0) ((range 8).map (frow u))) ∈ D)
    (e : o.H t (v.w 1 :: pws (val o) v) = o.H t (wordsQuad (val o) (u.w 0) ((range 8).map (frow u)))) : v.w 1 = u.w 0 ∧ (range 8).map (prow v) = (range 8).map (frow u) := by
  have q := cons.inj (nc.args a b e).2; have r := tie hn (h := u.w 0) q.2
  rw [map_map] at r
  exact ⟨q.1, map_congr_left fun j m => by have := map_inj_left.1 r j m; simp only [Function.comp, Prod.mk.injEq] at this; simp only [prow, ← this.1, ← this.2.1, ← this.2.2]; rfl⟩
/-- the circuit of V without the child and the glue of val: the root is V's item and Val holds of V's ports -/
theorem val_tie {x : VPub W U Bool} {w : VWit W U Bool} (a : (1041, v.w 1 :: v.w 2 :: (val o).n (v.n 1) :: pws (val o) v) ∈ D) (b : (1041, x.D (val o) :: x.anc :: (val o).n w.e :: (wordsQuad (val o) w.hr (w.hist.take 8)).tail) ∈ D)
    (e : o.H 1041 (v.w 1 :: v.w 2 :: (val o).n (v.n 1) :: pws (val o) v) = o.H 1041 (x.D (val o) :: x.anc :: (val o).n w.e :: (wordsQuad (val o) w.hr (w.hist.take 8)).tail))
    (k : Val o P cv d dp D (v.w 2) (v.n 1) ((range 8).map (prow v))) : o.H DomainTagNumber.it [v.w 1, v.w 2] = itemV (val o) x ∧ Val o P cv d dp D x.anc w.e (w.hist.take 8) := by
  have q := (nc.args a b e).2; simp only [cons.injEq] at q
  obtain ⟨o0, o1, t, p1, p2, p3, p4⟩ := k
  refine ⟨by rw [q.1, q.2.1]; rfl, o0, o1, t, p1, p2, q.2.1 ▸ p3, fun r m z => ?_⟩
  obtain ⟨j, u, y⟩ := mem_map.1 (tie hn q.2.2.2 ▸ mem_map_of_mem m); simp only [Prod.mk.injEq] at y
  rw [← y.1, ← y.2.1, ← hn.n q.2.2.1]; exact p4 _ (mem_map_of_mem u) (y.2.2.trans z)
omit hn in
/-- the premise of checkX, checkY: each shown word is (lo, bit, 0, 0) -/
theorem be_tie {t h l l'} {ports : Rows W} (s : l.length = l'.length) (a : (t, l ++ (range 8).flatMap fun j => [v.w (10 + 12 * j), v.w (11 + 12 * j)]) ∈ D) (b : (t, l' ++ (wordsQuad (val o) h ports).tail) ∈ D)
    (e : o.H t (l ++ (range 8).flatMap fun j => [v.w (10 + 12 * j), v.w (11 + 12 * j)]) = o.H t (l' ++ (wordsQuad (val o) h ports).tail)) : ∀ j < 8, ∃ n c, v.w (11 + 12 * j) = (val o).n2 n ((val o).bits [c]) := fun j z =>
  let ⟨_, _, y⟩ := mem_map.1 (pairs (append_inj (nc.args a b e).2 s).2 ▸ mem_map_of_mem (mem_range.2 z)); ⟨_, _, (Prod.mk.inj y).2.symm⟩
end LedgerRules.ChainCircuits.CachedHistory
#print axioms LedgerRules.ChainCircuits.CachedHistory.val_tie
#print axioms LedgerRules.ChainCircuits.CachedHistory.hs_tie
#print axioms LedgerRules.ChainCircuits.CachedHistory.be_tie
#print axioms LedgerRules.ChainCircuits.CachedHistory.o_nat

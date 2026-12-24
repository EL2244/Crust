import LedgerRules.CachedRowBackend
/-! Got, HeldV, leaf_R of the recursive design's verifier, with the history inputs fixed by the leaf (hin). rec_all and rec_chainP use this form, and not the general one of CachedRowBackend. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (d m dp : Nat) (D : Cs W) (vs : List (View W)) (as : List (Anc W)) (Au : Auth) (us : List (Step W))
def Got (R : Nat) (x : VPub W U Bool) (w : VWit W U Bool) (rows : Rows W) : Prop := .v x w ∈ us ∧ buildQuad o P false true d m R (setOf P false vs) w.e.toNat (hin o P x w) = some rows
def HeldV (R : Nat) (x : VPub W U Bool) : Prop := ∃ b w ls rows, ls ⊆ lifts us ∧ unlift o P x.anc ls = some b ∧
  Got o P d m vs us R { x with anc := b } w rows ∧ ChainCircuits.R o P (hQuad P false true d m R) Au (.v { x with anc := b }) (.v [] { w with hist := rows }) = some []
variable {o P d m dp D vs as Au us} (ho : Gap.Ord o.lt) (hn : Safe.NumInj o) (en : Ends o) (nc : NC o.H (zero o) D) (c : Ctx o P d m dp D vs as) (u : Two o P d m dp D vs as Au us)
include ho hn en nc c u
theorem leaf_R {x w} (h : .v x w ∈ us) (k : Can o P as x.anc) : ∃ R0, ∀ R ≥ R0, ∃ rows, Got o P d m vs us R x w rows ∧ ChainCircuits.R o P (hQuad P false true d m R) Au (.v x) (.v [] { w with hist := rows }) = some [] := by
  obtain ⟨hP, ⟨K, s, rn, an⟩, aD, fD, eD, fit, hm, hw⟩ := c
  obtain ⟨_, r⟩ := leaf_ok u.1 _ h
  simp only [Step.ok, ChainCircuits.R, unlift, Option.bind_some, Option.isSome_ite, Bool.and_eq_true, beq_iff_eq] at r
  obtain ⟨⟨l, sh⟩, ok⟩ := r
  have c : ChainCircuits.ancC o w.e w.rt w.hr w.sp ∈ D := u.2.1 _ h (.tail _ (.tail _ (.head _)))
  simp only [VWit.shape, outQuad, hQuad, Bool.and_eq_true, beq_iff_eq, replicate_zero, append_nil] at sh
  have lh : w.hist.length = m + P.C := by simpa using congrArg length sh.2
  rw [V, ok_appQ, Bool.and_eq_true] at ok
  have a : x.anc = ancOf (val o) P w.e w.rt w.hr w.sp := by
    have := all_eq_true.1 ok.1 _ (.head _); simpa [hP.on, Chk.ok, Alg.tt, show (val o).cB true = true from rfl] using this
  obtain v | v := u.2.2.2 x w h
  · obtain ⟨R0, h1⟩ := val_rows hP ho hn en nc rn an aD fD eD fit hm hw (a ▸ k) c (by simp [VPub.on, l, sh.1.1]) (by simp [lh]) ok.2 (a ▸ v)
    refine ⟨R0, fun R g => (h1 R g).imp fun rows ⟨b, h2⟩ => ⟨⟨h, b⟩, ?_⟩⟩
    have : P.ok (V (val o) P (hQuad P false true d m R) { x with anc := x.anc } { w with hist := rows }) = true := by
      rw [V, ok_appQ, Bool.and_eq_true]; exact ⟨ok.1, h2.2⟩
    simp only [ChainCircuits.R, unlift, Option.bind_some, this, VWit.shape, l, sh.1.1, sh.1.2, h2.1, BEq.rfl, Bool.and_self, ite_true]
  obtain ⟨j, le, lt, e1, e2⟩ := (a ▸ k).opn hP hn nc rn an aD c
  have x24 : j ≤ 2 ^ 24 := Nat.le_trans (Nat.le_of_lt lt) (Nat.pow_le_pow_right (by omega) hw)
  obtain ⟨o1, o2⟩ := ok
  generalize hp : map _ (zip _ w.pos) = ps at o2
  have lp : ps.length = P.C := by simp [← hp, VPub.on, l, sh.1.1]
  replace o2 : P.ok (outerQuad (val o) false true (.ofNat j) (w.hist.take m) (ps.zip (w.hist.drop m))) = true := e1 ▸ o2
  rw [outerQuad_iff o false true hP (by omega)] at o2
  obtain ⟨rs, e⟩ := pool_some ho (d := d) (m := m) (n := j) (files := setOf P false vs) (cv := true) (P := P) ps.zipIdx fun p mp s z a b => by
    have hi := mk_mem_zipIdx_iff_getElem?.1 mp
    have il := (List.getElem?_eq_some_iff.1 hi).1
    have := o2 _ (mem_of_getElem? (getElem?_zip_eq_some (z := (_, _)).2 ⟨hi, getElem?_eq_getElem (by simp; omega)⟩))
    obtain ⟨y, my, t⟩ := this.1 (by simp only [owesQuad, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨s, Nat.lt_of_le_of_lt a b⟩)
    obtain ⟨u1, u2, u3⟩ := this.2 y my t
    have t : Span o P true _ (y.1.w (val o) 0) (y.1.n (val o) 0).toNat (UInt64.ofNat j).toNat := v.symm.elim (fun v => e1 ▸ v k _ (fst_mem_of_mem_zipIdx my) u1) fun v => Kid.tr (cv := true) (sv := false) hP ho hn en nc (by omega) (fun _ q => let ⟨i, p, q⟩ := mem_flatMap.1 q; fD (mem_flatMap.2 ⟨i, mem_range.2 (Nat.lt_of_lt_of_le (mem_range.1 p) le), q⟩)) (e2 ▸ v)
      (fst_mem_of_mem_zipIdx my) u1
    exact u2 ▸ t z (Nat.le_trans u3 a) (by simp only [UInt64.toNat_ofNat']; omega)
  refine ⟨rs.length, fun R g => ?_⟩
  obtain ⟨rows, b⟩ : ∃ y, buildQuad o P false true d m R (setOf P false vs) j ps = some y := ⟨_, by simp only [buildQuad, e, Option.bind_some]; exact ite_eq_left g⟩
  have q := buildQuad_ok o false true d m hP fit x24 lp hm b
  refine ⟨rows, ⟨h, by rw [show hin o P x w = ps from hp, e1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact b⟩, ?_⟩
  have : P.ok (V (val o) P (hQuad P false true d m R) { x with anc := x.anc } { w with hist := rows }) = true := by
    rw [V, ok_appQ, Bool.and_eq_true]; exact ⟨o1, by have := q.2; rw [← e1, show j - false.toNat = j from rfl, ← e2, ← hp] at this; exact this⟩
  simp only [ChainCircuits.R, unlift, Option.bind_some, this, VWit.shape, l, sh.1.1, sh.1.2, q.1, BEq.rfl, Bool.and_self, ite_true]
end LedgerRules.RecursiveRows.RecursiveSoundness

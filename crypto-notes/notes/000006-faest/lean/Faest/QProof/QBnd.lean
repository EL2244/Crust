import Faest.QProof.QCount
import Faest.QProof.FinDefs
/-! The wrappers keep the query bounds. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx} {d : Nat} {α β : Type} {p : WQ → Bool} {p' : Query → Bool}

theorem qb_memo {rho : Prog C.WSig C.Key} (hr : rho.AtMost (S := C.WSig) p 0) {B : QProg C.WSig C.P.M d α} {n}
    (h : B.AtMost p p' n) : (C.memo rho B).AtMost p p' n := by
  have := QProg.atMost_simulate (S := C.WSig) (P := p) (h := C.memoOracles rho) (ov := fun _ _ => none)
    (p₂ := fun _ => false) (c := 0) (n₂ := 0) (fun q s => ?_) h (QProg.atMost_false _ _) []
  · exact QProg.AtMost.map (by simpa using this) _
  · cases q with
    | ro q => simpa [memoOracles] using (atMost_ask (S := C.WSig) (p := p) (.ro q)).map fun a => (a, s)
    | sign msg =>
      refine AtMost.bind0 hr fun ρ => ?_
      split
      · trivial
      · simpa using (atMost_ask (S := C.WSig) (p := p) (.sign msg)).map fun σ => (σ, ((msg, ρ), σ) :: s)

theorem qb_punct (sel) {B : QProg C.WSig C.P.M d α} :
    ∀ {n}, B.AtMost p p' n → (C.punct sel B).AtMost p p' n := by
  induction B with
  | pure a => intro _ _; trivial
  | unif j k ih => exact fun h i => ih i (h i)
  | query q k ih =>
    intro n h
    rw [QProg.atMost_query] at h
    cases q with
    | ro q =>
      unfold punct; split
      · trivial
      · exact QProg.atMost_query.2 ⟨h.1, fun r => ih r (h.2 r)⟩
    | sign m => unfold punct; exact QProg.atMost_query.2 ⟨h.1, fun r => ih r (h.2 r)⟩
  | gate U hU k ih => exact fun h => ih h
  | measure b k ih => exact fun h r => ih r (h r)
  | qquery x put hk k ih =>
    intro n h r
    rw [QProg.atMost_qquery] at h
    cases r
    · exact QProg.atMost_qquery.2 ⟨h.1, ih h.2⟩
    · trivial

theorem qb_pick (sel) {B : QProg C.WSig C.P.M d α} :
    ∀ {n} i, B.AtMost p p' n → (C.pick sel B i).AtMost p p' n := by
  induction B with
  | pure a => intro _ _ _; trivial
  | unif j k ih => exact fun i h l => ih l i (h l)
  | query q k ih =>
    intro n i h
    rw [QProg.atMost_query] at h
    cases q with
    | ro q =>
      unfold pick; split
      · split
        · trivial
        · exact QProg.atMost_query.2 ⟨h.1, fun r => ih r _ (h.2 r)⟩
      · exact QProg.atMost_query.2 ⟨h.1, fun r => ih r _ (h.2 r)⟩
    | sign m => unfold pick; exact QProg.atMost_query.2 ⟨h.1, fun r => ih r _ (h.2 r)⟩
  | gate U hU k ih => exact fun i h => ih i h
  | measure b k ih => exact fun i h r => ih r i (h r)
  | qquery x put hk k ih =>
    intro n i h
    rw [QProg.atMost_qquery] at h
    unfold pick; split
    · split
      · exact fun _ => trivial
      · exact QProg.atMost_qquery.2 ⟨h.1, ih _ h.2⟩
    · exact QProg.atMost_qquery.2 ⟨h.1, ih _ h.2⟩

variable {B : QProg C.WSig C.P.M d α} {q : Tag → Nat} {qs : Nat}

theorem QBnd.memo_bits (h : C.QBnd B q qs) : C.QBnd (C.memo (bits _) B) q qs :=
  ⟨fun t => qb_memo (atMost_bits _ _) (h.1 t), qb_memo (atMost_bits _ _) h.2⟩
theorem QBnd.memo_pure (h : C.QBnd B q qs) (ρ) : C.QBnd (C.memo (.pure ρ) B) q qs :=
  ⟨fun t => qb_memo (rho := .pure ρ) trivial (h.1 t), qb_memo (rho := .pure ρ) trivial h.2⟩
theorem QBnd.punct (h : C.QBnd B q qs) (sel) : C.QBnd (C.punct sel B) q qs :=
  ⟨fun t => qb_punct sel (h.1 t), qb_punct sel h.2⟩
theorem QBnd.pick (h : C.QBnd B q qs) (sel i) : C.QBnd (C.pick sel B i) q qs :=
  ⟨fun t => qb_pick sel i (h.1 t), qb_pick sel i h.2⟩
theorem QBnd.unif {n} {k : Fin (n + 1) → QProg C.WSig C.P.M d α} (h : ∀ i, C.QBnd (k i) q qs) :
    C.QBnd (.unif n k) q qs := ⟨fun t i => (h i).1 t, fun i => (h i).2⟩
theorem QBnd.map (h : C.QBnd B q qs) (f : α → β) : C.QBnd (B.bind fun a => .pure (f a)) q qs :=
  ⟨fun t => (h.1 t).map f, h.2.map f⟩

variable {A : C.QForger}
theorem QBounded.bnd (hA : C.QBounded A q qs) (pk) : C.QBnd (A.run pk) q qs := hA pk
theorem qbnd_famRand (hA : C.QBounded A q qs) (sel pk) : C.QBnd (C.famRand A sel pk) q qs :=
  (hA.bnd pk).memo_bits
theorem qbnd_famPick (hA : C.QBounded A q qs) (n sel pk) : C.QBnd (C.famPick A n sel pk) q qs :=
  QBnd.unif fun i => (hA.bnd pk).memo_bits.pick sel i
theorem qbnd_famFixed (hA : C.QBounded A q qs) (sel pk) : C.QBnd (C.famFixed A sel pk) q qs :=
  (hA.bnd pk).memo_pure 0
theorem qbnd_famPunct (hA : C.QBounded A q qs) (sel pk) : C.QBnd (C.famPunct A sel pk) q qs :=
  (((hA.bnd pk).memo_pure 0).punct sel).map _
theorem qbnd_famFind (hA : C.QBounded A q qs) (sel pk) : C.QBnd (C.famFind A sel pk) q qs :=
  (((hA.bnd pk).memo_pure 0).punct sel).map _

theorem noH3_finEuf (pk) : NoH3 (C.finEuf pk) := fun a v =>
  (atMost_finEuf (t := .H3) pk a v).mono (by simp [costVerify, costChals, costBody, costRec, tg])
theorem setFin_finEuf (pk) : SetFin (C.finEuf pk) := fun a v v' h => by
  have e : ∀ f, v.all f = v'.all f := fun f => Bool.eq_iff_iff.2 (by simp only [List.all_eq_true, h])
  unfold finEuf; simp only [e]

theorem qb_weaken {S : Sig} {m : Nat} {p₁ p₂ : S.Q → Bool} (hp : ∀ q, p₂ q = true → p₁ q = true)
    {B : QProg S m d α} : ∀ {n}, B.AtMost p₁ p' n → B.AtMost p₂ p' n := by
  induction B with
  | pure a => intro _ _; trivial
  | unif j k ih => exact fun h i => ih i (h i)
  | query q k ih =>
    intro n h
    rw [QProg.atMost_query] at h ⊢
    refine ⟨fun e => h.1 (hp q e), fun r => (ih r (h.2 r)).mono ?_⟩
    by_cases e : p₂ q
    · simp [e, hp q e]
    · simp only [e]; split <;> simp
  | gate U hU k ih => exact fun h => ih h
  | measure b k ih => exact fun h r => ih r (h r)
  | qquery x put hk k ih =>
    intro n h
    rw [QProg.atMost_qquery] at h ⊢
    exact ⟨h.1, ih h.2⟩

theorem qrepeats_of_bounded (hA : C.QBounded A q qs) : C.QRepeats A qs := fun pk msg =>
  qb_weaken (fun x e => by cases x <;> simp_all [WQ.isSign, WQ.isSignOf]) (hA pk).2

end Ctx
end Faest

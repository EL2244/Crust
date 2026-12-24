import Model.PR.Field
import Model.PR.Mach
namespace E2E.PR
open Lean.Grind MM Fields Classical
set_option linter.unusedSectionVars false
attribute [local irreducible] Par.Form view Par.send Par.out

theorem dimP : XP'.dim = 16 := spec_fields.2.2.1.1
theorem dimQ : XQ'.dim = 32 := spec_fields.2.2.2.1.1
theorem eltAt_congr {F E : Type} [Field F] [Field E] (X : Ext F E) {v w : Nat → F} (o : Nat)
    (h : ∀ m, m < X.dim → v (o + m) = w (o + m)) : eltAt X v o = eltAt X w o := X.ofCoords_congr h
attribute [local irreducible] XP' XQ'

def zk (R : Par) (t : RunSt) (j : Id) : Vec := ((Par.keyAt t j).sub ((R.kappa t).at R.cOld j)).vec
noncomputable def mR (R : Par) : Mach Om RunSt RunIn RunOut := ⟨.init, R.step⟩
def addOut (a : RunOut) (s : Sec) : RunOut := match a with | .pass o cs f => .pass (o.add s) cs f | a => a
noncomputable def mZ (R : Par) : Mach Om RunSt RunIn RunOut := ⟨.init, fun ω t x =>
  let r := R.step ω (Par.rekey t (zk R t)) x
  (addOut r.1 ((R.kappa t).at R.cNew (Par.actor x)),
   Par.rekey r.2 fun j => (((t.join j).orElse fun _ => r.2.join j).map Join.key).getD Vec.nil)⟩
noncomputable def newSh (R : Par) (ω : Om) (u : RunSt) (cs : List Common) (j : Id) : Sec :=
  (stored .reshare (R.outAt ω u cs j) (cs.getD 2 .nil).sum).sec
def OldOk (R : Par) (t : RunSt) : Prop := FitS R.f (R.hon R.S) (fun j => (zk R t j).sec) .zero
def badZ (R : Par) (ω : Om) (t : RunSt) (x : RunIn) : Prop :=
  ∃ o cs f, (R.step ω (Par.rekey t (zk R t)) x).1 = .pass o cs f ∧ OldOk R t ∧
    ¬ FitS R.f' (R.hon R.N) (newSh R ω (R.step ω (Par.rekey t (zk R t)) x).2 cs) .zero
def badR (R : Par) (ω : Om) (t : RunSt) (x : RunIn) : Prop :=
  ∃ o cs f, (R.step ω t x).1 = .pass o cs f ∧ OldOk R t ∧ ¬ FitS R.f' (R.hon R.N) (newSh R ω (R.step ω t x).2 cs) (R.kappa t)

variable {R : Par} {ω : Om} (hR : R.Ok) (hk : R.kind = .reshare)
include hk
theorem step_inv {t : RunSt} (hI : Inv R ω t) (x : RunIn) : Inv R ω (R.step ω t x).2 := (step_case hk t x).inv hI
theorem step_ext {t : RunSt} (hI : Inv R ω t) (x : RunIn) : Grows t (R.step ω t x).2 := (step_case hk t x).ext hI
theorem after_inv {t : RunSt} (hI : Inv R ω t) (l : List RunIn) : Inv R ω ((mR R).after ω t l) ∧ Grows t ((mR R).after ω t l) := by
  induction l generalizing t with
  | nil => exact ⟨hI, .refl _⟩
  | cons q l ih => exact ⟨(ih (step_inv hk hI q)).1, (step_ext hk hI q).trans (ih (step_inv hk hI q)).2⟩
theorem step_join (t : RunSt) (x : RunIn) (h : 0 < ((R.step ω t x).2.tr (Par.actor x)).length) : (R.step ω t x).2.join = t.join := by
  have c := step_case (ω := ω) hk t x
  generalize R.step ω t x = r at c h
  cases c with
  | idle => rfl
  | peek => rfl
  | drop => rfl
  | join i J => rw [emit_tr] at h; simp [Par.actor, upd_self] at h
  | acc => exact emit_join _ _ _ _
omit hk in
theorem joined {t : RunSt} (hI : Inv R ω t) {i : Id} (h : 0 < (t.tr i).length) : ∃ J, t.join i = some J := by
  cases e : t.join i with
  | none => rw [hI.nj i e] at h; cases h
  | some J => exact ⟨J, rfl⟩
omit hk in
theorem viewAt_eq {t : RunSt} {i J} (h : t.join i = some J) : R.viewAt ω t i = view R.C ω i J := by simp [Par.viewAt, h]

theorem after_dealt {t : RunSt} (hI : Inv R ω t) {i : Id} (h : 2 ≤ (t.tr i).length) {j : Id} (hj : j ∈ R.hon R.places) :
    0 < (t.tr j).length := by
  obtain ⟨J, hJ⟩ := joined hI (i := i) (by omega)
  obtain ⟨tr, x, rest, e, hl⟩ := cut (t.tr i) (n := 1) (by omega)
  obtain ⟨J', tr', rest', _, b, c, _⟩ := hI.peer hJ e (hl ▸ lst1 hk) (hI.jn i J hJ).1 (mem_hon.1 hj).1 (mem_hon.1 hj).2
  have := congrArg List.length c
  rw [b, List.length_append]; simp only [List.length_map] at this; omega
omit hk in
theorem kappa_congr {t T : RunSt} (h : ∀ j ∈ R.hon R.S, t.join j = T.join j) : R.kappa t = R.kappa T := by
  unfold Par.kappa secOf
  have e : ∀ j ∈ R.hon R.S, Par.keyAt t j = Par.keyAt T j := fun j hj => by unfold Par.keyAt; rw [h j hj]
  congr 3 <;> funext n <;> exact interp_congr (fun j hj => by rw [e j hj]) _
omit hk in
theorem hon_places {j : Id} (h : j ∈ R.hon R.S) : j ∈ R.hon R.places :=
  mem_hon.2 ⟨List.mem_append_left _ (mem_hon.1 h).1, (mem_hon.1 h).2⟩
theorem join_fixed {t T : RunSt} (hI : Inv R ω t) (hE : Grows t T) {i : Id} (h : 2 ≤ (t.tr i).length) :
    ∀ j ∈ R.hon R.places, t.join j = T.join j := fun j hj => by
  obtain ⟨J, hJ⟩ := joined hI (after_dealt hk hI h hj)
  rw [hJ, hE.jn j J hJ]

noncomputable def shP (R : Par) (ω : Om) (t : RunSt) (j : Id) : Val → FP := sh R ptP (R.viewAt ω t j).s.p (delP (t.tr j)) j
noncomputable def shQ (R : Par) (ω : Om) (t : RunSt) (j : Id) : Val → Fq := sh R ptQ (R.viewAt ω t j).s.q (delQ (t.tr j)) j

omit hk in
theorem fit_val {F : Type} [Field F] {pt : Id → F} {f : Nat} {G H : List Id} (hG : Distinct pt G) (hl : f + 1 ≤ G.length)
    (hs : H ⊆ G) {e : Id → List F} {lo hi m : Nat} (h : FitAll pt f G e lo hi) (h1 : lo ≤ m) (h2 : m < hi) {s : Id → F}
    (he : ∀ j ∈ H, (e j).getD m 0 = s j) : Fit pt f H s (valAt pt G e m) := by
  obtain ⟨a, ha⟩ := (h m h1 h2).fit
  have : a = valAt pt G e m := ha.eq_interp hG hl
  exact this ▸ (ha.subset hs).congr fun j hj => (he j hj).symm

include hR
theorem coin_val {t : RunSt} (hI : Inv R ω t) {i : Id} (h : 4 ≤ (t.tr i).length) :
    (∀ m, m < 16 → Fit ptP R.f (R.hon R.S) (fun j => shP R ω t j (.inl m)) (valAt ptP R.S (fun j => (((t.tr i).getD 3 .nil).com.ents j).p) m)) ∧
    ∀ m, m < 32 → Fit ptQ R.f (R.hon R.S) (fun j => shQ R ω t j (.inl m)) (valAt ptQ R.S (fun j => (((t.tr i).getD 3 .nil).com.ents j).q) m) := by
  obtain ⟨J, hJ⟩ := joined hI (i := i) (by omega)
  obtain ⟨tr, x, rest, e, hl⟩ := cut (t.tr i) (n := 3) (by omega)
  have ex : (t.tr i).getD 3 .nil = x := by rw [e, ← hl]; simp
  have ht := (hI.acc i J tr x rest hJ e).test
  unfold Par.test at ht; rw [if_pos hk] at ht
  have ht := ht.1 (by simpa using hl)
  have pe : ∀ j ∈ R.hon R.S, x.com.ents j = ⟨tab 16 fun m => shP R ω t j (.inl m), tab 32 fun m => shQ R ω t j (.inl m)⟩ := by
    intro j hj
    obtain ⟨J', tr', rest', a, b, c, d, _⟩ := hI.peer hJ e (hl ▸ lst3 hk) (hI.jn i J hJ).1 (mem_hon.1 hj).1 (mem_hon.1 hj).2
    have l' : tr'.length = 3 := by simpa [hl] using congrArg List.length c
    rw [d, send3 hk l' (mem_hon.1 hj).1]
    simp only [shP, shQ, viewAt_eq a, b, delP_append (show 0 < tr'.length by omega), delQ_append (show 0 < tr'.length by omega)]
  have hs : R.hon R.S ⊆ R.S := fun j hj => (mem_hon.1 hj).1
  have hl' := hR.S_len
  rw [ex]
  exact ⟨fun m hm => fit_val (ptsP hR hk).S (by omega) hs ht.1 (Nat.zero_le _) hm fun j hj => by
      rw [pe j hj]; simp only [tab_getD, if_pos hm],
    fun m hm => fit_val (ptsQ hR hk).S (by omega) hs ht.2 (Nat.zero_le _) hm fun j hj => by
      rw [pe j hj]; simp only [tab_getD, if_pos hm]⟩

theorem coin_agree {t : RunSt} (hI : Inv R ω t) {i i' : Id} (h : 4 ≤ (t.tr i).length) (h' : 4 ≤ (t.tr i').length) :
    R.coinP' ((t.tr i).getD 3 .nil).com = R.coinP' ((t.tr i').getD 3 .nil).com ∧
    R.coinQ' ((t.tr i).getD 3 .nil).com = R.coinQ' ((t.tr i').getD 3 .nil).com := by
  have a := coin_val hR hk hI h
  have b := coin_val hR hk hI h'
  have hl := (hon_len hR hk).1
  unfold Par.coinP' Par.coinQ'
  exact ⟨eltAt_congr XP' 0 fun m hm => by
      rw [dimP] at hm; rw [Nat.zero_add]; exact Fit.unique ((ptsP hR hk).S.filter _) hl (a.1 m hm) (b.1 m hm),
    eltAt_congr XQ' 0 fun m hm => by
      rw [dimQ] at hm; rw [Nat.zero_add]; exact Fit.unique ((ptsQ hR hk).S.filter _) hl (a.2 m hm) (b.2 m hm)⟩

omit hR in
theorem pass_case {t : RunSt} {x : RunIn} {o cs f} (h : (R.step ω t x).1 = .pass o cs f) :
    ∃ i y J, x = .reply i y ∧ t.join i = some J ∧ i ∉ R.S ∧ (t.tr i).length = 4 ∧ (R.step ω t x).2.tr i = t.tr i ++ [y] ∧
      (R.step ω t x).2.join = t.join ∧ cs = (t.tr i ++ [y]).map (·.com) ∧ o = R.out (view R.C ω i J) i (t.tr i ++ [y]) := by
  have c := step_case (ω := ω) hk t x
  generalize R.step ω t x = r at c h
  cases c with
  | idle => cases h
  | peek => cases h
  | drop => cases h
  | join i J =>
    unfold Par.emit at h; dsimp only at h
    rw [if_neg (fun c => by have := stop_ge hk i; have := c.1; simp at this; omega)] at h; cases h
  | acc i y J hJ hl =>
    have h' := h
    unfold Par.emit at h; dsimp only at h
    split at h
    · rename_i c
      have hi : i ∉ R.S := c.2.1.resolve_left fun c => c hk
      have := c.1; rw [stop_new hk hi, List.length_append] at this
      cases h
      exact ⟨i, y, J, rfl, hJ, hi, by simpa using this, by rw [emit_tr, upd_self], emit_join _ _ _ _, rfl, rfl⟩
    · cases h

omit hR in
theorem outAt_eq (u : RunSt) (cs j) : R.outAt ω u cs j =
    ⟨fun n => if n < 2176 then shP R ω u j (.inr n) else 0, fun n => if n < 1024 then shQ R ω u j (.inr n) else 0⟩ := by
  unfold Par.outAt; rw [hk]; dsimp only; rw [shP_eq, shQ_eq]; rfl
omit hR in
theorem out_eq (u : RunSt) (cs j) : R.out (R.viewAt ω u j) j (u.tr j) = R.outAt ω u cs j := by
  unfold Par.out Par.outAt; rw [hk]
omit hR hk in
theorem kappa_p (t : RunSt) {n : Nat} (h : ¬ n < 2176) : (R.kappa t).p n = 0 := by
  simp only [Par.kappa, Sec.vec, Vec.sec, tab_getD, if_neg h]
omit hR hk in
theorem kappa_q (t : RunSt) {n : Nat} (h : ¬ n < 1024) : (R.kappa t).q n = 0 := by
  simp only [Par.kappa, Sec.vec, Vec.sec, tab_getD, if_neg h]
omit hR in
theorem newSh_p (u : RunSt) (cs j n) : (newSh R ω u cs j).p n =
    if n < 2176 then shP R ω u j (.inr n) + (cs.getD 2 .nil).sum.p.getD n 0 else 0 := by
  unfold newSh stored; rw [if_neg (by decide), outAt_eq hk]
  simp only [Vec.sec, tab_getD]; split <;> rfl
omit hR in
theorem newSh_q (u : RunSt) (cs j n) : (newSh R ω u cs j).q n =
    if n < 1024 then shQ R ω u j (.inr n) + (cs.getD 2 .nil).sum.q.getD n 0 else 0 := by
  unfold newSh stored; rw [if_neg (by decide), outAt_eq hk]
  simp only [Vec.sec, tab_getD]; split <;> rfl

end E2E.PR

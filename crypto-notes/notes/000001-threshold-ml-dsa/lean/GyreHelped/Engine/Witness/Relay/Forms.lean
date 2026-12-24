import GyreHelped.Engine.Witness.Relay.Local
import GyreHelped.Engine.Proof.Deal.Forms
import GyreHelped.Engine.Proof.Deal.Masks
import GyreHelped.Engine.Proof.Forms
import GyreHelped.Engine.Proof.Carry.Key.Alike
/-! # The dealings of key generation in a relayed run, and what the holders keep

In a relayed key generation each helper takes its points of one family of polynomials (`formsP`), which is well formed for the
holders' keys (`formsP_for`). A helper that has passed keeps the value of that pass (`firstPass_of_pass`), which its last echo gave.
A holder's shares are linear in its values (`keyShare`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
open Finset hiding image
open Gyre.Circuit (KeyDraw)
open Parts (Low)

variable {p : Setup} {L : Layer.LockField}

section Forms
variable (sl : Key.Slots L) (w : Own p L) (ω : Table p L) (r : Run p)
/-- What party `a` sends helper `b` when it deals its forms (in setting A a holder deals as a helper). -/
def formSpec (a : Role p) (b : Fin p.M) : List Fq := if p.settingA = true ∧ a.isRight then [] else
  Deal.formSent p.levels (formSeedsOf a) a.helper (dealtCount sl a) (dealtValues sl (w.tab ω a) r a)
    (fun b => w.mix ω r (.inr ()) 0 a (.inl b)) b
/-- The polynomial through the helpers' points of form `f` of value `c` of party `a`. -/
def formP (a : Role p) (c : ℕ) (f : Deal.Form) : Fq[X] := throughPts fun b =>
  Deal.formTaken p.levels (formSeedsOf a) a.helper (dealtValues sl (w.tab ω a) r a) (fun b => w.mix ω r (.inr ()) 0 a (.inl b)) b
    (formSpec sl w ω r a b) c f
/-- The dealings of key generation, as polynomials. -/
def formsP : Key.Forms Fq[X] p.N p.M L.ℓ sl.d :=
  let off := if p.settingA then L.ℓ * sl.d else 0
  ⟨fun i e c => formP sl w ω r (keyDealer i) (e.val * sl.d + c.val) .share,
    fun κ' i e c => formP sl w ω r (keyDealer i) (e.val * sl.d + c.val) (.level κ'),
    fun a e => formP sl w ω r (.inl a) (off + e.val) .share, fun κ' a e => formP sl w ω r (.inl a) (off + e.val) (.level κ')⟩
/-- What the relay delivers at take `k` of key generation. -/
def keySpec (k : ℕ) (c : Deal.Count) : Role p → Fin p.M → List Fq :=
  Sum.elim (fun i b => if k = 0 then formSpec sl w ω r (.inl i) b else Deal.sent (Key.geo p.M p.h) c (w.among ω r (.inr ()) k) i b)
    fun i => formSpec sl w ω r (.inr i)
variable {sl w ω r}

theorem formP_facts (hp : p.Ok) {a : Role p} (ha : ¬ (p.settingA = true ∧ a.isRight)) {c : ℕ} (hc : c < dealtCount sl a) :
    ((formP sl w ω r a c .share).natDegree ≤ p.h ∧ (formP sl w ω r a c .share).eval 0 = dealtValues sl (w.tab ω a) r a c) ∧
    ∀ l ∈ p.levels, (formP sl w ω r a c (.level l)).natDegree ≤ l + p.h - 1 ∧
      ∀ s < l, (formP sl w ω r a c (.level l)).eval (-((s : ℕ) : Fq)) = dealtValues sl (w.tab ω a) r a c := by
  have hh := OneKey.h_lt_M hp
  have hl (l) (h : l ∈ p.levels) : 1 ≤ l ∧ l + 2 * p.h ≤ p.M := ⟨hp.1.1.trans (hp.2.2.2.2.2.2.1 l h).1, (hp.2.2.2.2.2.2.1 l h).2⟩
  obtain ⟨h1, h2, h3, h4⟩ := Deal.formsFit p.M p.h (dealtCount sl a) p.levels (formSeedsOf a) a.helper (dealtValues sl (w.tab ω a) r a)
    (fun b => w.mix ω r (.inr ()) 0 a (.inl b)) c hp.1.2.2.2 (by cases a <;> exact Deal.card_within (by omega))
    fun l h => ⟨(hl l h).1, by have := hl l h; omega⟩
  have e (f) (hf : f ∈ Deal.forms p.levels) (hd : (Deal.formPoly (formSeedsOf a) (dealtValues sl (w.tab ω a) r a)
      (fun b => w.mix ω r (.inr ()) 0 a (.inl b)) c f).natDegree < p.M) : formP sl w ω r a c f = Deal.formPoly (formSeedsOf a)
      (dealtValues sl (w.tab ω a) r a) (fun b => w.mix ω r (.inr ()) 0 a (.inl b)) c f := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hp.helperPt_injective (fun b => ?_) ?_
    · rw [formP, throughPts_eval hp.helperPt_injective, formSpec, if_neg ha]
      exact h4 b hc f hf
    · rw [Fintype.card_fin]
      exact max_lt (throughPts_natDegree_lt (by omega) _) hd
  refine ⟨by rw [e .share (by simp [Deal.forms]) (h1.trans_lt (by omega))]; exact ⟨h1, h2⟩, fun l h => ?_⟩
  have := hl l h
  rw [e (.level l) (by simp [Deal.forms, h]) ((h3 l h).1.trans_lt (by omega))]
  exact ⟨(h3 l h).1, fun s hs => (h3 l h).2 ⟨s, hs⟩⟩

theorem keyValues_at (K : Fin L.ℓ → L.F) (e : Fin L.ℓ) (c : Fin sl.d) : keyValues sl K (e.val * sl.d + c.val) = sl.coords (K e) c := by
  have := Forms.flat_at (N := 1) (fun _ e c => sl.coords (K e) c) 0 e c
  rwa [show (finProdFinEquiv (finProdFinEquiv ((0 : Fin 1), e), c)).val = e.val * sl.d + c.val by simp [finProdFinEquiv]; ring] at this

theorem dealer_facts (hp : p.Ok) (i : Fin p.N) (e : Fin L.ℓ) (c : Fin sl.d) : ¬ (p.settingA = true ∧ (keyDealer i).isRight) ∧
    e.val * sl.d + c.val < dealtCount sl (keyDealer i) ∧
    dealtValues sl (w.tab ω (keyDealer i)) r (keyDealer i) (e.val * sl.d + c.val) = sl.coords (w.key ω r i e) c := by
  have hlt : e.val * sl.d + c.val < L.ℓ * sl.d := by
    have : (e.val + 1) * sl.d ≤ L.ℓ * sl.d := Nat.mul_le_mul_right _ e.2
    have := c.2
    rw [Nat.succ_mul] at *; omega
  by_cases hA : p.settingA = true
  · obtain ⟨h1, -, h2⟩ := hp.2.2.2.2.2.2.2.2.1 hA
    have hi : i.val < p.M := by rw [h1]; exact i.2
    have : w.tab ω (.inl ⟨i.val, hi⟩) = w.tab ω (.inr i) := if_congr (h2 _ i rfl) rfl rfl
    rw [show keyDealer i = .inl ⟨i.val, hi⟩ from dif_pos ⟨hA, hi⟩, this]
    refine ⟨by simp, by simp [dealtCount, hA]; omega, ?_⟩
    simp only [dealtValues, hA, if_true, if_pos hlt, dif_pos i.2]
    exact keyValues_at _ e c
  · rw [show keyDealer i = .inr i from dif_neg fun h => hA h.1]
    exact ⟨fun h => hA h.1, hlt, keyValues_at _ e c⟩

/-- The dealings are well formed for the holders' keys. -/
theorem formsP_for (hp : p.Ok) : FormsFor sl p.h p.levels (w.key ω r) (formsP sl w ω r) := by
  have hk (i e c) := formP_facts (w := w) (ω := ω) (r := r) hp (dealer_facts (sl := sl) (w := w) (ω := ω) (r := r) hp i e c).1
    (dealer_facts (w := w) (ω := ω) (r := r) hp i e c).2.1
  have hb (a : Fin p.M) (e : Fin 16) := formP_facts (sl := sl) (w := w) (ω := ω) (r := r) hp (a := .inl a) (by simp)
    (c := (if p.settingA then L.ℓ * sl.d else 0) + e.val) (by simp [dealtCount])
  simp only [fun i e c => (dealer_facts (sl := sl) (w := w) (ω := ω) (r := r) hp i e c).2.2] at hk
  exact ⟨fun i e c => (hk i e c).1, fun l hl i e c => (hk i e c).2 l hl, fun a e => (hb a e).1.1,
    fun l hl a e => ⟨((hb a e).2 l hl).1, fun s hs => (((hb a e).2 l hl).2 s hs).trans (hb a e).1.2.symm⟩⟩

variable {ns : Fin p.M → ℕ} {hold : Fin p.N → Fin p.M → List Fq}
theorem keyCrew_base (j : Fin p.M) : ((keyCrew (L := L) r ns hold).base j).party = .inl j ∧
    ((keyCrew (L := L) r ns hold).base j).run = (keyCrew (L := L) r ns hold).run := ⟨rfl, rfl⟩

/-- A helper's points of the dealings, once it has taken them as sent. -/
theorem proc_forms (hp : p.Ok) {D : Desk p 1} (hD : D.Good (keySpec sl w ω r)) (h0 : 0 < D.gs.length) (j : Fin p.M) :
    ((keyCrew r ns hold).proc w D j).forms sl (w.tab ω (.inl j)) D.V = (formsP sl w ω r).map (evalAt (helperPt j)) := by
  set x := (keyCrew (L := L) r ns hold).proc w D j
  have e (a : Role p) (c : ℕ) (f : Deal.Form) : Deal.formTaken p.levels (formSeedsOf a) a.helper
      (dealtValues sl (w.tab ω (.inl j)) x.run a) (fun b' => x.stream (w.tab ω (.inl j)) (.inr ()) 0 a (.inl b')) j
      ((x.got.getD 0 fun _ => []) a) c f = evalAt (helperPt j) (formP sl w ω r a c f) := by
    have hg : (x.got.getD 0 fun _ => []) a = formSpec sl w ω r a j := by
      have := congrFun (congrFun (hD.2.2 0 h0) a) j
      rw [show keySpec sl w ω r 0 (D.cs.getD 0 ⟨0, 0⟩) a j = formSpec sl w ω r a j by cases a <;> rfl] at this
      rw [← this]; simp [x, Crew.proc, List.getD_eq_getElem?_getD, h0]
    rw [evalAt_apply, formP, throughPts_eval hp.helperPt_injective, hg]
    unfold Deal.formTaken
    have ht : x.stream (w.tab ω (.inl j)) (.inr ()) 0 a (.inl j) = w.mix ω r (.inr ()) 0 a (.inl j) :=
      proc_to keyCrew_base D j h0 (h0.trans_le hD.2.1) a
    by_cases h : a.helper = some j
    · obtain rfl : a = .inl j := by cases a <;> simp_all [Role.helper]
      rw [if_pos h, if_pos h, show (fun b' => x.stream (w.tab ω (.inl j)) (.inr ()) 0 (.inl j) (.inl b')) = _ from
        funext fun b => proc_from keyCrew_base D j (h0.trans_le hD.2.1) (.inl b)]
      rfl
    · simp only [if_neg h, ht]
  unfold Proc.forms
  simp only [show x.party = .inl j from rfl, if_pos (show 0 < takesIn D.V from hD.1 ▸ h0), e]
  rfl
end Forms

/-! ## The pass of key generation -/

section Pass
variable {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {x : Proc p 1} {j : Fin p.M} (hx : x.party = .inl j)
include hx
theorem keyAt_takes {W : List (Input 1)} {o : KeyOut p L sl} (h : x.keyAt E sl ω W = .pass o) : 5 ≤ takesIn W := by
  unfold Proc.keyAt Proc.keyPlan at h
  rw [hx] at h
  exact (needs_keyPlan _ _ _ _ _ _ _ _ _ _ _ _).takes h
theorem keyPlan_congr {V W : List (Input 1)} (hV : 5 ≤ takesIn V) (hW : 5 ≤ takesIn W) : x.keyPlan E sl ω V = x.keyPlan E sl ω W := by
  have hh (k : ℕ) (hk : k < 5) : x.held ω (.inr ()) V k = x.held ω (.inr ()) W k := by
    simp only [Proc.held, hx, if_pos (show k < takesIn V by omega), if_pos (show k < takesIn W by omega)]
  have hf : x.forms sl ω V = x.forms sl ω W := by
    simp only [Proc.forms, hx, if_pos (show 0 < takesIn V by omega), if_pos (show 0 < takesIn W by omega)]
  simp only [Proc.keyPlan, hx, hf, hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 4 (by omega)]
/-- A helper that stands at the pass keeps its value. -/
theorem firstPass_of_pass {o : KeyOut p L sl} (h : x.keyAt E sl ω x.view = .pass o) : firstPass (x.keyAt E sl ω) x.view = some o := by
  refine OneKey.findSome_unique (fun W hW b hb => ?_) ⟨x.view, by simp, by beta_reduce; rw [h]⟩
  have hb' : x.keyAt E sl ω W = .pass b := by
    split at hb
    · rename_i e; rw [e, Option.some.inj hb]
    · cases hb
  obtain ⟨T, hT⟩ := (List.mem_inits _ _).1 hW
  have h5 := keyAt_takes hx h
  unfold Proc.keyAt at h hb'
  rw [keyPlan_congr hx h5 (keyAt_takes hx hb'), ← hT, Plan.run_append, hb'] at h
  exact (Plan.run_pass_eq h).2
/-- The pass came right after an echo. -/
theorem echo_of_pass {V : List (Input 1)} {o : KeyOut p L sl} (h : x.keyAt E sl ω V = .pass o) :
    V = V.dropLast ++ [.echoed] ∧ x.keyAt E sl ω V.dropLast = .echo (.pass o) := by
  have he : EchoEnd (x.keyPlan E sl ω V) := by
    unfold Proc.keyPlan Key.plan
    rw [hx]
    refine .deal (.take (EchoEnd.bind (fun o => ?_) _))
    cases o with
    | none => exact .stop
    | some o =>
      unfold Key.rest Key.formPlan
      refine .list fun _ => .coin fun δ => .echo (.list fun ps => ?_)
      split_ifs
      · refine .sealed fun pr => ?_
        split_ifs
        · exact .sealed fun pt => EchoEnd.bind (fun x => .last _) _
        · exact .stop
      · exact .stop
  obtain ⟨W, rfl, hW⟩ := he.run h
  have h5 := keyAt_takes hx h
  rw [List.dropLast_concat]
  refine ⟨rfl, ?_⟩
  rw [← hW, Proc.keyAt, keyPlan_congr hx (by simpa [takesIn_snoc] using h5) h5]
end Pass

/-! ## A holder's shares -/

section Shares
variable {sl : Key.Slots L}
/-- The values that a helper keeps and hands to the holders, as polynomials. -/
def heldP {N ℓ d : ℕ} (o : Key.Held Fq[X] N ℓ d) (v : ℕ) : Fq[X] :=
  if h : v < 5 * 256 then o.s1 ⟨v, h⟩ else Key.flat o.sigma (v - 5 * 256)
theorem heldValues_map {N ℓ d : ℕ} (o : Key.Held Fq[X] N ℓ d) (x : Fq) :
    heldValues (o.map (evalAt x)) = fun v => (heldP o v).eval x := by
  funext v
  unfold heldValues heldP
  split_ifs
  · rfl
  · exact Key.flat_map (evalAt x) _ _
theorem keyShare_congr {u v : ℕ → Fq} (h : ∀ i < heldCount p.N sl.d, u i = v i) : keyShare (p := p) sl u = keyShare sl v := by
  refine Prod.ext (funext fun i => h _ (by have := i.2; unfold heldCount; omega))
    (funext fun i => funext fun k => congrArg sl.elt (funext fun c => h _ ?_))
  have h1 : (i.val * 256 + k.val + 1) * sl.d ≤ p.N * 256 * sl.d := Nat.mul_le_mul_right _ (by have := i.2; have := k.2; omega)
  have := c.2
  unfold heldCount
  rw [Nat.succ_mul] at h1; omega
theorem low_keyShare {d : ℕ} {Q : ℕ → Fq[X]} (h : ∀ v, (Q v).natDegree ≤ d) :
    Low d fun x => keyShare (p := p) sl fun v => (Q v).eval x :=
  (Low.pi fun _ => Low.eval (h _)).prod (Low.pi fun _ => Low.pi fun _ =>
    (Low.pi fun _ => Low.eval (h _)).map sl.basis.equivFun.symm.toLinearMap)
variable {E : Rho → Mat} {h : ℕ} {k : KeyDraw} {K : Fin p.N → Fin L.ℓ → L.F} {F : Key.Forms Fq[X] p.N p.M L.ℓ sl.d}
  {o : Key.Held Fq[X] p.N L.ℓ sl.d} (ho : KeptFor sl E h k K F o)
include ho
theorem heldP_degree (v : ℕ) : (heldP o v).natDegree ≤ h := by
  unfold heldP Key.flat
  split_ifs
  · exact (ho.s1 _).1
  · exact (ho.sigma _ _ _).1
  · simp
theorem keyShare_zero : keyShare (p := p) sl (fun v => (heldP o v).eval 0) =
    (modq k.key.1, fun i => Layer.sigma L (E k.2.2) k.key (K i)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun m => ?_)
  · simp only [keyShare, heldP, dif_pos i.2]; exact (ho.s1 i).2
  · refine Eq.trans (congrArg sl.elt (funext fun c => ?_)) (Key.elt_coords sl _)
    have := Forms.flat_at o.sigma i m c
    rw [show (finProdFinEquiv (finProdFinEquiv (i, m), c)).val = (i.val * 256 + m.val) * sl.d + c.val by
      simp [finProdFinEquiv]; ring] at this
    beta_reduce
    rw [heldP, dif_neg (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, this]
    exact (ho.sigma i m c).2
end Shares
end GyreHelped.Engine.Witness

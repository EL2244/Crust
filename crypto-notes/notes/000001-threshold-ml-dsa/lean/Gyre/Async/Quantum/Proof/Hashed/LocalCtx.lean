import Gyre.Async.Quantum.Proof.Hashed.LocalAct
import Gyre.Async.Quantum.Proof.Hashed.LocalAdapt
open Gyre.Async.Coupling Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Loc
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling.Luck Gyre.Async.Whole Gyre.Async.Whole.Chain Classical
open Gyre.Async.Base.Luck (zD rD lD rK lK callM zetaOf)
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out)
  (τ : Place (V L) → V L) (π : PadName L → V L)

abbrev all : Game.Setup L := { p with cor := fun _ => true }
def base (t : Place (V L) → V L) : Ctx Fq (V L) ℕ :=
  { (all p).bare t u.1 (p.circuit u H) 0 fun s b i l key v => τ (.stream s b i l key v) with
    pad := fun q s j r k => (p.draw (π (q, s, j, r, k, false)) (.point (.share k)), p.draw (π (q, s, j, r, k, true)) (.point (.opn k))) }
def full (t : Place (V L) → V L) (υ : MulCall (V L) → V L) : Ctx Fq (V L) ℕ := proved₃ (all p) t υ (base p u H τ π t)
abbrev tab (h : In (V L) → Ans L) : Place (V L) → V L := inField sidOf (calls h τ)
abbrev mul (h : In (V L) → Ans L) : MulCall (V L) → V L := inField (·.s) (muls h)
abbrev gm (h : In (V L) → Ans L) : Ctx Fq (V L) ℕ := game p u H h τ π
variable {p u H τ π} {h h' : In (V L) → Ans L}
theorem alike : Alike (gm p u H τ π h) (gm p u H τ π h') :=
  let c := gm p u H τ π h'
  ⟨c.forms, c.masked, c.digestW, c.chkForms, c.chkMasked, c.colW, c.coefW, c.weight, (c.mulMasked, c.mulForms), rfl⟩
theorem veiled_all (s j hs) : (all p).veiled s j hs = hs := by
  refine List.ext_getElem (by simp [Setup.veiled]) fun n _ _ => ?_
  simp only [Setup.veiled, List.getElem_mapIdx]
  exact if_neg fun k => by simpa using k j (by simp)
theorem field_congr {X : Type} {sid : X → Sid ℕ (V L)} {f g : X → V L} {x} (e : f x = g x) : inField sid f x = inField sid g x := by
  unfold inField
  rw [e]
def env (hp : p.Ok) (υ : MulCall (V L) → V L) : EnvU L := ⟨⟨all p, u, Setup.Ok.dims (p := all p) hp⟩, υ, 0, π⟩
def mid (υ : MulCall (V L) → V L) : Ctx Fq (V L) ℕ := inner₃ (all p) (base p u H τ π (tab τ h)) υ
section
variable (hp : p.Ok)
include hp
theorem full_pr (υ) : full p u H τ π (tab τ h) υ = pr (env (u := u) (π := π) hp υ) (tab τ h) (mid (p := p) (u := u) (H := H) (τ := τ) (π := π) (h := h) υ) := rfl
theorem full_pr' (υ) : full p u H τ π (tab τ h') υ = pr (env (u := u) (π := π) hp υ) (tab τ h')
    { mid (p := p) (u := u) (H := H) (τ := τ) (π := π) (h := h) υ with
      digestW := (base p u H τ π (tab τ h')).digestW, colW := (base p u H τ π (tab τ h')).colW
      coefW := (base p u H τ π (tab τ h')).coefW } := rfl
end
theorem set_keeps (c : Ctx Fq (V L) ℕ) (W W' l l') :
    let c₁ := Luck.Vec.setMul c W l; let c₂ := Luck.Vec.setMul c W' l'
    c₂.forms = c₁.forms ∧ c₂.masked = c₁.masked ∧ c₂.chkForms = c₁.chkForms ∧ c₂.chkMasked = c₁.chkMasked :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem full_set (t υ υ') : (full p u H τ π t υ').forms = (full p u H τ π t υ).forms ∧
    (full p u H τ π t υ').masked = (full p u H τ π t υ).masked ∧ (full p u H τ π t υ').chkForms = (full p u H τ π t υ).chkForms ∧
    (full p u H τ π t υ').chkMasked = (full p u H τ π t υ).chkMasked := by
  rw [full, full, proved_set, proved_set _ _ υ]
  exact set_keeps _ _ _ _ _
theorem proved_mul (q : Game.Setup L) (c : Ctx Fq (V L) ℕ) (w cw fw t t' υ) :
    let c' := proved₃ q t' υ { c with digestW := w, colW := cw, coefW := fw }
    c'.weight = (proved₃ q t υ c).weight ∧ c'.mulMasked = (proved₃ q t υ c).mulMasked ∧ c'.mulForms = (proved₃ q t υ c).mulForms :=
  ⟨rfl, rfl, rfl⟩
theorem full_mul (t t' υ) : (full p u H τ π t' υ).weight = (full p u H τ π t υ).weight ∧
    (full p u H τ π t' υ).mulMasked = (full p u H τ π t υ).mulMasked ∧ (full p u H τ π t' υ).mulForms = (full p u H τ π t υ).mulForms :=
  proved_mul (all p) (base p u H τ π t) (base p u H τ π t').digestW (base p u H τ π t').colW (base p u H τ π t').coefW t t' υ
theorem digestW_on {dg} (e : h' (.kings dg) = h (.kings dg)) : (gm p u H τ π h').digestW dg = (gm p u H τ π h).digestW dg := by
  show bitProd 28 (fun b => diag (nth (tab τ h' (.kings dg)) b)) = bitProd 28 fun b => diag (nth (tab τ h (.kings dg)) b)
  rw [show tab τ h' (.kings dg) = tab τ h (.kings dg) from field_congr (congrArg Prod.snd e)]

section Deal
abbrev zero (s : Sd L) (i : ℕ) (prev : List Shape) (N : List ℕ) (ro : List (List (Leaf ℕ (V L)))) : In (V L) :=
  .deal s i ⟨prev, N, ro.take s.n, [], []⟩
abbrev one (h : In (V L) → Ans L) (s : Sd L) (i : ℕ) (prev : List Shape) (N : List ℕ) (ro : List (List (Leaf ℕ (V L)))) :
    In (V L) := .totals (h (zero s i prev N ro)).1 (ro.drop s.n)
variable {s : Sd L} {i : ℕ} {prev : List Shape} {N : List ℕ} {ro : List (List (Leaf ℕ (V L)))} (hp : p.Ok)
  (e0 : h' (zero s i prev N ro) = h (zero s i prev N ro))
include e0
theorem tab0 : tab τ h' (zD s i prev N ro) = tab τ h (zD s i prev N ro) :=
  field_congr (by simp only [calls, if_true, List.take_take, Nat.min_self, e0])
theorem colW_on : (gm p u H τ π h').colW s i prev N (ro.take s.n) = (gm p u H τ π h).colW s i prev N (ro.take s.n) := by
  show colWeight (fun b => diag (nth (tab τ h' (zD s i prev N ro)) (28 + b))) _ =
    colWeight (fun b => diag (nth (tab τ h (zD s i prev N ro)) (28 + b))) _
  rw [tab0 e0]
variable (e1 : h' (one h s i prev N ro) = h (one h s i prev N ro))
include e1
theorem tabD {n v} (hn : n ≠ 0) (e : link h' (h (one h s i prev N ro)) 2 v = link h (h (one h s i prev N ro)) 2 v) :
    tab τ h' (.deal s i n ⟨prev, N, ro, v, []⟩) = tab τ h (.deal s i n ⟨prev, N, ro, v, []⟩) :=
  field_congr (by simp only [calls, if_neg hn, e0, e1, e])
theorem coefW_on : (gm p u H τ π h').coefW s i prev N ro = (gm p u H τ π h).coefW s i prev N ro := by
  show bitProd 28 (fun b => diag (nth (tab τ h' (.deal s i 3 ⟨prev, N, ro, [], []⟩)) b)) =
    bitProd 28 fun b => diag (nth (tab τ h (.deal s i 3 ⟨prev, N, ro, [], []⟩)) b)
  rw [tabD e0 e1 three_ne_zero rfl]
include hp
theorem masked_turned (y) : Turned h (h (one h s i prev N ro)) 2 ((gm p u H τ π h).masked s i prev N ro y)
    ((gm p u H τ π h').masked s i prev N ro y) h' := by
  show Turned _ _ _ ((full p u H τ π (tab τ h) (mul h)).masked s i prev N ro y) ((full p u H τ π (tab τ h') (mul h')).masked s i prev N ro y) _
  rw [(full_set _ (mul h) (mul h')).2.1, full_pr (h := h) hp, full_pr' (h := h) (h' := h') hp]
  exact ⟨masked_length .., fun n k => masked_take _ (tab0 e0) y _ _ _ n fun b h1 h2 => tabD e0 e1 one_ne_zero (k b h1 h2)⟩
theorem forms_on {v} (e : On h (linkPts h (h (one h s i prev N ro)) 2 (v.take 58)) h') (k) :
    (gm p u H τ π h').forms s i prev N ro v k = (gm p u H τ π h).forms s i prev N ro v k := by
  show (full p u H τ π (tab τ h') (mul h')).forms s i prev N ro v k = (full p u H τ π (tab τ h) (mul h)).forms s i prev N ro v k
  rw [(full_set _ (mul h) (mul h')).1, full_pr (h := h) hp, full_pr' (h := h) (h' := h') hp]
  exact forms_congr _ (tab0 e0) (fun hv => ⟨fun b hb => tabD e0 e1 one_ne_zero (link_round (j := b + 1)
    (fun z hz => e z (List.mem_of_mem_take hz)) (by omega) (by omega)),
    tabD e0 e1 two_ne_zero (link_on _ _ _ (by rwa [List.take_of_length_le (by omega)] at e))⟩) _ _ _ k
omit e0 e1 in
theorem masked_le (y) : ((gm p u H τ π h).masked s i prev N ro y).length ≤ 58 := by
  show ((full p u H τ π (tab τ h) (mul h)).masked s i prev N ro y).length ≤ 58
  have := Luck.masks_le s prev
  rw [full_pr hp, masked_len]
  omega
omit e0 e1 in
theorem hd_on {Hd : Header ℕ (V L)} (o : On h (ptsD h s i Hd) h') :
    Luck.HdAgree (gm p u H τ π h) (gm p u H τ π h') s i Hd.prev Hd.N Hd.roots Hd.masked :=
  have e0 := o _ List.mem_cons_self
  have e1 := o _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ⟨forms_on hp e0 e1 fun y hy => o y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)), colW_on e0, coefW_on e0 e1⟩
end Deal

section Check
variable {s : Sd L} {st : Step} {j : ℕ} {dg : Digest ℕ (V L)} {ts : List (V L)} {η : Shape} {pub : Pub ℕ (V L)} (hp : p.Ok)
  (e0 : h' (.kings dg) = h (.kings dg))
  (e1 : h' (.check s st j dg.deal (h (.kings dg)).1 ts) = h (.check s st j dg.deal (h (.kings dg)).1 ts))
include e0 e1
theorem tabK {b hs v} (e : link h' (h (.check s st j dg.deal (h (.kings dg)).1 ts)) 1 v =
    link h (h (.check s st j dg.deal (h (.kings dg)).1 ts)) 1 v) :
    tab τ h' (.check s st j b ⟨some dg, hs, ts, v⟩) = tab τ h (.check s st j b ⟨some dg, hs, ts, v⟩) :=
  field_congr (by simp only [calls, Option.elim, e0, e1, e])
include hp
theorem chkForms_on {hs v} (hR : Coupling.Luck.Ranges p s) (e : On h (linkPts h (h (.check s st j dg.deal (h (.kings dg)).1 ts)) 1 (v.take 58)) h') :
    (gm p u H τ π h').chkForms s η pub st j ⟨some dg, hs, ts, v⟩ = (gm p u H τ π h).chkForms s η pub st j ⟨some dg, hs, ts, v⟩ := by
  show (full p u H τ π (tab τ h') (mul h')).chkForms s η pub st j _ = (full p u H τ π (tab τ h) (mul h)).chkForms s η pub st j _
  rw [(full_set _ (mul h) (mul h')).2.2.1, full_pr (h := h) hp, full_pr' (h := h) (h' := h') hp]
  funext k
  by_cases hv : v.length ≤ 58
  · exact chkForms_congr (pf := ⟨some dg, hs, ts, v⟩) _ (fun d hd => by cases hd; exact digestW_on (p := p) (u := u) (H := H) (τ := τ) (π := π) e0)
      (fun b hb => tabK e0 e1 (link_round (j := b + 1) (fun z hz => e z (List.mem_of_mem_take hz)) (by omega)
        (by dsimp only at hb; omega))) (tabK e0 e1 (link_on _ _ _ (by rwa [List.take_of_length_le hv] at e))) k
  · have := hR.cK η (Plan.preNo st)
    rw [proved_chkForms, proved_chkForms]
    exact (if_neg (show ¬ v.length = 2 * Plan.lg (p.counts.len s (p.counts.tau s η) (Plan.preNo st)) + 2 by omega)).trans
      (if_neg (show ¬ v.length = 2 * Plan.lg (p.counts.len s (p.counts.tau s η) (Plan.preNo st)) + 2 by omega)).symm
end Check
section Own
variable {s : Sd L} {st : Step} {j : ℕ} {dg : Digest ℕ (V L)} {η : Shape} {pub : Pub ℕ (V L)} (hp : p.Ok)
include hp
theorem chk_turned {a y} (e0 : h' (.kings dg) = h (.kings dg))
    (e1 : h' (.check s st j dg.deal (h (.kings dg)).1 [a]) = h (.check s st j dg.deal (h (.kings dg)).1 [a])) :
    Turned h (h (.check s st j dg.deal (h (.kings dg)).1 [a])) 1 ((gm p u H τ π h).chkMasked s η pub st j dg a y)
      ((gm p u H τ π h').chkMasked s η pub st j dg a y) h' := by
  show Turned _ _ _ ((full p u H τ π (tab τ h) (mul h)).chkMasked s η pub st j dg a y)
    ((full p u H τ π (tab τ h') (mul h')).chkMasked s η pub st j dg a y) _
  rw [(full_set _ (mul h) (mul h')).2.2.2, full_pr (h := h) hp, full_pr' (h := h) (h' := h') hp]
  exact ⟨chkMasked_length .., fun n k => chkMasked_take (mid (p := p) (u := u) (H := H) (τ := τ) (π := π) (h := h) (mul h))
    (digestW_on (p := p) (u := u) (H := H) (τ := τ) (π := π) e0) n
    fun b h1 h2 => tabK e0 e1 (k b h1 h2)⟩
theorem chk_le (hR : Coupling.Luck.Ranges p s) (a y) : ((gm p u H τ π h).chkMasked s η pub st j dg a y).length ≤ 58 := by
  show ((full p u H τ π (tab τ h) (mul h)).chkMasked s η pub st j dg a y).length ≤ 58
  have := hR.cK η (Plan.preNo st)
  rw [full_pr hp, proved_chkMasked]
  exact (chainMasked_length ..).trans_le
    (show 2 * Plan.lg (p.counts.len s (p.counts.tau s η) (Plan.preNo st)) + 2 ≤ 58 by omega)
omit hp in
theorem chkForms_none {hs ts v} (hp : p.Ok) :
    (gm p u H τ π h').chkForms s η pub st j ⟨none, hs, ts, v⟩ = (gm p u H τ π h).chkForms s η pub st j ⟨none, hs, ts, v⟩ := by
  show (full p u H τ π (tab τ h') (mul h')).chkForms s η pub st j _ = (full p u H τ π (tab τ h) (mul h)).chkForms s η pub st j _
  rw [(full_set _ (mul h) (mul h')).2.2.1, full_pr (h := h) hp, full_pr' (h := h) (h' := h') hp]
  exact funext fun k => chkForms_congr (pf := ⟨none, hs, ts, v⟩) _ nofun (fun _ _ => rfl) rfl k
end Own

section Mul
variable {s : Sd L} {st : Step} {j : ℕ} {hs : List (List (V L) × ℕ)} {ts : List (V L)} {ys : List Shape} {pub : Pub ℕ (V L)}
  (e0 : h' (.prove s pub.deals st j hs) = h (.prove s pub.deals st j hs))
include e0
theorem mul0 : mul h' (callM s pub.deals st j ((all p).veiled s j hs) [] [] 0) = mul h (callM s pub.deals st j ((all p).veiled s j hs) [] [] 0) :=
  field_congr (by rw [veiled_all]; simp only [muls, e0, if_true])
theorem weight_on : (gm p u H τ π h').weight s pub.deals st j hs = (gm p u H τ π h).weight s pub.deals st j hs := by
  show (full p u H τ π (tab τ h') (mul h')).weight s pub.deals st j hs = (full p u H τ π (tab τ h) (mul h)).weight s pub.deals st j hs
  rw [(full_mul (tab τ h) _ _).1]
  exact weight_congr _ (mul0 e0)
variable (e1 : h' (.next (h (.prove s pub.deals st j hs)).1 1 ts) = h (.next (h (.prove s pub.deals st j hs)).1 1 ts))
include e1
theorem mulN {n v} (hn : n ≠ 0) (e : link h' (h (.next (h (.prove s pub.deals st j hs)).1 1 ts)) 2 v =
    link h (h (.next (h (.prove s pub.deals st j hs)).1 1 ts)) 2 v) :
    mul h' (callM s pub.deals st j ((all p).veiled s j hs) ts v n) = mul h (callM s pub.deals st j ((all p).veiled s j hs) ts v n) :=
  field_congr (by rw [veiled_all]; simp only [muls, e0, e1, e, if_neg hn])
theorem mul_turned (y) : Turned h (h (.next (h (.prove s pub.deals st j hs)).1 1 ts)) 2
    ((gm p u H τ π h).mulMasked s ys pub st j hs ts y) ((gm p u H τ π h').mulMasked s ys pub st j hs ts y) h' := by
  show Turned _ _ _ ((full p u H τ π (tab τ h) (mul h)).mulMasked s ys pub st j hs ts y)
    ((full p u H τ π (tab τ h') (mul h')).mulMasked s ys pub st j hs ts y) _
  rw [(full_mul (tab τ h) (tab τ h') (mul h')).2.1, full, full]
  generalize base p u H τ π (tab τ h) = c
  exact ⟨mulMasked_length c y, fun n k => mulMasked_take c (mul0 (p := p) e0) (mulN (p := p) e0 e1 one_ne_zero (v := []) rfl) y n
    fun b h1 h2 => mulN (p := p) e0 e1 two_ne_zero (k b h1 h2)⟩
theorem mulForms_on {dg v} (hR : Coupling.Luck.Ranges p s)
    (e : On h (linkPts h (h (.next (h (.prove s pub.deals st j hs)).1 1 ts)) 2 (v.take 58)) h') :
    (gm p u H τ π h').mulForms s ys pub st j ⟨dg, hs, ts, v⟩ = (gm p u H τ π h).mulForms s ys pub st j ⟨dg, hs, ts, v⟩ := by
  show (full p u H τ π (tab τ h') (mul h')).mulForms s ys pub st j _ = (full p u H τ π (tab τ h) (mul h)).mulForms s ys pub st j _
  rw [(full_mul (tab τ h) _ _).2.2, full, full, proved_mulForms, proved_mulForms]
  split_ifs with hv
  swap
  · rfl
  generalize base p u H τ π (tab τ h) = c
  have h28 : mM (all p) s ys st ≤ 28 := hR.cM (hR.len ..)
  dsimp only at hv
  have h0 := mul0 (p := p) e0
  have h1 := mulN (p := p) e0 e1 one_ne_zero (v := []) rfl
  have hr : chal (m := mM (all p) s ys st) ((box₂ (all p) c (mul h') (tab τ h)).mulCalls s ys pub st j hs ts).rnd v =
      chal ((box₂ (all p) c (mul h) (tab τ h)).mulCalls s ys pub st j hs ts).rnd v := funext fun b =>
    congrArg (fun a : V L => diag (a 0)) (mulN e0 e1 two_ne_zero (link_round (j := b + 1)
      (fun z hz => e z (List.mem_of_mem_take hz)) (by omega) (by have := b.2; omega)))
  have hz : ((box₂ (all p) c (mul h') (tab τ h)).mulCalls s ys pub st j hs ts).zeta v =
      ((box₂ (all p) c (mul h) (tab τ h)).mulCalls s ys pub st j hs ts).zeta v :=
    congrArg (fun a : V L => diag (zetaOf a)) (mulN e0 e1 three_ne_zero
      (link_on _ _ _ (by rwa [List.take_of_length_le (by omega)] at e)))
  funext k
  unfold mulFormsP chainForm
  rw [mulW_congr c h0 h1, mulSum_congr c h0 h1, hz]
  erw [hr]
  rfl
omit e0 e1 in
theorem mul_le (hR : Coupling.Luck.Ranges p s) (y) : ((gm p u H τ π h).mulMasked s ys pub st j hs ts y).length ≤ 58 := by
  show ((full p u H τ π (tab τ h) (mul h)).mulMasked s ys pub st j hs ts y).length ≤ 58
  have h28 : mM (all p) s ys st ≤ 28 := hR.cM (hR.len ..)
  rw [full, proved_mulMasked]
  exact (chainMasked_length ..).trans_le (show 2 * mM (all p) s ys st + 2 ≤ 58 by omega)
end Mul
end Gyre.Async.Hashed.Loc

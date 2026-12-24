import Gyre.Async.Proof.Keys.LuckVec
import Gyre.Async.Proof.Keys.Run
import Gyre.Async.Proof.Signing.From
import Gyre.Async.Proof.Signing.LuckAgree
import Gyre.Async.Proof.Signing.LuckArgs
open Gyre.Async.Game Gyre.Async.Whole.Chain Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Base Gyre.Async.Base.Luck
open Gyre.Async.Game (Lies field degree thetaIn zetaIn roundsIn sidOf inField Low sixQ share_theta_in share_first_in share_zeta_in div_le_six)
variable {L : Type} [Field L] [Algebra Fq L]

structure EnvU (L : Type) [Field L] [Algebra Fq L] extends Env L where
  (υ : Ub L) (ς : SaltName (V L) → ℕ) (π : PadName L → V L)
section Def
variable (E : EnvU L) (H : Bytes → Common.Out) (τ : Tb L)
def cx : Ctx Fq (V L) ℕ := E.p.game E.u H τ E.υ E.π
def bare : Ctx Fq (V L) ℕ :=
  { E.p.bare τ E.u.1 (E.p.circuit E.u H) 0 fun s b i l key u =>
      τ (.stream s b i l (if E.p.pair s i l then key + diag (τ (.offset s b i l) 0) else key) u) with
    pad := fun q s j r k => (E.p.draw (E.π (q, s, j, r, k, false)) (.point (.share k)),
      E.p.draw (E.π (q, s, j, r, k, true)) (.point (.opn k))) }
def inner : Ctx Fq (V L) ℕ := inner₃ E.p (bare E H τ) E.υ
def box (c : Ctx Fq (V L) ℕ) : Whole.BoxP (V L) ℕ := box₂ E.p c E.υ τ
def pr (c : Ctx Fq (V L) ℕ) : Ctx Fq (V L) ℕ :=
  let c' := c.withBoxPOn (box E τ c) (claims c)
  { c' with
    forms := fun s i prev N ro ms e => if ms.length = masks s prev - 2 then c'.forms s i prev N ro ms e
      else ⟨0, if e = 2 then 1 else 0⟩
    chkForms := fun s η pub st j pf e => if pf.masked.length = 2 * (box E τ c).rounds s [η] st 1 + 2 then
      c'.chkForms s η pub st j pf e else ⟨0, if e = 2 then 1 else 0⟩
    mulForms := fun s ys pub st j pf e => if pf.masked.length = 2 * (box E τ c).rounds s ys st 2 + 2 then
      c'.mulForms s ys pub st j pf e else ⟨0, if e = 2 then 1 else 0⟩ }
theorem cx_eq : cx E H τ = pr E τ (inner E H τ) := rfl
theorem cx_bare : cx E H τ = proved₃ E.p τ E.υ (bare E H τ) := rfl
theorem proved_forms (c : Ctx Fq (V L) ℕ) (s i prev N ro ms e) : (pr E τ c).forms s i prev N ro ms e =
    if ms.length = masks s prev - 2 then Whole.dealForms c (box E τ c) (claims c) s i prev N ro ms e
    else ⟨0, if e = 2 then 1 else 0⟩ := rfl
theorem proved_masked (c : Ctx Fq (V L) ℕ) : (pr E τ c).masked = Whole.dealMasked (box E τ c) (claims c) := rfl
theorem proved_chkForms (c : Ctx Fq (V L) ℕ) (s η pub st j pf e) : (pr E τ c).chkForms s η pub st j pf e =
    if pf.masked.length = 2 * (box E τ c).rounds s [η] st 1 + 2 then Whole.chkFormsP c (box E τ c) s η pub st j pf e
    else ⟨0, if e = 2 then 1 else 0⟩ := rfl
theorem proved_chkMasked (c : Ctx Fq (V L) ℕ) : (pr E τ c).chkMasked = Whole.chkMaskedP c (box E τ c) := by
  simp only [pr, Ctx.withBoxPOn, Ctx.withBoxP]
theorem proved_digestW (c : Ctx Fq (V L) ℕ) : (pr E τ c).digestW = c.digestW := by
  simp only [pr, Ctx.withBoxPOn, Ctx.withBoxP]
theorem proved_colW (c : Ctx Fq (V L) ℕ) : (pr E τ c).colW = c.colW := by
  simp only [pr, Ctx.withBoxPOn, Ctx.withBoxP]
theorem proved_coefW (c : Ctx Fq (V L) ℕ) : (pr E τ c).coefW = c.coefW := by
  simp only [pr, Ctx.withBoxPOn, Ctx.withBoxP]
structure Ins (σ : State ℕ (V L)) : Prop where
  good : (cx E H τ).Good
  run : (cx E H τ).Reachable .none σ
  lies : Lies sidOf τ
  sizes : ∀ s, σ.Joined s → Ranges E.p s ∧ Luck.epsNum s.n s.f s.t * q ^ (16 - degree s.committee) ≤ E.p.eps
end Def

section Off
variable {E : EnvU L} {H : Bytes → Common.Out} {τ τ' : Tb L} {σ : State ℕ (V L)}
theorem reproof_proved (c : Ctx Fq (V L) ℕ) (w cw fw) : Reproof (pr E τ c) (pr E τ' { c with digestW := w, colW := cw, coefW := fw }) := by
  simp only [Reproof, pr, Ctx.withBoxPOn, Ctx.withBoxP]
  congr 1
theorem inner_dig (h : ∀ y, (∀ s b i l k u, y ≠ .stream s b i l k u) ∨ τ' y = τ y)
    (h' : ∀ s b i l, τ' (.offset s b i l) = τ (.offset s b i l)) :
    inner E H τ' = { inner E H τ with
      digestW := (inner E H τ').digestW, colW := (inner E H τ').colW, coefW := (inner E H τ').coefW } := by
  have e : ∀ s b i l k u, τ' (.stream s b i l k u) = τ (.stream s b i l k u) := fun s b i l k u =>
    (h _).resolve_left fun hn => hn s b i l k u rfl
  simp only [inner, bare, inner₃, Setup.bare, e, h']
theorem from_of_reachable {c : Ctx Fq (V L) ℕ} (h : c.Reachable .none σ) : c.From .none σ := by
  induction h with
  | refl => exact .refl ⟨rfl, rfl, fun _ h => nomatch h⟩
  | tail _ hs ih => exact .tail ih hs
theorem low_of {p : Game.Setup L} {s} (h : Ranges p s) (he : Luck.epsNum s.n s.f s.t * q ^ (16 - degree s.committee) ≤ p.eps) :
    Low p.eps s := by
  have h3 := Luck.choose_one s.n s.f s.t
  have h4 := h.f
  have h5 : 1 ≤ (s.t + min s.f (s.n - s.t)) ^ 2 := Nat.one_le_pow _ _ (by omega)
  exact le_trans (Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul_left (28 * (s.t + min s.f (s.n - s.t)) ^ 2) h3))) he
theorem Ins.low (h : Ins E H τ σ) {s} (hs : σ.Joined s) : Low E.p.eps s := low_of (h.sizes s hs).1 (h.sizes s hs).2
theorem Ins.reach (h : Ins E H τ σ) : (cx E H τ).From .none σ := from_of_reachable h.run
end Off

variable {E : EnvU L} {τ τ' : Tb L} (c : Ctx Fq (V L) ℕ)
variable {s : Sid ℕ (V L)} {i : ℕ} {prev : List Shape} {N : List ℕ} {ro : List (List (Leaf ℕ (V L)))}
theorem forms_congr {v : List (V L)} (h0 : τ' (zD s i prev N ro) = τ (zD s i prev N ro)) (hr : v.length ≤ 56 →
    (∀ b, 2 * b + 2 < v.length → τ' (rD s i prev N ro (v.take (2 * b + 2))) = τ (rD s i prev N ro (v.take (2 * b + 2)))) ∧
      τ' (lD s i prev N ro v) = τ (lD s i prev N ro v)) (w cw fw) (e : ℕ) :
    (pr E τ' { c with digestW := w, colW := cw, coefW := fw }).forms s i prev N ro v e =
      (pr E τ c).forms s i prev N ro v e := by
  rw [proved_forms, proved_forms]
  refine if_ctx_congr Iff.rfl (fun hv => ?_) fun _ => rfl
  obtain ⟨hr, hl⟩ := hr (by have := masks_le s prev; omega)
  show dealForms c (box E τ' c) (claims c) s i prev N ro v e = _
  unfold dealForms
  split_ifs with hp
  swap
  · rfl
  have e1 : chal (m := rounds s prev) ((box E τ' c).dealCalls s i prev N ro).rnd v =
      chal ((box E τ c).dealCalls s i prev N ro).rnd v := funext fun b => congrArg (fun a : V L => diag (a 0))
    (hr b (by have := b.2; rw [masks, if_pos hp] at hv; omega))
  have e2 : ((box E τ' c).dealCalls s i prev N ro).zeta v = ((box E τ c).dealCalls s i prev N ro).zeta v :=
    congrArg (fun a : V L => diag (zetaOf a)) hl
  have e3 : dealW (box E τ' c) s i prev N ro = dealW (box E τ c) s i prev N ro :=
    congrArg (fun a : V L => bitProd (rounds s prev) fun b => diag (nth a b)) h0
  unfold chainForm
  rw [e2, e3]
  exact congrArg (fun r => AForm.toForm (Chain.ends _ _ r _ _ _ _ _ _ _ e)) e1
theorem masked_take (h0 : τ' (zD s i prev N ro) = τ (zD s i prev N ro)) (x) (w cw fw) (n : ℕ)
    (hr : ∀ b, 2 * b + 2 < n → 2 * b + 2 < ((pr E τ c).masked s i prev N ro x).length →
      τ' (rD s i prev N ro (((pr E τ c).masked s i prev N ro x).take (2 * b + 2))) =
        τ (rD s i prev N ro (((pr E τ c).masked s i prev N ro x).take (2 * b + 2)))) :
    ((pr E τ' { c with digestW := w, colW := cw, coefW := fw }).masked s i prev N ro x).take n =
      ((pr E τ c).masked s i prev N ro x).take n := by
  rw [proved_masked] at hr
  rw [proved_masked, proved_masked]
  have e3 : dealW (box E τ' c) s i prev N ro = dealW (box E τ c) s i prev N ro :=
    congrArg (fun a : V L => bitProd (rounds s prev) fun b => diag (nth a b)) h0
  show (dealMasked (box E τ' c) (claims c) s i prev N ro x).take n = _
  unfold dealMasked at hr ⊢
  split_ifs at hr ⊢ with hp
  swap
  · rfl
  rw [e3]
  exact chainMasked_take _ _ _ x n fun b hb hn => congrArg (fun a : V L => diag (a 0))
    (hr b hn (by rw [chainMasked_length]; exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hb two_pos) 2))
theorem masked_len (x) : ((pr E τ c).masked s i prev N ro x).length = masks s prev - 2 := by
  rw [proved_masked]
  unfold dealMasked masks
  split_ifs
  · exact chainMasked_length ..
  · rfl
theorem masked_length (x) (w cw fw) :
    ((pr E τ' { c with digestW := w, colW := cw, coefW := fw }).masked s i prev N ro x).length =
      ((pr E τ c).masked s i prev N ro x).length := (masked_len ..).trans (masked_len ..).symm
theorem colW_congr {H : Bytes → Common.Out} (h : τ' (zD s i prev N ro) = τ (zD s i prev N ro)) :
    (inner E H τ').colW s i prev N (ro.take s.n) = (inner E H τ).colW s i prev N (ro.take s.n) := by
  simp only [inner, bare, inner₃, Setup.bare, h]
theorem coefW_congr {H : Bytes → Common.Out} (h : τ' (oD s i prev N ro) = τ (oD s i prev N ro)) :
    (inner E H τ').coefW s i prev N ro = (inner E H τ).coefW s i prev N ro := by
  simp only [inner, bare, inner₃, Setup.bare, h]
variable {η : Shape} {pub : Pub ℕ (V L)} {st : Step}
theorem chkForms_congr {pf : Proof ℕ (V L)} {w cw fw} (hw : ∀ dg ∈ pf.dg, w dg = c.digestW dg)
    (hr : ∀ b, 2 * b + 2 < pf.masked.length → τ' (rK s i st pf.dg pf.ts (pf.masked.take (2 * b + 2))) =
      τ (rK s i st pf.dg pf.ts (pf.masked.take (2 * b + 2))))
    (hl : τ' (lK s i st pf.dg pf.ts pf.masked) = τ (lK s i st pf.dg pf.ts pf.masked)) (e : ℕ) :
    (pr E τ' { c with digestW := w, colW := cw, coefW := fw }).chkForms s η pub st i pf e = (pr E τ c).chkForms s η pub st i pf e := by
  rw [proved_chkForms, proved_chkForms]
  refine if_ctx_congr Iff.rfl (fun hv => ?_) fun _ => rfl
  have e1 : chal (m := (box E τ c).rounds s [η] st 1) ((box E τ' c).chkCalls s η pub st i pf.dg pf.ts).rnd pf.masked =
      chal ((box E τ c).chkCalls s η pub st i pf.dg pf.ts).rnd pf.masked :=
    funext fun b => congrArg (fun a : V L => diag (a 0)) (hr b (by have := b.2; omega))
  have e2 : ((box E τ' c).chkCalls s η pub st i pf.dg pf.ts).zeta pf.masked =
      ((box E τ c).chkCalls s η pub st i pf.dg pf.ts).zeta pf.masked := congrArg (fun a : V L => diag (zetaOf a)) hl
  have e3 : digestWeights { c with digestW := w, colW := cw, coefW := fw } pf.dg = digestWeights c pf.dg := by
    cases h : pf.dg with
    | none => rfl
    | some dg => exact hw dg h
  show chkFormsP { c with digestW := w, colW := cw, coefW := fw } (box E τ' c) s η pub st i pf e = _
  unfold chkFormsP chainForm chkSum
  rw [e2, e3]
  exact congrArg (fun r => AForm.toForm (Chain.ends _ _ r _ _ _ _ _ _ _ e)) e1
theorem chkMasked_take {dg u x w cw fw} (hw : w dg = c.digestW dg) (n : ℕ)
    (hr : ∀ b, 2 * b + 2 < n → 2 * b + 2 < ((pr E τ c).chkMasked s η pub st i dg u x).length →
      τ' (rK s i st (some dg) [u] (((pr E τ c).chkMasked s η pub st i dg u x).take (2 * b + 2))) =
        τ (rK s i st (some dg) [u] (((pr E τ c).chkMasked s η pub st i dg u x).take (2 * b + 2)))) :
    ((pr E τ' { c with digestW := w, colW := cw, coefW := fw }).chkMasked s η pub st i dg u x).take n =
      ((pr E τ c).chkMasked s η pub st i dg u x).take n := by
  rw [proved_chkMasked] at hr
  rw [proved_chkMasked, proved_chkMasked]
  have e3 : digestWeights { c with digestW := w, colW := cw, coefW := fw } (some dg) = digestWeights c (some dg) := hw
  show (chkMaskedP { c with digestW := w, colW := cw, coefW := fw } (box E τ' c) s η pub st i dg u x).take n = _
  unfold chkMaskedP at hr ⊢
  rw [e3]
  exact chainMasked_take _ _ _ x n fun b hb hn => congrArg (fun a : V L => diag (a 0))
    (hr b hn (by rw [chainMasked_length]; exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hb two_pos) 2))
theorem chkMasked_length (dg u x w cw fw) : ((pr E τ' { c with digestW := w, colW := cw, coefW := fw }).chkMasked s η pub st i dg u x).length =
    ((pr E τ c).chkMasked s η pub st i dg u x).length := by
  rw [proved_chkMasked, proved_chkMasked]
  exact (chainMasked_length ..).trans (chainMasked_length ..).symm
end Gyre.Async.Coupling.Luck

import Gyre.Async.Proof.Signing.LuckActs
import Gyre.Async.Statement.Game.Values
open Common
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join
variable {L : Type} [Field L] [Algebra Fq L]

inductive D5 (L : Type) [Field L] [Algebra Fq L]
  | forms (s : Sid ℕ (V L)) (i : ℕ) (prev : List Shape) (N : List ℕ) (ro : List (List (Leaf ℕ (V L)))) (ms : List (V L))
  | deal (s : Sid ℕ (V L)) (i : ℕ) (prev : List Shape) (N : List ℕ) (keys : List (List (V L))) (sh : Share (V L))
inductive K6 (L : Type) [Field L] [Algebra Fq L]
  | forms (s : Sid ℕ (V L)) (η : Shape) (pub : Pub ℕ (V L)) (st : Step) (j : ℕ) (pf : Proof ℕ (V L))
  | masked (s : Sid ℕ (V L)) (η : Shape) (pub : Pub ℕ (V L)) (st : Step) (j : ℕ) (dg : Digest ℕ (V L)) (u : V L)
      (x : Wire → V L)
structure Reads (L : Type) [Field L] [Algebra Fq L] where
  (d5 : Option (D5 L)) (dig : Option (Digest ℕ (V L))) (k6 : Option (K6 L))

def Reproof (c c' : Ctx Fq (V L) ℕ) : Prop :=
  c' = { c with forms := c'.forms, masked := c'.masked, digestW := c'.digestW, chkForms := c'.chkForms,
                chkMasked := c'.chkMasked, colW := c'.colW, coefW := c'.coefW }
def D5.Agree (c c' : Ctx Fq (V L) ℕ) : D5 L → Prop
  | .forms s i prev N ro ms => HdAgree c c' s i prev N ro ms
  | .deal s i prev N keys sh => let ro := (c.mkHeader s i prev N keys sh).roots; let x := c.dealTot s i prev N keys sh
    c'.masked s i prev N ro x = c.masked s i prev N ro x ∧ HdAgree c c' s i prev N ro (c.masked s i prev N ro x)
def K6.Agree (c c' : Ctx Fq (V L) ℕ) : K6 L → Prop
  | .forms s η pub st j pf => ∀ e, c'.chkForms s η pub st j pf e = c.chkForms s η pub st j pf e
  | .masked s η pub st j dg u x => η.proved = true → c'.chkMasked s η pub st j dg u x = c.chkMasked s η pub st j dg u x
def Reads.Agree (c c' : Ctx Fq (V L) ℕ) (r : Reads L) : Prop :=
  (∀ d ∈ r.d5, d.Agree c c') ∧ (∀ dg ∈ r.dig, c'.digestW dg = c.digestW dg) ∧ ∀ k ∈ r.k6, k.Agree c c'

abbrev HdT (L : Type) := Sid ℕ (V L) × ℕ × List Shape × List ℕ × List (List (Leaf ℕ (V L))) × List (V L)
abbrev PfT (L : Type) := Sid ℕ (V L) × Step × ℕ × Option (Digest ℕ (V L)) × List (V L) × List (V L)
def hdT (s : Sid ℕ (V L)) (i : ℕ) (H : Header ℕ (V L)) : HdT L := (s, i, H.prev, H.N, H.roots, H.masked)
def pfT (s : Sid ℕ (V L)) (st : Step) (j : ℕ) (pf : Proof ℕ (V L)) : PfT L := (s, st, j, pf.dg, pf.ts, pf.masked)
def D5.hd (c : Ctx Fq (V L) ℕ) : D5 L → HdT L
  | .forms s i prev N ro ms => (s, i, prev, N, ro, ms)
  | .deal s i prev N keys sh => hdT s i (c.mkHeader s i prev N keys sh)
def K6.pf (c : Ctx Fq (V L) ℕ) : K6 L → PfT L
  | .forms s _ _ st j pf => pfT s st j pf
  | .masked s η pub st j dg u x => (s, st, j, some dg, [u], if η.proved then c.chkMasked s η pub st j dg u x else [])

def Reads.empty : Reads L := ⟨none, none, none⟩
def Reads.atHd (s : Sid ℕ (V L)) (i : ℕ) (H : Header ℕ (V L)) : Reads L :=
  ⟨some (.forms s i H.prev H.N H.roots H.masked), none, none⟩
def Tested (x : Proc ℕ (V L)) (s : Sid ℕ (V L)) (i : ℕ) (H : Header ℕ (V L)) : Prop :=
  (∃ key item, x.frame s i (1, none, H.b, 0) = some (.deal H key item)) ∨ Ctx.countedHere .none x s H.b i = some H
def readsAct (c : Ctx Fq (V L) ℕ) (x : Proc ℕ (V L)) : Local ℕ (V L) → Reads L
  | .deal (.deal s b keys N) => match c.live x s, c.prevFor .none x s b with
    | some y, some prev => if (c.actDeal .none x s b keys N).isSome then
        ⟨some (.deal s y.1 prev N keys y.2), none, none⟩
      else .empty
    | _, _ => .empty
  | .deal (.good s i H) => if Tested x s i H then .atHd s i H else .empty
  | .deal (.rebuild s b i _) | .deal (.confirm s b i _) | .deal (.relay s b i _ _) =>
    ((Ctx.countedHere .none x s b i).map (Reads.atHd s i)).getD .empty
  | .deal (.forward s b i _) => ((x.firstHd s b i).map (Reads.atHd s i)).getD .empty
  | .arith (.check s st) => match c.live x s, c.mulOn .none x s st 1, x.heldDigest s st with
    | some y, some pub, some dg => if x.provedIn s st 1 then .empty else
        ⟨none, some dg, some (.masked s (c.shapeOn .none s pub) pub st y.1 dg
          (c.chkOn .none s pub st y.1 dg (c.myPt x s)) (c.wires .none s pub (c.myPt x s)))⟩
    | _, _, _ => .empty
  | .arith (.take s st _) => ⟨none, x.heldDigest s st, none⟩
  | .arith (.endsShow s st run j) => if run = 1 then match c.mulOn .none x s st 1, x.heldProof s st 1 j with
      | some pub, some pf => ⟨none, pf.dg, some (.forms s (c.shapeOn .none s pub) pub st j pf)⟩
      | _, _ => .empty
    else .empty
  | _ => .empty
def readsMsg (c : Ctx Fq (V L) ℕ) (au : ℕ → Signed ℕ (V L) → Bool) (x : Proc ℕ (V L)) (q : ℕ) : Msg ℕ (V L) → Reads L
  | .frame ⟨s, j, a, l, b, .check st pf⟩ => if c.takeFrame .none au x q ⟨s, j, a, l, b, .check st pf⟩ = [] then .empty
      else ⟨none, pf.dg, some (.forms s ⟨0, false, 0⟩ ⟨[], [], none, []⟩ st j pf)⟩
  | _ => .empty
def readsOf (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) : Act ℕ (V L) → Reads L
  | .loc pid b => ((σ.running pid).map fun x => readsAct c x b).getD .empty
  | .arrive pid idx => ((σ.running pid).bind fun x => (σ.net[idx]?).map fun y =>
      if y.x.1 = x.party then readsMsg c (c.auth σ) x y.p y.x.2 else .empty).getD .empty
  | .inject pid q m => ((σ.running pid).map fun x => if c.cor q then readsMsg c (c.auth σ) x q m else .empty).getD .empty
  | _ => .empty
section Rp
variable {c : Ctx Fq (V L) ℕ} {Fm Mk W CF CM Cw Pw}
theorem act_rp {au : ℕ → Signed ℕ (V L) → Bool} {x : Proc ℕ (V L)} {b : Local ℕ (V L)}
    (hA : (readsAct c x b).Agree c (rp c Fm Mk W CF CM Cw Pw)) :
    (rp c Fm Mk W CF CM Cw Pw).act .none au x b = c.act .none au x b := by
  obtain ⟨hD, hG, hK⟩ := hA
  have counted : ∀ {s i} {o : Option (Header ℕ (V L))}, (∀ d ∈ ((o.map (Reads.atHd s i)).getD .empty).d5,
      d.Agree c (rp c Fm Mk W CF CM Cw Pw)) → ∀ H, o = some H →
        HdAgree c (rp c Fm Mk W CF CM Cw Pw) s i H.prev H.N H.roots H.masked := fun h H hH => by
    rw [hH] at h
    exact h _ rfl
  cases b with
  | deal a =>
    cases a with
    | deal s b keys N =>
      by_cases h : (c.actDeal .none x s b keys N).isSome
      · refine actDeal_rp fun y prev hy hp => ?_
        simp only [readsAct, hy, hp, h, if_true] at hD
        exact hD _ rfl
      · have h' := actDeal_isSome (c := c) (Fm := Fm) (Mk := Mk) (W := W) (CF := CF) (CM := CM) (Cw := Cw) (Pw := Pw) x s b keys N
        rw [Bool.not_eq_true] at h
        rw [h] at h'
        exact (Option.isSome_eq_false_iff.1 h' |> Option.isNone_iff_eq_none.1).trans
          (Option.isSome_eq_false_iff.1 h |> Option.isNone_iff_eq_none.1).symm
    | good s i H =>
      by_cases h : Tested x s i H
      · simp only [readsAct, h, if_true] at hD
        exact actGood_rp (hD _ rfl)
      · exact (actGood_untested _ h).trans (actGood_untested _ h).symm
    | rebuild s b i hs => exact actRebuild_rp (counted hD)
    | confirm s b i l => exact actConfirm_rp (counted hD)
    | relay s b i l hs => exact actRelay_rp (counted hD)
    | forward s b i l => exact actForward_rp (counted hD)
    | _ => rfl
  | arith a =>
    cases a with
    | check s st =>
      refine actCheck_rp fun y pub dg hy hp hd hv => ?_
      simp only [readsAct, hy, hp, hd, hv, Bool.false_eq_true, if_false] at hG hK
      exact ⟨hG _ rfl, hK _ rfl⟩
    | take s st js => exact actTake_rp hG
    | endsShow s st run j =>
      refine actEndsShow_rp fun h1 pub pf hp hf => ?_
      simp only [readsAct, h1, hp, hf, if_true] at hK
      exact hK _ rfl
    | _ => simp only [Ctx.act]; apply actCalc_rp <;> simp
  | out a => exact actOut_rp au x a
  | attempts a => cases a; rfl
  | _ => rfl

theorem readsAct_rp {x : Proc ℕ (V L)} {b : Local ℕ (V L)}
    (hG : ∀ dg ∈ (readsAct c x b).dig, W dg = c.digestW dg) : readsAct (rp c Fm Mk W CF CM Cw Pw) x b = readsAct c x b := by
  cases b with
  | deal a =>
    cases a with
    | deal s b keys N => simp only [readsAct, live_rp, prevFor_rp, actDeal_isSome]
    | _ => rfl
  | arith a =>
    cases a with
    | check s st =>
      simp only [readsAct, live_rp, mulOn_rp] at hG ⊢
      split
      · next y pub dg hy hp hd =>
        simp only [hy, hp, hd] at hG
        split_ifs with hv
        · rfl
        · simp only [hv] at hG
          rw [myPt_rp, chkOn_rp (hG dg rfl), wires_rp, shapeOn_rp]
      · rfl
    | endsShow s st run j => simp only [readsAct, mulOn_rp]; rfl
    | _ => rfl
  | _ => rfl

theorem readsAct_dig_rp (x : Proc ℕ (V L)) (b : Local ℕ (V L)) :
    (readsAct (rp c Fm Mk W CF CM Cw Pw) x b).dig = (readsAct c x b).dig := by
  by_cases h : ∃ s st, b = .arith (.check s st)
  · obtain ⟨s, st, rfl⟩ := h
    simp only [readsAct, live_rp, mulOn_rp]
    split
    · split_ifs <;> rfl
    · rfl
  · have e : readsAct (rp c Fm Mk W CF CM Cw Pw) x b = readsAct (rp c Fm Mk c.digestW CF CM Cw Pw) x b := by
      cases b with
      | deal a =>
        cases a with
        | deal s b keys N => simp only [readsAct, live_rp, prevFor_rp, actDeal_isSome]
        | _ => rfl
      | arith a =>
        cases a with
        | check s st => exact absurd ⟨s, st, rfl⟩ h
        | endsShow s st run j => simp only [readsAct, mulOn_rp]; rfl
        | _ => rfl
      | _ => rfl
    rw [e, readsAct_rp fun _ _ => rfl]
end Rp

theorem Reproof.exists_rp {c c' : Ctx Fq (V L) ℕ} (h : Reproof c c') : ∃ Fm Mk W CF CM Cw Pw, c' = rp c Fm Mk W CF CM Cw Pw :=
  ⟨_, _, _, _, _, _, _, h⟩

theorem step_reproof {c c' : Ctx Fq (V L) ℕ} (h : Reproof c c') {σ : State ℕ (V L)} {a : Act ℕ (V L)}
    (hA : (readsOf c σ a).Agree c c') : c'.step .none a σ = c.step .none a σ := by
  obtain ⟨Fm, Mk, W, CF, CM, Cw, Pw, rfl⟩ := h.exists_rp
  by_cases ha : ∃ pid b, a = .loc pid b
  · obtain ⟨pid, b, rfl⟩ := ha
    have e : (rp c Fm Mk W CF CM Cw Pw).auth = c.auth := rfl
    simp only [Ctx.step, e]
    cases hx : σ.running pid with
    | none => simp only [Option.bind_none]
    | some x =>
      simp only [readsOf, hx, Option.map_some, Option.getD_some] at hA
      simp only [Option.bind_some, act_rp hA]
  · exact step_rp σ a fun pid b e => ha ⟨pid, b, e⟩
theorem reads_reproof {c c' : Ctx Fq (V L) ℕ} (h : Reproof c c') {σ : State ℕ (V L)} {a : Act ℕ (V L)}
    (hA : ∀ dg ∈ (readsOf c σ a).dig, c'.digestW dg = c.digestW dg) : readsOf c' σ a = readsOf c σ a := by
  obtain ⟨Fm, Mk, W, CF, CM, Cw, Pw, rfl⟩ := h.exists_rp
  cases a with
  | loc pid b =>
    simp only [readsOf] at hA ⊢
    cases hx : σ.running pid with
    | none => rfl
    | some x =>
      simp only [hx, Option.map_some, Option.getD_some] at hA
      exact readsAct_rp hA
  | _ => rfl
theorem reads_dig_same {c c' : Ctx Fq (V L) ℕ} (h : Reproof c c') (σ : State ℕ (V L)) (a : Act ℕ (V L)) :
    (readsOf c' σ a).dig = (readsOf c σ a).dig := by
  obtain ⟨Fm, Mk, W, CF, CM, Cw, Pw, rfl⟩ := h.exists_rp
  cases a with
  | loc pid b =>
    simp only [readsOf]
    cases σ.running pid with
    | none => rfl
    | some x => exact readsAct_dig_rp x b
  | _ => rfl

def Reads.Under (r : Reads L) : Prop := ∀ k ∈ r.k6, match k with
  | .forms _ _ _ _ _ pf => r.dig = pf.dg
  | .masked _ _ _ _ _ dg _ _ => r.dig = some dg
theorem under_empty : (Reads.empty : Reads L).Under := fun _ h => by cases h
theorem under_msg (c : Ctx Fq (V L) ℕ) (au x q m) : (readsMsg c au x q m).Under := by
  unfold readsMsg
  split
  · split_ifs
    · exact under_empty
    · rintro _ ⟨⟩; rfl
  · exact under_empty
theorem under_act (c : Ctx Fq (V L) ℕ) (x b) : (readsAct c x b).Under := by
  unfold readsAct
  split
  · split
    · split_ifs <;> exact fun _ h => by cases h
    · exact under_empty
  · split_ifs <;> exact fun _ h => by cases h
  iterate 3
    cases Ctx.countedHere .none x _ _ _ <;> exact fun _ h => by cases h
  · cases Proc.firstHd x _ _ _ <;> exact fun _ h => by cases h
  · split
    · split_ifs
      · exact under_empty
      · rintro _ ⟨⟩; rfl
    · exact under_empty
  · exact fun _ h => by cases h
  · split_ifs
    · split
      · rintro _ ⟨⟩; rfl
      · exact under_empty
    · exact under_empty
  · exact under_empty
theorem reads_dig (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (a : Act ℕ (V L)) :
    (∀ k ∈ (readsOf c σ a).k6, match k with
      | .forms _ _ _ _ _ pf => (readsOf c σ a).dig = pf.dg
      | .masked _ _ _ _ _ dg _ _ => (readsOf c σ a).dig = some dg) := by
  change (readsOf c σ a).Under
  cases a with
  | loc pid b =>
    simp only [readsOf]
    cases σ.running pid with
    | none => exact under_empty
    | some x => exact under_act c x b
  | arrive pid idx =>
    simp only [readsOf]
    cases σ.running pid with
    | none => exact under_empty
    | some x =>
      cases σ.net[idx]? with
      | none => exact under_empty
      | some y =>
        simp only [Option.bind_some, Option.map_some, Option.getD_some]
        split_ifs
        · exact under_msg _ _ _ _ _
        · exact under_empty
  | inject pid q m =>
    simp only [readsOf]
    cases σ.running pid with
    | none => exact under_empty
    | some x =>
      simp only [Option.map_some, Option.getD_some]
      split_ifs
      · exact under_msg _ _ _ _ _
      · exact under_empty
  | _ => exact under_empty
end Gyre.Async.Base.Luck

import Gyre.Async.Quantum.Proof.Attackers.LazyChain
import Gyre.Async.Quantum.Proof.Attackers.LazyPlan
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Whole Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (k : ℕ → Bool) (u : Public)
  (z : Circ Fq (V L) ℕ)

abbrev Strm (L : Type) := Sd L → ℕ → ℕ → ℕ → V L → Use → V L
def base (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (π : PadName L → V L) (strm : Strm L) : C L :=
  { ({ p with cor := k } : Game.Setup L).params u τ υ π z strm with cor := p.cor }
def wide : Place (V L) → ℕ | .deal _ _ _ H => H.masked.length | .check _ _ _ _ pf => pf.masked.length | _ => 0
def mulAt (s : Sd L) (ds : List (Stmts ℕ (V L))) (st : Step) (j n : ℕ) (hs : List (List (V L) × ℕ)) (ts v : List (V L)) :
    MulCall (V L) := ⟨s, ds, st, j, n, ⟨none, ({ p with cor := k } : Game.Setup L).veiled s j hs, ts, v⟩⟩
def weightOf (a : V L) (n : ℕ) : V L := diag (nth a 27) * bitProd 27 (fun b => diag (nth a b)) n
def omegaOf (f : ℕ) (a : V L) : ℕ → V L := bitProd (f + 1) fun b => diag (nth a b)
def boxOf (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) : BoxP (V L) ℕ := Plan.boxP p.counts
  { dealRounds := rounds, rounds := 0, mask := fun _ _ _ _ _ _ => .key 0
    dealTheta := fun s i prev N ro b => diag (nth (τ (.deal s i 0 ⟨prev, N, ro.take s.n, [], []⟩)) b)
    dealCalls := fun s i prev N ro => chain fun last v => τ (.deal s i (if last then 2 else 1) ⟨prev, N, ro, v, []⟩)
    chkCalls := fun s _ _ st j dg ts => chain fun last v => τ (.check s st j last ⟨dg, [], ts, v⟩)
    mulTheta := fun s _ pub st j hs ts b => diag (nth (υ (mulAt p k s pub.deals st j 1 hs ts [])) b)
    mulCalls := fun s _ pub st j hs ts => chain fun last v => υ (mulAt p k s pub.deals st j (if last then 3 else 2) hs ts v) }
abbrev untabled : C L := p.own u 0 0 0 0 z
abbrev claimsOf (c : C L) := Luck.Deal.coordClaims c (Luck.Deal.inAll Fq L)
def sumAt (c : C L) (s : Sd L) (ys : List Shape) (st : Step) (j : ℕ) (ts : List (V L)) (W ω : ℕ → V L)
    (M : List (Triple Fq (V L) Wire)) : AForm Fq (V L) Wire :=
  ∑ g ∈ Finset.range (s.f + 1), ω g • (constF (ts.getD g 0) - projF (c.circ.mu s ys st j g)) -
    ∑ q ∈ Finset.range ((M.length + s.f) / (s.f + 1)), ∑ g ∈ Finset.range s.f, ∑ i ∈ Finset.range s.f,
      (W q * ω (g + 1) * (j : V L) ^ (1 + i)) • projF (c.circ.zero s ys st q (g + 1) (1 + i)) +
    thirdSum (fun t => W (t / (s.f + 1)) * ω (t % (s.f + 1))) M
section
variable (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (π : PadName L → V L) (strm : Strm L)
theorem base_tab : base p k u z τ υ π strm = tab (untabled p u z) (base p k u z τ υ π strm) := rfl
theorem base_masked : (base p k u z τ υ π strm).masked = dealMasked (boxOf p k τ υ) (claimsOf (untabled p u z)) := rfl
theorem base_forms (s i prev N ro ms e) : (base p k u z τ υ π strm).forms s i prev N ro ms e =
    if ms.length = masks s prev - 2 then dealForms (untabled p u z) (boxOf p k τ υ) (claimsOf (untabled p u z)) s i prev N ro ms e
    else ⟨0, if e = 2 then 1 else 0⟩ := rfl
def kingsOf (dg : Option (Digest ℕ (V L))) : ℕ → V L :=
  (dg.map fun dg => bitProd 28 fun b => diag (nth (τ (.kings dg)) b)).getD 0
theorem base_chkMasked (s η pub st j dg v x) : (base p k u z τ υ π strm).chkMasked s η pub st j dg v x =
    chainMasked ((boxOf p k 0 0).rounds s [η] st 1) (chain fun last w => τ (.check s st j last ⟨some dg, [], [v], w⟩)).rnd
      (fun n => kingsOf τ (some dg) n • (tripleAt (listOf (untabled p u z) s η pub.vals st) n).1)
      (fun n => (tripleAt (listOf (untabled p u z) s η pub.vals st) n).2.1) ((boxOf p k 0 0).mask s [η] st 1 j) x := rfl
theorem base_chkForms (s η pub st j pf e) : (base p k u z τ υ π strm).chkForms s η pub st j pf e =
    if pf.masked.length = 2 * (boxOf p k 0 0).rounds s [η] st 1 + 2 then
      chainForm (half (untabled p u z)) ((boxOf p k 0 0).rounds s [η] st 1)
        (chain fun last v => τ (.check s st j last ⟨pf.dg, [], pf.ts, v⟩)).rnd
        (chain fun last v => τ (.check s st j last ⟨pf.dg, [], pf.ts, v⟩)).zeta
        (fun n => kingsOf τ pf.dg n • (tripleAt (listOf (untabled p u z) s η pub.vals st) n).1)
        (fun n => (tripleAt (listOf (untabled p u z) s η pub.vals st) n).2.1)
        (constF (pf.ts.getD 0 0) + thirdSum (kingsOf τ pf.dg) (listOf (untabled p u z) s η pub.vals st) -
          ∑ i ∈ Finset.range s.f, (j : V L) ^ (1 + i) • projF (z.nu s η st (1 + i)))
        ((boxOf p k 0 0).mask s [η] st 1 j) pf.masked e
    else ⟨0, if e = 2 then 1 else 0⟩ := rfl
theorem base_mulMasked (s ys pub st j hs ts x) : (base p k u z τ υ π strm).mulMasked s ys pub st j hs ts x =
    chainMasked ((boxOf p k 0 0).rounds s ys st 2)
      (chain fun last v => υ (mulAt p k s pub.deals st j (if last then 3 else 2) hs ts v)).rnd
      (fun n => (weightOf (υ (mulAt p k s pub.deals st j 0 hs [] [])) (n / (s.f + 1)) *
        omegaOf s.f (υ (mulAt p k s pub.deals st j 1 hs ts [])) (n % (s.f + 1))) •
          (tripleAt (listOf (untabled p u z) s (.first ys) pub.vals st) n).1)
      (fun n => (tripleAt (listOf (untabled p u z) s (.first ys) pub.vals st) n).2.1) ((boxOf p k 0 0).mask s ys st 2 j) x := rfl
theorem base_mulForms (s ys pub st j pf e) : (base p k u z τ υ π strm).mulForms s ys pub st j pf e =
    if pf.masked.length = 2 * (boxOf p k 0 0).rounds s ys st 2 + 2 then
      chainForm (half (untabled p u z)) ((boxOf p k 0 0).rounds s ys st 2)
        (chain fun last v => υ (mulAt p k s pub.deals st j (if last then 3 else 2) pf.hashes pf.ts v)).rnd
        (chain fun last v => υ (mulAt p k s pub.deals st j (if last then 3 else 2) pf.hashes pf.ts v)).zeta
        (fun n => (weightOf (υ (mulAt p k s pub.deals st j 0 pf.hashes [] [])) (n / (s.f + 1)) *
          omegaOf s.f (υ (mulAt p k s pub.deals st j 1 pf.hashes pf.ts [])) (n % (s.f + 1))) •
            (tripleAt (listOf (untabled p u z) s (.first ys) pub.vals st) n).1)
        (fun n => (tripleAt (listOf (untabled p u z) s (.first ys) pub.vals st) n).2.1)
        (sumAt (untabled p u z) s ys st j pf.ts (weightOf (υ (mulAt p k s pub.deals st j 0 pf.hashes [] [])))
          (omegaOf s.f (υ (mulAt p k s pub.deals st j 1 pf.hashes pf.ts [])))
          (listOf (untabled p u z) s (.first ys) pub.vals st))
        ((boxOf p k 0 0).mask s ys st 2 j) pf.masked e
    else ⟨0, if e = 2 then 1 else 0⟩ := rfl
end
theorem claims_dealt' {c : C L} {s i prev} {x y : Val → V L} (h : ∀ v ∈ c.layout s prev, x v = y v) :
    ∀ w ∈ claimsOf c s i prev, linL x w.1 = linL y w.1 ∧ linL x w.2.1 = linL y w.2.1 ∧ linL x w.2.2 = linL y w.2.2 :=
  fun w hw => by
  rcases Luck.Deal.of_coordClaims hw with e | ⟨q, p', e, rfl⟩
  · exact claims_dealt c h w e
  · obtain ⟨e1, e2, e3⟩ := claims_dealt c h p' e
    simp only [Luck.Deal.onCoord, Luck.Deal.linL_coordF, e1, e2, e3, and_self]
theorem untabled_masks (s prev) (h : s.proves prev = true) : 2 * rounds s prev + 4 ≤ (untabled p u z).nmask s prev := (if_pos h).ge
theorem base_maskedDealt (τ υ π strm s i prev N ro) (x y : Val → V L) (e : ∀ v ∈ (untabled p u z).layout s prev, x v = y v) :
    (base p k u z τ υ π strm).masked s i prev N ro x = (base p k u z τ υ π strm).masked s i prev N ro y := by
  rw [base_masked]
  exact dealMasked_congr _ _ (claims_dealt' e) fun hp n hn =>
    e _ (mask_mem_layout (untabled p u z) (lt_of_lt_of_le hn (untabled_masks p u z s prev hp)))
theorem base_formsDealt (τ υ π strm s i prev N ro ms n) (x y : Val → V L) (e : ∀ v ∈ (untabled p u z).layout s prev, x v = y v) :
    ((base p k u z τ υ π strm).forms s i prev N ro ms n).lin x = ((base p k u z τ υ π strm).forms s i prev N ro ms n).lin y := by
  rw [base_forms]
  split
  · exact dealFormsDealt_on (untabled p u z) _ (untabled_masks p u z) (fun _ _ _ _ _ h => claims_dealt' h) s i prev N ro ms n x y e
  · rfl
theorem rounds_chk {s : Sd L} (h : Ranged p s) (η st) : (boxOf p k 0 0).rounds s [η] st 1 ≤ 28 := h.1.cK _ _
theorem rounds_mul {s : Sd L} (h : Ranged p s) (ys st) : (boxOf p k 0 0).rounds s ys st 2 ≤ 28 := h.1.cM (h.1.len _ _)
end Gyre.Async.Quantum.Lazy

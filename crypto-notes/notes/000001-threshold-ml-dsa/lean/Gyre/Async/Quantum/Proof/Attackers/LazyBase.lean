import Gyre.Async.Quantum.Proof.Attackers.LazyBox
open Gyre.Async.Coupling Common Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Whole Classical
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type} (p : Game.Setup L) (k : ℕ → Bool) (u : Public)
  (z : Circ Fq (V L) ℕ) {κ : ℕ} {τ : ((i : ι) → X i) → Place (V L) → V L} {υ : ((i : ι) → X i) → MulCall (V L) → V L}
  {π : ((i : ι) → X i) → PadName L → V L} {strm : ((i : ι) → X i) → Strm L}

theorem chain_rd {x : ((i : ι) → X i) → Bool → List (V L) → V L} {v} (h : ∀ b, Rd κ fun t => x t b v) :
    (Rd κ fun t => (chain (x t)).rnd v) ∧ Rd κ fun t => (chain (x t)).zeta v :=
  ⟨(h false).factor fun _ _ e => by simp only [chain, e], (h true).factor fun _ _ e => by simp only [chain, e]⟩
variable (hτ : ∀ y, wide y ≤ 58 → Rd κ fun t => τ t y) (hυ : ∀ y : MulCall (V L), y.pf.masked.length ≤ 58 → Rd κ fun t => υ t y)
include hτ in
theorem kings_rd (dg) : Rd κ fun t => kingsOf (τ t) dg := by
  cases dg with
  | none => exact .const _
  | some dg => exact (hτ (.kings dg) (Nat.zero_le _)).comp fun a => bitProd 28 fun b => diag (nth a b)
include hτ in
theorem dealW_rd (s i prev N ro) : Rd κ fun t => dealW (boxOf p k (τ t) (υ t)) s i prev N ro :=
  (hτ (.deal s i 0 ⟨prev, N, ro.take s.n, [], []⟩) (Nat.zero_le _)).comp fun a =>
    bitProd (rounds s prev) fun b => diag (nth a b)
include hτ in
theorem masked_rd (s i prev N ro x) : Rd (60 * κ) fun t => (base p k u z (τ t) (υ t) (π t) (strm t)).masked s i prev N ro x := by
  have r := Luck.rounds_le s prev
  simp only [base_masked, dealMasked]
  by_cases hp : s.proves prev = true
  · simp only [if_pos hp]
    refine (chainMasked_rd (κ := κ) (rounds s prev) (rnd := fun t => (chain fun last v =>
      τ t (.deal s i (if last then 2 else 1) ⟨prev, N, ro, v, []⟩)).rnd)
      (fun v hv => (chain_rd fun b => hτ _ (by show v.length ≤ 58; omega)).1)
      ((dealW_rd p k hτ (υ := υ) s i prev N ro).comp fun (w : ℕ → V L) n => w n • (tripleAt (claimsOf (untabled p u z) s i prev) n).1)
      _ _ x).mono (by nlinarith)
  · simp only [if_neg hp]
    exact .const _
include hτ in
theorem forms_rd (s i prev N ro ms e) : Rd (60 * κ) fun t => (base p k u z (τ t) (υ t) (π t) (strm t)).forms s i prev N ro ms e := by
  have r := Luck.rounds_le s prev
  simp only [base_forms]
  refine Rd.ite (fun hm => ?_) fun _ => .const _
  have hl : ms.length ≤ 58 := by rw [hm]; unfold masks; split <;> omega
  simp only [dealForms]
  by_cases hp : s.proves prev = true
  · simp only [if_pos hp]
    have hc (v : List (V L)) (hv : v.length ≤ 58) := chain_rd (κ := κ) (v := v) (x := fun t last v =>
      τ t (.deal s i (if last then 2 else 1) ⟨prev, N, ro, v, []⟩)) fun b => hτ _ hv
    refine (chainForm_rd (half (untabled p u z)) (rounds s prev) hl (fun v hv => (hc v hv).1) (hc ms hl).2
      ((dealW_rd p k hτ (υ := υ) s i prev N ro).comp fun (w : ℕ → V L) =>
        (fun n => w n • (tripleAt (claimsOf (untabled p u z) s i prev) n).1, thirdSum w (claimsOf (untabled p u z) s i prev)))
      _ Val.mask e).mono (by nlinarith)
  · simp only [if_neg hp]
    exact .const _
variable {s : Sd L} (hs : Ranged p s)
include hτ hs in
theorem chkMasked_rd (η pub st j dg v x) :
    Rd (60 * κ) fun t => (base p k u z (τ t) (υ t) (π t) (strm t)).chkMasked s η pub st j dg v x := by
  have r := rounds_chk p k hs η st
  simp only [base_chkMasked]
  generalize (boxOf p k 0 0).rounds s [η] st 1 = m at r
  exact (chainMasked_rd (κ := κ) m (fun w hw => (chain_rd (x := fun t last w => τ t (.check s st j last ⟨some dg, [], [v], w⟩))
      fun b => hτ _ (by show w.length ≤ 58; omega)).1)
    ((kings_rd hτ (some dg)).comp fun (w : ℕ → V L) n => w n • (tripleAt (listOf (untabled p u z) s η pub.vals st) n).1)
    _ _ x).mono (by nlinarith)
include hτ hs in
theorem chkForms_rd (η pub st j pf e) :
    Rd (60 * κ) fun t => (base p k u z (τ t) (υ t) (π t) (strm t)).chkForms s η pub st j pf e := by
  have r := rounds_chk p k hs η st
  simp only [base_chkForms]
  generalize (boxOf p k 0 0).rounds s [η] st 1 = m at r
  refine Rd.ite (fun hm => ?_) fun _ => .const _
  have hl : pf.masked.length ≤ 58 := by omega
  have hc (v : List (V L)) (hv : v.length ≤ 58) := chain_rd (κ := κ) (v := v) (x := fun t last v =>
    τ t (.check s st j last ⟨pf.dg, [], pf.ts, v⟩)) fun b => hτ _ hv
  exact (chainForm_rd (half (untabled p u z)) m hl (fun v hv => (hc v hv).1) (hc _ hl).2
    ((kings_rd hτ pf.dg).comp fun (w : ℕ → V L) => (fun n => w n • (tripleAt (listOf (untabled p u z) s η pub.vals st) n).1,
      constF (pf.ts.getD 0 0) + thirdSum w (listOf (untabled p u z) s η pub.vals st) -
        ∑ i ∈ Finset.range s.f, (j : V L) ^ (1 + i) • projF (z.nu s η st (1 + i)))) _ _ e).mono (by nlinarith)
include hυ hs in
theorem mulMasked_rd (ys pub st j hh ts x) :
    Rd (60 * κ) fun t => (base p k u z (τ t) (υ t) (π t) (strm t)).mulMasked s ys pub st j hh ts x := by
  have r := rounds_mul p k hs ys st
  simp only [base_mulMasked]
  generalize (boxOf p k 0 0).rounds s ys st 2 = m at r
  exact (chainMasked_rd (κ := κ) m (fun w hw => (chain_rd (x := fun t last w =>
      υ t (mulAt p k s pub.deals st j (if last then 3 else 2) hh ts w)) fun b => hυ _ (by show w.length ≤ 58; omega)).1)
    (Rd.comp₂ (fun (a b : V L) n => (weightOf a (n / (s.f + 1)) * omegaOf s.f b (n % (s.f + 1))) •
      (tripleAt (listOf (untabled p u z) s (.first ys) pub.vals st) n).1)
      (hυ (mulAt p k s pub.deals st j 0 hh [] []) (Nat.zero_le _)) (hυ (mulAt p k s pub.deals st j 1 hh ts []) (Nat.zero_le _)))
    _ _ x).mono (by nlinarith)
include hυ hs in
theorem mulForms_rd (ys pub st j pf e) :
    Rd (60 * κ) fun t => (base p k u z (τ t) (υ t) (π t) (strm t)).mulForms s ys pub st j pf e := by
  have r := rounds_mul p k hs ys st
  simp only [base_mulForms]
  generalize (boxOf p k 0 0).rounds s ys st 2 = m at r
  refine Rd.ite (fun hm => ?_) fun _ => .const _
  have hl : pf.masked.length ≤ 58 := by omega
  have hc (v : List (V L)) (hv : v.length ≤ 58) := chain_rd (κ := κ) (v := v) (x := fun t last v =>
    υ t (mulAt p k s pub.deals st j (if last then 3 else 2) pf.hashes pf.ts v)) fun b => hυ _ hv
  exact (chainForm_rd (half (untabled p u z)) m hl (fun v hv => (hc v hv).1) (hc _ hl).2
    (Rd.comp₂ (fun (a b : V L) => (fun n => (weightOf a (n / (s.f + 1)) * omegaOf s.f b (n % (s.f + 1))) •
        (tripleAt (listOf (untabled p u z) s (.first ys) pub.vals st) n).1,
      sumAt (untabled p u z) s ys st j pf.ts (weightOf a) (omegaOf s.f b) (listOf (untabled p u z) s (.first ys) pub.vals st)))
      (hυ (mulAt p k s pub.deals st j 0 pf.hashes [] []) (Nat.zero_le _))
      (hυ (mulAt p k s pub.deals st j 1 pf.hashes pf.ts []) (Nat.zero_le _))) _ _ e).mono (by nlinarith)
omit hs
include hτ hυ in
theorem base_rds (hπ : Flat π) (hst : ∀ s b i l key v, Rd 1 fun t => strm t s b i l key v) :
    Rds (Ranged p) (untabled p u z) (60 * κ) (60 * κ) fun t => base p k u z (τ t) (υ t) (π t) (strm t) where
  strm s b i l key v := (hst s b i l key v).comp (p.draw · v)
  pad q s j r n := Rd.comp₂ (fun a b => (p.draw a (.point (.share n)), p.draw b (.point (.opn n))))
    (hπ (q, s, j, r, n, false)) (hπ (q, s, j, r, n, true))
  colW s i prev N ro := ((hτ (.deal s i 0 ⟨prev, N, ro, [], []⟩) (Nat.zero_le _)).comp fun a =>
    colWeight (fun b => diag (nth a (28 + b))) (1 + (z.rows s prev + masks s prev + s.f) / (s.f + 1))).mono (by omega)
  coefW s i prev N ro := ((hτ (.deal s i 3 ⟨prev, N, ro, [], []⟩) (Nat.zero_le _)).comp fun a =>
    bitProd 28 fun b => diag (nth a b)).mono (by omega)
  digestW dg := ((hτ (.kings dg) (Nat.zero_le _)).comp fun a => bitProd 28 fun b => diag (nth a b)).mono (by omega)
  weight s ds st j hh := ((hυ (mulAt p k s ds st j 0 hh [] []) (Nat.zero_le _)).comp weightOf).mono (by omega)
  masked s i prev N ro x _ := masked_rd p k u z hτ s i prev N ro x
  forms s i prev N ro ms e _ _ := by rw [ite_self]; exact forms_rd p k u z hτ s i prev N ro ms e
  chkMasked _ η pub st j dg v x hs := chkMasked_rd p k u z hτ hs η pub st j dg v x
  chkForms _ η pub st j pf e hs := chkForms_rd p k u z hτ hs η pub st j pf e
  mulMasked _ ys pub st j hh ts x hs := mulMasked_rd p k u z hυ hs ys pub st j hh ts x
  mulForms _ ys pub st j pf e hs := mulForms_rd p k u z hυ hs ys pub st j pf e
  maskedDealt _ s i prev N ro x y e := base_maskedDealt p k u z _ _ _ _ s i prev N ro x y fun v hv => e v (List.mem_cons_of_mem _ hv)
  formsDealt _ s i prev N ro ms n x y e :=
    base_formsDealt p k u z _ _ _ _ s i prev N ro ms n x y fun v hv => e v (List.mem_cons_of_mem _ hv)
end Gyre.Async.Quantum.Lazy

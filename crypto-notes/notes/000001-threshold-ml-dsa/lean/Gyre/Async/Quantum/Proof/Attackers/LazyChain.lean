import Gyre.Async.Quantum.Proof.Lemmas.Reads
import Gyre.Async.Statement.Sumcheck.Boxes
open Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async Gyre.Async.Whole Classical
variable {ι : Type} {X : ι → Type} {K A W : Type} [CommRing K] [CommRing A] [Algebra K A]
  {rnd zeta : ((i : ι) → X i) → List A → A} {κ a b c B : ℕ}

theorem hMasked_pair {m : ℕ} (hr : ∀ v, v.length ≤ B → Rd κ fun t => rnd t v) (tm : (Fin m → A) → ℕ → A) (mask : ℕ → A) :
    ∀ n ≤ B, Rd (n * κ) fun t => (Chain.hMasked (rnd t) tm mask n,
      fun k => if k < n then rnd t ((Chain.hMasked (rnd t) tm mask n).take k) else 0)
  | 0, _ => Rd.of_all fun _ _ => by simp [Chain.hMasked]
  | n + 1, hn => by
    have h1 := Rd.app (fun t (y : List A × (ℕ → A)) => (y, rnd t y.1)) (hMasked_pair hr tm mask n (by omega)) fun t₀ =>
      (hr _ (by rw [Chain.hMasked_length]; omega)).comp fun r => (_, r)
    rw [Nat.succ_mul]
    refine h1.factor fun t t' e => ?_
    obtain ⟨e12, e3⟩ := Prod.mk.inj e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e12
    have len := Chain.hMasked_length (rnd t') tm mask n
    have key (k : ℕ) : rnd t ((Chain.hMasked (rnd t') tm mask n).take k) = rnd t' ((Chain.hMasked (rnd t') tm mask n).take k) := by
      by_cases hk : k < n
      · have := congrFun e2 k
        simpa only [if_pos hk, e1] using this
      · rw [List.take_of_length_le (by omega)]
        simpa only [e1] using e3
    have e4 : Chain.hMasked (rnd t) tm mask (n + 1) = Chain.hMasked (rnd t') tm mask (n + 1) := by
      simp only [Chain.hMasked, e1, key]
    refine Prod.ext e4 (funext fun k => ?_)
    dsimp only
    split_ifs with hk
    · rw [e4, Chain.hMasked, List.take_append_of_le_length (by omega)]
      exact key k
    · rfl
theorem chainMasked_rd (m : ℕ) (hr : ∀ v, v.length ≤ 2 * m + 2 → Rd κ fun t => rnd t v)
    {xw : ((i : ι) → X i) → ℕ → AForm K A W} (hx : Rd a xw) (yw : ℕ → AForm K A W) (mk : ℕ → W) (x : W → A) :
    Rd (a + (2 * m + 2) * κ) fun t => chainMasked m (rnd t) (xw t) yw mk x :=
  Rd.app (fun t y => chainMasked m (rnd t) y yw mk x) hx fun _ =>
    (hMasked_pair hr _ _ (2 * m + 2) le_rfl).comp Prod.fst
theorem chainForm_rd (h : A) (m : ℕ) {v : List A} (hv : v.length ≤ B) (hr : ∀ v, v.length ≤ B → Rd κ fun t => rnd t v)
    (hz : Rd κ fun t => zeta t v) {y : ((i : ι) → X i) → (ℕ → AForm K A W) × AForm K A W} (hy : Rd a y)
    (yw : ℕ → AForm K A W) (mk : ℕ → W) (e : ℕ) :
    Rd (a + (m + 1) * κ) fun t => chainForm h m (rnd t) (zeta t) (y t).1 yw (y t).2 mk v e := by
  have hc : Rd (m * κ) fun t => (Chain.chal (rnd t) v : Fin m → A) :=
    Rd.pi fun _ => hr _ ((List.length_take_le' _ _).trans hv)
  rw [Nat.succ_mul]
  refine (hy.pair (hc.pair hz)).factor fun t t' e' => ?_
  obtain ⟨e1, e2⟩ := Prod.mk.inj e'
  obtain ⟨e2, e3⟩ := Prod.mk.inj e2
  simp only [chainForm, e1, e2, e3]

theorem hMasked_congr {m : ℕ} (r : List A → A) (tm : (Fin m → A) → ℕ → A) {a b : ℕ → A} :
    ∀ n, (∀ j < n, a j = b j) → Chain.hMasked r tm a n = Chain.hMasked r tm b n
  | 0, _ => rfl
  | n + 1, h => by simp only [Chain.hMasked, hMasked_congr r tm n fun j hj => h j (by omega), h n (by omega)]
theorem chainMasked_congr (m : ℕ) (r : List A → A) (xw yw : ℕ → AForm K A W) (mk : ℕ → W) {x y : W → A}
    (hx : ∀ t, evL x (xw t) = evL y (xw t)) (hy : ∀ t, evL x (yw t) = evL y (yw t))
    (hm : ∀ n < 2 * m + 4, x (mk n) = y (mk n)) : chainMasked m r xw yw mk x = chainMasked m r xw yw mk y := by
  simp only [chainMasked, hx, hy, hm (2 * m + 2) (by omega), hm (2 * m + 3) (by omega)]
  exact hMasked_congr _ _ _ fun j hj => hm j (by omega)
variable {P : Type} [DecidableEq A] [DecidableEq P]
theorem dealMasked_congr (cl : DealClaims K A P) {s : Sid P A} {i : ℕ} {prev : List Shape} {N : List ℕ}
    {ro : List (List (Leaf P A))} (B : BoxP A P) {x y : Val → A}
    (hc : ∀ z ∈ cl s i prev, linL x z.1 = linL y z.1 ∧ linL x z.2.1 = linL y z.2.1 ∧ linL x z.2.2 = linL y z.2.2)
    (hm : s.proves prev = true → ∀ n < 2 * B.dealRounds s prev + 4, x (.mask n) = y (.mask n)) :
    dealMasked B cl s i prev N ro x = dealMasked B cl s i prev N ro y := by
  have ht u : linL x (tripleAt (cl s i prev) u).1 = linL y (tripleAt (cl s i prev) u).1 ∧
      linL x (tripleAt (cl s i prev) u).2.1 = linL y (tripleAt (cl s i prev) u).2.1 := by
    rw [tripleAt, List.getD_eq_getElem?_getD]
    cases hz : (cl s i prev)[u]? with
    | none => simp
    | some z => exact ⟨(hc z (List.mem_of_getElem? hz)).1, (hc z (List.mem_of_getElem? hz)).2.1⟩
  unfold dealMasked
  split
  case isFalse => rfl
  refine chainMasked_congr _ _ _ _ Val.mask (fun u => ?_) (fun u => ?_) (hm ‹_›)
  · rw [map_smul, map_smul, evL_apply, evL_apply, ← linL_apply, ← linL_apply, (ht u).1]
  · rw [evL_apply, evL_apply, ← linL_apply, ← linL_apply, (ht u).2]
theorem interp_rd {V : Type} [AddCommGroup V] [Module K V] (I : Nodes K) {js : List ℕ} {g : ((i : ι) → X i) → ℕ → V} {n k : ℕ}
    (h : ∀ j ∈ js, Rd n fun t => g t j) (l : js.length ≤ k) (x : ℕ) : Rd (k * n) fun t => I.interp js (g t) x :=
  Rd.list h l fun _ _ e => by rw [interp_congr I e]
end Gyre.Async.Quantum.Lazy

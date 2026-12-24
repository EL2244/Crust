import Gyre.Async.Proof.Signing.CoverLoc
import Gyre.Async.Statement.Game.Calls
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Cover
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical Filter Gyre.Async.Whole
variable {T : Type} {l : Filter T} {t₀ : T}

section Chain
variable {K A ι : Type} [CommRing K] [CommRing A] [Algebra K A] {rnd zeta : T → List A → A}
  {xw yw : T → ℕ → AForm K A ι} {S0 : T → AForm K A ι}
theorem chainForm_loc (h : A) (m : ℕ) (hr : ∀ v, Loc l t₀ fun t => rnd t v) (hz : ∀ v, Loc l t₀ fun t => zeta t v)
    (hx : Loc l t₀ xw) (hy : Loc l t₀ yw) (hS : Loc l t₀ S0) (mk : ℕ → ι) (v : List A) (e : ℕ) :
    Loc l t₀ fun t => chainForm h m (rnd t) (zeta t) (xw t) (yw t) (S0 t) mk v e := by
  have hc : Loc l t₀ fun t => (Chain.chal (rnd t) v : Fin m → A) := Loc.pi fun _ => hr _
  filter_upwards [hc.ev, (hz v).ev, hx.ev, hy.ev, hS.ev] with t e1 e2 e3 e4 e5
  simp only [chainForm, e1, e2, e3, e4, e5]
theorem hMasked_loc {m : ℕ} (hr : ∀ v, Loc l t₀ fun t => rnd t v) (tm : (Fin m → A) → ℕ → A) (mask : ℕ → A) :
    ∀ n, Loc l t₀ fun t => Chain.hMasked (rnd t) tm mask n
  | 0 => .const _
  | n + 1 => Loc.app (fun t (v : List A) => v ++ [tm (fun b => rnd t (v.take (2 * b.1 + 2))) n - mask n])
      (hMasked_loc hr tm mask n) ((Loc.pi fun _ : Fin m => hr _).comp fun r => Chain.hMasked (rnd t₀) tm mask n ++ [tm r n - mask n])
theorem chainMasked_loc (m : ℕ) (hr : ∀ v, Loc l t₀ fun t => rnd t v) (hx : Loc l t₀ xw) (hy : Loc l t₀ yw)
    (mk : ℕ → ι) (x : ι → A) : Loc l t₀ fun t => chainMasked m (rnd t) (xw t) (yw t) mk x :=
  Loc.app (fun t a => chainMasked m (rnd t) a (yw t) mk x) hx
    (Loc.app (fun t b => chainMasked m (rnd t) (xw t₀) b mk x) hy (hMasked_loc hr _ _ _))
theorem hMasked_congr {m : ℕ} (r : List A → A) (tm : (Fin m → A) → ℕ → A) {a b : ℕ → A} :
    ∀ n, (∀ j < n, a j = b j) → Chain.hMasked r tm a n = Chain.hMasked r tm b n
  | 0, _ => rfl
  | n + 1, h => by simp only [Chain.hMasked, hMasked_congr r tm n fun j hj => h j (by omega), h n (by omega)]
theorem chainMasked_congr (m : ℕ) (r : List A → A) (xw yw : ℕ → AForm K A ι) (mk : ℕ → ι) {x y : ι → A}
    (hx : ∀ t, evL x (xw t) = evL y (xw t)) (hy : ∀ t, evL x (yw t) = evL y (yw t))
    (hm : ∀ n < 2 * m + 4, x (mk n) = y (mk n)) : chainMasked m r xw yw mk x = chainMasked m r xw yw mk y := by
  simp only [chainMasked, hx, hy, hm (2 * m + 2) (by omega), hm (2 * m + 3) (by omega)]
  exact hMasked_congr _ _ _ fun j hj => hm j (by omega)
end Chain

section Box
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {B : T → BoxP A P}
  (cl : DealClaims K A P) {s : Sid P A} {i : ℕ} {prev : List Shape} {N : List ℕ} {ro : List (List (Leaf P A))} {m : ℕ}
theorem dealMasked_loc (hm : ∀ t, (B t).dealRounds s prev = m) (hw : Loc l t₀ fun t => dealW (B t) s i prev N ro)
    (hr : ∀ v, Loc l t₀ fun t => ((B t).dealCalls s i prev N ro).rnd v) (x : Val → A) :
    Loc l t₀ fun t => dealMasked (B t) cl s i prev N ro x := by
  simp only [dealMasked, hm]
  have h1 : Loc l t₀ fun t u => dealW (B t) s i prev N ro u • (tripleAt (cl s i prev) u).1 :=
    hw.comp fun (w : ℕ → A) u => w u • (tripleAt (cl s i prev) u).1
  split
  · exact chainMasked_loc (yw := fun _ u => (tripleAt (cl s i prev) u).2.1) m hr h1 (.const _) Val.mask x
  · exact .const _
theorem dealForms_loc (c : Ctx K A P) (hm : ∀ t, (B t).dealRounds s prev = m)
    (hw : Loc l t₀ fun t => dealW (B t) s i prev N ro) (hr : ∀ v, Loc l t₀ fun t => ((B t).dealCalls s i prev N ro).rnd v)
    (hz : ∀ v, Loc l t₀ fun t => ((B t).dealCalls s i prev N ro).zeta v) (ms e) :
    Loc l t₀ fun t => dealForms c (B t) cl s i prev N ro ms e := by
  simp only [dealForms, hm]
  have h1 : Loc l t₀ fun t u => dealW (B t) s i prev N ro u • (tripleAt (cl s i prev) u).1 :=
    hw.comp fun (w : ℕ → A) u => w u • (tripleAt (cl s i prev) u).1
  have h2 : Loc l t₀ fun t => thirdSum (dealW (B t) s i prev N ro) (cl s i prev) := hw.comp fun w => thirdSum w (cl s i prev)
  by_cases hp : s.proves prev = true
  · simp only [if_pos hp]
    exact chainForm_loc (yw := fun _ u => (tripleAt (cl s i prev) u).2.1) (half c) m hr hz h1 (.const _) h2 Val.mask ms e
  · simp only [if_neg hp]
    exact .const _
theorem chkMasked_loc {c : T → Ctx K A P} {η pub st j dg u mk} (hm : ∀ t, (B t).rounds s [η] st 1 = m)
    (hk : ∀ t, (B t).mask s [η] st 1 j = mk) (hr : ∀ v, Loc l t₀ fun t => ((B t).chkCalls s η pub st j (some dg) [u]).rnd v)
    (hw : Loc l t₀ fun t => digestWeights (c t) (some dg)) (hl : Loc l t₀ fun t => listOf (c t) s η pub.vals st) (x) :
    Loc l t₀ fun t => chkMaskedP (c t) (B t) s η pub st j dg u x := by
  simp only [chkMaskedP, hm, hk]
  exact chainMasked_loc m hr (Loc.comp₂ (fun (w : ℕ → A) (L : List (Triple K A Wire)) u => w u • (tripleAt L u).1) hw hl)
    (hl.comp fun L u => (tripleAt L u).2.1) mk x
theorem dealMasked_congr (B : BoxP A P) {x y : Val → A}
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
end Box

variable {L : Type} [Field L] [Algebra Fq L] {c : Ctx Fq (V L) ℕ}

abbrev claimsOf (c : Ctx Fq (V L) ℕ) := Luck.Deal.coordClaims c (Luck.Deal.inAll Fq L)

theorem chain_loc {x : T → Bool → List (V L) → V L} (h : ∀ b v, Loc l t₀ fun t => x t b v) (v) :
    (Loc l t₀ fun t => (chain (x t)).rnd v) ∧ Loc l t₀ fun t => (chain (x t)).zeta v :=
  ⟨by filter_upwards [(h false v).ev] with t e; simp only [chain, e],
    by filter_upwards [(h true v).ev] with t e; simp only [chain, e]⟩
theorem claims_dealt' {s i prev} {x y : Val → V L} (h : ∀ v ∈ c.layout s prev, x v = y v) : ∀ z ∈ claimsOf c s i prev,
    linL x z.1 = linL y z.1 ∧ linL x z.2.1 = linL y z.2.1 ∧ linL x z.2.2 = linL y z.2.2 := fun z hz => by
  rcases Luck.Deal.of_coordClaims hz with e | ⟨q, p', e, rfl⟩
  · exact claims_dealt c h z e
  · obtain ⟨e1, e2, e3⟩ := claims_dealt c h p' e
    simp only [Luck.Deal.onCoord, Luck.Deal.linL_coordF, e1, e2, e3, and_self]

end Gyre.Async.Base.Cover

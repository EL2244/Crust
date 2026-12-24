import Rime.Counted.Proof.Upper.Host
import Rime.Counted.Proof.Upper.LateLast
import Rime.Counted.Proof.Upper.ServeBegin
import Rime.Counted.Proof.Upper.ServeName
import Rime.Counted.Proof.Upper.ServeRecover
import Rime.Counted.Proof.Upper.ServeRequest
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Upper
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Library.Programs (atop)
variable {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {δ : ℝ≥0∞} {α γ : Type}

def upRates : Rates :=
  { op := { a := 22070, op := 1 }, req := { a := 70, req := 1 }, call := { a := 230, call := 1 }, big := { a := 230, big := 1 }, bit₀ := 1, bit₁ := 1 }
def lowered (θ : Ghost x) (φ : Fees) : Port (Keygen.Op x.T) Keygen.Op.Reply := { opPort θ φ with fee := fun z => (opPort θ φ).fee z + 64 + 6 }
theorem under_lowered : Under (lowered θ φ) θ (upRates.at φ) where
  call z _ h := by cases z <;> exact h
  reply z _ _ h := by cases z <;> exact h
  ora z := by
    change oraFee θ φ z + 64 + 6 + _ + 160 ≤ _
    simp only [oraFee, Rates.at, upRates, Price.mk_at, Nat.add_mul, Nat.one_mul]; split_ifs <;> omega
  light z h h' := by
    have : (opPort θ φ).fee z = φ.op := by cases z <;> first | exact absurd rfl h | exact absurd rfl h' | rfl
    change (opPort θ φ).fee z + 64 + 6 + 22000 ≤ _
    simp only [this, Rates.at, upRates, Price.mk_at]; omega
  heavy z h := by
    have : (opPort θ φ).fee z = φ.req := by cases z <;> first | exact absurd h Bool.false_ne_true | rfl
    change (opPort θ φ).fee z + 64 + 6 ≤ _
    simp only [this, Rates.at, upRates, Price.mk_at]; omega
theorem sim_alone {P : α → γ → ℕ → Prop} {p : Mid x.T α} {M : _root_.Cost.Run γ} (h : Sim δ (lowered θ φ) P p M) :
    Sim δ (atop E (opPort θ φ)) P (alone p) M := by
  induction h with
  | ret h => exact .ret h
  | @ask P z u k k' hc _ ih => exact Sim.ask (J := atop E (opPort θ φ)) (x := Sum.inl z) hc ih
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih

attribute [local irreducible] Price.at
def hostP (x : Caps) : Price := Price.add { a := 130 } ((nameP x).top ((beginP x).top ((serveStepP x).top ((restoreP x).top ((requestP x).top (awayP x))))))
def movePrice (x : Caps) : Price := (hostP x).through upRates
def endPrice (x : Caps) : Price := ((firstP x).top (lastP x)).through upRates
abbrev hostCodes (x : Caps) (r : ℕ) : List Code := [.num 0, (serveName_made x).code, (serveStart_made x r).code, (serveStep_made x).code,
  (serveRecover_made x).code, (serveRequest_made x).code, (serveAway_made x).code]
theorem ex_host [L : Lends E x φ] {J} [Under J θ φ] {r j : ℕ} (hr : r < x.W.qG) (hj : j < 2 ^ 290) (z : Rime.Call x.T) {v s t}
    (hc : (callPort θ φ).call z (.inl v)) (hs : state θ φ j s t) : _root_.Cost.Ex E δ J (pair v t) (serve (G := x.G) (T := x.T) x.U x.dl r z s)
      (both ((callPort θ φ).reply z) (state θ φ (j + 1))) (pick (.comp .fst .fst) (hostCodes x r) 0) ((hostP x).at φ) := by
  have a₁ := Price.le_top (φ := φ) (requestP x) (awayP x)
  have a₂ := Price.le_top (φ := φ) (restoreP x) ((requestP x).top (awayP x))
  have a₃ := Price.le_top (φ := φ) (serveStepP x) ((restoreP x).top ((requestP x).top (awayP x)))
  have a₄ := Price.le_top (φ := φ) (beginP x) ((serveStepP x).top ((restoreP x).top ((requestP x).top (awayP x))))
  have a₅ := Price.le_top (φ := φ) (nameP x) ((beginP x).top ((serveStepP x).top ((restoreP x).top ((requestP x).top (awayP x)))))
  have go {k c n} {q : Mid x.T (z.Reply × Keygen.Up x.T)} {T} (e : v.fst = num k) (hk : k < 7) (g : (hostCodes x r)[k]? = some c)
      (h : _root_.Cost.Ex E δ J (pair v t) q T c n) (hn : n + 130 ≤ (hostP x).at φ) : _root_.Cost.Ex E δ J (pair v t) q T (pick (.comp .fst .fst) (hostCodes x r) 0) ((hostP x).at φ) :=
    (Ex.pick (m := 3) (e ▸ rfl) g h).mono (fun _ _ => id) (by
      have := Nat.size_le.2 (show k < 2 ^ 3 by omega); have : (k + 1) * (3 + 3 * k.size + 6) ≤ 7 * 18 := Nat.mul_le_mul (by omega) (by omega); omega)
  have u := held_call hc
  simp only [hostP, Price.add_at, Price.mk_at] at go ⊢
  cases z with
  | ora z => exact u.elim
  | name p => exact go (k := 1) (by obtain ⟨_, e, -⟩ := u; rw [e]; rfl) (by decide) rfl ((serveName_made x).spec E φ θ δ J r j p v s t hc hs hj) (by omega)
  | start i => exact go (k := 2) (by rw [show v = _ from u]; rfl) (by decide) rfl ((serveStart_made x r).spec hr E φ θ δ J j i v s t hc hs hj) (by omega)
  | step m y => exact go (k := 3) (by rw [u.1]; rfl) (by decide) rfl ((serveStep_made x).spec E φ θ δ J j r m y s v t hc hs hj) (by omega)
  | recover i y => exact go (k := 4) (by rw [u.1]; rfl) (by decide) rfl ((serveRecover_made x).spec E φ θ δ J r j i y v s t hc hs hj) (by omega)
  | request n l y => exact go (k := 5) (by rw [u.1.1]; rfl) (by decide) rfl ((serveRequest_made x).spec E φ θ δ J r j n l y v s t hc hs hj) (by omega)
  | away i y =>
    refine go (k := 6) ?_ (by decide) rfl ((serveAway_made x).spec E φ θ δ J r j i y v s t hc hs hj) (by omega)
    cases y <;> first | exact u.elim | (rw [show v = _ from u]; rfl)
theorem upper_cert (x : Caps) : UpperCert x 1700000 (movePrice x) (endPrice x) := fun r hr => by
  refine ⟨⟨(first_made x).code, .id, pick (.comp .fst .fst) (hostCodes x r) 0, (last_made x).code⟩, ?_, fun E φ L δ _ N u hN => ?_⟩
  · have a := Sized.out (c := (first_made x).code); have b := Sized.out (c := (last_made x).code)
    have d := Sized.out (c := pick (.comp .fst .fst) (hostCodes x r) 0)
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a (le_refl 1)) d) b).trans (by decide +kernel)
  have L' := L.rates upRates
  have ends := Price.le_top (φ := upRates.at φ) (firstP x) (lastP x)
  refine ⟨fun θ j _ => state θ (upRates.at φ) j, fun θ => ⟨fun _ _ h => h.elim, fun j _ z v s t k ho hc _ => ?_, fun j hj z v s t k ho hc hs => ?_,
    fun j hj a w s t k ha hs => ?_⟩, fun θ w => ?_⟩
  · cases z <;> first | exact (held_call hc).elim | exact absurd ho Bool.false_ne_true
  · have := under_lowered (θ := θ) (φ := φ)
    refine sim_alone ((ex_host (L := L') (J := lowered θ φ) hr (hj.trans hN) z (by cases z <;> exact hc) hs).out.mono fun y o g h => ⟨?_, 0, h.1.2, ?_⟩)
    · cases z <;> exact h.1.1
    · have := h.2; change _ ≤ (movePrice x).at φ + k; rw [movePrice, Price.through_at]; omega
  · have := under_lowered (θ := θ) (φ := φ)
    refine sim_alone (((last_made x).spec E (upRates.at φ) θ δ (lowered θ φ) j a s w t ha hs).out.mono fun y o g h => ⟨h.1, ?_⟩)
    have := h.2; rw [endPrice, Price.through_at]; omega
  · have := under_lowered (θ := θ) (φ := φ)
    refine sim_alone (((first_made x).spec E (upRates.at φ) θ δ (lowered θ φ) w).out.mono fun y o g h => ⟨h.1.1, h.1.2, ?_⟩)
    have := h.2; rw [endPrice, Price.through_at]; omega
end Rime.Counted.Upper

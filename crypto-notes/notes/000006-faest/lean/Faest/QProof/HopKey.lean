import Faest.QProof.HopKeyAbs
import Faest.QProof.Games
/-! Removing the key: isolation and the lossy-key step. -/
namespace Faest
open Prog Ctx
variable {m d : Nat}

theorem hk_unif (n : Nat) (k : Fin (n + 1) → QProg (RO m) m d Bool) :
    probQROM (.unif n k) = avg fun i => probQROM (k i) := expect_unif _ _ _

theorem hk_bits (n : Nat) (k : BitVec n → QProg (RO m) m d Bool) :
    probQROM ((QProg.ofProg (bits n)).bind k) = avg fun a => probQROM (k a) := by
  rw [← expect_bits, bits, bits, expect_unif]; exact hk_unif _ _

theorem hk_unif' {α : Type} (n : Nat) (f : Fin (n + 1) → Prog (RO m) α) (k : α → QProg (RO m) m d Bool) :
    probQROM ((QProg.ofProg (.unif n f)).bind k) = avg fun i => probQROM ((QProg.ofProg (f i)).bind k) :=
  hk_unif _ _

theorem hk_bits' {α : Type} (n : Nat) (f : BitVec n → Prog (RO m) α) (k : α → QProg (RO m) m d Bool) :
    probQROM ((QProg.ofProg ((bits n).bind f)).bind k) = avg fun a => probQROM ((QProg.ofProg (f a)).bind k) := by
  rw [← expect_bits, bits, bits, expect_unif]; exact hk_unif _ _

theorem hk_pure {α : Type} (a : α) (k : α → QProg (RO m) m d Bool) :
    (QProg.ofProg (.pure a : Prog (RO m) α)).bind k = k a := rfl

theorem hk_keyGen {C : Ctx} (k : C.Key × PK C.P → QProg C.O C.P.M d Bool) :
    probQROM ((QProg.ofProg C.keyGen).bind k) =
      (C.keyGen (S := Sig.empty)).expect fun kp => probQROM (k kp) := by
  simp only [Ctx.keyGen, expect_unif, expect_bind, expect_bits, expect_pure, hk_unif', hk_bits', hk_pure]

theorem hk_qnorm (ψ : QState d) : 0 ≤ qnorm ψ := by
  rw [qnorm, sumFin_eq]
  refine lsum_nonneg fun w _ => ?_
  rcases Rat.le_total (a := 0) (b := ψ w) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -ψ w) (b := -ψ w) (by grind) (by grind); grind

theorem hk_weight (p : QProg (RO m) m d Bool) : ∀ ψ, All (0 ≤ ·) (p.weight ψ) := by
  induction p with
  | pure b => intro ψ; show 0 ≤ (if b then qnorm ψ else 0); split; exact hk_qnorm ψ; exact Rat.le_refl
  | unif n k ih => exact fun ψ i => ih i ψ
  | query q k ih => exact fun ψ r => ih r ψ
  | gate U h k ih => exact fun ψ => ih _
  | measure b k ih =>
    exact fun ψ => (ih true _).bind fun r1 h1 => (ih false _).bind fun r0 h0 => Rat.add_nonneg h1 h0
  | qquery x put h k ih => exact fun ψ => (all_of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun _ _ => ih _

theorem hk_nonneg (p : QProg (RO m) m d Bool) : 0 ≤ probQROM p := by
  have h := All.simulate (S := RO m) (hk_weight p (qinit d)) (lazyRO (m := m)) []
  have := expect_mono_on h (f := fun _ => 0) (g := (·.1)) fun _ h => h
  rwa [expect_const] at this

variable {C : Ctx} {α : Type}

theorem hk_override_false (st : QSt C) (q : Query) :
    C.override (fun _ => false) st q = st.prog.lookup q := by
  have : ∀ (l : List (QRec C)) (f : QRec C → Option C.Ans), (∀ r, f r = none) → l.findSome? f = none :=
    fun l f h => List.findSome?_eq_none_iff.2 fun r _ => h r
  simp only [override]
  rw [this _ _ (fun r => by simp)]
  simp

theorem hk_cap_false : C.overrideCap (fun _ => false) = C.override fun _ => false := by
  funext st q
  rw [overrideCap, hk_override_false, hk_override_false]

theorem hop_key (hC : C.OK) {F : C.QFam d α} {fin : C.Final α} {η ε : Rat} (h0 : 0 ≤ η) (hη : (1 + η) * C.qRho < 1)
    (hε : avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) *
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (fin ⟨x, y⟩))) ≤ ε) :
    (C.keyGen (S := Sig.empty)).expect
        (fun kp => probQROM (C.qSimGame (C.overrideCap (· == kp.1)) kp.2 (F (· == kp.1) kp.2) (fin kp.2))) ≤
      16 * (C.P.lam + 1) / 3 * ((1 + η) * ε + C.advQPrg η (C.qPrgAdv F fin)) / (1 - (1 + η) * C.qRho) := by
  haveI := hC.field
  refine key_abs (by have := hC.params.lam_ge; omega)
    (fun pk sel => probQROM (C.qSimGame (C.overrideCap sel) pk (F sel pk) (fin pk)))
    (fun _ _ => hk_nonneg _) h0 hη (by simpa only [hk_cap_false] using hε)
    (fun pk => probQROM (C.qPrgAdv F fin pk)) (fun pk => ?_) ?_
  · refine (hk_unif _ _).trans (avg_congr fun s => ?_)
    refine (hk_bits _ _).trans (avg_congr fun a => ?_)
    exact hk_bits _ _
  · unfold advQPrg
    rw [hk_keyGen, hk_bits]
    simp only [hk_bits]
    grind

end Faest

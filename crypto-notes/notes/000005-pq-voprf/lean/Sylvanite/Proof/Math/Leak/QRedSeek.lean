import Sylvanite.Proof.Math.Leak.QRedSearch
import Sylvanite.Proof.Math.Leak.QRedCost
import Sylvanite.Proof.Math.Quantum.SeekClaims
/-! The search claims with leakage and reductions on two lists. -/
open ENNReal
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace Sylvanite.Final.QPrfL
open Model Scheme Bridge Suite Suite.QPrf QPrf Seeding Sylvanite.Cost Leak Setting
open Quantum hiding hon
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {kept : Kept C N} {M : Reg Bytes} {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] {α : Type}

theorem KeyHyp.calls (hy : KeyHyp L T kept) (u) : (makerL L T kept).Calls u (2 ^ 43 * (u + 1)) := by
  obtain ⟨z, hz, a, b, -⟩ := hy.step
  exact fun k => ⟨_, _, b k, iter_cost a u, by nlinarith⟩

variable (κ : T.PrfKit) (ρ E Y c pub)

variable (L kept) in
/-- What the claims need of a suite. -/
structure ReadyL (K b : ℕ) : Prop where
  outer : OuterL L T b
  simKey : T.SimKeyL L b
  keys : KeyHyp L T kept
  calm : ∃ cc cv, PrfHyp T κ.Xk κ.Y κ.rs K cc cv ∧
    (∀ u, (κ.X u).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv)) ∧ CalmL κ cc cv
  key : (T.thin ρ E Y c pub).KeyHyp K
  sizes : ∃ sz cr, SizesR E ρ sz 65 cr cr ∧ (∀ q, sz q ≤ 2 ^ 32) ∧ cr ≤ 2 ^ 31
  plain : ∀ q, (ρ q).Cost (fun b => if Used b then 0 else 1) 0

variable {ρ E Y c pub} [Nonempty (Fin (C.suite N).P.m)] {K b b' : ℕ}
  (h : ReadyL L kept κ ρ E Y c pub K b) (κ₁ : (carve T.β E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂) (good)
include h

omit κ₁ κ₂ in
theorem ReadyL.counts {u qH qU qE qF qV qS qN U} {D : ℕ → (T.qmodel M).Adv Srv (Srv.Ans Shown) α}
    (hD : ∀ i, SrvBound (D i) qH (u + 1) qU qE qF qV qS qN)
    (w : qH + 2 ^ 43 * (u + 1) + 2 ^ 11 * qE + 2 ^ 4 * (qF + qV) + 2 ^ 39 * qS + 2 ^ 5 * qN ≤ U) (d W k) :
    QPrf.Counts (seekG T d E ρ (makerL L T kept) (fun i : Fin (u + 1) => restSL L T (D i)) W k) U (2 ^ 32 * U) qE
      (winN P qE (qF + qV + P.nMain * qS)) := by
  obtain ⟨_, cr, z, hs, hr⟩ := h.sizes
  have m := Nat.mul_le_mul_right qS h.outer.cores.main.2
  have r := Nat.mul_le_mul_right qE hr
  refine (seek_counts (h.keys.calls u) z hs (by norm_num) (fun i => h.outer.slimBoundS (hD i)) W _).mono
    (by omega) ?_ le_rfl le_rfl
  simp only [Nat.add_mul _ _ qE]
  generalize 2 ^ 43 * (u + 1) = y at *
  omega

theorem ReadyL.unforgeableAll (ops : ∀ u A n, AtServers A n → n.key = u + 1 → ∀ k {V o e s},
      QPrf.Counts (seekOmuT (M := M) L T kept (T.thin ρ E Y c pub) κ.π u A k) V o e s →
      QPrf.Counts (seekOmuT (M := M) L T kept (T.thin ρ E Y c pub) κ.π u A k) V n.ops e s) (hs : ∀ u D V, (∀ k, (seekG T (standIn κ.π) E ρ (makerL L T kept)
      (fun i : Fin (u + 1) => restSL L T (D i)) (· = true) k).Cost wQuery V) →
      (∃ A, D = fun i => (T.SL L).omu (focusS (u + 1) i (upA T.β.lower askStr A))) →
      SeeksL L kept κ ρ E Y c pub u D ((T.thin ρ E Y c pub).onLists κ₁ κ₂ V
        (seekG T (standIn κ.π) E ρ (makerL L T kept) (fun i : Fin (u + 1) => restSL L T (D i)) (· = true)))) :
    (T.thin ρ E Y c pub).UnforgeableAllH κ₁ κ₂ (((T.SL L).lower T.β.lower).play good (Qrom M))
      ((T.SL L).lower T.β.lower) ⟨K, b, b'⟩ (seekOmuT L T kept (T.thin ρ E Y c pub) κ.π) := by
  intro A n σ u V a hz hu w
  obtain ⟨_, _, hp, hX, hκ⟩ := h.calm
  have ct : ∀ k, QPrf.Counts (seekOmuT L T kept (T.thin ρ E Y c pub) κ.π u A k) V (2 ^ 32 * V) n.eval
      (n.symbols (C.suite N) + (n.eval * P.nMain + 1)) := fun k => by
    obtain ⟨qH, qK, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ := n
    obtain rfl : qK = u + 1 := hu
    simp only [Count.work] at w
    have m : qE * (T.SL L).nOut ≤ qE * 31 := Nat.mul_le_mul_left qE h.outer.cores.main.2
    refine (h.counts κ (fun i => omu_focusS_bound (S := T.SL L) (u := u + 1) (n := i)
      (qboundL (T := T) a)) (by dsimp only; omega) _ _ k).mono le_rfl le_rfl le_rfl (le_of_eq ?_)
    simp only [winN, Count.symbols]
    change _ = (P.nMain + P.nChk) * qE + (_ + P.nMain * _) + (qE * P.nMain + 1)
    change _ + (qF + (qV + (qE * P.nMain + 1)) + _) = _
    ring
  refine (fun fr => ⟨by
    rw [← Thin.Frugal.short κ₁ κ₂ fr a.hash le_rfl (by simp only [Count.work] at w; omega)]
    exact omuAll_thinL κ h.outer hp h.keys hX h.key hκ good a hz hu w
      (hs u _ V (fun k => (ct k).wQuery) ⟨A, rfl⟩), fr⟩) ⟨h.key.starts, fun k => ops u A n a hu k (ct k), fun p₀ v m hm k =>
    (seekS_strings (p₀ := p₀) (fun q => (h.plain q).odd v) (h.keys.calls u) (fun _ => owns_restSL
      ((Owns.upA (hm.mono_weight ?_)).focusS _ _).omu) _ k).mono_weight ?_⟩
  · rintro ((_ | _) | _) <;> exact le_rfl
  · rintro (((_ | _ | _) | _) | _) <;> exact le_rfl

theorem ReadyL.guessingOne (ops : ∀ g p u A n, Within A Pw.srvCalls Pw.cliCalls n → n.key = u + 1 →
      Calls A (Pw.wLoose g p) 0 → ∀ k {V o e s},
      QPrf.Counts (seekPwT (M := M) L T kept (T.thin ρ E Y c pub) κ.π g u A k) V o e s →
      QPrf.Counts (seekPwT (M := M) L T kept (T.thin ρ E Y c pub) κ.π g u A k) V n.ops e s) (hs : ∀ u D V, (∀ k, (seekG T (standIn κ.π) E ρ (makerL L T kept)
      (fun i : Fin (u + 1) => restSL L T (D i)) (· = true) k).Cost wQuery V) →
      (∃ g A, D = fun i => pwPlain (T.XL L) g (focus (u + 1) i (upA T.β.lower askStr A))) →
      SeeksL L kept κ ρ E Y c pub u D ((T.thin ρ E Y c pub).onLists κ₁ κ₂ V
        (seekG T (standIn κ.π) E ρ (makerL L T kept) (fun i : Fin (u + 1) => restSL L T (D i)) (· = true)))) :
    (T.thin ρ E Y c pub).GuessingOneH κ₁ κ₂ (((T.SL L).lower T.β.lower).play good (Qrom M))
      ⟨K, b, b'⟩ (seekPwT L T kept (T.thin ρ E Y c pub) κ.π) := by
  intro g p A n σ u V a hz hu ho hl w
  obtain ⟨_, _, hp, hX, hκ⟩ := h.calm
  have ct : ∀ k, QPrf.Counts (seekPwT L T kept (T.thin ρ E Y c pub) κ.π g u A k) V (2 ^ 32 * V) n.eval
      (n.symbols (C.suite N)) := fun k => by
    obtain ⟨qH, qK, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ := n
    obtain rfl : qK = u + 1 := hu
    simp only [Count.work] at w
    obtain ⟨cF, hF, hC⟩ := h.outer.cores.costs
    have n4 := Nat.mul_le_mul_right mF hF
    have e : ∀ i, pwPlain (T.XL L) g (focus (u + 1) i (upA T.β.lower askStr A : (T.qmodel M).Adv ..)) =
        pwPrf (T.XL L) g p (focus (u + 1) i (upA T.β.lower askStr A)) := fun _ =>
      pwPlain_eq (M := T.qmodel M) _ (calls_focus rfl
        (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (.upA hl))
    simp only [seekPwT, pwOn, e]
    exact h.counts κ (fun i => pwPrf_bound hC (focus_bound (u := u + 1) (n := i)
      (pwBoundL (T := T) a)) g p) (by dsimp only; omega) _ _ k
  refine (fun fr => ⟨by
    rw [← Thin.Frugal.short κ₁ κ₂ fr a.hash le_rfl (by simp only [Count.work] at w; omega)]
    exact guessOne_thinL κ h.outer hp h.keys hX h.key hκ h.simKey good a hz hu ho hl w
      (hs u _ V (fun k => (ct k).wQuery) ⟨g, A, rfl⟩), fr⟩) ⟨h.key.starts, fun k => ops g p u A n a hu hl k (ct k), fun p₀ v m hm k =>
    (seekS_strings (p₀ := p₀) (fun q => (h.plain q).odd v) (h.keys.calls u) (fun _ => owns_restSL
      (owns_pwPlainL ((Owns.upA (hm.mono_weight ?_)).focus _ _) g)) _ k).mono_weight ?_⟩
  · rintro ((_ | _) | _) <;> exact le_rfl
  · rintro (((_ | _ | _) | _) | _) <;> exact le_rfl

end Sylvanite.Final.QPrfL

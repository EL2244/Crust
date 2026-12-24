import Sylvanite.Spec.Math.Quantum.SeekClaims
import Sylvanite.Proof.Math.Quantum.ListShort
import Sylvanite.Spec.Final.QClaimsRed
import Sylvanite.Proof.Math.Quantum.PrfAtSearch
import Sylvanite.Proof.Math.Quantum.SeekCostInst
/-! The search claims with reductions on two lists. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf Seeding Sylvanite.Cost
open Quantum hiding hon
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {M : Reg Bytes}
  {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]

/-- A program on lists of at most `2 V + 1` entries. -/
noncomputable abbrev Thin.onLists (U : Thin C N) (κ₁ : (carve U.β U.E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂)
    (V : ℕ) (c : U.Body M) : Run C N := fun k L => Algo.den ((carve U.β U.E).algo (Carve.dom_dom _ M)
      κ₁ κ₂ (2 * V + 1) (2 * V + 1) (c k) L)

namespace Setting.PrfKit
variable (κ : T.PrfKit) (ρ E Y c pub)

/-- What the claims need of a suite. -/
structure Ready (K b : ℕ) : Prop where
  outer : T.Outer b
  tight : T.QTightCores b
  simKey : T.SimKey b
  calm : ∃ cc cv, PrfHyp T κ.Xk κ.Y κ.rs K cc cv ∧
    (∀ u, (κ.X u).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv)) ∧ κ.Calm cc cv
  key : (T.thin ρ E Y c pub).KeyHyp K
  sizes : ∃ sz cr, SizesR E ρ sz 65 cr cr ∧ (∀ q, sz q ≤ 2 ^ 32) ∧ cr ≤ 2 ^ 31
  plain : ∀ q, (ρ q).Cost (fun b => if Used b then 0 else 1) 0

variable {ρ E Y c pub} [Nonempty (Fin (C.suite N).P.m)] {K b b' : ℕ} (h : κ.Ready ρ E Y c pub K b)
  (κ₁ : (carve T.β E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂) {Leak : Type} (f : ℕ → Leak) (good)
include h

omit κ₁ κ₂ in
theorem Ready.prf : ∃ cc cv, PrfHyp T κ.Xk κ.Y κ.rs K cc cv ∧
    ∀ u, (κ.X u).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv) :=
  have ⟨_, _, a, b, _⟩ := h.calm; ⟨_, _, a, b⟩

omit κ₁ κ₂ in
theorem Ready.make : P.keyTries * (3 * T.cpk + 8) + 1 ≤ 2 ^ 43 := by
  obtain ⟨_, _, h, -⟩ := h.prf
  obtain ⟨_, _, -, -, -, hn, -⟩ := h.key
  exact (show P.keyTries = 256 from hn.tries) ▸ h.cpk

theorem Ready.unforgeableAll (ops : ∀ u A n, AtServers A n → n.key = u + 1 → ∀ k {V o e s},
      QPrf.Counts ((T.thin ρ E Y c pub).seekOmu (M := M) T κ.π f u A k) V o e s →
      QPrf.Counts ((T.thin ρ E Y c pub).seekOmu (M := M) T κ.π f u A k) V n.ops e s) (hs : ∀ u A V, (∀ k, ((T.thin ρ E Y c pub).seekOmu T κ.π f u A k).Cost
      wQuery V) → κ.Seeks ρ E Y c pub u (fun i => T.sch.omu (focusS (u + 1) i (upA T.β.lower askStr
        (seeing (Srv.relabel f) A)))) ((T.thin ρ E Y c pub).onLists κ₁ κ₂ V
        ((T.thin ρ E Y c pub).seekOmu T κ.π f u A))) :
    (T.thin ρ E Y c pub).UnforgeableAll κ₁ κ₂ (((T.sch.lower T.β.lower).mapLeak f).play good (Qrom M))
      ((T.sch.lower T.β.lower).mapLeak f) ⟨K, b, b'⟩ ((T.thin ρ E Y c pub).seekOmu T κ.π f) := by
  intro A n u V a hu w
  obtain ⟨_, _, hp, hX, hκ⟩ := h.calm
  obtain ⟨_, _, z, z₁, z₂⟩ := h.sizes
  have a' := a.seeing (Srv.relabel f)
  have ct := h.outer.omu_counts (d := standIn κ.π) z z₁ z₂ h.make a' hu w (· = true)
  refine (fun fr => ⟨by
    rw [← Thin.Frugal.short κ₁ κ₂ fr a.hash le_rfl (by simp only [Count.work] at w; omega)]
    exact (Scheme.omuAdv_mapLeak _ f A).trans_le (κ.omuAll_thin h.outer h.tight hp hX h.key hκ good a' hu w
      (hs u A V fun k => (ct k).wQuery)), fr⟩) ⟨h.key.starts, fun k => ops u A n a hu k (ct k), fun p₀ v m hm k =>
    (omu_strings (T := T) (d := standIn κ.π) (p₀ := p₀) (fun q => (h.plain q).odd v)
      (Owns.seeing (Srv.relabel f) (hm.mono_weight ?_)) u (· = true) k).mono_weight ?_⟩
  · rintro ((_ | _) | _) <;> exact le_rfl
  · rintro (((_ | _ | _) | _) | _) <;> exact le_rfl

theorem Ready.guessingOne (ops : ∀ g p u A n, Within A Pw.srvCalls Pw.cliCalls n → n.key = u + 1 →
      Calls A (Pw.wLoose g p) 0 → ∀ k {V o e s},
      QPrf.Counts ((T.thin ρ E Y c pub).seekPw (M := M) T κ.π f g u A k) V o e s →
      QPrf.Counts ((T.thin ρ E Y c pub).seekPw (M := M) T κ.π f g u A k) V n.ops e s) (hs : ∀ g u A V, (∀ k, ((T.thin ρ E Y c pub).seekPw T κ.π f g u A k).Cost
      wQuery V) → κ.Seeks ρ E Y c pub u (fun i => pwPlain T.sim g (focus (u + 1) i (upA T.β.lower askStr
        (seeing (Pw.relabel f) A)))) ((T.thin ρ E Y c pub).onLists κ₁ κ₂ V
        ((T.thin ρ E Y c pub).seekPw T κ.π f g u A))) :
    (T.thin ρ E Y c pub).GuessingOne κ₁ κ₂ (((T.sch.lower T.β.lower).mapLeak f).play good (Qrom M))
      ⟨K, b, b'⟩ ((T.thin ρ E Y c pub).seekPw T κ.π f) := by
  intro g p A n u V a hu ho hl w
  obtain ⟨_, _, hp, hX, hκ⟩ := h.calm
  obtain ⟨_, _, z, z₁, z₂⟩ := h.sizes
  have a' := a.seeing (Pw.relabel f)
  have ct := h.outer.pw_counts (d := standIn κ.π) z z₁ z₂ h.make a' hu (hl.seeing _) w (· = true)
  refine (fun fr => ⟨by
    rw [← Thin.Frugal.short κ₁ κ₂ fr a.hash le_rfl (by simp only [Count.work] at w; omega)]
    exact (Scheme.pwAdv_mapLeak _ f g p A).trans_le (κ.guessOne_thin h.outer h.tight hp hX h.key hκ
      h.simKey good a' hu (ho.imp_right fun ⟨i, h⟩ => ⟨i, h.seeing _⟩) (hl.seeing _) w
      (hs g u A V fun k => (ct k).wQuery)), fr⟩) ⟨h.key.starts, fun k => ops g p u A n a hu hl k (ct k), fun p₀ v m hm k =>
    (pw_strings (T := T) (d := standIn κ.π) (p₀ := p₀) (fun q => (h.plain q).odd v)
      (Owns.seeing (Pw.relabel f) (hm.mono_weight ?_)) g u (· = true) k).mono_weight ?_⟩
  · rintro ((_ | _) | _) <;> exact le_rfl
  · rintro (((_ | _ | _) | _) | _) <;> exact le_rfl

end Setting.PrfKit
end Sylvanite.Final

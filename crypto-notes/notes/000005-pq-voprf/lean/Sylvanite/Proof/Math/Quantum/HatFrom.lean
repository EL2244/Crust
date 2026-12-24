import Sylvanite.Proof.Math.Quantum.PrfOuterClosed
/-! The adversary against independent oracles, with its side table started at a given table. -/
open ENNReal
namespace Sylvanite.Final
open Quantum Bridge Model Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

namespace Setting
variable (T : Setting C N) {M : Reg Bytes} {α : Type}

/-- `hat` with its side table starting at `L`. -/
noncomputable def hatFrom {G RG} (L : Log _ T.β.SideR) (B : (T.qmodel M).Adv G RG α) :
    (qrom (TR C N) (T.regI M)).Adv G RG α := Prod.fst <$> Comp.sim (viaStep (Final.apart T.β)) B L

/-- The slim adversary after its keys. -/
noncomputable abbrev restFrom (L : Log _ T.β.SideR) (D : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) :=
  T.sch.slimRest T.lst T.sim (echo T.W T.Good) (T.hatFrom L D)

variable {T} {L : Log _ T.β.SideR} {G RG} {B : (T.qmodel M).Adv G RG α}

theorem hatFrom_hashes {n} (h : Model.Hashes B n) : Model.Hashes (T.hatFrom L B) n := by
  refine (Cost.sim ?_ h _).map _
  rintro ((o | q | q) | g) L
  · refine Cost.liftL (((Final.apart T.β).step_cost (.inl o) L).mono_weight ?_ |>.mono ?_)
    · rintro ((_ | _) | _) <;> exact le_rfl
    · cases o <;> exact le_rfl
  · refine Cost.liftL (((Final.apart T.β).step_cost (M := M) (.inr q) L).mono_weight ?_)
    rintro ((_ | _) | _) <;> exact le_rfl
  · exact (Cost.ask _).map _
  · exact (Cost.ask _).map _

theorem hatFrom_calls {w n} (h : Model.Calls B w n) : Model.Calls (T.hatFrom L B) w n := by
  refine (Cost.sim ?_ h _).map _
  rintro ((o | q | q) | g) L
  exacts [Cost.liftL (Cost.zero _), Cost.liftL (Cost.zero _), (Cost.ask _).map _, (Cost.ask _).map _]

theorem ideal_hatFrom {Q' R'} {N' : Model Q' R'} (Y : Simulator (qrom (TR C N) (T.regI M)) N' ℕ)
    (A : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) :
    T.sch.ideal (Simulator.pre (M := T.qmodel M) (viaProg (Final.apart T.β)) L Y) A =
      T.sch.ideal Y (T.hatFrom L A) := by
  have e : liftT (M := T.qmodel M) (M₁ := qrom (TR C N) (T.regI M)) (G := Srv)
      (RG := Srv.Ans ℕ) (viaProg (Final.apart T.β)) = viaStep (Final.apart T.β) := by
    funext x L
    rcases x with (o | q | q) | g <;> rfl
  exact (Scheme.ideal_pre (M := T.qmodel M) (M₁ := qrom (TR C N) (T.regI M))
    (viaProg (Final.apart T.β)) T.sch L Y A).trans (by rw [e]; rfl)

theorem Outer.slimBoundFrom {b} (h : T.Outer b) {qH u qU qE qF qV qS qN : ℕ}
    {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} (b : SrvBound B qH u qU qE qF qV qS qN) (L made) :
    SlimBound (T.restFrom L B made)
      (qH + 2 ^ 10 * qE + 3 * qV + (2 ^ 38 + 2 ^ 12) * qS + 2 ^ 5 * qN) qU qE
      (qF + qV + P.nMain * qS) := by
  obtain ⟨cF, hF, hC⟩ := h.cores.costs
  have c : ∀ {w n}, Calls B w n → Calls (T.hatFrom L B) w n := fun h => hatFrom_calls h
  have n3 := Nat.mul_le_mul_right qS hF
  have n4 := Nat.mul_le_mul_right qN hF
  exact ⟨slimRest_slim .., Comp.Cost.mono (slimRest_hashes hC ⟨h.last.reply, h.last.again, h.last.verdict⟩
      ⟨hatFrom_hashes b.hash, c b.key, c b.upkeep, c b.eval, c b.value, c b.check, c b.session,
        c b.finish⟩ made) (by nlinarith), slimRest_upkeep (c b.upkeep) _, slimRest_eval (c b.eval) _,
    slimRest_value' start_cap (c b.value) (c b.check) (c b.session) _⟩

end Setting
end Sylvanite.Final

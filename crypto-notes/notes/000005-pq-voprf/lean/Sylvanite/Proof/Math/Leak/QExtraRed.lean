import Sylvanite.Spec.Leak.QExtraRed
import Sylvanite.Proof.Math.Leak.QExtraSharp
import Sylvanite.Proof.Math.Leak.QExtraWork
import Sylvanite.Proof.Math.Leak.QHeeds
/-! The claims with reductions on lists carry over to `S.addLeak E`. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Tell Quantum Seeding QPrf
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {U : Thin C N} {M : Reg Bytes}
  {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] {Leak Leak' : Type}
  {E : View → Comp Bytes (RB Bytes Block) (Leak → Leak')} {c : ℕ} (hE : Completes E c)
  {S : Scheme Bytes (RB Bytes Block) Leak} {k : Numbers} {r : Count → ℕ} {good}

/-- Bounds on what `E` reads of the strings of the client's proof, and of those that stand for its query
streams. -/
def Spares (E : View → Comp Bytes (RB Bytes Block) (Leak → Leak')) : Prop :=
  (∀ v, (E v).Cost QPrfL.ofClient ((2 ^ 18 - 2 ^ 10) * v.asks)) ∧ ∀ v, (E v).Cost QPrfL.ofQuery (2 ^ 9 * v.asks)

theorem heeds_told {G RG α} {B : (Qrom M).Adv G RG α} {n : Count} (hq : Spares E) (hc : 2 ^ 18 ≤ c)
    (h : ∀ ν x, (∀ b, ν b ≤ 1) → (∀ v, (E v).Cost ν (x * v.asks)) → Lite ν B (n.hash + x * (n.eval + n.session))) :
    Heeds B (n.told c) (n.heardAt c) := by
  refine ⟨_, _, h _ _ QPrfL.ofClient_le hq.1, h _ _ QPrfL.ofQuery_le hq.2, by omega, ?_,
    max_le_max (le_of_eq ?_) (by simp only [Count.told]; omega)⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
  · congr 3; simp only [Count.told, Count.loud]; omega

include hE

section
variable {κ₁ : (carve U.β U.E).dom M ↪ K₁} {κ₂ : M.D ↪ K₂}

variable (hq : Spares E) (hc : 2 ^ 18 ≤ c)
include hq hc

theorem Thin.UnforgeableAllH.addLeak {red} (h : U.UnforgeableAllH κ₁ κ₂ (S.play good (Qrom M)) S k red) :
    U.UnforgeableAllAt κ₁ κ₂ c ((S.addLeak E).play good (Qrom M)) (S.addLeak E) k (Count.heardAt c)
      (srv.told E) red :=
  fun A n u T a b w => by
    have := h (srv.told E A) (n.told c) _ u T (within_srv hE.cost a) (heeds_told hq hc fun _ _ o e =>
      lite_told e (a.hash.lite o) (a.eval.mono_weight (by simp)) (a.session.mono_weight (by simp))) b w
    rw [(hE.qtold S good M).omu A]
    exact this

theorem Thin.GuessingOneH.addLeak {red} (h : U.GuessingOneH κ₁ κ₂ (S.play good (Qrom M)) k red) :
    U.GuessingOneAt κ₁ κ₂ c ((S.addLeak E).play good (Qrom M)) k (Count.heardAt c)
      ((Tell.pw S.nOut).told E) red :=
  fun g p A n u T a b x d w => by
    have := h g p ((Tell.pw S.nOut).told E A) (n.told c) _ u T (within_pw hE.cost a)
      (heeds_told hq hc fun _ _ o e => lite_told_pw e (a.hash.lite o) a.eval a.session) b
      (x.imp_right fun ⟨i, h⟩ => ⟨i, Teller.calls _ h⟩) (Teller.calls _ d) w
    exact ⟨((hE.qtold S good M).pw g p A).trans this.1, this.2⟩
end

variable {T : Setting C N} {π} {κ₁ : ∀ u, (regE T U.E (u + 1) M).D ↪ K₁}
  {κ₂ : ∀ u, domO C N (u + 1) M ↪ K₂} {J : Maker C N}

omit hE in
theorem Aims.priced {G RG α} {A : (Qrom M).Adv G RG α} {q} : Aims A q ↔ A.Cost (Sum.elim
    (Sum.elim (Qrom M).cost fun b => if Aimed b then 1 else 0) fun _ => 0) q :=
  ⟨fun h => h.mono_weight (by rintro (((_ | _) | _) | _) <;> exact le_rfl),
    fun h => h.mono_weight (by rintro (((_ | _) | _) | _) <;> exact le_rfl)⟩

variable (hq : Spares E) (hc : 2 ^ 18 ≤ c)
include hq hc

theorem Thin.GuessingH.addLeak {rest} (ha : ∀ y, (E y).Cost (fun b => if Aimed b then 1 else 0) 0)
    (h : U.GuessingH T π κ₁ κ₂ J (S.play good (Qrom M)) k rest) :
    U.GuessingAt T π κ₁ κ₂ J c ((S.addLeak E).play good (Qrom M)) k (Count.heardAt c)
      ((Tell.pw S.nOut).told E) rest :=
  fun g p A n q u e l V a y b x z d w => by
    have := h g p ((Tell.pw S.nOut).told E A) (n.told c) _ q u e l V (within_pw hE.cost a)
      (heeds_told hq hc fun _ _ o e => lite_told_pw e (a.hash.lite o) a.eval a.session)
      (Aims.priced.2 (by simpa using told_price_pw (c := 0) (by simpa using ha) a (Aims.priced.1 y))) b x z
      (Teller.calls _ d) w
    exact ⟨((hE.qtold S good M).pw g p A).trans this.1, this.2⟩

theorem Thin.PseudorandomH.addLeak {rest Y} (hs : ∀ y, (E y).Cost (wLong (2 ^ 24)) 0)
    (ha : ∀ y, (E y).Cost (fun b => if Aimed b then 1 else 0) 0) (hY : ∀ u V, QSim.Steady (Y u V))
    (h : U.PseudorandomH T π κ₁ κ₂ J (S.play good (Qrom M)) S k rest Y) :
    U.PseudorandomAt T π κ₁ κ₂ J c ((S.addLeak E).play good (Qrom M)) (S.addLeak E) k (Count.heardAt c)
      (toldFirst E) rest fun u V => (Y u V).addLeak E := by
  refine ⟨fun u V => (h.1 u V).addLeak hE hs, fun A n q u e l V a y b x z w => ?_⟩
  have := h.2 (toldFirst E A) (n.told c) _ q u e l V (within_first hE.cost a) (heeds_told hq hc fun _ _ o e =>
      lite_toldFirst e (a.hash.lite o) (a.eval.mono_weight (by simp)) (a.session.mono_weight (by simp)))
    (Aims.priced.2 (by simpa using (told_price (c := 0) (by simpa using ha) a (Aims.priced.1 y)).2)) b x z w
  rw [ideal_addLeak (hY u l) hE.cost, ideal_toldFirst _ hE.light, hE.servers_first]
  exact this

end Sylvanite.Final

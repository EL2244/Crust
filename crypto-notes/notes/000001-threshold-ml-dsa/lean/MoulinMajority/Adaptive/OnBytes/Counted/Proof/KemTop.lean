import MoulinMajority.Adaptive.Counted.Proof.Lower
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemAns
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemBill
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemClose
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemCore
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemLawChain
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemLawFlat
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemRing
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemRows
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemSafeTop
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Lent
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Vault
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Wire
import MoulinMajority.Adaptive.OnBytes.Solvers.Proof.Verdict
/-! # The claim on the solver against ML-KEM -/
noncomputable section
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
open Classical Function Common Cost Cost.Val Moulin.Proof
open Cost.Data (code)
open MoulinMajority.Counted (Forgery.steps)
open MoulinMajority.Counted.Programs.Flat (comp_run)
open Counted.Kem (Asked)
open Counted.Kem.Numbers (c)
open scoped MoulinMajority.Adaptive.Counted
variable {G : Setup} {k : Kit G}

theorem cca_le (ok : k.Ok) (short : ∀ s, (k.K.gen s).1.length ≤ 4096) {D D' : (Unit → Bytes) → Prog _ Asked Bool}
    (h : ∀ y, (y ()).length ≤ 4096 → Cost.Close (2 ^ 14) 0 (D y) (D' y)) : ManyKeys.cca k.K Unit k.r D ≤ ManyKeys.cca k.K Unit k.r D' := by
  have bytes (z : Bytes) : (code z).size ≤ 8 * z.length + 2 := Nat.succ_le_succ (size_pack z).le
  have coins (u : Coins) : (code u).size ≤ 258 := (bytes (List.ofFn u)).trans (by rw [List.length_ofFn])
  have one (own : Bool) {X X' : (Unit → Bytes) → Prog _ Asked Bool} (h : ∀ y, (y ()).length ≤ 4096 → Cost.Close (2 ^ 14) 0 (X y) (X' y)) :
      (ManyKeys.game k.K _ k.r own).chance X ≤ (ManyKeys.game k.K _ k.r own).chance X' + 0 := by
    refine chance_near' (ρ := 2 ^ 14) (ε := 0) _ _ _ _ _ (fun _ => True) h (fun y hy => ⟨?_, trivial⟩) (fun x s T _ r hr => ⟨trivial, ?_⟩) zero_le le_rfl
    · rw [lazyT_map] at hy
      obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact short _
    have fit {α : Type} [Data α] {o : Option α} (e : ∀ a ∈ o, (code a).size ≤ 2 ^ 14 - 3) : (code o).size ≤ 2 ^ 14 := by
      cases o with
      | none => exact (by decide : (num 0).size ≤ 2 ^ 14)
      | some a => have := e a rfl; change Nat.size 1 + 1 + (code a).size + 1 ≤ _; rw [Nat.size_one]; omega
    rcases x with i | ⟨i, ct⟩
    · dsimp only at hr
      split_ifs at hr
      all_goals first
        | (rw [lazyT_map] at hr
           obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
           refine fit (α := Bytes × Coins) fun a e => ?_
           have := bytes a.1; have := coins a.2
           have : a.1.length = 1568 := (congrArg (·.1.length) (Option.some.inj e)).symm.trans (ok.2.2.2 ..)
           change (code a.1).size + (code a.2).size + 1 ≤ _; omega)
        | (rw [lazyT_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact fit (α := Bytes × Coins) nofun)
    · rw [lazyT_pure, PMF.mem_support_pure_iff] at hr; subst hr
      exact fit (α := Coins) fun a _ => (coins a).trans (by norm_num)
  have h' := fun y a => (h y a).symm
  exact (abs_near' (one true h) (one true h') (one false h) (one false h')).trans (by simp [ManyKeys.cca])
theorem covers : Covers nums c := by unfold Covers Under; decide +kernel
theorem solves : Counted.Kem.Claims c := by
  intro G k D x pre S h
  have hM : x.M < 2 ^ 256 := by have := h.1.2.2.2.1; omega
  choose Y a' zY za' C using fun p => chain_cert (wireCert k) (vaultCert k false) (coreCert k) (safeCert k) (ringCert k p) ringIdles
    (Adaptive.Code.lower ⟨⟩).2.2.2.2.2 hM
  obtain ⟨a, za, ans⟩ := answered
  refine ⟨fun p => solver (Y p) a (a' p), fun y η A n ℓ hA hL => ?_⟩
  intro E T
  suffices all : ∀ p, Counted.Kem.Solves k x y E c A T (solver (Y p) a (a' p)) p from
    ⟨fun p _ => all p, fun last q => Finset.sum_le_sum fun p _ => add_le_add ((all p).2.2.2 last) le_rfl⟩
  intro p
  obtain ⟨L, -, tolls⟩ := lent G k D S x pre y η h
  obtain ⟨S₁, S₅, top, seen, peeks⟩ := C p E _ _ y.g y.ζ
  obtain ⟨c₀, ⟨c₁, c₂, c₃, c₇⟩, -⟩ := id covers
  have b : 2 ^ 17 * (fallBits (MoulinMajority.Counted.bits x) x.M + 300) + 8 ≤ (c 1 + c 2 * x.B) * (x.M + 1) := by
    refine le_trans ?_ (Nat.mul_le_mul_right (x.M + 1) (add_le_add c₁ (Nat.mul_le_mul_right x.B c₂)))
    unfold fallBits pointBits leakBits MoulinMajority.Counted.bits; nlinarith
  have b' : 2 ^ 38 ≤ (c 1 + c 2 * x.B) * (x.M + 1) := le_trans (by unfold fallBits pointBits; omega) b
  have := Nat.mul_le_mul_right G.n c₃
  obtain ⟨costs, close⟩ := closes (a := a) (b := (c 1 + c 2 * x.B) * (x.M + 1) + c 3 * G.n) (τ := fun z => Forgery.steps y c z.kind (code z).size) top peeks
    (fun z => by cases z <;> exact le_rfl) (fun _ => rfl) (Nat.le_add_right ..) ⟨by omega, by omega, by omega⟩
    (fun j s t u z q => (ans G _ _ E y kemAt kemOf oraK safeK _ _ (fun _ => ⟨rfl, le_rfl⟩)
      (fun z => ⟨.inl (.inl (.inr z)), id, rfl, fun _ => rfl, (LawfulFunctor.id_map _).symm⟩)
      (fun z => ⟨.inl (.inr z), id, rfl, fun _ => rfl, (LawfulFunctor.id_map _).symm⟩) (seen j s t u) z q).mono fun _ _ _ e =>
        ⟨e.1, by have := covers.steps (y := y) (j := z.kind) (by clear e; cases z <;> first | exact of_decide_eq_true q | exact (by decide : 4 < 5)) (code z).size; omega⟩) hA.1 hA.2 hL c₇ (covers.total n ℓ)
  have near (i : Unit → Bytes) (hi : (i ()).length ≤ 4096) : Cost.Close (2 ^ 14) 0 ((Solvers.kemSolver k Win p).run (Counted.onWire A) i)
      (Counted.Kem.runs E A (solver (Y p) a (a' p)) i) := fun σ g s r => by
    rw [chainLaw k p x.M noCall noBeneath noSec A n h.2.1 h.2.2.2.1 hM hL.1 hA.1 (fun i => (hL.2.2 i).1) i σ g s, flatLaw k p _ _ _ _ A i hi σ g s]
    exact close i ((Nat.succ_le_succ (size_pack (i ())).le).trans (by omega)) σ g s r
  refine ⟨by have := size_solver (Y p) a (a' p); have := zY p; have := za' p; omega, costs, fun i hi σ g s r U => ?_, fun last => ?_⟩
  · have m (l : PMF (Bool × σ)) : l.toOuterMeasure U = avg l (U.indicator 1) := by
      rw [PMF.toOuterMeasure_apply]; exact tsum_congr fun a => by by_cases e : a ∈ U <;> simp [e]
    rw [m, m]
    exact near i hi σ g s r _ fun a => by by_cases e : a ∈ U <;> simp [e]
  · rw [Solvers.verdictUnread G k Win last, advantageAt, show (toKem k p).run _ = (Solvers.kemSolver k Win p).run (Counted.onWire A) by
      simp only [comp_run, above]]
    exact cca_le h.2.1 (fun s => (h.2.2.2.2 s).1) near
theorem claims : Counted.Kem.Numbers.Claims := ⟨solves, Counted.Kem.Numbers.rows⟩
end MoulinMajority.Adaptive.OnBytes.Code.Solver

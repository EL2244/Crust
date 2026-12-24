import Sylvanite.Spec.Math.Quantum.PrfKeysExp
import Sylvanite.Proof.Math.Quantum.PrfKeys
import Sylvanite.Proof.Math.Quantum.PrfExpAlg
import Sylvanite.Proof.Math.Quantum.PrfExtCost
import Sylvanite.Proof.Math.Quantum.PrfGuess
import Sylvanite.Proof.Math.Quantum.PrfTest
import Sylvanite.Proof.Math.Quantum.PrfGuessPot
/-! The two search experiments, averaged over the keys phase. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params Function
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α : Type}
  [DecidableEq QR] [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] {K K' : Keys S u} {G G' : Syms S u}
  {i : Fin u} {B B' : Adv S u RR M α}

theorem expOf_congr (hK : K = K') (hG : update G i 0 = update G' i 0) (hB : cut i B = cut i B')
    (two n) [NeZero n] : (expOf two K G i B n).alg K = (expOf two K' G' i B' n).alg K' := by
  subst hK
  simp only [expOf, exp1, exp2, pre1, pre2, upTo, hG, hB]

/-- Nothing is won on key `i` if the wired adversary makes no move before `i` is corrupted. -/
theorem expOf_zero {s} (h : wired K (cut i B) = .pure ((), s)) (two n) [NeZero n] (g L) :
    Exp.pr ((expOf two K G i B n).alg K) g L = 0 := by
  refine le_antisymm ((EProg.mean_winAt K _ g L).le_const fun H => le_of_eq ?_) zero_le
  have z : ∀ {β : Type} (m : KProg (Bas (RC S u) (reg K M).left) β) ψ, wp m (fun _ _ => 0) ψ = 0 :=
    fun m => by induction m <;> simp [wp, *]
  have k : ∀ c : EProg K RR M Bool, c.Ends (· = false) → ∀ T ψ, wp (c.sim (eK K (L.overlay H) g) T)
      (Quantum.out fun o => if o.1 then 1 else 0) ψ = 0 := fun c hc => by
    induction hc with
    | pure a ha => intro T ψ; subst ha; simp [wp, Quantum.out]
    | sample p k _ ih => intro T ψ; simp [wp, ih]
    | query x k _ ih => intro T ψ; erw [Comp.sim_query, wp_bind]; simp only [ih, z]
  refine k _ ?_ _ _
  unfold expOf exp1 exp2 pre1 pre2 upTo
  rw [h]
  cases two <;> exact .sample _ _ fun _ => .sample _ _ fun _ => .sample _ _ fun _ =>
    .query _ _ fun _ => .pure _ rfl

theorem expOf_cost {a b m} (h : (wired K (cut i B)).Cost (wX i a b) m) (two n) [NeZero n] :
    ((expOf two K G i B n).alg K).Cost (weight a (wAB a b)) (m + b * (S.P.nChk + 1)) := by
  cases two
  exacts [exp1_cost K i G n h, exp2_cost K i G n h]

end Sylvanite.Suite.QPrf

namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function Seeding Privacy Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (d : (C.suite N).ServerKey)

theorem wired_corrupt {M : Reg (Q₂ C N)} {α} (K : Keys (C.suite N) u) {i : Fin u} {l : List (Fin u)}
    (hi : i ∈ l) (c : Unit → Suite.QPrf.Adv (C.suite N) u (RR C N) M α) {s : St (C.suite N) u}
    (hs : s.hid = []) :
    ∃ s', (Suite.QPrf.cut i (corruptAll l >>= c)).sim (wire K) s = .pure ((), s') := by
  induction l generalizing s with
  | nil => cases hi
  | cons j l ih =>
    have e : (corruptAll (j :: l) >>= c) =
      .query (.inr (.inr (.corrupt j))) fun _ => corruptAll l >>= c := rfl
    rw [e]
    unfold Suite.QPrf.cut
    split_ifs with h
    · exact ⟨s, rfl⟩
    · obtain ⟨s', e'⟩ := ih ((List.mem_cons.1 hi).resolve_left (Ne.symm h))
        (s := { s with cor := j :: s.cor, hid := [] }) rfl
      refine ⟨s', Eq.trans ?_ e'⟩
      simp [wire, server, settle, hs]

variable (X : QExtractor C N u) {M : Reg (TQ C N)} {α : Type}
  (A₁ : List (List ℕ × Option (Bytes × Bytes)) → (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α)

/-- The sum that bounds the step from R1' to R2. -/
noncomputable def sumP (two : Bool) (n : ℕ) [NeZero n]
    (o : List (Made C N) × Log (Q₂ C N) (R₂ C N)) : ℝ≥0∞ :=
  ∑ i, (family T d X A₁ two n o.1 i).pr (symsOf (sks u d o.1) i) o.2

variable {T d X A₁} {dl cm} (hX : X.Sound (C.suite N).RelCl dl cm) (two : Bool) (n : ℕ) [NeZero n]

theorem sumP_eq : sumP T d X A₁ two n = (family T d X A₁ two n).total := by
  funext o
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : o.1[i.1]?.bind symsK = (key? o.1 i).map fun k => symK k.1.1.coins.k := by
    unfold key?; cases o.1[i.1]? <;> rfl
  rw [e]
  cases h : key? o.1 i with
  | none =>
    obtain ⟨s, hs⟩ := wired_corrupt (keysOf (sks u d o.1)) (i := i) (l := failed u o.1)
      (by simp [failed, h]) _ (s := {}) rfl
    exact expOf_zero hs ..
  | some k => simp only [Option.map, Option.elim]; unfold symsOf; simp only [sks, h]; rfl

include hX
theorem family_like (i ks ks') (h : Like i ks ks') :
    family T d X A₁ two n ks i = family T d X A₁ two n ks' i :=
  expOf_congr (h.keys d) (h.syms d) ((cut_advB T d hX A₁ ks fun _ => h.secs_off).trans
    (congrArg _ (h.advB T d X A₁ _))) two n

variable {qH qE qV : ℕ} (hH : ∀ m, Model.Hashes (A₁ m) qH) (hE : ∀ m, Calls (A₁ m) Srv.wEval qE)
  (hV : ∀ m, Calls (A₁ m) Srv.wValue qV)

include hE in
theorem family_sym (ks i) : (family T d X A₁ two n ks i).Cost
    (weight 0 (Sum.elim (fun _ => 0) fun _ => 1)) (qE * P.nMain + (P.nChk + 1)) := by
  have h := wired_sym (keysOf (sks u d ks)) (i := i) (s := {})
    ((advB_eval T hX (sec := secs u ks) (d := d) (ks := ks) (hE _)).mono_weight
      (by rintro ((_ | _) | _ | (_ | _ | _)) <;> exact le_rfl)) (by simp)
  exact (expOf_cost h two n).mono (by rw [one_mul]; exact le_rfl)

/-- The bound with uniform symbols. -/
noncomputable def guessErr (S : Suite) (εT : ℝ≥0∞) (two : Bool) (n q qE qV : ℕ) : ℝ≥0∞ :=
  (if two then (q + qE : ℕ) / (n : ℝ≥0∞) * (S.P.l : ℝ≥0∞)⁻¹ else (S.P.l : ℝ≥0∞)⁻¹) + clashErr S εT q qE qV

end Sylvanite.Final.QPrf


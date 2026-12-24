import Sylvanite.Proof.Math.Quantum.PrfExt
import Sylvanite.Proof.Math.Quantum.PrfExtCost
import Sylvanite.Proof.Math.Quantum.PrfPhase
import Sylvanite.Proof.Math.Quantum.PrfKeysExp
import Sylvanite.Proof.Math.Quantum.PrfPatch
import Sylvanite.Proof.Math.Quantum.PrfGate
import Sylvanite.Proof.Math.Quantum.PrfVeil
import Sylvanite.Proof.Math.Quantum.PrfMean
/-! From the real game to game R4. -/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params Points
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} [DecidableEq QR] [∀ q, Fintype (RR q)]
  [∀ q, Nonempty (RR q)] {M : Reg (Q S QR)} {α : Type}

theorem rt_Ex_le_const {β : Type} (p : PMF β) {f g : β → ℝ≥0∞} {d : ℝ≥0∞}
    (h : ∀ a ∈ p.support, rt (f a) ≤ rt (g a) + d) : rt (Ex p f) ≤ rt (Ex p g) + d := by
  have := rt_Ex_le p (f := f) (g := g) (e := fun _ => d ^ 2) fun a ha => by
    rw [rt_of_sq]; exact h a ha
  rwa [ex_const, rt_of_sq] at this

open Classical in
/-- R1 against R4 for fixed keys. -/
theorem real_le_four' (sk : Fin u → S.ServerKey) (hK : (keysOf sk).kid.Injective)
    (hd : ∀ i, Decrypts (sk i)) {ε₁ εT} (hS : S.H.Spread ε₁ εT) {B : Adv S u RR M α} {T T' n v : ℕ}
    (hT : B.Cost wH T) (hT' : B.Cost wK T') (hn : B.Cost wE n)
    (hv : B.Cost (weight 0 (Sum.elim (fun _ => 0) fun | .value .. => 1 | _ => 0)) v)
    {L} (hL : Clear (keysOf sk) L) {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (h₁ : T' + n ≤ N₁)
    (h₂ : n ≤ N₂) {X : Points (R1 S u) (Grp S u) S.P.F} (hX : X.grp = fun p => (p.1, p.2.1))
    (hP : X.pt = fun _ => S.H.toX) (E : α → Prop) {v₄ : Outs S u → ℝ≥0∞}
    (h₄ : ∀ Z, Mean (fun H => X.idealVal (gateProg (keysOf sk) (symsOf sk) Z (L.overlay H) B)
      fun a => if E a then 1 else 0) (v₄ Z)) :
    rt (Pr (realLaw sk B L) E) ≤ rt (Ex (PMF.uniformOfFintype _) v₄) +
      (rt (zeroErr (T + n + 2 * v) ε₁ εT) + openErr (3 * T) (S.P.nMain * n) ε₁) +
      (2 * N₁ * rt (∑ i, Exp.pr ((exp1 (keysOf sk) (symsOf sk) i B N₁).alg _) (symsOf sk i) L) +
        2 * N₂ * rt (∑ i, Exp.pr ((exp2 (keysOf sk) (symsOf sk) i B N₂).alg _) (symsOf sk i) L)) := by
  have hg : ∀ a, (if E a then 1 else 0 : ℝ≥0∞) ≤ 1 := fun a => by split_ifs <;> simp
  have a := rt_real_le_val sk hK hS (B := B) ((Comp.Cost.zero B).mono_weight (by
      rintro ((_ | _) | _ | (_ | _ | _)) <;> simp [weight, wUndec, hd]))
    (T := T + n + 2 * v) (((hT.add hn).add (hv.smul 2)).mono_weight (by
      rintro ((_ | _) | _ | (_ | _ | _)) <;> simp [weight, wZ, wH, wE])) hL E
  have b := (veil_game (G := symsOf sk) hK hL hT' hn h₁ h₂ hg).1
  have c := rt_Ex_le_const (PMF.uniformOfFintype (Outs S u)) fun Z _ =>
    (gate_close _ (symsOf sk) Z X hX hP hK hS (T := T) (n := n) hT
      (hn.mono_weight (by rintro ((_ | _) | _ | (_ | _ | _)) <;> simp [weight, wE, PQ.wE])) hg hL
      (mean_val _ _ _ true B hg L) (h₄ Z)).1
  grw [a, b, c]
  exact le_of_eq (by ring)

end Sylvanite.Suite.QPrf

namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Model Scheme Points
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {d : (C.suite N).ServerKey} {X : QExtractor C N u} {M : Reg (TQ C N)} {α : Type}
  {A₁ : List (List ℕ × Option (Bytes × Bytes)) → (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α}
  {dl cm : ℕ → ℕ → ℝ≥0∞} {qH qE qV : ℕ} {ε₁ εT : ℝ≥0∞}

theorem phase_clear {o} (ho : o ∈ (phase T u).support) (K : Keys (C.suite N) u) : Clear K o.2 :=
  fun e he i => by
    have := phase_table T ho e he
    rcases e with ⟨(_ | _ | _ | _ | _ | _) | _, r⟩ <;> simp [wId] at this ⊢

end Sylvanite.Final.QPrf

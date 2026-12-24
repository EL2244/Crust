import Faest.Spec.QStatement
import Faest.Proof.ProbWP
/-! The quantum game extends the classical game. -/
namespace Faest
open Prog
variable {S S' : Sig} {m d : Nat} {α β σ : Type}

theorem ext_ofProg_bind (p : Prog S α) (f : α → Prog S β) :
    (QProg.ofProg p : QProg S m d α).bind (fun a => .ofProg (f a)) = .ofProg (p.bind f) := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [QProg.ofProg, QProg.bind, Prog.bind, ih]
  | query q k ih => simp only [QProg.ofProg, QProg.bind, Prog.bind, ih]

theorem ext_ofProg_simulate (h : (q : S.Q) → σ → Prog S' (S.R q × σ)) (ov) (p : Prog S α) (s : σ) :
    (QProg.ofProg p : QProg S m d α).simulate h ov s = .ofProg (p.simulate h s) := by
  induction p generalizing s with
  | pure a => rfl
  | unif n k ih => simp only [QProg.ofProg, QProg.simulate, Prog.simulate, ih]
  | query q k ih => simp only [QProg.ofProg, QProg.simulate, Prog.simulate, ih, ext_ofProg_bind]

theorem ext_weight (p : Prog (RO m) Bool) (ψ : QState d) :
    (QProg.ofProg p : QProg (RO m) m d Bool).weight ψ = p.bind fun b => .pure (if b then qnorm ψ else 0) := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [QProg.ofProg, QProg.weight, Prog.bind, ih]
  | query q k ih => simp only [QProg.ofProg, QProg.weight, Prog.bind, ih]

theorem ext_qnorm_init : qnorm (qinit 1) = 1 := by decide +kernel

theorem probQROM_ofProg (p : Prog (RO m) Bool) :
    probQROM (QProg.ofProg p : QProg (RO m) m 1 Bool) = probROM p := by
  rw [probROM_eq, probQROM, ext_weight, ext_qnorm_init]
  show wp _ [] (·.1) = _
  rw [wp_bind]
  simp only [wp_pure, ind_bool]

theorem ext_atMost {p : S.Q → Bool} (p' : Query → Bool) {A : Prog S α} {n} (h : A.AtMost p n) :
    (QProg.ofProg A : QProg S m d α).AtMost p p' n := by
  induction A generalizing n with
  | pure a => trivial
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih =>
    simp only [QProg.ofProg, QProg.AtMost]
    simp only [Prog.AtMost] at h
    split
    · rename_i hq; rw [ite_eq_left hq] at h; exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · rename_i hq; rw [ite_eq_right hq] at h; exact fun r => ih r (h r)

theorem ext_oracles (C : Ctx) (det k pk) (p : Prog C.WSig α) (s : List (Bits × Option Bits)) :
    p.simulate (C.qOracles (C.pickRho det) k pk) (s.map (·.1)) =
      (p.simulate (C.wireOracles det k pk) s).bind fun r => .pure (r.1, r.2.map (·.1)) := by
  induction p generalizing s with
  | pure a => rfl
  | unif n k ih => simp only [Prog.simulate, Prog.bind, ih]
  | query q K ih =>
    cases q with
    | ro q =>
      simp only [Prog.simulate, Ctx.qOracles, Ctx.wireOracles, bind_assoc', pure_bind', ih]
    | sign msg =>
      simp only [Prog.simulate, Ctx.qOracles, Ctx.wireOracles, Ctx.signBits, Bind.bind, Pure.pure,
        bind_assoc', pure_bind', ← ih, List.map_cons]

theorem ext_game (C : Ctx) (A : C.WForger) (det : Bool) :
    probQROM ((QProg.ofProg C.keyGen).bind fun (k, pk) =>
      C.qEufWith (C.pickRho det) ⟨1, fun pk => .ofProg (A pk)⟩ k pk) = C.advEUFWire det A := by
  have e : ∀ k pk, C.qEufWith (C.pickRho det) ⟨1, fun pk => .ofProg (A pk)⟩ k pk = QProg.ofProg
      (((A pk).simulate (C.wireOracles det k pk) []).bind fun r =>
        (C.verifyBits pk r.1.1 r.1.2).bind fun ok => .pure (ok && !(r.2.map (·.1)).contains r.1.1)) := by
    intro k pk
    have := ext_oracles C det k pk (A pk) []
    simp only [List.map_nil] at this
    simp only [Ctx.qEufWith, ext_ofProg_simulate, this]
    rw [show (fun x : (Bits × Bits) × List Bits => match x with
        | ((msg, σ), signed) => (QProg.ofProg (do
          let ok ← C.verifyBits pk msg σ
          Pure.pure (ok && !signed.contains msg)) : QProg C.O C.P.M 1 Bool)) =
        fun x => QProg.ofProg ((C.verifyBits pk x.1.1 x.1.2).bind fun ok =>
          .pure (ok && !x.2.contains x.1.1)) from rfl, ext_ofProg_bind]
    simp only [bind_assoc', pure_bind']
  unfold Ctx.advEUFWire
  simp only [e]
  rw [ext_ofProg_bind]
  exact probQROM_ofProg _

theorem qExtends : QExtends := fun C A _ _ =>
  ⟨ext_game C A false, ext_game C A true,
    fun h pk => ⟨fun t => ext_atMost _ ((h pk).1 t), ext_atMost _ (h pk).2⟩⟩

end Faest

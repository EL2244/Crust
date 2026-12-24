import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Uc.QRInner
import Sylvanite.Proof.Math.Uc.QREngBack
import Sylvanite.Proof.Math.Uc.QGradedEnv
/-! Simulation for quantum environments whose clients load any key, in two counts. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Bridge Consts Nizk Quantum Wrap Suite QF

variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : ClientCfg P F} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (ok : c.Ok)
  {M : Reg Bytes} {α : Type}

variable {K b b' cc cv : ℕ} (s : Std T) (ho : T.Outer b) (ht : T.QTightCores b) (ha : T.Apart)
  (hf : T.sch.FreshCore T.model (1 / 2 ^ num(digestBits - 23))) (hs : C.Spreads) (hm : MixHyp T ok b)
include s ho ht ha hf hs hm

theorem foreign_by {v p} (hF : Mix.FlagsLite T (lazyRead T.β) v p) (hp : v → p = (2 ^ b')⁻¹) :
    QForeignBy (free := outside C) (α := α) (tLite T.β) (T.sch.lower T.β.lower) ⟨K, b, b'⟩
      (fun _ => foreignOf' T ok M) v := by
  rintro lim R E n y l₀ U a hu hv G
  obtain ⟨g, m, r₀, hZ, hc, hR, hr, wl₀, wl, w⟩ := a.sorted (s.tariffLite ok).w
  generalize l₀ + y = l at wl ⊢
  rw [hu] at hZ
  have hn : P.nMain ≤ 31 := ho.cores.main.2
  obtain ⟨h₀, ⟨u₂, h₂, h₂'⟩, ⟨ε, hε, hV⟩, -, -, -, n₁, -⟩ := id hm
  obtain ⟨x, fl, e₁, e₂, back⟩ := foreign_back_by ok s ho hm hc hR hr wl₀
    (r := if v then R else n.finish) (lim := lim) hF hZ hu w (by
      cases v; exacts [.inr le_rfl, .inl (hv rfl).le]) ⟨K, b, b'⟩ hε
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := s.cores ho.cores ha ho.p hf M
  have hB := Inside.env_bound lim (s.one_costs ok) hZ
  have alt := Inside.altAdv_guarded_le (lim := lim) (lim' := ⊤) T.avoid_lazy (s.wrap M) c₃ (s.one_costs ok) hZ
  rw [guarded_eq _ hZ.key] at alt
  have tA := s.tariffAll ok
  have st := fun G => qa_of (δ := simLite b n.start (withProvers n l) U) (lim := ⊤) (s.wrap M)
    ⟨c₁, c₂, ⟨_, c₃⟩, c₄, c₅, entropy_closed T hs n₁.le _⟩ (QPrf.emptySim T M ℕ).peel.simulator v hB
    (fun dec => (SimReads.sims (s.simReads ho ht M) (Ends.mid_bound (s.wrap M) hB dec)
      (mid_reads tA.paces tA.again hB (Inside.env_reads tA.inside tA.w lim _ hZ) dec)).mono
      (mid_lite hn hn hu wl w (Nat.le_add_right ..))) monotone_id (fun G => by
      rw [← Scheme.real_peel, ← Scheme.ideal_peel (emptySim_fitted (T := T)).calm,
        QPrf.emptySim_real T M _ (wrapper_bound (lim := ⊤) (s.wrap M) hB).peel.key]
      exact le_rfl) G
  rw [show real (T.sch.lower T.β.lower) lim E = _ from
    real_lowering T s.agrees (Model.Pointwise.qrom _ M) lim E, ← real_envFree s.offAll, foreignOf'_ideal,
    uc_lowered _ _ (lazyRead T.β), ← add_zero (qextract _)]
  refine s.glue ok h₀ h₂ hV _ hZ (a := U ^ 2 / 2 ^ num(digestBits))
    (e := 2 * simLite b n.start (withProvers n l) U + restLite n.key n.start U)
    (fun G => (st G).trans ?_) back e₁ (e₂.trans (le_of_eq ?_)) (front_lite ⟨K, b, b'⟩ h₂' wl w hu.ge) G
  · have n₂ := Nat.mul_le_mul_left n.finish hn
    have n₃ := Nat.mul_le_mul_left n.start hn
    simp only [qmixWork, qucWork, hu] at w
    rw [add_zero, rt_sq, Inside.alien_zero lim (s.one_costs ok) (pins_lower _ _ _ _), zero_add, hu]
    refine add_le_add (add_le_add le_rfl (ideal_num hn (by omega))) ?_
    have := rest_le (u := 0) (qS := n.start) (qE := n.eval) (qL := n.load) (T := U)
      (t := tDummy P.nMain (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 30 + 2 ^ 23) 32 67
        (n.hash + g + (n.load * 2 ^ 30 + n.start * 2 ^ 38 + n.finish * 32)) 0 n.upkeep n.eval
        (n.value + n.check) n.load n.start n.finish) (z := (n.start + n.finish) * P.nMain)
      (by simp only [tDummy, tMid]; nlinarith) (by omega)
      (y₁ := n.start * P.nMain) (y₂ := n.value + n.check + n.finish * P.nMain) rfl (by omega) (by omega)
      ((alt.trans ((bind_le (U := U) (by
        have := Nat.mul_le_mul_left n.finish (show 32 + P.nMain * 67 ≤ 4096 by omega)
        rw [show (lazy T.β T.W (attempts T.W) T.Good).nOut = P.nMain from rfl]
        simp only [tAuth, tSrv]; omega)).trans (half_le _))).trans (le_mul_of_one_le_left' one_le_two))
    grw [← this]
    have r : ∀ a x δ k z d e f : ℝ≥0∞, x + (2 * δ + k + z + d + e + f) ≤
        2 * δ + (a + x + (k + z + d + e + f)) := fun a x δ k z d e f =>
      (le_add_self (b := a)).trans (le_of_eq (by ring))
    exact r ..
  · cases v
    · rfl
    · simp only [hp rfl, Numbers.qtries, div_eq_mul_inv, if_true]; ring

theorem foreign_lite {v p} (hF : Mix.FlagsLite T (lazyRead T.β) v p) (hp : v → p = (2 ^ b')⁻¹) :
    QForeignLit (free := outside C) (α := α) (T.sch.lower T.β.lower) ⟨K, b, b'⟩ (fun _ => foreignOf' T ok M) v :=
  fun lim R E n l U a => foreign_by ok s ho ht ha hf hs hm hF hp lim R E n 0 l U (a.graded (s.tariffLite ok).w)

end Sylvanite.Final.Uc

namespace Sylvanite.Suites
open Final Final.Uc Quantum Nizk
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.uc_lite_foreign_costs (s : SuiteId) (M : Reg Bytes) : (foreignOf' s.setting s.clOk M).Costs 57 mixedCost :=
  foreignOf'_costs _ s.std (s.outer s.qClientCores)

protected theorem _root_.Sylvanite.SuiteId.foreignLite (s : SuiteId) (ht : s.tagged) (M : Reg Bytes) {v : Bool} (hv : v → s.verifiable) {α} :
    QForeignLit (free := outside s.C) (α := α) (s.setting.sch.lower s.setting.β.lower) s.plain (fun _ => foreignOf' s.setting s.clOk M) v :=
  foreign_lite s.clOk s.std (s.outer s.qClientCores) s.qTightCores s.apart s.freshCore s.spreads (s.mixHyp ht)
    (s.flagsLite ht hv) fun _ => rfl

end Sylvanite.Suites

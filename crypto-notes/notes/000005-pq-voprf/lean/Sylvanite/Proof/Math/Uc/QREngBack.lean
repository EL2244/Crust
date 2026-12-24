import Sylvanite.Spec.Math.Uc.QREngBack
import Sylvanite.Proof.Math.Uc.QREngFinal
/-! The simulators that do not repeat a read, and the step to the ideal world in two counts. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Model Bridge Nizk Quantum Wrap Suite QF Mix Privacy
open Sylvanite.Comp hiding pure
attribute [local instance] xrNe xrFin sumFin sumNe
variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : ClientCfg P F} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (ok : c.Ok) {M : Reg Bytes} {α : Type}

theorem simOf'_avoids (u X free) : (simOf' (M := M) T ok u X).Avoids free :=
  final_avoids _ u ((Wrap.opened_mute _ _ _ _ X).comp _) _ _ free

section
variable {S : Scheme Bytes (RB Bytes Block) ℕ} (v lim) (Z : Env (Qrom M) (outside C) ℕ α)
theorem foreignOf'_ideal : ideal S ((foreignOf' T ok M).simulator encD (Classical.arbitrary _)) v lim Z =
    ideal S ((simOf' T ok 0 (QPrf.emptySim T M ℕ)).simulator encD (Classical.arbitrary _)) v lim (envFree Z) :=
  ideal_global _ _ _ S (simOf'_avoids ..) v lim Z
end

variable {b cc cv : ℕ} (s : Std T) (ho : T.Outer b)
include s ho

theorem foreignOf'_costs : (foreignOf' T ok M).Costs 57 mixedCost := by
  have f := s.front ok
  have hn : (typed T.W (attempts T.W) T.Good).nOut ≤ 31 := ho.cores.main.2
  have l := QPrf.lift_spent T M
  have sp : Wrap.Spends (QPrf.emptySim T M ℕ) 1 0 :=
    ⟨fun _ => .pure _ _, fun q t => (l _ t).map _, fun q t => l (.inr q) t, fun _ _ _ => .pure _ _⟩
  have e := engine_costs (blank := Classical.arbitrary _) T.β (lazyKit T) _ sp (fun _ _ => .pure _ _)
    (s.wrap M).costs (s.wrap M).again
  have := (mixed_costs' (W := T.W) (Good := T.Good) (pc := picks T.β) (cz := clsZ) 0 e rfl f.validate f.stored f.start
    (fun st r => (f.finish st r).1) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl).global
    (free := outside C)
  refine ⟨this.wake, this.query, this.hash, fun q t => (this.call q t).mono ?_⟩
  cases q <;> simp only [frontCost, Wrap.openCost, Wrap.callCost, mixedCost, Nat.add_eq] <;> omega

omit ho in
theorem Std.frontLite : FrontRates (tLite T.β) (Dum T (lazyRead T.β) (twoCode ok C.hashes)) (2 ^ 10) (2 ^ 7) 32 :=
  have t := s.tariffLite ok
  ⟨t.paces.validate, t.paces.stored, t.dummy, fun st r => .paid ((s.front ok).finish st r)⟩

variable (hm : MixHyp T ok b) {E : Env (Qrom M) (None Bytes) ℕ α} {n : Count} {g m h U : ℕ}
  (hC : Calls E wCorrupts m) (wl : qmixLight n g m ≤ h)
include hm hC wl

omit s ho hm hC in
theorem back_num {j a₀ a₁ Tq r : ℕ} {v p ε} (K : Numbers) (hk : k.cv ≤ 500) (hn : P.nMain ≤ 31) (w : qmixWork n g m ≤ U)
    (h₀ : a₀ + (2 ^ 11 * n.load + 2 ^ 7 * n.finish + 32 * n.start + 2 ^ 10) ≤ 16 * j * lightAll n g m)
    (h₁ : a₁ + (2 ^ 11 * n.load + 2 ^ 7 * n.finish + 32 * n.start + 2 ^ 10) ≤ 16 * j * lightAll n g m)
    (h₂ : Tq + n.finish ≤ 16 * (j * U)) (hb : P.blindTries = 32) (hε : ε ≤ 1 / 2 ^ K.b) :
    hopErr k a₀ n.load (P.nMain * n.finish) ≤ qextract (j * withKeys n h) ∧
    flagLite P k.cv v p r a₁ Tq n.load n.start n.finish + n.start * (P.blindTries * ε) + (j * U : ℕ) ^ 2 / 2 ^ num(digestBits) ≤
      K.qinnerLite n.start (j * withKeys n h) (j * U) + if v then 513 / 512 * r * p else 0 := by
  have l₁ : loadCalls k * n.load ≤ 2 ^ 11 * n.load := Nat.mul_le_mul_right _ (by unfold loadCalls; omega)
  have l₂ := Nat.mul_le_mul_right n.finish hn
  have e₁ := Nat.mul_le_mul_left j (lightAll_le wl)
  have e₂ := Nat.mul_le_mul_left j (lightAll_le' w)
  rw [mul_assoc] at h₀ h₁
  exact ⟨hop_le k (by omega), flagLite_le K (G := j * lightAll n g m) (by omega) h₂ e₂ e₁ hb hn hε⟩

section
omit wl
variable {r₀ : ℕ} (hR : Model.Reads (tLite T.β) E (r₀ + g)) (hr : r₀ ≤ n.hash) (wr : qmixLight { n with hash := r₀ } g m ≤ h)
include hR hr wr

omit s ho hm hC hR wr in
theorem work_le (w : qmixWork n g m ≤ U) : qmixWork { n with hash := r₀ } g m ≤ U := by
  simp only [qmixWork, qucWork] at *; omega

/-- The step to the ideal world in two counts, for a simulator `X` of `u` keys. -/
theorem back_by {X : Final.QSim (RB Bytes Block) (R₂' C c k) M ℕ} {u bb a cB cA cS Tq q' : ℕ} (fit : Fitted T X)
    {Up} (hT : Tolls X Up bb a cB) (hf : Fares X (tLite T.β) clsY Up a)
    (hs : ∀ q, Wrap.Asked q → ∀ s, Up s → (X.call (.inr q) s).Cost wOuter (fee cS cA q))
    (nums : 1 ≤ a ∧ a ≤ 5 ∧ cS ≤ 2 ∧ cA ≤ 5 * 2 ^ 10 ∧ bb ≤ u * 2 ^ 41) (hu : 0 < u ∨ Up X.init) (hu' : u ≤ n.key)
    {v lim p} {r : ℕ} (hF : FlagsLite T (lazyRead T.β) v p)
    (hZ : Bound E (n.hash + g) u n.upkeep n.eval (n.value + n.check) n.load n.start n.finish)
    (w : qmixWork n g m ≤ U) (hl : lim ≤ (r : ℕ∞) ∨ n.finish ≤ r)
    (c₁ : ∀ i, ((engine T.β (lazyKit T) X (Classical.arbitrary _)).game encD (Classical.arbitrary _)
      (Dum T (lazyRead T.β) (twoCode ok C.hashes)) (nameAt T.W) v u lim E).Cost
      (weight (![1, 0, 0, 0] i) (Sum.elim (wAll i) fun _ => 0)) (![q', 0, n.load, P.nMain * n.finish] i))
    (c₂ : ∀ τ, (compiled T (engineAt T.β (lazyKit T) X (Classical.arbitrary _) τ) (Classical.arbitrary _)
      (judgedGame T _ (lazyRead T.β) (twoCode ok C.hashes) (Classical.arbitrary _) (nameAt T.W) v u lim E
        (unfitJ T.W T.Good (lazyRead T.β))) []).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) Tq)
    (hq : Tq + n.finish ≤ 16 * U) (K : Numbers) {ε} (hε : ε ≤ 1 / 2 ^ K.b) :
    ∃ x fl, x ≤ qextract (withKeys n h) ∧ fl + n.start * (P.blindTries * ε) + U ^ 2 / 2 ^ num(digestBits) ≤
      K.qinnerLite n.start (withKeys n h) U + (if v then 513 / 512 * r * p else 0) ∧ ∀ G : α → Prop,
      Pr (ideal (zS T) (lifted (W := W₁ (lazyKit T)) (lazyKit T) X.peel.simulator) v ⊤ (Swap.judged lim
        ((dummy T.W T.Good T.β (lazyRead T.β) (twoCode ok C.hashes)).inside (fgn T.β)) u E
        (unfitJ T.W T.Good (lazyRead T.β)))) (fun o => (G o.1.1 ∧ o.1.2 = false) ∨ o.2 = true) ≤
      (rt (Pr (ideal (zS T) ((simOf' T ok u X).simulator encD (Classical.arbitrary _)) v lim E) G) + x) ^ 2 + fl := by
  obtain ⟨-, -, -, hι, hW, hop, n₁, -, -, n₄, -⟩ := hm
  obtain ⟨⟨_, _, ⟨hP⟩⟩, ⟨_, hI⟩, hw, hK⟩ := fit
  obtain ⟨m₀, m₁, m₂, m₃, m₄⟩ := nums
  have hn : P.nMain ≤ 31 := ho.cores.main.2
  have he := T.fits.e
  have t := s.tariffLite ok
  have du := fun d => opened_dues (RC := RCC C c k) (A := 2) (d := d) (wC := Sum.elim (fun _ => 1) (wLoads d))
    (lazyKit T) (Classical.arbitrary _) (fgn T.β) (fun pk => .inr (.load (cut pk))) hT hs hf ⟨rfl, fun _ => rfl⟩ m₀
    (fgn_lite T) (s.wrap M).costs (s.wrap M).again t.paces t.again one_le_two (fun _ => one_le_two) fun _ => le_rfl
  have bk := back_of T (pc := picks T.β) du (engine₀_uses T.β _ X _) (engine_plain T.β _ X)
    (fun τ => ⟨faithful T _ _ τ hP hK (pinned_lowered T _)⟩) hW hop hF (qb_validate ho.cores.cv) (by decide)
    (s.frontLite ok) s.test_cost hu hZ hC hR hl c₁ c₂
  have q := fun d o x (hd : d ≤ 2 ^ 9) (ho : o ≤ 3) (hx : x ≤ 96) => light_le (n := { n with hash := r₀ }) (g := g) (m := m) (s := 16 * 1)
    (p := rates 2 a cS cA P.nMain (2 ^ 10) (2 ^ 8) (2 ^ 10) 32 d) (b := 2 * bb) hu' le_rfl hn ho (by omega) hx
    (by simp only [rates, prices]; omega) (by simp only [rates, prices]; omega) (by simp only [rates, prices]; omega)
    (by simp only [rates, prices]; omega)
    (by have := Nat.mul_le_mul hn (show 2 * cS + 1 ≤ 5 by omega); simp only [rates, prices]; omega)
    (by simp only [rates, prices]; omega) (by simp only [rates, prices]; omega) (by simp only [rates, prices]; omega)
    (by have := Nat.mul_le_mul hn (show 2 * cS + 1 ≤ 5 by omega); have := Nat.mul_le_mul hn m₂
        simp only [rates, prices]; omega)
  have nm := back_num (n := { n with hash := r₀ }) (v := v) (p := p) (r := r) (j := 1) wr K n₄ hn (work_le hr w)
    ((Nat.add_le_add_right (Nat.le_add_right ..) _).trans (q 0 0 0 (by decide) (by decide) (by decide)))
    (q (2 ^ 9) 3 (P.e * 64 + 1 + P.nMain) le_rfl le_rfl (by omega)) (Tq := Tq) (by dsimp only; omega) n₁ hε
  simp only [one_mul] at nm
  exact ⟨_, _, nm.1, nm.2, fun G => (Left.left T (lazyKit T) hι hW hP hI hw rfl v u lim E _ G (· = true)).trans
    (add_le_add (bk G).1 (bk G).2)⟩

theorem foreign_back_by {v lim p} {r : ℕ} (hF : FlagsLite T (lazyRead T.β) v p)
    (hZ : Bound E (n.hash + g) 0 n.upkeep n.eval (n.value + n.check) n.load n.start n.finish)
    (hu : n.key = 0) (w : qmixWork n g m + 2 ^ 43 ≤ U) (hl : lim ≤ (r : ℕ∞) ∨ n.finish ≤ r) (K : Numbers) {ε}
    (hε : ε ≤ 1 / 2 ^ K.b) :
    ∃ x fl, x ≤ qextract (withKeys n h) ∧ fl + n.start * (P.blindTries * ε) + U ^ 2 / 2 ^ num(digestBits) ≤
      K.qinnerLite n.start (withKeys n h) U + (if v then 513 / 512 * r * p else 0) ∧ ∀ G : α → Prop,
      Pr (ideal (zS T) (lifted (W := W₁ (lazyKit T)) (lazyKit T) (QPrf.emptySim T M ℕ).peel.simulator) v ⊤
        (Swap.judged lim ((dummy T.W T.Good T.β (lazyRead T.β) (twoCode ok C.hashes)).inside (fgn T.β)) 0 E
        (unfitJ T.W T.Good (lazyRead T.β)))) (fun o => (G o.1.1 ∧ o.1.2 = false) ∨ o.2 = true) ≤
      (rt (Pr (ideal (zS T) ((simOf' T ok 0 (QPrf.emptySim T M ℕ)).simulator encD (Classical.arbitrary _)) v lim E)
        G) + x) ^ 2 + fl := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hm.nums
  have hn : P.nMain ≤ 31 := ho.cores.main.2
  have fee := fun A (wC : CC C c k → ℕ) d (hd : ∀ pk, wC (.inr (.load pk)) ≤ d) =>
    engine₀_fees (A := A) T.β (lazyKit T) (Classical.arbitrary _) (empty_tolls (M := M) T) (s.wrap M).costs
      (s.wrap M).again hd
  have co := fun A (wC : CC C c k → ℕ) d o (hw : ∀ z, wC (.inl z) ≤ A) hd => cost_toProg (mid_zero
    ((raised_fees T.β hw (fee A wC d hd)).priced (N := QF.Name C) (bytes := encD)
      (blank := Classical.arbitrary _) o) (s.front ok) (fun _ => cost_outWide o (nameAt T.W)) hZ hC v lim)
  refine back_by ok s ho hm hC hR hr wr (cS := 0) (cA := 0) emptySim_fitted (empty_tolls T) (empty_fares T)
    (fun _ _ _ _ => .pure _ _) ⟨le_rfl, by decide, by decide, by decide, le_rfl⟩ (.inr trivial) (Nat.zero_le _) hF hZ
    (le_of_add_le_left w) hl (q' := QF.hashes 0 (zS T) 1 0 (2 ^ 30) (2 ^ 38) (2 ^ 30 + 2 ^ 23) 32 (2 ^ 30) (2 ^ 38) 32 0
      (n.hash + g) m n.upkeep n.eval (n.value + n.check) n.load n.start n.finish 0 0) (fun i => ?_)
    (fun τ => cost_compiled T (qb_validate ho.cores.cv) (midJ_zero ((raisedAt_fees T.β τ (fun _ => le_rfl)
      (fee 1 (wLoads (2 ^ 9)) _ fun _ => le_rfl)).priced 3) (s.front ok)
      (fun _ => cost_outWide 3 _) hZ hC v lim (unfitJ_cost T s.test_cost)) []) ?_ K hε
  · fin_cases i
    · exact (co 1 (Sum.elim (fun _ => 1) fun _ => 0) 0 0 (fun _ => le_rfl) fun _ => le_rfl).mono_weight
        (by rintro ((_ | _) | ((_ | _ | _) | _) | _) <;> exact le_rfl)
    · exact ((co 0 (fun | .inr (.pin _) => 1 | _ => 0) 0 0 (fun _ => le_rfl) fun _ => le_rfl).mono_weight
        (by rintro ((_ | _) | ((_ | _ | _) | _) | _) <;> exact le_rfl)).mono (by simp [gamePrice, Wrap.prices])
    · exact ((co 0 (fun | .inr (.load _) => 1 | _ => 0) 1 0 (fun _ => le_rfl) fun _ => le_rfl).mono_weight
        (by rintro ((_ | _) | ((_ | _ | _) | _) | _) <;> exact le_rfl)).mono (by simp [gamePrice, Wrap.prices])
    · exact ((co 0 (fun _ => 0) 0 1 (fun _ => le_rfl) fun _ => le_rfl).mono_weight
        (by rintro ((_ | _) | ((_ | _ | _) | _) | _) <;> exact le_rfl)).mono
        (by simp [gamePrice, Wrap.prices]; exact le_rfl)
  · have hl : (zS T).nOut ≤ 31 := hn
    have := price_le (n := { n with key := 0 + 1 }) (g := g) (m := m) (T := U) (u := 0) (s := 16)
      (p := Wrap.prices 2 1 0 (zS T).nOut (2 ^ 30) (2 ^ 38) (2 ^ 30 + 2 ^ 23) 32 (2 ^ 9)) (b := 0) (o := 3)
      (cT := P.e * 64 + 1 + P.nMain) (x := 2 * (1 + 1))
      (by simp only [qmixWork, qucWork, hu] at w ⊢; omega) rfl le_rfl hl le_rfl
      (by omega) (Nat.zero_le _) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · refine le_trans (Nat.add_le_add (le_of_eq ?_) (by dsimp only; omega)) this
      rfl
    all_goals
      simp only [Wrap.prices]
      generalize (zS T).nOut = l at hl
      omega

end

end Sylvanite.Final.Uc

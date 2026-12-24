import Sylvanite.Spec.Math.Uc.QREngFinal
import Sylvanite.Proof.Math.Uc.QREngHop
import Sylvanite.Proof.Math.Uc.QRPrfPass
import Sylvanite.Proof.Math.Uc.QRStrLazy
import Sylvanite.Proof.Math.Uc.QMixForeign
import Sylvanite.Spec.Uc.QClaimsMixLite
import Sylvanite.Spec.Lemmas.Eqns.Spec.Uc.QWrap
/-! From dummy sessions to the ideal world, with streams counted once. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite

theorem Comp.Fits.query {X X' K α : Type} {RX' : X' → Type} {cls : X → Option K} {w} {cls' : X' → Option K} {w' a x}
    {y : X'} {f : RX' y → Comp X' RX' α} (hc : cls' y = cls x) (hw : w' y ≤ a * w x)
    (hf : ∀ r, Comp.Within (.of cls' w') none (f r)) : Comp.Fits (.of cls w) (.of cls' w') a x (.query y f) :=
  ⟨.pay _ _ _ 0 _ hw fun r => .of_idle (hf r),
    fun e => .query _ _ (.inl ⟨Nat.le_zero.1 (by rw [show w x = 0 from e.1] at hw; exact hw), hc.trans e.2⟩) hf,
    fun _ e => .query _ _ (.inr ⟨nofun, hc.trans e⟩) fun r => (hf r).of_none⟩

namespace Final.Uc
open Quantum Model Mix Bridge Nizk Privacy Wrap Swap
open Sylvanite.Comp hiding pure
attribute [local instance] xrNe xrFin sumFin sumNe

section
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

theorem clsY_inj (x y : QPrf.Q₂ C N) (a) (e : clsY x = some a) (e' : clsY y = some a) : x = y := by
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp only [clsY] at e e' <;>
    (try split_ifs at e) <;> (try split_ifs at e') <;> cases e <;> cases e' <;> rfl

theorem clsY_passed {q : (C.seeding N).Q} (h : ¬ IsCl q) (h' : QPrf.passed C N q) :
    ∃ y, QPrf.to₂ q = some y ∧ clsY y = some q := by
  rcases q with (q | q | q) | q
  · exact ⟨_, rfl, if_neg (by simpa [QPrf.passed] using h')⟩
  exacts [(h trivial).elim, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩]

variable (T : Final.Setting C N) {M : Reg Bytes} {Q' : Type} {R' : Q' → Type}

theorem fares_of {X : Final.QSim (RB Bytes Block) R' M ℕ} {Up b a c} (h : Tolls X Up b a c) {cy} (f : QPrf.Q₂ C N → Q')
    (hy : ∀ y, cy (f y) = clsY y)
    (h₁ : ∀ s b x y, Up s → T.β.dec b = some x → QPrf.passed C N x.1 → QPrf.to₂ x.1 = some y →
      ∀ w, (X.call (.inl b) s).Cost w (w (.inr (.inl (f y)))))
    (h₂ : ∀ s b, Up s → (∀ x, T.β.dec b = some x → IsCl x.1) → (X.call (.inl b) s).Cost (weight 1 fun _ => 1) 0) :
    Fares X (tLite T.β) cy Up a := fun q s e => by
  refine ⟨.of_cost ((h.hash q s e).1.mono (mul_one a).ge), fun i => .of_cost ((h₂ s q e i.2).mono_weight ?_),
    fun j i => .of_cost ?_⟩
  · rintro ((_ | _) | _)
    · exact (if_pos (.inl ⟨rfl, rfl⟩)).le
    all_goals split_ifs <;> simp [weight]
  · obtain ⟨i, -, i₁, i₂⟩ : _ ∧ _ ∧ _ := by simpa [strTariff, Option.filter_eq_some_iff] using i
    obtain ⟨x, ex, rfl⟩ : ∃ x, T.β.dec q = some x ∧ x.1 = j := by simpa using i
    obtain ⟨y, e₁, e₂⟩ := clsY_passed i₁ i₂
    exact (h₁ s q x y e ex i₂ e₁ _).mono (if_pos (.inr ⟨nofun, (hy y).trans e₂⟩)).le

theorem empty_fares : Fares (QPrf.emptySim T M ℕ) (tLite T.β) clsY (fun _ => True) 1 := by
  have key : ∀ b s w n, (∀ x, T.β.dec b = some x → ∀ L, (((QPrf.toTwo C N).keep.cl x.1 L).Cost
      (fun y => w (.inr (.inl y))) n)) → ((QPrf.emptySim T M ℕ).call (.inl b) s).Cost w n := fun b s w n h => by
    refine Cost.subst (w := Sum.elim (fun o => w (.inl (match o with | .act I => .act I | .query q => .query (liftQ _ q))))
      fun y => w (.inr (.inl y))) (by rintro ((_ | _) | _) <;> exact Cost.ask _) (Cost.map ?_ _)
    simp only [Local.step, Local.cl, Bridge.toLocal]
    cases e : T.β.dec b with
    | none => exact .sample _ _ _ fun _ => .pure _ _
    | some x => exact (Cost.liftR (h x e _)).bind (m := 0) fun _ => .sample _ _ _ fun _ => .pure _ _
  refine fares_of ⟨fun _ => ⟨.pure _ _, .triv _⟩, fun _ _ => ⟨.pure _ _, .triv _⟩,
    fun q s _ => ⟨((QPrf.emptySim_passes T M ℕ).upQuery q s trivial).1, .triv _⟩,
    fun q s _ => ⟨(QPrf.emptySim_passes T M ℕ).hashCost q s trivial, .triv _⟩, fun _ _ _ _ => ⟨.pure _ 0, .triv _⟩⟩
    (b := 0) (T := T) id (fun _ => rfl) (fun s b x y _ e _ e' w => key b s w _ fun x' e₂ L => ?_)
    fun s b _ h => key b s _ _ fun x e L => ?_
  · cases e.symm.trans e₂
    obtain ⟨(q | q | q) | q, i⟩ := x <;> cases e' <;> exact .query _ _ 0 fun _ => .pure _ _
  · have := h x e
    obtain ⟨(q | q | q) | q, i⟩ := x <;> first | exact this.elim | exact .sample _ _ _ fun _ => .pure _ _

variable {u : ℕ} {V : QPrf.Par C N u} {Rel dl cm}

theorem fgn_lite (l b) (h : fgn T.β l b) : ¬ (tLite T.β).idle b ∧ (tLite T.β).cls b = none := by
  unfold fgn at h
  cases e : T.β.dec b with
  | none => simp [e] at h
  | some x =>
    obtain ⟨(q | q | q) | q, i⟩ := x <;> simp [e, kidOf] at h
    refine ⟨fun a => a.2 _ e, ?_⟩
    cases q <;> simp_all [strTariff, QPrf.passed, QPrf.keyed, kidOf]
end

variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} (T : Final.Setting C (QF.Nz C c k)) {α γ : Type} {M : Reg Bytes}

namespace QF
theorem clsZ_inj (x y : ZZ C c k) (a) (e : clsZ x = some a) (e' : clsZ y = some a) : x = y := by
  rcases x with x | x <;> rcases y with y | y <;> first | cases e | cases e' | rw [clsY_inj x y a e e']

theorem clsZ_outer (y) : clsZ (outer C c k y).1 = clsY y := by
  rcases y with q | q
  · by_cases e : QPrf.keyed q <;> simp [outer, e, clsY]
  · rfl

variable {V : Inner C c k M} {Up : V.σ → Prop} {b d : ℕ} {p : Prices}
  (h : V.Dues (tLite T.β) (clsE clsY) 2 (Sum.elim (fun _ => 1) (wLoads d)) Up b p)
include h

theorem raised_dues : (raised T.β V).Dues (tLite T.β) (clsC clsZ) 1 (wLoads d) (Up ·.1) b p := by
  let _ : DecidableEq ((C.seeding (Nz C c k)).Q ⊕ Bytes) := fun a b => instDecidableEqSum a b
  refine h.comp _ (fun q s => .sample _ _ _ fun _ => (Cost.ask _).map _) ?_
  rintro ((x | x) | x | x) L
  · exact .loud (.of_cost (Cost.liftR (Cost.subst (w := fun _ => 1) (fun z => Cost.ask (R := RCC C c k) (.inl z))
      ((joint T.β).cl_cost (.inl x) L)))) le_rfl (fun e => nomatch e.1) rfl
  · exact Fits.query (RX' := SumR OpR (RCC C c k)) (y := .inr (.inl (outer C c k x).1)) (clsZ_outer x) le_rfl
      fun _ => .pure _
  · exact .loud (n := 1) (.map (.ask _ le_rfl) _) le_rfl (fun e => nomatch e.1) rfl
  · refine .map ?_ _; exact .ask (by rfl) (by exact (one_mul _).ge)

theorem raisedAt_dues (F) : (raisedAt T.β F V).Dues (tLite T.β) (clsC clsZ) 1 (wLoads d) (Up ·.1) b p := by
  refine h.comp _ (fun q s => Cost.ask _) ?_
  rintro ((x | x) | x | x) L
  · refine .loud (.map (.of_cost (Cost.liftR (Cost.subst (w := fun _ => 1) (fun z => Cost.ask (R := RCC C c k) (.inl z))
      (Cost.subst ?_ ((joint T.β).link_cost (.inl x)))))) _) le_rfl (fun e => nomatch e.1) rfl
    rintro (z | z)
    exacts [Cost.ask _, .pure _ _]
  · exact Fits.query (RX' := SumR OpR (RCC C c k)) (y := .inr (.inl (outer C c k x).1)) (clsZ_outer x) le_rfl
      fun _ => .pure _
  · exact .loud (n := 1) (.map (.ask _ le_rfl) _) le_rfl (fun e => nomatch e.1) rfl
  · refine .map ?_ _; exact .ask (by rfl) (by exact (one_mul _).ge)

omit h in
theorem runs_outWide {M' blank nameOf o x} : Comp.Runs (tW (W := wideWorld (RB Bytes Block) (RZZ C c k)
    (ROut (RCC C c k) (Name C) Digest) M' encD blank) (Sum.elim (fun _ => none) (Sum.elim (clsC clsZ) fun _ => none))
    (weight 1 (Sum.elim (wLoads d) fun _ => o))) none (outWide (RCC C c k) encD blank nameOf x) o :=
  .of_cost (cost_outWide o nameOf x)

variable {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C (Nz C c k) q)} {X₀ : (C.suite (Nz C c k)).cl.Sim} {code : X₀.Code}
  {cLoad cStart cFin u u' qH qR qC qU qE qV qL qS qF : ℕ} {Z₀ : Env (qrom (RB Bytes Block) M) (fun _ => False) ℕ α}
  (hD : FrontRates (tLite T.β) (Dum T ι code) cLoad cStart cFin) (hu : 0 < u ∨ Up V.init)
  (hZ : Bound Z₀ qH u' qU qE qV qL qS qF) (hC : Calls Z₀ wCorrupts qC) (hR : Model.Reads (tLite T.β) Z₀ qR)
include hD hu hZ hC hR

theorem game_runs (blank) (nameOf : Site → Option (Name C)) (v lim) :
    Comp.Runs (tI (Sum.elim (clsC clsZ) fun _ => none) 1 (Sum.elim (wLoads d) fun _ => 0)) none
      ((raised T.β V).game encD blank (Dum T ι code) nameOf v u lim Z₀)
      (gamePrice p b P.nMain 0 0 cLoad cStart cFin u qR qC qU qE qV qL qS qF) :=
  runs_toProg (((raised_dues T h).rated 0 ⟨rfl, fun _ => rfl⟩).mid hD (fun _ _ => runs_outWide) hu hZ hC hR v lim)

theorem judged_runs (hv : ∀ b, ((C.seeding (Nz C c k)).wValidate T.W b).QBound d) (h0 : 0 < d) (F blank nameOf v lim)
    {j : _ → Comp Bytes (RB Bytes Block) γ} {cJ} (hj : ∀ l, l.length ≤ qS → (j l).QBound cJ) :
    Comp.Runs (tI clsZ 1 fun _ => 1) none
      (compiled T (raisedAt T.β F V) blank (judgedGame T _ ι code blank nameOf v u lim Z₀ j) [])
      (gamePrice p b P.nMain 0 3 cLoad cStart cFin u qR qC qU qE qV qL qS qF + cJ * p.hash) :=
  runs_compiled hv h0 (((raisedAt_dues T h F).rated 3 ⟨rfl, fun _ => rfl⟩).midJ hD (fun _ _ => runs_outWide)
    hu hZ hC hR v lim hj) []
omit h hD hu hZ hC hR

/-- **From world 1 to the ideal world**, for any engine with these counts. -/
theorem back_of {pc : Picks C c k} {v pr} {V : Inner C c k M} {Up : V.σ → Prop} {b cv : ℕ} {p : ℕ → Prices}
    (h : ∀ d, V.Dues (tLite T.β) (clsE clsY) 2 (Sum.elim (fun _ => 1) (wLoads d)) Up b (p d))
    (us : V.Uses used) (hV : (raised T.β V).Plain (Named T.W)) (hf : ∀ τ, Nonempty (Faithful T (raisedAt T.β τ V)))
    (hW : T.W.Inj) (hop : Hop (KR C c k) T.W T.Good pc) (hF : FlagsLite T ι v pr)
    (hv : ∀ b, ((C.seeding (Nz C c k)).wValidate T.W b).QBound cv) (h0 : 0 < cv)
    (hD : FrontRates (tLite T.β) (Dum T ι code) cLoad cStart cFin) {cT}
    (hT : ∀ ck t xs, ((testStart T.W T.Good ck t xs).subst ι).QBound cT) (hu : 0 < u ∨ Up V.init)
    (hZ : Bound Z₀ qH u qU qE qV qL qS qF) (hC : Calls Z₀ wCorrupts qC)
    (hR : Model.Reads (tLite T.β) Z₀ qR) {n : ℕ} {lim : ℕ∞} (hl : lim ≤ n ∨ qF ≤ n)
    {q' Tq} (c₁ : ∀ i, ((raised T.β V).game encD (Classical.arbitrary _) (Dum T ι code) (nameAt T.W) v u lim Z₀).Cost
      (weight (![1, 0, 0, 0] i) (Sum.elim (wAll i) fun _ => 0)) (![q', 0, qL, P.nMain * qF] i))
    (c₂ : ∀ τ, (compiled T (raisedAt T.β τ V) (Classical.arbitrary _) (judgedGame T _ ι code (Classical.arbitrary _)
      (nameAt T.W) v u lim Z₀ (unfitJ T.W T.Good ι)) []).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) Tq)
    (Ev : α → Prop) :
    let w := wOneP (one₀ T.W T.Good) [] (toProg (midJ (Dum T ι code)
      ((raised T.β V).engine encD (Classical.arbitrary _) (Name C)) v
      (fun _ => outWide (RCC C c k) encD (Classical.arbitrary _) (nameAt T.W)) u lim Z₀ (unfitJ T.W T.Good ι)))
    Pr w (fun o => Ev o.1.1 ∧ ¬ o.1.2.flags.Any) ≤
      (rt (Pr (ideal (Sch T ι) ((mixed' T.W T.Good pc clsZ (Dum T ι code) u (raised T.β V)).simulator encD
        (Classical.arbitrary _)) v lim Z₀) Ev) +
        hopErr k (gamePrice (p 0) b P.nMain 0 0 cLoad cStart cFin u qR qC qU qE qV qL qS qF) qL (P.nMain * qF)) ^ 2 ∧
    Pr w (fun o => let g := o.1.2.flags; g.odd ∨ g.bind ∨ g.reused ∨ g.dev ∨ g.zero ∨ o.2 = true) ≤
      flagLite P k.cv v pr n (gamePrice (p cv) b P.nMain 0 3 cLoad cStart cFin u qR qC qU qE qV qL qS qF +
        qS * cT * (p cv).hash) Tq qL qS qF := by
  refine ⟨?_, raised_le T.W T.Good T.β us _ _ _ _ _ _ _ _ _ fun τ => hF (hf τ).some code _ _ clsZ_inj hl
    (naming_nameAt T hW T.fits.p) hZ (judged_runs T (h cv) hD hu hZ hC hR hv h0 τ _ _ v lim (unfitJ_cost T hT)) (c₂ τ)⟩
  have := right' clsZ_inj hop hW T.fits.p (dummy_sound code T.W T.Good T.β ι) hV v u lim Z₀ Ev c₁
    (game_runs T (h 0) hD hu hZ hC hR _ _ v lim)
  rw [← wOneP_midJ (j := unfitJ T.W T.Good ι), Pr_map] at this
  exact le_sq_of_rt_le this
end QF

/-! ### Numbers -/

variable {n : Count} {g m h : ℕ}

/-- The light count. -/
def lightAll (n : Count) (g m : ℕ) : ℕ :=
  n.hash + g + 2 ^ 12 * (n.eval + n.load + n.value + n.check + 2 * n.finish) + 2 ^ 11 * m + 2 ^ 10 * n.start + 2 ^ 6 +
    2 ^ 43 * (n.key + n.upkeep)

theorem lightAll_le (w : qmixLight n g m ≤ h) : lightAll n g m ≤ withKeys n h := by
  simp only [lightAll, qmixLight, withKeys] at *; omega
theorem lightAll_le' (w : qmixWork n g m ≤ h) : lightAll n g m ≤ h := by
  simp only [lightAll, qmixWork, qucWork] at *; omega

theorem light_le {p : Prices} {s b l o u x : ℕ} (hu : u ≤ n.key) (hs : 16 ≤ s)
    (hl : l ≤ 31) (ho : o ≤ 3) (hb : b ≤ u * 2 ^ 42) (hx : x ≤ 96) (h₀ : p.hash ≤ s)
    (h₁ : p.key ≤ 2 ^ 12 * s) (h₂ : p.corrupt ≤ 2 ^ 11 * s) (h₃ : p.upkeep ≤ 2 ^ 12 * s)
    (h₄ : p.accept + p.respond ≤ 2 ^ 12 * s) (h₅ : p.permit + p.verdict ≤ 2 ^ 12 * s)
    (h₆ : p.note + p.load ≤ 2 ^ 11 * s) (h₇ : p.start ≤ 2 ^ 9 * s) (h₈ : p.finish ≤ 2 ^ 12 * s) :
    gamePrice p b l 0 o (2 ^ 10) (2 ^ 7) 32 u (n.hash + g) m n.upkeep n.eval (n.value + n.check)
      n.load n.start n.finish + n.start * x * p.hash + (2 ^ 11 * n.load + 2 ^ 7 * n.finish + 32 * n.start + 2 ^ 10)
      ≤ s * lightAll n g m := by
  have := Nat.mul_le_mul hl ho
  have y := Nat.mul_le_mul hx h₀
  have k := Nat.mul_le_mul_left s hu
  have a₀ := Nat.mul_le_mul_right (n.hash + g) h₀
  have a₁ := Nat.mul_le_mul_left u (show 2 ^ 42 + p.key ≤ s * 2 ^ 43 by omega)
  have a₂ := Nat.mul_le_mul_right m h₂
  have a₃ := Nat.mul_le_mul_right n.upkeep (show p.upkeep ≤ s * 2 ^ 43 by omega)
  have a₄ := Nat.mul_le_mul_right n.eval h₄
  have a₅ := Nat.mul_le_mul_right (n.value + n.check) h₅
  have a₆ := Nat.mul_le_mul_right n.load (show 2 ^ 10 * p.hash + (p.note + p.load) + 2 ^ 11 ≤ s * 2 ^ 12 by omega)
  have a₇ := Nat.mul_le_mul_right n.start (show 2 ^ 7 * p.hash + p.start + x * p.hash + 32 ≤ s * 2 ^ 10 by omega)
  have a₈ := Nat.mul_le_mul_right n.finish
    (show 32 * p.hash + (p.finish + l * o) + 2 ^ 7 ≤ s * 2 ^ 13 by omega)
  simp only [gamePrice, lightAll, zero_add]
  linarith

set_option exponentiation.threshold 800 in
theorem flagLite_le {P : Params} (k : Numbers) {cv r Tl Tq qL qS qF G G' T : ℕ} {v : Bool} {p ε : ℝ≥0∞}
    (h : Tl + cv + 7 + 4 * qL + 32 * qS ≤ 16 * G) (h' : Tq + qF ≤ 16 * T) (hG : G ≤ T) (hG' : G ≤ G')
    (hb : P.blindTries = 32) (hn : P.nMain ≤ 31) (hε : ε ≤ 1 / 2 ^ k.b) :
    flagLite P cv v p r Tl Tq qL qS qF + qS * (P.blindTries * ε) + T ^ 2 / 2 ^ num(digestBits) ≤
      k.qinnerLite qS G' T + if v then 513 / 512 * r * p else 0 := by
  have a := dl192_sq_le (cc := 7) (cv := cv) (T := Tl) (n := 1) (U := 16 * G) (by omega)
  have m := Nat.mul_le_mul_left qS (Nat.add_le_add_right hn 1)
  have b : ((Tl + 4 * qL + qS * (P.nMain + 1) : ℕ) : ℝ≥0∞) ≤ 16 * T := by exact_mod_cast (by omega)
  have c : ((Tq + qF : ℕ) : ℝ≥0∞) ≤ 16 * T := by exact_mod_cast h'
  have d : (qS : ℝ≥0∞) ≤ T := by exact_mod_cast (by omega)
  have a' : ((16 * G : ℕ) : ℝ≥0∞) ^ 3 ≤ (16 * T) ^ 3 := by gcongr; exact_mod_cast (by omega)
  have e : (if v then 513 / 512 * r * p + ((Tq + qF : ℕ) : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 14) else 0) ≤
      (16 * T) ^ 3 / 2 ^ num(digestBits - 14) + if v then 513 / 512 * r * p else 0 := by
    split_ifs
    · rw [add_comm]; gcongr
    · exact zero_le
  have f : (qS : ℝ≥0∞) * (qS * (32 * (2 ^ num(digestBits))⁻¹) + 32 * (2 ^ 131)⁻¹) ≤ T ^ 2 * (32 * kap) + qS / 2 ^ 126 := by
    rw [mul_add, ← mul_assoc, sq, div_eq_mul_inv]
    gcongr
    exact two_pow_inv_le _ 5 (by norm_num) rfl
  simp only [flagLite, Claim.keyErr, hb, Nat.cast_ofNat]
  grw [a, a', b, e, f, hε]
  generalize (if v then _ else _ : ℝ≥0∞) = z
  simp only [Numbers.qinnerLite, div_eq_mul_inv, inv_two_pow num(level) num(digestBits - level) rfl, inv_two_pow num(digestBits - 13) 13 rfl,
    inv_two_pow num(digestBits - 14) 14 rfl, inv_two_pow num(level - 14) num(digestBits - level + 14) rfl, inv_two_pow num(digestBits - 27) 27 rfl, inv_two_pow num(digestBits - 6) 6 rfl]
  push_cast
  calc _ = 32 * qS * (2 ^ k.b)⁻¹ + qS * (2 ^ 126)⁻¹ + G ^ 2 * ((8704 * 2 ^ num(digestBits - level)) * kap) + T ^ 2 * (33 * kap) +
      T ^ 3 * ((4096 * (2 ^ 13 + 9 + 2 ^ 14)) * kap) + z := by ring
    _ ≤ _ := by gcongr <;> first | exact_mod_cast hG' | norm_num

end Final.Uc
end Sylvanite

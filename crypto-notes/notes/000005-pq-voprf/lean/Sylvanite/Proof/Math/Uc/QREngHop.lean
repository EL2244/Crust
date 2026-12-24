import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Uc.QREngHop
import Sylvanite.Proof.Math.Uc.QREngOpen
import Sylvanite.Proof.Math.Uc.QMixGlobal
import Sylvanite.Proof.Math.Uc.QMixFlags
/-! The foreign hop and the flags when repeated reads of one point count once. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite

theorem Comp.Runs.cost_memo_of {X K α : Type} {RX : X → Type} {cls : X → Option K} {w} {c : Comp X RX α} {n}
    (h : Comp.Runs (.of cls w) none c n) (x₀ : X) (hi : ∀ x y k, cls x = some k → cls y = some k → x = y)
    (hw : ∀ x, cls x ≠ none → w x ≤ 1) {p : X → Prop} (hp : ∀ x, p x ↔ cls x ≠ none) : (Comp.memo p c).Cost w n := by
  classical
  refine Comp.Runs.cost_memo (t := ⟨fun x => (cls x).map fun _ => x, fun x => w x = 0 ∧ cls x = none, w, 1⟩) ?_
    (fun x e => ⟨fun a => (hp x).1 a e.2, e.1⟩)
    (h.rename (fun k => if e : ∃ x, cls x = some k then e.choose else x₀) (fun x k e => ?_) (fun _ e => e)
      (fun _ => le_rfl) le_rfl)
  · intro x k e
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 e
    have : cls x ≠ none := by simp [hj]
    exact ⟨(hp x).2 this, rfl, hw x this⟩
  · have e' : cls x = some k := e
    have ex : ∃ x, cls x = some k := ⟨x, e'⟩
    simp only [e', Option.map_some, dif_pos ex]
    exact congrArg some (hi _ _ _ e' ex.choose_spec)

namespace Final.Uc
open Quantum Model Mix Bridge Nizk Privacy
open Sylvanite.Comp hiding pure
attribute [local instance] xrNe xrFin sumFin sumNe

theorem runs_bake {Ω C N P A K α : Type} {RΩ : Ω → Type} {RC : C → Type} {RP : P → Type} [∀ c, Nonempty (RΩ c)]
    [∀ p, Nonempty (RP p)] {M : Reg (Ω ⊕ P)} {cls : C ⊕ N → Option K} {w n}
    {c : Prog (SumR RΩ RP) M ((C ⊕ N) ⊕ P) (SumR (ROut RC N A) RP) α} (h : Comp.Runs (tI cls 1 w) none c n) (H) :
    Comp.Runs (tP cls 1 w) none (c.subst (bake H)) n := by
  refine ((Ran.of h).subst (t' := tP cls 1 w) (Nat.le_refl 1) ?_).1
  rintro ((I | q) | x | p)
  · exact .ask (by rfl) (by exact le_rfl)
  · exact .loud (n := 1 + 0) ((Runs.ask _ (by exact le_rfl)).bind fun _ => .map (.ask _ (by exact le_rfl)) _) le_rfl
      (fun e => nomatch e.1) rfl
  · exact .ask (by rfl) (by exact (one_mul _).ge)
  · exact .pure _

variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR K : Type} {RR : QR → Type} [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)]
  {α : Type}

namespace QF
open Foreign
variable (W : (C.suite (Nz C c k)).Codec) (Good : P.PkWit → Prop) (pc : Picks C c k) (cz : Z C c k QR → Option K)

variable {S : Scheme Bytes (RB Bytes Block) ℕ} {M : Reg Bytes}

variable {W Good pc cz} (hz : ∀ x y a, cz x = some a → cz y = some a → x = y)
include hz

theorem hop_runs (h : Hop RR W Good pc) (M : Reg (Z C c k QR)) {q q' n nO} {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1)
    (G : Ctx₀ RR M α) (hG : ∀ i, G.Cost (weight (![1, 0, 0, 0] i) (wAll i)) (![q', 0, n, nO] i))
    (hq : Comp.Runs (tP (Sum.elim (clsC cz) fun _ => none) 1 (Sum.elim (wLoads 0) fun _ => 0)) none G q) :
    rt (Ex (wOne (one₀ W Good) [] G) g) ≤
      rt (Ex (wTwo (renamer' W Good pc cz M) (fun n s => outR W Good pc M n s.2) G) g) + hopErr k q n nO := by
  erw [wTwo_memo, ← wOne_memo (one₀ W Good) [] (p := (clsC cz · ≠ none))]
  · refine hop_plain h M hg _ fun i => ?_
    fin_cases i
    · refine (hq.cost_memo_of (.inl (.act (.perm (.refl _)))) ?_ ?_ ?_).mono_weight
        (by rintro ((_ | _) | (_ | _ | _) | _) <;> exact le_rfl)
      · rintro (_ | (x | _) | _) (_ | (y | _) | _) a e e' <;> first | cases e | cases e' | skip
        rw [hz x y a e e']
      · rintro (_ | (_ | _) | _) e <;> first | exact le_rfl | exact absurd rfl e
      · rintro (_ | (_ | _) | _) <;> simp [callsIn]
    exacts [(hG 1).memo, (hG 2).memo, (hG 3).memo]
  · rintro (z | _) e H
    exacts [⟨H z, fun s => by simp [one₀, PMF.pure_map]⟩, absurd rfl e]

variable {D : Uc.Dummy S} {V : Open (RB Bytes Block) Digest (RZ C c k QR RR) (RC₀ C c k QR RR) M ℕ} {blank : Digest}

/-- World 1 against the ideal world, where `q` counts runs of calls. -/
theorem right' (h : Hop RR W Good pc) (hW : W.Inj) (hp : P.p ≤ 256 ^ num(fpBytes)) {Len Used}
    (hD : Mix.Dummy.Sound D Len Used) (hV : V.Plain (Named W)) (v u lim)
    (Z₀ : Env (qrom (RB Bytes Block) M) (fun _ => False) ℕ α) (F : α → Prop) {q q' n nO}
    (hc : ∀ i, (V.game encD blank D (nameAt W) v u lim Z₀).Cost
      (weight (![1, 0, 0, 0] i) (Sum.elim (wAll i) fun _ => 0)) (![q', 0, n, nO] i))
    (hq : Comp.Runs (tI (Sum.elim (clsC cz) fun _ => none) 1 (Sum.elim (wLoads 0) fun _ => 0)) none
      (V.game encD blank D (nameAt W) v u lim Z₀) q) :
    rt (Pr (wOneP (one₀ W Good) [] (V.game encD blank D (nameAt W) v u lim Z₀))
        fun o => F o.1 ∧ ¬ o.2.flags.Any) ≤
      rt (Pr (ideal S ((mixed' W Good pc cz D u V).simulator encD blank) v lim Z₀) F) + hopErr k q n nO := by
  classical
  have hi := siteOf_inj hW hp
  rw [pr_eq_ex]
  have hg : ∀ a : α × Mid D, @ite ℝ≥0∞ (F a.1 ∧ ¬ a.2.flags.Any) (Classical.propDecidable _) 1 0 ≤ 1 := fun _ => by
    split_ifs <;> simp
  refine ((mean_second (bake_one _ _ _) hg).rt_le (mean_second (bake_two (renamer' W Good pc cz V.reg.left)
    (fun n s => outR W Good pc _ n s.2) _) hg) fun H =>
      hop_runs hz h _ hg _ (fun i => cost_bake (hc i) H) (runs_bake hq H)).trans (add_le_add (rt_mono ?_) le_rfl)
  refine le_of_eq_of_le (pr_eq_ex ..).symm ?_
  refine right_of (pointOf W) D u V _ _ v lim Z₀ F (fun n n' e => hi ?_) (fun _ _ e => by cases e)
    (fun n => hV.dom _ ⟨n, rfl⟩) (fun p n e => ?_) (fun n s H a ha => ?_) fun τ g g' t ha ho => ?_
  · simp only [pointOf, Prod.mk.injEq, Index.other.injEq] at e
    exact Prod.ext e.1.1 (Prod.ext e.1.2 e.2)
  · rw [pointOf, (hi.isPartialInv _ _).1 e]
  · unfold outR at ha
    split at ha
    · exact .inl (by simpa using ha)
    · rw [Comp.eval_bind, PMF.mem_support_bind_iff] at ha
      obtain ⟨_ | _, -, ha⟩ := ha
      · exact .inl (by simpa using ha)
      · exact .inr (by simpa [PMF.pure_map] using ha)
  · refine (Mix.book (hV.apart (fun p i ⟨n, e⟩ => by subst e; exact fun e => by cases e)
      fun x hx => ha x fun n => hx _ ⟨n, rfl⟩) hD (fun _ => ho) Z₀ F t).trans_eq ?_
    unfold idealProg
    congr 4
    funext q s; cases q <;> rfl

omit hz in
theorem mixed_costs' {a cl cs cf cLoad cStart cFin} {cc : SimQ → ℕ} (u)
    (hV : V.Costs (weight 14 (Sum.elim wTyped fun _ => 1)) a cc) (hk : cc (.key none) = 0)
    (hv : ∀ pk r, (S.validate pk r).QBound cLoad) (hs : ∀ sh r, (S.stored sh r).QBound cLoad)
    (h₁ : ∀ k t l, (D.start k t l).QBound cStart) (h₂ : ∀ st r, (D.finish st r).QBound cFin)
    (hl : ∀ l, cc (.load l) ≤ cl) (hst : ∀ j k t l, cc (.start j k t l) ≤ cs) (hf : ∀ j r, cc (.finish j r) ≤ cf) :
    (mixed' W Good pc cz D u V).Costs a (frontCost a cc 0 cl cs cf cLoad cStart cFin) :=
  final_costs D u _ _ (fun q s => ((renamer_costs _).1 q s.2).map _)
    (fun x s => (Cost.sim (renamer_costs _).2 (cost_reuse _ wTyped x s.1) s.2).map _) hV hk hv hs h₁ h₂ hl hst hf
end QF

namespace Mix
open QF
variable {T : Final.Setting C (Nz C c k)} {M : Reg Bytes} {V : Eng C c k RR M} {blank : Digest} {cv : ℕ}
  {cz : Z C c k QR → Option K}

theorem runs_compiled (hv : ∀ b, ((C.seeding (Nz C c k)).wValidate T.W b).QBound cv) (h0 : 0 < cv)
    {p : (Wd V blank).M.Prog α} {n}
    (h : Comp.Runs (tW (W := Wd V blank) (Sum.elim (fun _ => none) (Sum.elim (clsC cz) fun _ => none))
      (weight 1 (Sum.elim (wLoads cv) fun _ => 3))) none p n) (τ) :
    Comp.Runs (tI cz 1 fun _ => 1) none (compiled T V blank p τ) n := by
  refine ((Ran.of (runs_toProg h)).sim₁ (t' := tI cz 1 fun _ => 1) (I := fun _ => True) (Nat.le_refl 1)
    (fun x s _ => ⟨?_, .triv _⟩) trivial).1
  have z : ∀ {β n} {p : Comp (Z C c k QR) (RZ C c k QR RR) β}, p.QBound n →
      Comp.Runs (tI cz 1 fun _ => 1) none (liftR (liftL p) : ΩProg V β) n := fun h =>
    .of_cost (Cost.liftR (Cost.liftL h))
  rcases x with (_ | _) | ((_ | _ | b) | n) | _
  · refine .map ?_ _; exact .ask (by rfl) (by exact le_rfl)
  · refine .map ?_ _; exact .ask (by rfl) (by exact le_rfl)
  · exact (Fits.ask (RX' := SumR OpR (Wide (RZ C c k QR RR) (RB Bytes Block) Digest)) (y := .inr (.inl _))
      (by rfl) (by exact le_rfl)).map (·, s)
  · exact .pure _
  · refine .loud (z (Cost.map (Cost.liftL (Cost.subst (w := fun _ => 1) ?_ (Cost.liftR (hv b)))) _)) (one_mul _).ge
      (fun e => h0.ne' e.1) rfl
    rintro (_ | (_ | _ | _) | _) <;> first | exact Cost.ask _ | exact .pure _ _
  · refine .loud (n := 3) (z ?_) le_rfl (fun e => nomatch e.1) rfl
    dsimp only [one₀]; split
    · exact .pure _ _
    refine Cost.map ((qb_symbol ..).bind (m := 1) fun o => ?_) _
    cases o
    exacts [.pure _ _, (Cost.ask _).map _]
  · exact .quiet (.query _ _ (.inl (And.intro rfl rfl)) fun _ => .pure _)

theorem evalAt_memo {Ω : Type} {RΩ : Ω → Type} [∀ q, Nonempty (RΩ q)] {M : Reg Ω} {p : Quantum.Op RΩ M ⊕ Ω → Prop}
    (hp : ∀ o, ¬ p (.inl o)) (c : Prog RΩ M Ω RΩ α) (H) : evalAt (memo p c) H = evalAt c H := by
  unfold evalAt
  congr 1
  refine run_memo (H := fun | .inr x, _ => H x | .inl o, h => (hp o h).elim) ?_ c _
  rintro (o | x) h s
  exacts [(hp o h).elim, PMF.pure_map ..]

theorem run_congr {Ω : Type} {RΩ : Ω → Type} {_ : DecidableEq Ω} {_ : ∀ q, Fintype (RΩ q)} {_ : ∀ q, Nonempty (RΩ q)}
    {M : Reg Ω} {c c' : Prog RΩ M Ω RΩ α} (h : ∀ H, evalAt c H = evalAt c' H) :
    (qrom RΩ M).run c = (qrom RΩ M).run c' := by
  rw [qrom_run, qrom_run]
  exact out_congr_eval fun H => (eval_den ..).trans ((h _).trans (eval_den ..).symm)

variable {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C (Nz C c k) q)} {X : (C.suite (Nz C c k)).cl.Sim} {code : X.Code}
  {nameOf : Site → Option (QF.Name C)} {v : Bool} {u : ℕ} {lim : ℕ∞}
  {Z₀ : Env (qrom (RB Bytes Block) M) (fun _ => False) ℕ α} {qH qU qE qV qL qS qF Tl Tq : ℕ}
  (hz : ∀ x y a, cz x = some a → cz y = some a → x = y)
include hz

theorem claims_runs (F : Faithful T V) (hι : Lowers T ι) {a}
    (hk : k.Ok num(level) a) (hG : k.C.Good (P := P) = T.Good) (hp : 2 ^ num(fpBits) ≤ P.p)
    (hN : Naming T nameOf) (hZ : Bound Z₀ qH u qU qE qV qL qS qF)
    (hT : Comp.Runs (tI cz 1 fun _ => 1) none
      (compiled T V blank (judgedGame T V ι code blank nameOf v u lim Z₀ (unfitJ T.W T.Good ι)) []) Tl) :
    Pr (law₁ T V blank (judgedGame T V ι code blank nameOf v u lim Z₀ (unfitJ T.W T.Good ι)))
      (fun o => o.1.2.flags.bind ∨ o.1.2.flags.zero ∨ o.2 = true) ≤
      Claim.keyErr k.cv Tl + 9 * (Tl + 4 * qL + qS * (P.nMain + 1) : ℕ) ^ 3 / 2 ^ num(digestBits) := by
  refine le_trans ?_ (add_le_add le_rfl (Claim.badErr_le hp _))
  rw [show Tl + 4 * qL + qS * (P.nMain + 1) = Tl + 2 * qL + (2 * qL + qS * (P.nMain + 1)) by ring]
  unfold law₁ wOneP
  have hm := (hT.map Prod.fst).cost_memo_of (.inl (.act (.perm (.refl _)))) (by
      rintro (_ | x | _) (_ | y | _) a e e' <;> first | cases e | cases e' | skip
      rw [hz x y a e e'])
    (by rintro (_ | _ | _) e <;> first | exact le_rfl | exact absurd rfl e) fun _ => Iff.rfl
  have ev := evalAt_memo (p := fun x => (tI (M' := V.reg) (RΩ := Wide (RZ C c k QR RR) (RB Bytes Block) Digest)
    (Y := Bytes ⊕ Point) cz 1 fun _ => 1).cls x ≠ none) (fun _ e => e rfl)
    (Prod.fst <$> compiled T V blank (judgedGame T V ι code blank nameOf v u lim Z₀ (unfitJ T.W T.Good ι)) [])
  refine le_of_eq_of_le (congrArg (Pr · _) (run_congr ev).symm) ?_
  refine claims_wide (qL := qL) (qS := qS) (Claim.hyp hk hG) hm (·.1.2.loaded) (·.1.2.asked) _ fun G a ha => ?_
  erw [ev] at ha
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  have := runs_claims (code := code) (blank := blank) (v := v) (lim := lim) F hι hN hZ fun z => G (.inl z)
  refine EndsOn.run (P := fun a : (α × Mid (Dum T ι code)) × Bool =>
    a.1.2.flags.bind ∨ a.1.2.flags.zero ∨ a.2 = true → a.1.2.loaded.length ≤ qL ∧ a.1.2.asked.length ≤ qS ∧
      (Claim.Unsound _ _ (suspect (P := P) T a.1.2.loaded) ∨
        Claim.Bad _ (Claim.hasOn _ (listed T _ a.1.2.loaded a.1.2.asked)))) (EndsOn.map this) ?_ _ o ho
  rintro (x | z | x) s o ho
  · trivial
  · simp only [stepAt, PMF.pure_map, PMF.mem_support_pure_iff] at ho
    subst ho; rfl
  · trivial
omit hz

/-- The bound on the flags, with `Tl` runs of calls and `Tq` calls. -/
noncomputable def flagLite (P : Params) (cv : ℕ) (v : Bool) (p : ℝ≥0∞) (n Tl Tq qL qS qF : ℕ) : ℝ≥0∞ :=
  Claim.keyErr cv Tl + 9 * (Tl + 4 * qL + qS * (P.nMain + 1) : ℕ) ^ 3 / 2 ^ num(digestBits) +
  (qS * (qS * (P.blindTries * (2 ^ num(digestBits))⁻¹) + P.blindTries * (2 ^ 131)⁻¹) +
    if v then 513 / 512 * n * p + (Tq + qF : ℕ) ^ 3 / 2 ^ num(digestBits - 14) else 0)

variable (T) in
def FlagsLite (ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C (Nz C c k) q)) (v : Bool) (p : ℝ≥0∞) : Prop :=
  ∀ {QR K : Type} {RR : QR → Type} [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] {M : Reg Bytes}
    {V : Eng C c k RR M} (_ : Faithful T V) {X : (C.suite (Nz C c k)).cl.Sim} (code : X.Code) (blank nameOf)
    {α : Type} {Z₀ : Env (qrom (RB Bytes Block) M) (fun _ => False) ℕ α} {u lim} {n qH qU qE qV qL qS qF Tl Tq : ℕ}
    {cz : Z C c k QR → Option K}, (∀ x y a, cz x = some a → cz y = some a → x = y) →
    lim ≤ (n : ℕ∞) ∨ qF ≤ n → Naming T nameOf → Bound Z₀ qH u qU qE qV qL qS qF →
    Comp.Runs (tI cz 1 fun _ => 1) none
      (compiled T V blank (judgedGame T V ι code blank nameOf v u lim Z₀ (unfitJ T.W T.Good ι)) []) Tl →
    (compiled T V blank (judgedGame T V ι code blank nameOf v u lim Z₀ (unfitJ T.W T.Good ι)) []).Cost
      (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) Tq →
    Pr (law₁ T V blank (judgedGame T V ι code blank nameOf v u lim Z₀ (unfitJ T.W T.Good ι)))
      (fun o => let g := o.1.2.flags; g.odd ∨ g.bind ∨ g.reused ∨ g.dev ∨ g.zero ∨ o.2 = true) ≤
      flagLite P k.cv v p n Tl Tq qL qS qF

theorem flagsLite (hι : Lowers T ι) {a p} (hk : k.Ok num(level) a) (hG : k.C.Good (P := P) = T.Good)
    (hp : 2 ^ num(fpBits) ≤ P.p) (hC : C.Spreads)
    (hv : v → ((C.suite (Nz C c k)).SelSound p ∧ P.nChk ≠ 0) ∧ (2 ^ 64)⁻¹ ≤ p) : FlagsLite T ι v p := by
  intro QR K RR _ _ M V F X code blank nameOf α Z u lim n qH qU qE qV qL qS qF Tl Tq cz hz hl hN hZ hL hT
  have run : ∀ {F : _ → Prop} {δ}, (judgedGame T V ι code blank nameOf v u lim Z (unfitJ T.W T.Good ι)).Rare F δ →
      Pr (law₁ T V blank (judgedGame T V ι code blank nameOf v u lim Z (unfitJ T.W T.Good ι))) F ≤ δ := fun h =>
    Pr_bind_le _ _ _ fun _ _ => (Pr_map ..).le.trans ((((h.subst _).sim _ _).map _ fun _ => id) _ _ _)
  refine (Pr_mono _ (F := fun o => o.1.2.flags.odd ∨ (o.1.2.flags.bind ∨ o.1.2.flags.zero ∨ o.2 = true) ∨
    o.1.2.flags.reused ∨ o.1.2.flags.dev) fun o _ h => by
      clear hp; rcases h with h | h | h | h | h | h <;> simp only [h, true_or, or_true]).trans
    ((Pr_or _ (fun o : (_ × Mid _) × _ => o.1.2.flags.odd) _).trans ?_)
  rw [odd_zero F hι, zero_add]
  refine (Pr_or ..).trans (add_le_add (claims_runs hz F hι hk hG hp hN hZ hL) ((Pr_or ..).trans (add_le_add
    (run (reused_rareJ _ _ _ _ _ (reused_rare _ _ _ (setting_spread code T hC ι) u lim hZ.start
      fun _ _ _ => le_rfl) _)) ?_)))
  cases v
  · exact run fun _ g s => (pr_eq_zero fun o ho => ends_run dev_false g s o ho).le
  · exact (dev_le_of F hι (start_base F ·) (step_base hι) (hv rfl).1.1 (hv rfl).1.2 hl hZ hT).trans
      (devErr_le (hv rfl).2 _ _)
end Mix
end Final.Uc

namespace Suites
open Final Final.Uc.Mix Nizk
set_option maxRecDepth 8000
protected theorem _root_.Sylvanite.SuiteId.flagsLite (s : SuiteId) (ht : s.tagged) {v : Bool} (hv : v → s.verifiable) :
    FlagsLite s.setting (lazyRead s.setting.β) v (2 ^ s.e)⁻¹ :=
  flagsLite s.lowers s.keyOk s.good (by cases s <;> decide +kernel) s.spreads fun h =>
    ⟨⟨s.sel (hv h), by cases s <;> first | exact absurd (hv h) (by decide) | decide⟩,
      ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by cases s <;> decide))⟩
end Suites
end Sylvanite

import MoulinUnaided.Carries.Proof.Engine.RunInv
import MoulinUnaided.Carries.Proof.Engine.RunInvGrow
import MoulinUnaided.Carries.Proof.Shared.Plan
import MoulinUnaided.Proof.Shared.RunBase
open _root_.Common Common.Coin Shared.Circuit.Stock Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
open Moulin.Engine.Frame
variable {G : Setup} {F : Face G} {α β γ : Type}

section
variable (ρ : Rules G) (S : Moulin.Engine.Task G → Crs G) (μ : Mode F)
theorem answer_congrC {μ' : Mode F} {x : Move F} {w : World G}
    (h : Moulin.Engine.answerC ρ (strOf S x) μ x w = Moulin.Engine.answerC ρ (strOf S x) μ' x w) : answerC ρ S μ x w = answerC ρ S μ' x w := by
  by_cases hp : Peeks w x
  · obtain ⟨e, d, rfl, he⟩ := hp.coin; rw [answer_earlyC ρ S μ he, answer_earlyC ρ S μ' he]
  · rw [answer_lateC ρ S μ hp, answer_lateC ρ S μ' hp, h]
theorem answer_auditC (c : ℕ) (w : World G) : answerC ρ S μ (.audit c) w = Moulin.Engine.answerC ρ noStr μ (.audit c) w := rfl
theorem answer_gateC (c : ℕ) (v : F.W) (w : World G) : answerC ρ S μ (.pass c v) w = Moulin.Engine.answerC ρ noStr μ (.pass c v) w := rfl
theorem answer_startC {w : World G} {j : Party G} {t : Moulin.Engine.Task G} (h : w.Starts ρ j t) : answerC ρ S μ (.start j t) w =
    advance (decide ((honest t.old).head? = some j) && μ.exact w.runs.length) (drawn j) >>= fun
      | .inl x => (w.push (.fresh j t x)).settle μ w.runs.length (.fresh j t x) (μ.stepsC ρ (S t) w.runs.length j t x)
      | .inr _ => pure (none, w) :=
  (Moulin.Engine.answer_startC ρ (S t) μ h).trans (congrArg (_ >>= ·) (funext fun | .inl _ | .inr _ => rfl))
theorem answer_start_notC {w : World G} {j : Party G} {t : Moulin.Engine.Task G} (h : ¬ w.Starts ρ j t) :
    answerC ρ S μ (.start j t) w = pure (none, w) := Moulin.Engine.answer_start_notC ρ (S t) μ h
theorem answer_replyC {w : World G} {c : ℕ} {a : Run G} {e k} (r held off) (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k)) :
    answerC ρ S μ (.reply c r held off) w = if w.Admits c a e r then w.fourFor μ e a.dg >>= fun y =>
      y.2.settle μ c (y.2.heard μ a e r off) (k (y.2.got μ a e r held off y.1)) else pure (none, w.drop c a) :=
  Moulin.Engine.answer_replyC ρ noStr μ r held off ha hw
theorem answer_reply_idleC {w : World G} {c : ℕ} (r held off) (h : ∀ a ∈ w.runs[c]?, a.wait = none) :
    answerC ρ S μ (.reply c r held off) w = pure (none, w) := Moulin.Engine.answer_reply_idleC ρ noStr μ r held off h
theorem real_eqC (s : Crs G) : realC (F := F) ρ = Moulin.Engine.realC ρ s := rfl
end

section
variable (H : Bytes → Out) (U : Upper F) (ρ : Rules G) (S : Moulin.Engine.Task G → Crs G) (μ : Mode F)
def lawMoveC (x : Move F) (w : World G) (u : U.σ) : PMF ((x.Reply × World G) × U.σ) := lawU H U (answerC ρ S μ x w) u
theorem lawMove_lateC {x : Move F} {w : World G} (h : ¬ Peeks w x) (u : U.σ) :
    lawMoveC H U ρ S μ x w u = Moulin.Engine.lawMoveC H U ρ (strOf S x) μ x w u := by rw [lawMoveC, answer_lateC ρ S μ h]; rfl
theorem lawMove_earlyC {e : Echo} {d : Digest G} {w : World G} (h : Early w e d) (u : U.σ) :
    lawMoveC H U ρ S μ (.coin e d) w u = .pure ((some (w.coin e d, 0), w), u) := by
  rw [lawMoveC, answer_earlyC ρ S μ h]; rfl
def earnsC (φ : Payoff U α) (A : Att F α) (w : World G) (u : U.σ) : ℝ≥0∞ :=
  mean (lawU H U (A.serve (answerC ρ S μ) w) u) fun r => φ r.1.1 r.1.2 r.2
variable (φ : Payoff U α)
theorem earns_retC (f : α) (w : World G) (u : U.σ) : earnsC H U ρ S μ φ (.ret f) w u = φ f w u :=
  mean_pure _ _
theorem earns_coinC (n : ℕ) (k : Fin (n + 1) → Att F α) (w : World G) (u : U.σ) : earnsC H U ρ S μ φ (.coin n k) w u =
    mean (PMF.uniformOfFintype (Fin (n + 1))) fun i => earnsC H U ρ S μ φ (k i) w u := by
  show mean (lawU H U (.coin n fun i => (k i).serve _ w) u) _ = _
  rw [lawU_coin, mean_bind]; rfl
theorem earns_askC (x : Move F) (K : x.Reply → Att F α) (w : World G) (u : U.σ) : earnsC H U ρ S μ φ (.ask x K) w u =
    mean (lawMoveC H U ρ S μ x w u) fun r => earnsC H U ρ S μ φ (K r.1.1) r.1.2 r.2 := by
  show mean (lawU H U (answerC ρ S μ x w >>= fun r => (K r.1).serve _ r.2) u) _ = _
  rw [lawU_bind, mean_bind]; rfl
theorem earns_addC (φ' : Payoff U α) (A : Att F α) (w : World G) (u : U.σ) :
    earnsC H U ρ S μ (fun f w u => φ f w u + φ' f w u) A w u = earnsC H U ρ S μ φ A w u + earnsC H U ρ S μ φ' A w u :=
  mean_add _ _ _
theorem earns_le_oneC (h : ∀ f w u, φ f w u ≤ 1) (A : Att F α) (w : World G) (u : U.σ) : earnsC H U ρ S μ φ A w u ≤ 1 :=
  mean_le_one _ fun _ => h _ _ _
end

section
variable (ν : Naming G) (H : Bytes → Out) (U : Upper F) (ρ : Rules G) (s : Crs ν.N) (𝒜 : Adv F ν α) (event : α → U.σ → Prop)
def onPlantC (μ : Crs ν.N → Trapdoor ν.N → Mode F) (φ : Payoff U α) (s : Crs ν.N) : ℝ≥0∞ :=
  mean (distM H U.init) fun r => mean (plantLaw ν.N) fun π =>
    earnsC H U ρ (ν.str (s.withTrapdoor π)) (μ (s.withTrapdoor π) π) φ (𝒜 r.1 (s.withTrapdoor π)) .empty r.2
theorem mean_playC (μ : Crs ν.N → Trapdoor ν.N → Mode F) (g : (α × World G) × U.σ → ℝ≥0∞) :
    mean (distM H (U.play fun k => do let π ← trapdoors ν; runsC ν ρ (s.withTrapdoor π) (μ (s.withTrapdoor π) π) 𝒜 k)) g =
      mean (distM H U.init) fun r => mean (plantLaw ν.N) fun π =>
        mean (lawU H U ((𝒜 r.1 (s.withTrapdoor π)).serve (answerC ρ (ν.str (s.withTrapdoor π)) (μ (s.withTrapdoor π) π)) .empty) r.2) g := by
  rw [Upper.play, lawM_bind, mean_bind]
  refine congrArg _ (funext fun r => ?_)
  show mean (lawU H U (trapdoors ν >>= _) r.2) g = _
  rw [lawU_bind, lawU_planting, PMF.bind_map, mean_bind]; rfl
theorem solve_eqC (i : ℕ) (back : Bool) (own : Code G) : distM H (solveC ν ρ 𝒜 U event i back s own) true =
    onPlantC ν H U ρ 𝒜 (fun s π => hybridC ρ (ν.str s) (ν.keys π) i own back)
      (fun f w u => if event f u ∧ i ∈ w.passed then 1 else 0) s := by
  rw [solveC, lawM_true]
  have := mean_playC ν H U ρ s 𝒜 (fun s π => hybridC ρ (ν.str s) (ν.keys π) i own back)
    (fun r => if event r.1.1 r.2 ∧ i ∈ r.1.2.passed then 1 else 0)
  refine (Eq.trans ?_ this).trans rfl
  congr 1; funext r; obtain ⟨⟨f, v⟩, w⟩ := r; exact lawM_pure_true H _
theorem won_eqC (i : ℕ) (back : Bool) (own : Code G) : wonC ν H ρ 𝒜 U event i back own = (mean (lawH 0 crs)
    (onPlantC ν H U ρ 𝒜 (fun s π => hybridC ρ (ν.str s) (ν.keys π) i own back)
      fun f w u => if event f u ∧ i ∈ w.passed then 1 else 0)).toReal := by
  rw [wonC, PrM, lawM_true, lawM_string]
  exact congrArg _ (congrArg _ (funext fun s => solve_eqC ν H U ρ s 𝒜 event i back own))
theorem planted_eqC (μ : Crs ν.N → Trapdoor ν.N → Mode F) : plantedC ν H ρ 𝒜 U event μ =
    (mean (lawH 0 crs) (onPlantC ν H U ρ 𝒜 μ fun f _ u => if event f u then 1 else 0)).toReal := by
  rw [plantedC, PrM, lawM_true, lawM_string]
  refine congrArg _ (congrArg _ (funext fun s => ?_))
  rw [lawM_true]
  refine (Eq.trans ?_ (mean_playC ν H U ρ s 𝒜 μ fun r => if event r.1.1 r.2 then 1 else 0)).trans rfl
  congr 1; funext r; obtain ⟨⟨f, v⟩, w⟩ := r; exact lawM_pure_true H _
end

variable (ρ : Rules G) (S : Moulin.Engine.Task G → Crs G) (μ : Mode F) in
inductive MovesC : Move F → World G → World G → Prop
  | stay (x w) : MovesC x w w
  | start {w j t x y} : w.Starts ρ j t →
      x ∈ (lawD (decide ((honest t.old).head? = some j) && μ.exact w.runs.length) (drawn j)).support →
      Next (μ.stepsC ρ (S t) w.runs.length j t x).run y →
      MovesC (.start j t) w ((w.push (.fresh j t x)).after μ w.runs.length (.fresh j t x) y).2
  | reply {w c a e k r held off g w' y} : w.runs[c]? = some a → a.wait = some (e, k) → w.Admits c a e r →
      (if e = some .four then w.Fourth a.dg g w' else g = 0 ∧ w' = w) → Next (k (w'.got μ a e r held off g)).run y →
      MovesC (.reply c r held off) w (w'.after μ c (w'.heard μ a e r off) y).2
  | refuse {w c a r held off} : w.runs[c]? = some a → a.wait.isSome → MovesC (.reply c r held off) w (w.drop c a)
  | audit {w c a} : w.runs[c]? = some a → a.kept = none → MovesC (.audit c) w (w.drop c a)
  | four {w d g w'} : (d.1.new \ G.C).Nonempty → w.Tagged .four d → w.NearTagged .one d.rid →
      w.Fourth d g w' → MovesC (.coin .four d) w w'
  | pass {w c a v} : w.runs[c]? = some a → a.Leads → a.kept.isSome → c ∉ w.passed → w.Tagged .final a.dg →
      MovesC (.pass c v) w { w with passed := c :: w.passed }
variable {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {μ : Mode F} {H : Bytes → Out} {U : Upper F}
theorem MovesC.base {x : Move F} {w w'} (h : MovesC ρ S μ x w w') : Moulin.Engine.MovesC ρ (strOf S x) μ x w w' := by
  cases h with
  | stay => exact .stay _ _
  | start h1 h2 h3 => exact .start h1 h2 h3
  | reply h1 h2 h3 h4 h5 => exact .reply h1 h2 h3 h4 h5
  | refuse h1 h2 => exact .refuse h1 h2
  | audit h1 h2 => exact .audit h1 h2
  | four h1 h2 h3 h4 => exact .four h1 h2 h3 h4
  | pass h1 h2 h3 h4 h5 => exact .pass h1 h2 h3 h4 h5
theorem MovesC.of_base {x : Move F} {w w'} (h : Moulin.Engine.MovesC ρ (strOf S x) μ x w w') : MovesC ρ S μ x w w' := by
  generalize e : strOf S x = s at h
  cases h with
  | stay => exact .stay _ _
  | start h1 h2 h3 => subst e; exact .start h1 h2 h3
  | reply h1 h2 h3 h4 h5 => exact .reply h1 h2 h3 h4 h5
  | refuse h1 h2 => exact .refuse h1 h2
  | audit h1 h2 => exact .audit h1 h2
  | four h1 h2 h3 h4 => exact .four h1 h2 h3 h4
  | pass h1 h2 h3 h4 h5 => exact .pass h1 h2 h3 h4 h5
theorem moves_of_lawC {x : Move F} {w u r} (h : r ∈ (lawMoveC H U ρ S μ x w u).support) : MovesC ρ S μ x w r.1.2 := by
  by_cases hp : Peeks w x
  · obtain ⟨e, d, rfl, he⟩ := hp.coin
    rw [lawMove_earlyC H U ρ S μ he, PMF.mem_support_pure_iff] at h
    rw [h]; exact .stay _ _
  · exact .of_base (Moulin.Engine.moves_of_lawC (lawMove_lateC H U ρ S μ hp u ▸ h))
theorem MovesC.grows {x : Move F} {w w'} (h : MovesC ρ S μ x w w') : w.Grows w' := h.base.grows
theorem MovesC.length {x : Move F} {w w'} (h : MovesC ρ S μ x w w') : w.runs.length ≤ w'.runs.length := h.base.length
theorem MovesC.new {x : Move F} {w w'} {c : ℕ} {a : Run G} (h : MovesC ρ S μ x w w') (hc : w.runs.length ≤ c)
    (ha : w'.runs[c]? = some a) : c = w.runs.length ∧ x = .start a.party a.dg.1 ∧ w.Starts ρ a.party a.dg.1 := h.base.new hc ha
theorem MovesC.sane {x : Move F} {w w' : World G} (hm : MovesC ρ S μ x w w') (h : w.Sane ρ) : w'.Sane ρ := h.movesC hm.base
variable (ρ S μ) in
inductive ReachC : World G → Prop
  | empty (h : ρ.Ok) : ReachC .empty
  | step {x w w'} : ReachC w → MovesC ρ S μ x w w' → ReachC w'
theorem ReachC.ok {w : World G} (h : ReachC ρ S μ w) : ρ.Ok := by
  induction h with
  | empty h => exact h
  | step _ _ ih => exact ih
theorem ReachC.sane {w : World G} (h : ReachC ρ S μ w) : w.Sane ρ := by
  induction h with
  | empty => exact sane_empty
  | step _ hm ih => exact hm.sane ih

variable {φ φ' : Payoff U α}
theorem earns_monoC {I : World G → Prop} (hI : ∀ x w w', I w → MovesC ρ S μ x w w' → I w')
    (h : ∀ f w u, I w → φ f w u ≤ φ' f w u) (A : Att F α) {w} (hw : I w) (u) :
    earnsC H U ρ S μ φ A w u ≤ earnsC H U ρ S μ φ' A w u := by
  induction A generalizing w u with
  | ret f => rw [earns_retC, earns_retC]; exact h f w u hw
  | coin n k ih => rw [earns_coinC, earns_coinC]; exact mean_mono _ fun i _ => ih i hw u
  | ask x K ih => rw [earns_askC, earns_askC]; exact mean_mono _ fun r hr => ih _ (hI x w _ hw (moves_of_lawC hr)) _
theorem earns_leC {I : World G → Prop} (hI : ∀ x w w', I w → MovesC ρ S μ x w w' → I w') {c : ℝ≥0∞}
    (h : ∀ f w u, I w → φ f w u ≤ c) (A : Att F α) {w} (hw : I w) (u) : earnsC H U ρ S μ φ A w u ≤ c :=
  (earns_monoC (φ' := fun _ _ _ => c) hI h A hw u).trans (mean_const _ c).le
theorem earns_coupleC {μ' : Mode F} {Lost : World G → Prop} {T : World G → U.σ → World G → U.σ → Prop}
    (hL : ∀ x w w', Lost w → MovesC ρ S μ x w w' → Lost w') (h0 : ∀ f w u, Lost w → φ f w u = 0)
    (hφ : ∀ f w u w' u', T w u w' u' → φ f w u ≤ φ' f w' u')
    (hT : ∀ x w u w' u', T w u w' u' → ∀ g g' : x.Reply → World G → U.σ → ℝ≥0∞,
      (∀ r v t v' t', T v t v' t' → g r v t ≤ g' r v' t') → (∀ r v t, Lost v → g r v t = 0) →
      mean (lawMoveC H U ρ S μ x w u) (fun r => g r.1.1 r.1.2 r.2) ≤
        mean (lawMoveC H U ρ S μ' x w' u') fun r => g' r.1.1 r.1.2 r.2)
    (A : Att F α) {w u w' u'} (h : T w u w' u') : earnsC H U ρ S μ φ A w u ≤ earnsC H U ρ S μ' φ' A w' u' := by
  induction A generalizing w u w' u' with
  | ret f => rw [earns_retC, earns_retC]; exact hφ f w u w' u' h
  | coin n k ih => rw [earns_coinC, earns_coinC]; exact mean_mono _ fun i _ => ih i h
  | ask x K ih =>
    rw [earns_askC, earns_askC]
    exact hT x w u w' u' h (fun r v t => earnsC H U ρ S μ φ (K r) v t) (fun r v t => earnsC H U ρ S μ' φ' (K r) v t)
      (fun r _ _ _ _ h => ih r h) fun r v t hv => le_zero_iff.1 (earns_leC hL (fun f w u h => (h0 f w u h).le) _ hv t)
end MoulinUnaided.Engine.Shared

import Block.Engine.Proof.RunInv
import Block.Engine.Proof.Shared.Plan
open _root_.Common Common.Coin Shared.Circuit.Stock Moulin.Base MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (q)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Shared
open Classical Finset
open scoped ENNReal
open MoulinBlock.Engine.Frame
variable {G : Setup} {F : Face G} {α β γ : Type}

theorem Peeks.coin {w : World G} {x : Move F} (h : Peeks w x) : ∃ e d, x = .coin e d ∧ Early w e d := by
  cases x <;> first | exact ⟨_, _, rfl, h⟩ | exact h.elim
section
variable (ρ : Rules G) (S : Task G → Crs G) (μ : Mode F)
theorem answer_congr {μ' : Mode F} {x : Move F} {w : World G}
    (h : MoulinBlock.Engine.answer ρ (strOf S x) μ x w = MoulinBlock.Engine.answer ρ (strOf S x) μ' x w) : answer ρ S μ x w = answer ρ S μ' x w := by
  by_cases hp : Peeks w x
  · obtain ⟨e, d, rfl, he⟩ := hp.coin; rw [answer_early ρ S μ he, answer_early ρ S μ' he]
  · rw [answer_late ρ S μ hp, answer_late ρ S μ' hp, h]
theorem answer_base (x : F.Q) (w : World G) : answer ρ S μ (.base x) w = MoulinBlock.Engine.answer ρ noStr μ (.base x) w := rfl
theorem answer_audit (c : ℕ) (w : World G) : answer ρ S μ (.audit c) w = MoulinBlock.Engine.answer ρ noStr μ (.audit c) w := rfl
theorem answer_gate (c : ℕ) (v : F.W) (w : World G) : answer ρ S μ (.pass c v) w = MoulinBlock.Engine.answer ρ noStr μ (.pass c v) w := rfl
theorem answer_look (w : World G) : answer ρ S μ .look w = MoulinBlock.Engine.answer ρ noStr μ .look w := rfl
theorem answer_start {w : World G} {j : Party G} {t : Task G} (h : w.Starts ρ j t) : answer ρ S μ (.start j t) w =
    advance (decide ((honest t.old).head? = some j) && μ.exact w.runs.length) (drawn j (ρ.lay t).block) >>= fun
      | .inl x => (w.push (.fresh j t x)).settle μ w.runs.length (.fresh j t x) (μ.steps ρ (S t) w.runs.length j t x)
      | .inr _ => pure (none, w) :=
  (MoulinBlock.Engine.answer_start ρ (S t) μ h).trans (congrArg (_ >>= ·) (funext fun | .inl _ | .inr _ => rfl))
theorem answer_start_not {w : World G} {j : Party G} {t : Task G} (h : ¬ w.Starts ρ j t) :
    answer ρ S μ (.start j t) w = pure (none, w) := MoulinBlock.Engine.answer_start_not ρ (S t) μ h
theorem answer_reply {w : World G} {c : ℕ} {a : Run G} {e k} (r held off) (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k)) :
    answer ρ S μ (.reply c r held off) w = if w.Admits c a e r then w.fourFor μ e a.dg >>= fun y =>
      y.2.settle μ c (y.2.heard μ a e r off) (k (y.2.got μ a e r held off y.1)) else pure (none, w.drop c a) :=
  MoulinBlock.Engine.answer_reply ρ noStr μ r held off ha hw
theorem answer_reply_idle {w : World G} {c : ℕ} (r held off) (h : ∀ a ∈ w.runs[c]?, a.wait = none) :
    answer ρ S μ (.reply c r held off) w = pure (none, w) := MoulinBlock.Engine.answer_reply_idle ρ noStr μ r held off h
theorem real_eq (s : Crs G) : real (F := F) ρ = MoulinBlock.Engine.real ρ s := rfl
end

section
variable (H : Bytes → Out) (U : Upper F) {N : Setup}
def Leaves (p : Mid F β) (q : PartyProg N β) : Prop := ∀ u, lawU H U p u = (lawD true q).map (·, u)
variable {H U}
theorem Leaves.pure (b : β) : Leaves H U (Pure.pure b) (Pure.pure b : PartyProg N β) := fun u => by
  rw [lawU_pure, lawD_pure, PMF.pure_map]
theorem Leaves.bind {p : Mid F β} {q : PartyProg N β} {f : β → Mid F γ} {f' : β → PartyProg N γ} (hp : Leaves H U p q)
    (hf : ∀ a, Leaves H U (f a) (f' a)) : Leaves H U (p >>= f) (q >>= f') := fun u => by
  rw [lawU_bind, hp, lawD_bind, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun a => hf a u)
theorem Leaves.map {p : Mid F β} {q : PartyProg N β} (hp : Leaves H U p q) (f : β → γ) : Leaves H U (f <$> p) (f <$> q) :=
  hp.bind fun _ => .pure _
theorem Leaves.each {n : ℕ} {f : Fin n → Mid F β} {f' : Fin n → PartyProg N β} (h : ∀ i, Leaves H U (f i) (f' i)) :
    Leaves H U (Common.each n f) (Common.each n f') := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun a => (ih fun i => h i.succ).bind fun v => .pure _
theorem Leaves.family {ι : Type} [Fintype ι] {p : ι → Mid F β} {p' : ι → PartyProg N β} (h : ∀ i, Leaves H U (p i) (p' i)) :
    Leaves H U (Moulin.Engine.family p) (Moulin.Engine.family p') := (Leaves.each fun _ => h _).map _
theorem Leaves.elt (d : ℕ) {p : Mid F ℤ} {p' : PartyProg N ℤ} (h : Leaves H U p p') : Leaves H U (Moulin.Engine.elt d p) (Moulin.Engine.elt d p') :=
  (Leaves.each fun _ => h).map _
theorem Leaves.draw (l : Moulin.Engine.Dist) : Leaves H U (Coin.call (Top.draw true l)) (MoulinBlock.Engine.draw (G := N) l) := fun u => by
  rw [lawU_draw, lawD_draw]
end
attribute [local irreducible] elt family in
theorem lawU_planting (ν : Naming G) (H : Bytes → Out) (U : Upper F) (u : U.σ) :
    lawU H U (trapdoors ν) u = (plantLaw ν.N).map (·, u) := by
  have g : Leaves H U (family fun _ : Fin 6 => elt 16 (Coin.call (Top.draw true (.around 3.2 0))))
      (family fun _ : Fin 6 => hard (G := ν.N) 16) := .family fun _ => .elt 16 (.draw _)
  unfold trapdoors plantLaw
  exact Leaves.family (fun _ => .family fun _ => g.bind fun _ => g.bind fun _ => .pure _) u
theorem rings_str (ν : Naming G) {s : Crs ν.N} (h : s.Rings) (t : Task G) : (ν.str s t).Rings := ⟨h.1, fun _ => h.2 _⟩

section
variable (H : Bytes → Out) (U : Upper F) (ρ : Rules G) (S : Task G → Crs G) (μ : Mode F)
def lawMove (x : Move F) (w : World G) (u : U.σ) : PMF ((x.Reply × World G) × U.σ) := lawU H U (answer ρ S μ x w) u
theorem lawMove_late {x : Move F} {w : World G} (h : ¬ Peeks w x) (u : U.σ) :
    lawMove H U ρ S μ x w u = MoulinBlock.Engine.lawMove H U ρ (strOf S x) μ x w u := by rw [lawMove, answer_late ρ S μ h]; rfl
theorem lawMove_early {e : Echo} {d : Digest G} {w : World G} (h : Early w e d) (u : U.σ) :
    lawMove H U ρ S μ (.coin e d) w u = .pure ((some (w.coin e d, 0), w), u) := by
  rw [lawMove, answer_early ρ S μ h]; rfl
def earns (φ : Payoff U α) (A : Att F α) (w : World G) (u : U.σ) : ℝ≥0∞ :=
  mean (lawU H U (A.serve (answer ρ S μ) w) u) fun r => φ r.1.1 r.1.2 r.2
variable (φ : Payoff U α)
theorem earns_ret (f : α) (w : World G) (u : U.σ) : earns H U ρ S μ φ (.ret f) w u = φ f w u :=
  mean_pure _ _
theorem earns_coin (n : ℕ) (k : Fin (n + 1) → Att F α) (w : World G) (u : U.σ) : earns H U ρ S μ φ (.coin n k) w u =
    mean (PMF.uniformOfFintype (Fin (n + 1))) fun i => earns H U ρ S μ φ (k i) w u := by
  show mean (lawU H U (.coin n fun i => (k i).serve _ w) u) _ = _
  rw [lawU_coin, mean_bind]; rfl
theorem earns_ask (x : Move F) (K : x.Reply → Att F α) (w : World G) (u : U.σ) : earns H U ρ S μ φ (.ask x K) w u =
    mean (lawMove H U ρ S μ x w u) fun r => earns H U ρ S μ φ (K r.1.1) r.1.2 r.2 := by
  show mean (lawU H U (answer ρ S μ x w >>= fun r => (K r.1).serve _ r.2) u) _ = _
  rw [lawU_bind, mean_bind]; rfl
theorem earns_add (φ' : Payoff U α) (A : Att F α) (w : World G) (u : U.σ) :
    earns H U ρ S μ (fun f w u => φ f w u + φ' f w u) A w u = earns H U ρ S μ φ A w u + earns H U ρ S μ φ' A w u :=
  mean_add _ _ _
theorem earns_le_one (h : ∀ f w u, φ f w u ≤ 1) (A : Att F α) (w : World G) (u : U.σ) : earns H U ρ S μ φ A w u ≤ 1 :=
  mean_le_one _ fun _ => h _ _ _
end

section
variable (ν : Naming G) (H : Bytes → Out) (U : Upper F) (ρ : Rules G) (s : Crs ν.N) (𝒜 : Adv F ν α) (event : α → U.σ → Prop)
def onPlant (μ : Crs ν.N → Trapdoor ν.N → Mode F) (φ : Payoff U α) (s : Crs ν.N) : ℝ≥0∞ :=
  mean (distM H U.init) fun r => mean (plantLaw ν.N) fun π =>
    earns H U ρ (ν.str (s.withTrapdoor π)) (μ (s.withTrapdoor π) π) φ (𝒜 r.1 (s.withTrapdoor π)) .empty r.2
theorem mean_play (μ : Crs ν.N → Trapdoor ν.N → Mode F) (g : (α × World G) × U.σ → ℝ≥0∞) :
    mean (distM H (U.play fun k => do let π ← trapdoors ν; runs ν ρ (s.withTrapdoor π) (μ (s.withTrapdoor π) π) 𝒜 k)) g =
      mean (distM H U.init) fun r => mean (plantLaw ν.N) fun π =>
        mean (lawU H U ((𝒜 r.1 (s.withTrapdoor π)).serve (answer ρ (ν.str (s.withTrapdoor π)) (μ (s.withTrapdoor π) π)) .empty) r.2) g := by
  rw [Upper.play, lawM_bind, mean_bind]
  refine congrArg _ (funext fun r => ?_)
  show mean (lawU H U (trapdoors ν >>= _) r.2) g = _
  rw [lawU_bind, lawU_planting, PMF.bind_map, mean_bind]; rfl
theorem solve_eq (i : ℕ) (back : Bool) (own : Code G) : distM H (solve ν ρ 𝒜 U event i back s own) true =
    onPlant ν H U ρ 𝒜 (fun s π => hybrid ρ (ν.str s) (ν.keys π) i own back)
      (fun f w u => if event f u ∧ i ∈ w.passed then 1 else 0) s := by
  rw [solve, lawM_true]
  have := mean_play ν H U ρ s 𝒜 (fun s π => hybrid ρ (ν.str s) (ν.keys π) i own back)
    (fun r => if event r.1.1 r.2 ∧ i ∈ r.1.2.passed then 1 else 0)
  refine (Eq.trans ?_ this).trans rfl
  congr 1; funext r; obtain ⟨⟨f, v⟩, w⟩ := r; exact lawM_pure_true H _
theorem won_eq (i : ℕ) (back : Bool) (own : Code G) : won ν H ρ 𝒜 U event i back own = (mean (lawH 0 crs)
    (onPlant ν H U ρ 𝒜 (fun s π => hybrid ρ (ν.str s) (ν.keys π) i own back)
      fun f w u => if event f u ∧ i ∈ w.passed then 1 else 0)).toReal := by
  rw [won, PrM, lawM_true, lawM_string]
  exact congrArg _ (congrArg _ (funext fun s => solve_eq ν H U ρ s 𝒜 event i back own))
theorem planted_eq (μ : Crs ν.N → Trapdoor ν.N → Mode F) : planted ν H ρ 𝒜 U event μ =
    (mean (lawH 0 crs) (onPlant ν H U ρ 𝒜 μ fun f _ u => if event f u then 1 else 0)).toReal := by
  rw [planted, PrM, lawM_true, lawM_string]
  refine congrArg _ (congrArg _ (funext fun s => ?_))
  rw [lawM_true]
  refine (Eq.trans ?_ (mean_play ν H U ρ s 𝒜 μ fun r => if event r.1.1 r.2 then 1 else 0)).trans rfl
  congr 1; funext r; obtain ⟨⟨f, v⟩, w⟩ := r; exact lawM_pure_true H _
end

variable (ρ : Rules G) (S : Task G → Crs G) (μ : Mode F) in
inductive Moves : Move F → World G → World G → Prop
  | stay (x w) : Moves x w w
  | start {w j t x y} : w.Starts ρ j t →
      x ∈ (lawD (decide ((honest t.old).head? = some j) && μ.exact w.runs.length) (drawn j (ρ.lay t).block)).support →
      Next (μ.steps ρ (S t) w.runs.length j t x).run y →
      Moves (.start j t) w ((w.push (.fresh j t x)).after μ w.runs.length (.fresh j t x) y).2
  | reply {w c a e k r held off g w' y} : w.runs[c]? = some a → a.wait = some (e, k) → w.Admits c a e r →
      (if e = some .four then w.Fourth a.dg g w' else g = 0 ∧ w' = w) → Next (k (w'.got μ a e r held off g)).run y →
      Moves (.reply c r held off) w (w'.after μ c (w'.heard μ a e r off) y).2
  | refuse {w c a r held off} : w.runs[c]? = some a → a.wait.isSome → Moves (.reply c r held off) w (w.drop c a)
  | audit {w c a} : w.runs[c]? = some a → a.kept = none → Moves (.audit c) w (w.drop c a)
  | four {w d g w'} : (d.1.new \ G.C).Nonempty → w.Tagged .four d → w.NearTagged .one d.rid →
      w.Fourth d g w' → Moves (.coin .four d) w w'
  | pass {w c a v} : w.runs[c]? = some a → a.Leads → a.kept.isSome → c ∉ w.passed → w.Tagged .final a.dg →
      Moves (.pass c v) w { w with passed := c :: w.passed }
variable {ρ : Rules G} {S : Task G → Crs G} {μ : Mode F} {H : Bytes → Out} {U : Upper F}
theorem Moves.base {x : Move F} {w w'} (h : Moves ρ S μ x w w') : MoulinBlock.Engine.Moves ρ (strOf S x) μ x w w' := by
  cases h with
  | stay => exact .stay _ _
  | start h1 h2 h3 => exact .start h1 h2 h3
  | reply h1 h2 h3 h4 h5 => exact .reply h1 h2 h3 h4 h5
  | refuse h1 h2 => exact .refuse h1 h2
  | audit h1 h2 => exact .audit h1 h2
  | four h1 h2 h3 h4 => exact .four h1 h2 h3 h4
  | pass h1 h2 h3 h4 h5 => exact .pass h1 h2 h3 h4 h5
theorem Moves.of_base {x : Move F} {w w'} (h : MoulinBlock.Engine.Moves ρ (strOf S x) μ x w w') : Moves ρ S μ x w w' := by
  generalize e : strOf S x = s at h
  cases h with
  | stay => exact .stay _ _
  | start h1 h2 h3 => subst e; exact .start h1 h2 h3
  | reply h1 h2 h3 h4 h5 => exact .reply h1 h2 h3 h4 h5
  | refuse h1 h2 => exact .refuse h1 h2
  | audit h1 h2 => exact .audit h1 h2
  | four h1 h2 h3 h4 => exact .four h1 h2 h3 h4
  | pass h1 h2 h3 h4 h5 => exact .pass h1 h2 h3 h4 h5
theorem moves_of_law {x : Move F} {w u r} (h : r ∈ (lawMove H U ρ S μ x w u).support) : Moves ρ S μ x w r.1.2 := by
  by_cases hp : Peeks w x
  · obtain ⟨e, d, rfl, he⟩ := hp.coin
    rw [lawMove_early H U ρ S μ he, PMF.mem_support_pure_iff] at h
    rw [h]; exact .stay _ _
  · exact .of_base (MoulinBlock.Engine.moves_of_law (lawMove_late H U ρ S μ hp u ▸ h))
theorem Moves.grows {x : Move F} {w w'} (h : Moves ρ S μ x w w') : w.Grows w' := h.base.grows
theorem Moves.length {x : Move F} {w w'} (h : Moves ρ S μ x w w') : w.runs.length ≤ w'.runs.length := h.base.length
theorem Moves.new {x : Move F} {w w'} {c : ℕ} {a : Run G} (h : Moves ρ S μ x w w') (hc : w.runs.length ≤ c)
    (ha : w'.runs[c]? = some a) : c = w.runs.length ∧ x = .start a.party a.dg.1 ∧ w.Starts ρ a.party a.dg.1 := h.base.new hc ha
theorem Moves.sane {x : Move F} {w w' : World G} (hm : Moves ρ S μ x w w') (h : w.Sane ρ) : w'.Sane ρ := h.moves hm.base
variable (ρ S μ) in
inductive Reach : World G → Prop
  | empty (h : ρ.Ok) : Reach .empty
  | step {x w w'} : Reach w → Moves ρ S μ x w w' → Reach w'
theorem Reach.ok {w : World G} (h : Reach ρ S μ w) : ρ.Ok := by
  induction h with
  | empty h => exact h
  | step _ _ ih => exact ih
theorem Reach.sane {w : World G} (h : Reach ρ S μ w) : w.Sane ρ := by
  induction h with
  | empty => exact sane_empty
  | step _ hm ih => exact hm.sane ih

variable {φ φ' : Payoff U α}
theorem earns_mono {I : World G → Prop} (hI : ∀ x w w', I w → Moves ρ S μ x w w' → I w')
    (h : ∀ f w u, I w → φ f w u ≤ φ' f w u) (A : Att F α) {w} (hw : I w) (u) :
    earns H U ρ S μ φ A w u ≤ earns H U ρ S μ φ' A w u := by
  induction A generalizing w u with
  | ret f => rw [earns_ret, earns_ret]; exact h f w u hw
  | coin n k ih => rw [earns_coin, earns_coin]; exact mean_mono _ fun i _ => ih i hw u
  | ask x K ih => rw [earns_ask, earns_ask]; exact mean_mono _ fun r hr => ih _ (hI x w _ hw (moves_of_law hr)) _
theorem earns_le {I : World G → Prop} (hI : ∀ x w w', I w → Moves ρ S μ x w w' → I w') {c : ℝ≥0∞}
    (h : ∀ f w u, I w → φ f w u ≤ c) (A : Att F α) {w} (hw : I w) (u) : earns H U ρ S μ φ A w u ≤ c :=
  (earns_mono (φ' := fun _ _ _ => c) hI h A hw u).trans (mean_const _ c).le
theorem earns_couple {μ' : Mode F} {Lost : World G → Prop} {T : World G → U.σ → World G → U.σ → Prop}
    (hL : ∀ x w w', Lost w → Moves ρ S μ x w w' → Lost w') (h0 : ∀ f w u, Lost w → φ f w u = 0)
    (hφ : ∀ f w u w' u', T w u w' u' → φ f w u ≤ φ' f w' u')
    (hT : ∀ x w u w' u', T w u w' u' → ∀ g g' : x.Reply → World G → U.σ → ℝ≥0∞,
      (∀ r v t v' t', T v t v' t' → g r v t ≤ g' r v' t') → (∀ r v t, Lost v → g r v t = 0) →
      mean (lawMove H U ρ S μ x w u) (fun r => g r.1.1 r.1.2 r.2) ≤
        mean (lawMove H U ρ S μ' x w' u') fun r => g' r.1.1 r.1.2 r.2)
    (A : Att F α) {w u w' u'} (h : T w u w' u') : earns H U ρ S μ φ A w u ≤ earns H U ρ S μ' φ' A w' u' := by
  induction A generalizing w u w' u' with
  | ret f => rw [earns_ret, earns_ret]; exact hφ f w u w' u' h
  | coin n k ih => rw [earns_coin, earns_coin]; exact mean_mono _ fun i _ => ih i h
  | ask x K ih =>
    rw [earns_ask, earns_ask]
    exact hT x w u w' u' h (fun r v t => earns H U ρ S μ φ (K r) v t) (fun r v t => earns H U ρ S μ' φ' (K r) v t)
      (fun r _ _ _ _ h => ih r h) fun r v t hv => le_zero_iff.1 (earns_le hL (fun f w u h => (h0 f w u h).le) _ hv t)
end MoulinBlock.Engine.Shared

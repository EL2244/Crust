import ExactSeeds.Robust.Proof.VaultDefs
import ExactSeeds.SlotRuns.Proof.VaultHost
/-! True values behind hidden masks are uniform, as long as no call fouls. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open SlotRuns.Proof (mean_swap)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ}

/-- The masks under all labels. -/
abbrev Masks (G : Engine Γ) := G.Tag → G.One
instance : Fintype (Masks G) := inferInstance
instance : Nonempty (Masks G) := ⟨0⟩

/-- Both forms of hiding in one: a function of the masks of other kinds, constant off the levels, plus a unit times the own mask. -/
theorem Hides.form {tag : G.Tag} {f : Masks G → G.One} {y : G.Spot} (h : Hides tag f y) : ∃ (g : Masks G → y.V) (e : y.Vˣ),
    (∀ w w', (IsLevel y → ∀ x z, ¬ IsLevel z → w x z = w' x z) → g w = g w') ∧ ∀ w, f w y = g w + e * w tag y := by
  unfold Hides at h
  split_ifs at h with l
  · obtain ⟨g, a, b⟩ := h
    exact ⟨g, -1, fun w w' k => a w w' (k l), fun w => by rw [b]; simp [sub_eq_add_neg]⟩
  · obtain ⟨b, e, a⟩ := h
    exact ⟨fun _ => b, e, fun _ _ _ => rfl, a⟩

/-- After a foul the log stays foul. -/
theorem foul_zero {α : Type} (w : G.Streams) (F : α → ℝ≥0∞) (p : Prog (Show G) (fun _ => G.Msg) α) (L : VaultLog G) (h : L.foul) :
    mean (lawWith (vaultReal w) p L) (fun r => ind (¬ r.2.foul) * F r.1) = 0 := by
  refine le_antisymm (mean_le _ fun r hr => ?_) zero_le
  have := lawWith_inv (Inv := fun L : VaultLog G => L.foul) (fun x s hs r hr => by
    rw [vaultReal, PMF.mem_support_pure_iff] at hr; subst hr; exact .inl hs) p h r hr
  rw [ind_neg (not_not.2 this), zero_mul]

/-- The hidden masks of a list of streams. -/
def hiddenOf (w : G.Streams) : Masks G := (w.mask · G.plus)

/-- The streams `φ ω` hold `ω` at the places that have not shown, and constants at the others off the levels. -/
structure Lays (done : G.Tag → G.Spot → Prop) (φ : Masks G → G.Streams) : Prop where
  fresh : ∀ ω tag y, ¬ done tag y → hiddenOf (φ ω) tag y = ω tag y
  fixed : ∀ ω ω' tag y, done tag y → ¬ IsLevel y → hiddenOf (φ ω) tag y = hiddenOf (φ ω') tag y

section Step
variable (x : Show G) (φ : Masks G → G.Streams)
/-- The masks with the shown values at the places of the call. -/
def turn (ω : Masks G) : Masks G := fun tag y =>
  if h : ∃ a, x.tag a = tag ∧ x.S a y then x.f h.choose (hiddenOf (φ ω)) y else ω tag y
/-- The masks with the values of a message at the places of the call. -/
def sown (u : G.Msg) (ω : Masks G) : Masks G := fun tag y =>
  if h : ∃ a, x.tag a = tag ∧ x.S a y then u h.choose y else ω tag y
variable {x φ} {L : VaultLog G} (n : ¬ (L.note x).foul)
include n
theorem note_fair {a y} (s : x.S a y) :
    ¬ L.done (x.tag a) y ∧ Hides (x.tag a) (x.f a) y ∧ ∀ a', x.tag a' = x.tag a → x.S a' y → a' = a := by
  refine ⟨fun d => n (.inr ⟨a, y, s, .inl d⟩), by_contra fun d => n (.inr ⟨a, y, s, .inr (.inl d)⟩), fun a' e s' => ?_⟩
  exact by_contra fun d => n (.inr ⟨a, y, s, .inr (.inr ⟨a', d, e, s'⟩)⟩)
theorem choose_eq {a y} (s : x.S a y) (h : ∃ a', x.tag a' = x.tag a ∧ x.S a' y) : h.choose = a :=
  (note_fair n s).2.2 _ h.choose_spec.1 h.choose_spec.2
theorem turn_at {a y} (s : x.S a y) (ω) : turn x φ ω (x.tag a) y = x.f a (hiddenOf (φ ω)) y := by
  rw [turn, dif_pos ⟨a, rfl, s⟩, choose_eq n s]
theorem sown_at {a y} (s : x.S a y) (u ω) : sown x u ω (x.tag a) y = u a y := by
  rw [sown, dif_pos ⟨a, rfl, s⟩, choose_eq n s]

theorem turn_inj (l : Lays L.done φ) : Injective (turn x φ) := fun ω ω' e => by
  have key (tag y) (k : IsLevel y → ∀ t z, ¬ IsLevel z → hiddenOf (φ ω) t z = hiddenOf (φ ω') t z) : ω tag y = ω' tag y := by
    have e := congrFun (congrFun e tag) y
    by_cases h : ∃ a, x.tag a = tag ∧ x.S a y
    · obtain ⟨a, rfl, s⟩ := h
      obtain ⟨g, v, b, c⟩ := (note_fair n s).2.1.form
      rw [turn_at n s, turn_at n s, c, c, b _ _ k, add_right_inj, Units.mul_right_inj, l.fresh _ _ _ (note_fair n s).1,
        l.fresh _ _ _ (note_fair n s).1] at e
      exact e
    · simpa only [turn, dif_neg h] using e
  funext tag y
  refine key tag y fun _ t z k => ?_
  by_cases d : L.done t z
  · exact l.fixed _ _ _ _ d k
  · rw [l.fresh _ _ _ d, l.fresh _ _ _ d]; exact key t z fun c => absurd c k

theorem lays_next (l : Lays L.done φ) (ψ : Masks G → Masks G) (inv : ∀ ω, turn x φ (ψ ω) = ω) (u : G.Msg) :
    Lays (L.note x).done fun ω => φ (ψ (sown x u ω)) where
  fresh ω tag y d := by
    have h : ¬ ∃ a, x.tag a = tag ∧ x.S a y := fun h => d (.inr h)
    have e := congrFun (congrFun (inv (sown x u ω)) tag) y
    rw [l.fresh _ _ _ fun c => d (.inl c)]
    simpa only [turn, sown, dif_neg h] using e
  fixed ω ω' tag y d k := by
    rcases d with d | ⟨a, rfl, s⟩
    · exact l.fixed _ _ _ _ d k
    · obtain ⟨g, v, b, c⟩ := (note_fair n s).2.1.form
      have e (ω) : x.f a (hiddenOf (φ (ψ (sown x u ω)))) y = u a y := by
        rw [← turn_at n s, inv, sown_at n s]
      have e' := (e ω).trans (e ω').symm
      rwa [c, c, b _ _ fun c => absurd c k, add_right_inj, Units.mul_right_inj] at e'

theorem mean_sown (g : Masks G → ℝ≥0∞) :
    mean (unif (Masks G)) g = mean (unif G.Msg) fun u => mean (unif (Masks G)) fun ω => g (sown x u ω) := by
  refine mean_swap (fun p : G.Msg × Masks G => (fun a y => if x.S a y then p.2 (x.tag a) y else p.1 a y, sown x p.1 p.2)) (fun p => ?_) g
  refine Prod.ext (funext fun a => funext fun y => ?_) (funext fun tag => funext fun y => ?_)
  · by_cases s : x.S a y
    · simp only [if_pos s, sown_at n s]
    · simp only [if_neg s]
  · by_cases h : ∃ a, x.tag a = tag ∧ x.S a y
    · obtain ⟨a, rfl, s⟩ := h
      simp only [sown_at n s, if_pos s]
    · simp only [sown, dif_neg h]
end Step

theorem vault_run {α : Type} (F : α → ℝ≥0∞) (p : Prog (Show G) (fun _ => G.Msg) α) (L : VaultLog G) (φ : Masks G → G.Streams)
    (l : Lays L.done φ) :
    mean (unif (Masks G)) (fun ω => mean (lawWith (vaultReal (φ ω)) p L) fun r => ind (¬ r.2.foul) * F r.1) ≤
      mean (lawWith vaultIdeal p L) fun r => F r.1 := by
  induction p generalizing L φ with
  | ret a =>
    simp only [lawWith, mean_pure]
    refine mean_le _ fun _ _ => ?_
    by_cases c : L.foul <;> simp [ind, c]
  | draw p k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact mean_mono _ fun b _ => ih b L φ l
  | ask x k ih =>
    simp only [lawWith, vaultReal, vaultIdeal, PMF.pure_bind, mean_bind, mean_map]
    by_cases n : (L.note x).foul
    · exact (mean_le _ fun ω _ => (foul_zero _ F _ _ n).le).trans zero_le
    let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (turn_inj n l))
    have inv (ω) : turn x φ (e.symm ω) = ω := e.apply_symm_apply ω
    rw [← mean_unif_equiv e.symm, mean_sown n]
    refine mean_mono _ fun u _ => le_trans (le_of_eq (mean_congr _ fun ω _ => ?_)) (ih _ _ _ (lays_next n l _ inv u))
    congr 3
    funext a y
    split_ifs with s
    · exact (turn_at n s _).symm.trans (by rw [inv, sown_at n s])
    · rfl

theorem vault_le : VaultLe := fun Γ G α p F => by
  let put (w : G.Streams) (ω : Masks G) : G.Streams := { w with mask := fun tag U => if U = G.plus then ω tag else w.mask tag U }
  rw [mean_swap (B := Masks G) (fun q => (fun tag => q.2.mask tag G.plus, put q.2 q.1)) (fun q => ?_), mean_comm]
  · refine mean_le _ fun w _ => vault_run F p _ (put w) ⟨fun ω tag y _ => ?_, fun _ _ _ _ d => d.elim⟩
    simp only [put, hiddenOf, if_true]
  · obtain ⟨ω, w⟩ := q
    refine Prod.ext (funext fun tag => by simp only [put, if_true]) ?_
    simp only [put]
    congr 1
    funext tag U
    split_ifs with c
    · rw [c]
    · rfl
end ExactSeeds.Robust.Proof

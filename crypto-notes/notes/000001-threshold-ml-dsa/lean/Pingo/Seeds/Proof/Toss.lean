import Pingo.Seeds.Proof.Sharing
import Pingo.Seeds.Proof.Redraw
import Pingo.Seeds.Proof.Piece

/-! # Lemma 5 (a): the piece of `U*` is unread until the opening -/
noncomputable section
namespace Pingo.Seeds.Proof.Toss
open Finset Function Classical Common Pingo Pingo.Seeds Pingo.Seeds.Toss
open scoped ENNReal

variable {N L E F β : Type} {T f : ℕ} [Field F] {π : Places T F} {D : Names N T f} {g : Log N L E F T f}
  {ν : PMF F} {γ : ℝ≥0∞} {μ : PMF (L → F)} {k : L → F}

/-- A point was sent on listed labels only. -/
def Listed (g : Log N L E F T f) : Prop := ∀ n j ℓ e, g.sent n j = some (ℓ, e) → ∃ p, g.list ℓ = some (n, p)

/-- The log after signer `j` has sent its point. -/
def sentBy (D : Names N T f) (g : Log N L E F T f) (n : N) (j : Fin T) (ℓ : L) (e : E) : Log N L E F T f := { g with
  sent := update g.sent n (update (g.sent n) j (some (ℓ, e)))
  first := if j ∉ (D.star n).1 ∧ g.first n = none then update g.first n (some (ℓ, e)) else g.first }

omit [Field F] in
lemma sentBy_sent {n n' : N} {j j' : Fin T} {ℓ : L} {e : E} :
    (sentBy D g n j ℓ e).sent n' j' = if n' = n ∧ j' = j then some (ℓ, e) else g.sent n' j' := by
  by_cases c : n' = n
  · subst c; simp [sentBy, update_apply]
  · simp [sentBy, c]

omit [Field F] in
lemma Listed.sentBy (h : Listed g) {n : N} {j : Fin T} {ℓ : L} {e : E} {p : Sets T f → F} (hl : g.list ℓ = some (n, p)) :
    Listed (sentBy D g n j ℓ e) := by
  intro n' j' ℓ' e' m
  rw [sentBy_sent] at m
  split_ifs at m with c
  · obtain ⟨rfl, rfl⟩ := c
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj m)
    exact ⟨p, hl⟩
  · exact h n' j' ℓ' e' m

omit [Field F] in
lemma Listed.list (h : Listed g) {ℓ : L} (hl : g.list ℓ = none) (x : N × (Sets T f → F)) :
    Listed { g with list := update g.list ℓ (some x) } := by
  intro n j ℓ' e m
  obtain ⟨p, hp⟩ := h n j ℓ' e m
  exact ⟨p, (update_of_ne (by rintro rfl; simp [hl] at hp) _ _).trans hp⟩

omit [Field F] in
lemma opened_sentBy {n : N} {j : Fin T} {ℓ ℓ' : L} {e : E} (hs : g.sent n j = none) :
    Opened D (sentBy D g n j ℓ e) ℓ' ↔ Opened D g ℓ' ∨ ℓ' = ℓ ∧ j ∉ (D.star n).1 := by
  constructor
  · rintro ⟨n', e', j', a, m⟩
    rw [sentBy_sent] at m
    split_ifs at m with c
    · obtain ⟨rfl, rfl⟩ := c
      exact .inr ⟨(Prod.mk.inj (Option.some.inj m)).1.symm, a⟩
    · exact .inl ⟨n', e', j', a, m⟩
  · rintro (⟨n', e', j', a, m⟩ | ⟨rfl, a⟩)
    · refine ⟨n', e', j', a, sentBy_sent.trans ((if_neg ?_).trans m)⟩
      rintro ⟨rfl, rfl⟩
      simp [hs] at m
    · exact ⟨n, e, j, a, sentBy_sent.trans (if_pos ⟨rfl, rfl⟩)⟩

lemma step_send {t : L → F} {j : Fin T} {ℓ : L} {e : E} {n : N} {p : Sets T f → F} (hl : g.list ℓ = some (n, p))
    (ha : j ∉ D.corrupt n ∧ g.sent n j = none) :
    step π D t g (.send j ℓ e) = (some (π.point (update p (D.star n) (t ℓ)) j), sentBy D g n j ℓ e) := by
  simp only [step, hl, Option.elim_some, if_pos ha, pieces, sentBy]

/-- The host that draws the piece of `U*` at the opening, and never records a hit. -/
def late (π : Places T F) (D : Names N T f) (ν : PMF F) (x : Call N L E F T f) (u : Log N L E F T f × (L → F)) :
    PMF (Option F × Log N L E F T f × (L → F)) :=
  if h : ∃ ℓ, ¬ Opened D u.1 ℓ ∧ Opened D (step π D u.2 u.1 x).2 ℓ then
    ν.map fun a => ((step π D (update u.2 h.choose a) u.1 x).1, (step π D u.2 u.1 x).2, update u.2 h.choose a)
  else .pure ((step π D u.2 u.1 x).1, { (step π D u.2 u.1 x).2 with hit := False }, u.2)

structure Fit (D : Names N T f) (ν : PMF F) (g : Log N L E F T f) (u : Log N L E F T f × (L → F)) (μ : PMF (L → F)) :
    Prop where
  same : u.1 = g
  clean : g.hit = False
  listed : Listed g
  fits : ∀ ω ∈ μ.support, ∀ ℓ, Opened D g ℓ → ω ℓ = u.2 ℓ
  free : ∀ ℓ, ¬ Opened D g ℓ → Redraw ν μ ℓ (Pi.single ℓ 1)

lemma Fit.hit_le (h : Fit D ν g (g, k) μ) (hν : ∀ x, ν x ≤ γ) (ℓ : L) (a : Fin (f + 1) → F) :
    mean μ (fun ω => ind (¬ Opened D g ℓ ∧ IsTrue π D ω g ℓ a)) ≤ γ := by
  by_cases o : Opened D g ℓ
  · simp [o]
  cases hl : g.list ℓ with
  | none => simp [IsTrue, hl]
  | some x =>
    refine le_trans (mean_ind_mono _ fun ω _ c => ?_) ((h.free ℓ o).guess (ℓ := LinearMap.proj ℓ) (by simp) hν
      (∑ U ∈ univ \ {D.star x.1}, x.2 U) (a 0))
    rw [c.2.2, coeffs_zero, pieces, hl, Option.elim_some, value_update]
    rfl

omit [Field F] in
lemma clean_eq {g : Log N L E F T f} (h : g.hit = False) : { g with hit := False } = g := by rw [← h]

/-- A call that opens no label, and after which the log is `g'` off a hit. -/
lemma Fit.quiet (h : Fit D ν g (g, k) μ) {x : Call N L E F T f} {a : Option F} {g' : Log N L E F T f} {c : ℝ≥0∞}
    (bad : (L → F) → Prop) (hb : mean μ (fun ω => ind (bad ω)) ≤ c)
    (e : ∀ ω ∈ μ.support, ¬ bad ω → step π D ω g x = (a, g'))
    (e' : (step π D k g x).1 = a ∧ { (step π D k g x).2 with hit := False } = g') (hc : g'.hit = False) (hl : Listed g')
    (ho : ∀ ℓ, Opened D g' ℓ ↔ Opened D g ℓ) :
    Step (fun x ω g => step π D ω g x) (late π D ν) (Fit D ν) β x g (g, k) μ c := by
  refine Step.of_bad (t' := (g', k)) bad hb e ?_
    ⟨rfl, hc, hl, fun ω hω ℓ o => h.fits ω hω ℓ ((ho ℓ).1 o), fun ℓ o => h.free ℓ (mt (ho ℓ).2 o)⟩
  rw [late, dif_neg, e'.1, e'.2]
  rintro ⟨ℓ, a, b⟩
  exact a ((ho ℓ).1 (e'.2 ▸ b))

lemma Fit.still (h : Fit D ν g (g, k) μ) {x : Call N L E F T f} {c : ℝ≥0∞} (e : ∀ ω, step π D ω g x = (none, g)) :
    Step (fun x ω g => step π D ω g x) (late π D ν) (Fit D ν) β x g (g, k) μ c :=
  h.quiet (fun _ => False) (by simp) (fun ω _ _ => e ω) (by rw [e]; exact ⟨rfl, clean_eq h.clean⟩) h.clean h.listed
    fun _ => Iff.rfl

lemma step_all (hν : ∀ x, ν x ≤ γ) (x : Call N L E F T f) (g : Log N L E F T f) (u : Log N L E F T f × (L → F))
    (μ : PMF (L → F)) (h : Fit D ν g u μ) :
    Step (fun x ω g => step π D ω g x) (late π D ν) (Fit D ν) β x g u μ (x.turns.toNat * γ) := by
  obtain ⟨g', k⟩ := u
  obtain rfl : g' = g := h.same
  cases x with
  | list ℓ n p =>
    by_cases hl : g'.list ℓ = none
    · exact h.quiet (a := none) (g' := { g' with list := update g'.list ℓ (some (n, p)) }) (fun _ => False) (by simp)
        (fun ω _ _ => by simp only [step, if_pos hl])
        (by simp only [step, if_pos hl, true_and, h.clean]) h.clean (h.listed.list hl (n, p)) fun _ => Iff.rfl
    · exact h.still fun ω => by simp only [step, if_neg hl]
  | send j ℓ e =>
    cases hl : g'.list ℓ with
    | none => exact h.still fun ω => by simp only [step, hl, Option.elim_none]
    | some x =>
      obtain ⟨n, p⟩ := x
      by_cases ha : j ∉ D.corrupt n ∧ g'.sent n j = none
      swap
      · exact h.still fun ω => by simp only [step, hl, Option.elim_some, if_neg ha]
      by_cases o : j ∈ (D.star n).1 ∨ Opened D g' ℓ
      · refine h.quiet (a := some (π.point (update p (D.star n) (k ℓ)) j)) (g' := sentBy D g' n j ℓ e) (fun _ => False)
          (by simp) (fun ω hω _ => ?_) (by rw [step_send hl ha]; exact ⟨rfl, clean_eq (g := sentBy D g' n j ℓ e) h.clean⟩) h.clean (h.listed.sentBy hl) fun ℓ' => ?_
        · rw [step_send hl ha]
          rcases o with o | o
          · rw [point_update π p _ o, point_update π p _ o]
          · rw [h.fits ω hω ℓ o]
        · rw [opened_sentBy ha.2, or_iff_left_iff_imp]
          rintro ⟨rfl, c⟩
          exact o.resolve_left c
      · obtain ⟨o₁, o₂⟩ := not_or.1 o
        have ex : ∃ ℓ', ¬ Opened D g' ℓ' ∧ Opened D (step π D k g' (.send j ℓ e)).2 ℓ' :=
          ⟨ℓ, o₂, by rw [step_send hl ha]; exact (opened_sentBy ha.2).2 (.inr ⟨rfl, o₁⟩)⟩
        have ch : ex.choose = ℓ := by
          obtain ⟨a, b⟩ := ex.choose_spec
          generalize ex.choose = ℓ' at a b
          rw [step_send hl ha] at b
          exact (((opened_sentBy ha.2).1 b).resolve_left a).1
        refine Step.fresh (fun ω => ω ℓ) ν (fun a => μ.map (update · ℓ a))
          (fun a => some (π.point (update p (D.star n) a) j)) (fun _ => sentBy D g' n j ℓ e)
          (fun a => (sentBy D g' n j ℓ e, update k ℓ a)) (fun Φ => by rw [(h.free ℓ o₂).reveal, excess_self]; exact zero_le)
          (fun ω _ => step_send hl ha) ?_ fun a => ⟨rfl, h.clean, h.listed.sentBy hl, fun ω hω ℓ' c => ?_, fun ℓ' c => ?_⟩
        · rw [late, dif_pos ex, ch]
          simp only [step_send hl ha, update_self]
        · obtain ⟨ω₀, h₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hω
          by_cases q : ℓ' = ℓ
          · subst q; simp
          · simp only [update_of_ne q]
            exact h.fits ω₀ h₀ ℓ' (((opened_sentBy ha.2).1 c).resolve_right fun c => q c.1)
        · rw [opened_sentBy ha.2, not_or] at c
          exact (h.free ℓ' c.1).revealed (fun q => c.2 ⟨q, o₁⟩) a
  | deliver j n a =>
    cases hs : g'.sent n j with
    | none => exact h.still fun ω => by simp only [step, hs, Option.elim_none]
    | some x =>
      obtain ⟨ℓ, e⟩ := x
      obtain ⟨p, hl⟩ := h.listed n j ℓ e hs
      have pt : ∀ ω ∈ μ.support, π.point (pieces D ω g' ℓ) j = π.point (pieces D k g' ℓ) j := fun ω hω => by
        simp only [pieces, hl, Option.elim_some]
        by_cases o : j ∈ (D.star n).1
        · rw [point_update π p _ o, point_update π p _ o]
        · rw [h.fits ω hω ℓ ⟨n, e, j, o, hs⟩]
      by_cases ha : g'.ready n j = none ∧ Passes π a j (π.point (pieces D k g' ℓ) j)
      · refine h.quiet (a := none) (g' := { g' with
            ready := update g'.ready n (update (g'.ready n) j (some (ℓ, e, a)))
            early := fun n' => g'.early n' ∨ n' = n ∧ g'.first n = none
            hit := False }) _ (by simpa [Call.turns] using h.hit_le (π := π) hν ℓ a) (fun ω hω c => ?_)
          (by simp only [step, hs, Option.elim_some, if_pos ha, and_self]) rfl h.listed fun _ => Iff.rfl
        simp only [step, hs, Option.elim_some, pt ω hω, if_pos ha, hitAfter, h.clean, c, or_self]
      · exact h.quiet (a := none) (fun _ => False) (by simp)
          (fun ω hω _ => by simp only [step, hs, Option.elim_some, pt ω hω, if_neg ha])
          (by simp only [step, hs, Option.elim_some, if_neg ha, true_and, clean_eq h.clean]) h.clean h.listed fun _ => Iff.rfl
  | turn ℓ a =>
    refine h.quiet (a := none) (g' := { g' with hit := False }) _
      (by simpa [Call.turns] using h.hit_le (π := π) hν ℓ a) (fun ω hω c => ?_) ⟨rfl, rfl⟩ rfl h.listed fun _ => Iff.rfl
    simp only [step, hitAfter, h.clean, c, or_self]

theorem early : Early := by
  intro N L E F B α T f _ _ _ _ π D fe γ A m hγ hm
  have start : Fit (E := E) D (piece fe) Log.empty (Log.empty, 0) ((unif (L → B)).map (fe ∘ ·)) :=
    ⟨rfl, rfl, nofun, fun _ _ _ ⟨_, _, _, _, c⟩ => (nomatch c), fun ℓ _ => redraw_start fe ℓ⟩
  have := excess_run (h := fun x ω g => step π D ω g x) (h' := late π D (piece fe)) (Fit := Fit D (piece fe))
    (p := fun _ => false) (q := Call.turns) (δ := 0) (γ := γ)
    (fun x g u μ h => (step_all hγ x g u μ h).mono le_add_self) (fun _ g => g.hit) (fun _ _ => False)
    (fun _ _ _ _ h => h.clean) A 0 m (calls_false A) hm _ _ _ start
  have e := (mean_le_add_excess _ _ (φ := ind) ind_le_one).trans (add_le_add_right this _)
  rw [mean_ind_true, mean_map, PMF.bind_map] at e
  simpa [hitChance, run, PMF.map_comp, Function.comp_def] using e

theorem earlyPrime : EarlyPrime := by
  intro N L E α T f _ π D A m hm
  rw [div_eq_mul_inv, ← one_div]
  exact early N L E _ _ α T f π D reduced _ A m fieldPiece.2 hm

end Pingo.Seeds.Proof.Toss

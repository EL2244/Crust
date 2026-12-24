import Gyre.Records.Proof.Carry
/-! # The steps of the proof for any event on the result and the last state -/
noncomputable section
namespace Gyre.Records.Shape
open Common Classical Finset Function
open Gyre.Circuit (nth)
open Gyre.Engine (Setup Party Suite Coins)
open scoped ENNReal
variable {p : Setup} {π : Primitives} (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
  (φ : Label p π × Bytes × Sig → State p π → Prop) (𝒜 : Adversary p π)

/-- The chance of the event in game `g` on given seeds, keys and polynomials. It is zero if two link keys are equal. -/
def endAt (g : Stage) (z : Seeds p.N π) (κ : Keys p) (ω : Coins p) : ℝ≥0∞ :=
  val ((𝒜 z.public).serve (host g z (nth κ) ω enc Γ H E) Mem.first) (fun y => ind (z.Apart ∧ φ y.1 y.2.state)) fun _ => none
def endIn (g : Stage) : ℝ≥0∞ :=
  mean (Env.closed.law (seeds π)) fun z => mean (unif (Keys p)) fun κ => mean (unif (Coins p)) fun ω => endAt enc Γ H E φ 𝒜 g z κ ω
theorem endIn_ne_top (g) : endIn enc Γ H E φ 𝒜 g ≠ ⊤ :=
  mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => val_le_one _ (fun _ => ind_le_one _) _
theorem endAt_eq (g z κ ω) : endAt enc Γ H E φ 𝒜 g z κ ω =
    mean (lawWith (hostAt z (nth κ) ω enc Γ H E g) (𝒜 z.public) Mem.start) fun r => ind (z.Apart ∧ φ r.1 r.2.1.state) := by
  rw [endAt, val, runs, show laws = law₂ by funext x; cases x <;> rfl]
  exact mean_lawWith_serve (ro law₂) (host g z (nth κ) ω enc Γ H E) (𝒜 z.public) _ _ fun r => ind (z.Apart ∧ φ r.1.1 r.1.2.state)
variable {enc Γ H E φ 𝒜}

/-- On link keys that differ, the parties on one table play game 0. -/
theorem end_split {z : Seeds p.N π} (hz : z.Apart) : (mean (lawWith (ro In.law)
      (within z .empty ((𝒜 z.public).serve (answer enc Γ H E) ⟨[], [], [], []⟩)) fun _ => none) fun r => ind (φ r.1.1.1 r.1.1.2)) =
    mean (unif (Keys p)) fun κ => mean (unif (Coins p)) fun ω => endAt enc Γ H E φ 𝒜 0 z κ ω := by
  rw [within, ((Prog.Same.serve_host _ (answer_eq enc Γ H E) _).serve _ _) _ _ _, serve_serve_pair, mean_lawWith_map]
  refine (mean_lawWith_serve _ (hostWith z enc Γ H E _) _ _ _ fun r => ind (φ r.1.1 r.1.2.1)).trans ?_
  refine (keys_late z enc Γ H E _ _ _).trans (mean_congr _ fun κ _ => ?_)
  refine (mean_const (unif (Coins p)) _).symm.trans (mean_congr _ fun ω _ => ?_)
  refine (two_tables z enc Γ H E κ ω _ fun y s => ind (φ y s)).trans ?_
  rw [endAt_eq]; simp only [hz, true_and]
  exact mean_lawWith_serve (ro law₂) (host 0 z (nth κ) ω enc Γ H E) (𝒜 z.public) _ _ fun r => ind (φ r.1.1 r.1.2.state)
theorem end_conceal (inj : Injective enc) {Q} (hQ : ∀ k, (𝒜 k).Calls Sum.isLeft Q) :
    (endIn enc Γ H E φ 𝒜 0).toReal ≤ (endIn enc Γ H E φ 𝒜 1).toReal + (4 * Q + 2 * π.slots ^ 2) / 2 ^ 256 := by
  refine toReal_le_add_ofReal (endIn_ne_top _ _ _ _ _ _ _) (by positivity) ?_
  simp only [endIn, endAt_eq]
  have step (z : Seeds p.N π) (κ : Keys p) (ω) : mean (lawWith (hostAt z (nth κ) ω enc Γ H E 0) (𝒜 z.public) Mem.start)
      (fun r => ind (z.Apart ∧ φ r.1 r.2.1.state)) ≤ mean (lawWith (hostAt z (nth κ) ω enc Γ H E 1) (𝒜 z.public) Mem.start)
      fun r => ind (z.Apart ∧ φ r.1 r.2.1.state) + ind (z.Apart ∧ Guessed z (nth κ) r.2) := by
    by_cases ap : z.Apart
    · simp only [ap, true_and]
      exact ((two_tables z enc Γ H E κ ω (𝒜 z.public) fun y s => ind (φ y s)).trans (mean_lawWith_serve (ro law₂)
        (host 0 z (nth κ) ω enc Γ H E) (𝒜 z.public) _ _ fun r => ind (φ r.1.1 r.1.2.state))).symm.trans_le
        (untilGuess p π z κ ω enc Γ H E _ (𝒜 z.public) (fun y s => ind (φ y s)) inj ap fun _ _ => ind_le_one _)
    · simp [ap]
  refine (mean_mono _ fun z _ => mean_mono _ fun κ _ => mean_mono _ fun ω _ => step z κ ω).trans ?_
  simp only [mean_add]
  gcongr
  rw [seeds_again, show ENNReal.ofReal ((4 * Q + 2 * π.slots ^ 2) / 2 ^ 256) = (4 * Q + 2 * π.slots ^ 2) / 2 ^ 256 by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      show (4 * Q + 2 * π.slots ^ 2 : ℝ) = (4 * Q + 2 * π.slots ^ 2 : ℕ) by push_cast; rfl, ENNReal.ofReal_natCast]; simp]
  refine mean_le _ fun z _ => ?_
  simp only [mean_comm (unif (Keys p)) (unif (Coins p))]
  rw [mean_comm]
  refine mean_le _ fun ω _ => ?_
  by_cases ap : z.Apart
  · exact le_trans (mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => ind_mono And.right)
      (guessRare p π z ω enc Γ H E _ (𝒜 z.public) Q inj ap (hQ _))
  · exact mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => (ind_neg fun h => ap h.1).trans_le zero_le
theorem end_scrub {a} (ha : ∀ k, (𝒜 k).Calls Sum.isRight a) :
    (endIn enc Γ H E φ 𝒜 1).toReal ≤ (endIn enc Γ H E φ 𝒜 2).toReal + 2 * p.N * a / 2 ^ 256 := by
  have : endIn enc Γ H E φ 𝒜 1 ≤ endIn enc Γ H E φ 𝒜 2 + a * (p.N * (2 ^ 256)⁻¹) := by
    rw [endIn, endIn, ← mean_const (Env.closed.law (seeds π)) (a * _), ← mean_add]
    refine mean_mono _ fun z _ => ?_
    rw [← mean_const (unif (Keys p)) (a * _), ← mean_add]
    refine mean_mono _ fun keys _ => ?_
    rw [← mean_const (unif (Coins p)) (a * _), ← mean_add]
    exact mean_mono _ fun ω _ => scrub_run (ha _) (fun _ => ind_le_one _) ⟨.first _, fun _ h => (h rfl).elim⟩
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨endIn_ne_top _ _ _ _ _ _ _, by finiteness⟩) this).trans ?_
  rw [ENNReal.toReal_add (endIn_ne_top _ _ _ _ _ _ _) (by finiteness)]
  gcongr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [div_eq_mul_inv]
  have : (0 : ℝ) ≤ a * (p.N * (2 ^ 256)⁻¹) := by positivity
  linarith
theorem end_redraw (hr : p.rows ≤ 2 ^ 24) (inj : Injective enc) : (endIn enc Γ H E φ 𝒜 2).toReal ≤ (endIn enc Γ H E φ 𝒜 3).toReal := by
  refine ENNReal.toReal_mono (endIn_ne_top _ _ _ _ _ _ _) (mean_mono _ fun z _ => mean_mono _ fun keys _ => mean_le _ fun ω _ => ?_)
  have fi := Fine.first (π := π) (nth keys)
  unfold endAt
  rw [late_eq _ _ fi, val, runs, mean_lawWith_serve]
  have := Path.couples (fun x s t _ h => twin_step (z := z) (ω := ω) (Γ := Γ) (H := H) (E := E) hr inj x s t h)
    (path_any (ans := fun _ _ => True) (𝒜 z.public)) (s := (Mem.first, fun _ => none)) (t := (Mem.first, fun _ => none))
    ⟨rfl, rfl, rfl, fi, ⟨nofun, nofun⟩, fun _ _ => rfl, fun k sid i l _ => by simp [dealers, State.dealer, Mem.first],
      fun _ _ _ _ _ _ _ => .inl ⟨rfl, rfl⟩⟩
  simpa using this _ _ (fun _ => ind_le_one _) fun r r' h => ind_mono (by rw [h.1, h.2.2.state]; exact id)
theorem end_relabel [Countable π.kem.EK] (rows : p.rows ≤ 2 ^ 24) (inj : Injective enc) :
    (endIn enc Γ H E φ 𝒜 3).toReal ≤ deepChance enc Γ H E 𝒜 fun y m => φ y m.shadow.state ∨ m.Bad := by
  rw [deep_eq]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)
    (mean_mono _ fun z _ => mean_mono _ fun keys _ => mean_mono _ fun ω _ => ?_)
  have e (c : Tabs p π ((Label p π × Bytes × Sig) × Mem p π)) (φ) : val c φ (fun _ => none) =
      mean (lazy Index.law (c.via fun a => call (R := Index.Out) (.inl a)) fun _ => none) φ := by
    rw [lazy_inl, lazy_eq_lawWith, mean_map, show (fun a => Index.law (.inl a : Index p π)) = laws by funext a; cases a <;> rfl]; rfl
  by_cases ap : z.Apart
  swap; · simp [endAt, val, ap]
  rw [endAt, e]
  refine lazy_le_of_mixed Index.law Plain _ _ _ _ fun g => ?_
  rw [via_serve, mean_lawWith_serve, mean_lawWith_serve]
  have := Path.couples_bad (Rel := fun t u => Link g (widthOf Γ H E) (nth keys) enc z ω t u ∧ Opened t.1 ∧ u.1.gifts = t.1.gifts) (Bad := Worse)
    (worse_stays (Γ := Γ) (H := H) (E := E)) (fun x t u _ h => link_step rows inj x t u h) (path_all (𝒜 z.public))
    (s := (Mem.first, fun _ => none)) (t := (.start, fun _ => none))
    ⟨⟨rfl, ⟨rfl, rfl, Fine.first _, fun _ _ _ h => by simp [Mem.first, State.dealer] at h⟩,
      good_start ap rfl, fun n x h => by simp [Full.start] at h,
      ⟨fun n x h => by simp [Mem.first] at h, fun _ h => by cases h⟩, fun _ h => (by cases h),
      fun _ => none, fun _ _ h => (by cases h), fun _ h => (h rfl).elim, fun _ _ => rfl, fun _ h => (h rfl).elim⟩, fun _ h => (by cases h), rfl⟩
  refine (this _ _ (fun _ => ind_le_one _) fun r r' h => ind_mono fun w => ?_).trans_eq (by rw [one_mul, add_zero]; rfl)
  rcases h with h | ⟨e1, -, l, -⟩
  · exact ⟨ap, .inr (h.imp id .inl)⟩
  · exact ⟨ap, .inl (by rw [← e1, ← l.side.state]; exact w.2)⟩
end Gyre.Records.Shape

namespace Gyre.Records
open Common Classical Function
open Gyre.Circuit (nth)
open Finset hiding image
open Gyre.Engine (Setup Party Suite Coins Poly)
open Gyre.Reshare (Name)
open Gyre.Keyed (Nil)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {𝒜 : Adversary p π}

/-- One call keeps game 4 and the simulator tied, and the shares of gifts noted. -/
theorem step_gifted [Countable π.kem.EK] (G : Γ.Good) (hr : p.rows ≤ 2 ^ 24) (inj : Injective enc) {z keys ω g} (x) {s s' t gf}
    (T₀ : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (J₀ : Gifted g z enc Γ H E s gf) (nb : ¬ s.Bad) : let gf' := noteAt Γ H E x s.state gf
    Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1 ∧ TiedAt g z (widthOf Γ H E) ω gf' enc r.2 r'.2.1 r'.2.2 ∧ Gifted g z enc Γ H E r.2 gf') 1 0
      (lft g (hostSim z keys ω gf' enc Γ H E x) s) (rgt g ω Γ H E (respond z enc Γ H E keys x) (s', t)) := by
  have T : TiedAt g z (widthOf Γ H E) ω (noteAt Γ H E x s.state gf) enc s s' t := T₀.regift
  have J := J₀.note x
  refine (coupled_supp (Rel := Goal g z (widthOf Γ H E) ω (noteAt Γ H E x s.state gf) enc) ?_).mono
    (fun r r' h => h.1.imp id fun e => ⟨e.1, e.2, Gifted.step inj T₀ J₀ x r h.2.1⟩) le_rfl le_rfl
  rcases x with x | mv
  · exact step_oracle T x
  cases mv
  case enrol => exact step_enrol inj T _ _
  case draw => exact step_draw inj T _ _
  case start => exact step_start inj T nb _ _ _
  case receive => exact step_receive inj T J _ _ _ _ _
  case deal => exact couples_deal inj T _ _ _ _ _
  case test => exact couples_test hr inj T _ _ _ _ _
  case answer => exact step_answer G inj T nb _ _ _
  case parts => exact step_parts G T nb _ _
  case sums => exact step_sums G inj T nb _ _
  case coin => exact step_coin G inj T nb _
  case vouch => exact step_vouch G inj T nb _
  case pass => exact step_pass G inj T nb _ _
  case release => exact step_release G inj T nb _ (noteAt_noted ..)
  case take => exact step_take G inj T nb _ _ _
  case message => exact step_message G inj T nb _ _
  case vote => exact step_vote G inj T nb _
  case disclose => exact step_disclose G inj T nb _ _
  case attest => exact step_attest G inj T nb _ _
  case status => exact step_status inj T _
variable {φ : Label p π × Bytes × Sig → State p π → Prop} {ψ : Coins p → Name p × Bytes × Sig → Reshare.State p → Prop}
variable (enc Γ H E φ ψ) in
/-- The event passes from a state of the parties to each ideal state that is tied to it, for the name that the simulator returns. -/
def EndTied : Prop := ∀ g z ω gf s s' t y, TiedAt g z (widthOf Γ H E) ω gf enc s s' t → Noted Γ H E s.state gf → ¬ s.Bad → φ y s.state →
  ∀ b, (∀ a ∈ trName s y.1, b = a) → ψ ω (b, y.2) t
theorem end_tracks (G : Γ.Good) (pass : EndTied enc Γ H E φ ψ) {Q a} (ok : Fair p π enc 𝒜 Q a) (z : Seeds p.N π) (keys ω) (g : Whole p π) (ap : z.Apart) :
    mean (fixed g ((𝒜 z.public).serve (hostDeep z keys ω enc Γ H E) .start)) (fun y => ind (φ y.1 y.2.shadow.state ∧ ¬ y.2.Bad)) ≤
      mean (fixed g (rightRun Γ H E ω z keys enc 𝒜)) fun y => ind (ψ ω y.1 y.2) := by
  obtain ⟨-, hr, _, hc, inj, _⟩ := ok
  have proj := lawWith_abs (h := fun x m => fixed g (hostDeep z keys ω enc Γ H E x m))
    (h' := hostNoted z keys ω enc Γ H E g) (fun m => (m.shadow, m.gifts)) (fixed_hostNoted z keys ω enc Γ H E g) (𝒜 z.public) .start
  have run := until_bad (h := hostNoted z keys ω enc Γ H E g)
    (h' := fun x u => rgt g ω Γ H E (respond z enc Γ H E keys x) u) (Bad := fun s => s.1.Bad)
    (Inv := fun s u => TiedAt g z (widthOf Γ H E) ω s.2 enc s.1 u.1 u.2 ∧ Gifted g z enc Γ H E s.1 s.2)
    (fun x s b r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact (leaves_fixed ((Gains.hostSim z keys ω _ enc Γ H E x).out s.1) y hy).bad b)
    (fun x s u T nb => PMF.map_id (rgt g ω Γ H E _ u) ▸ Coupled.map (step_gifted G hr inj x T.1 T.2 nb)) (𝒜 z.public)
    (s := (Full.start.shadow, 0)) (t := (Full.start.shadow, ⟨[], [], [], [], []⟩)) (.inr ⟨tied_start ap, .start⟩)
  rw [fixed_serve, rightRun, fixed_bind, mean_bind, fixed_serve]
  refine (mean_ind_mono _ (E' := fun y => φ y.1 y.2.shadow.state ∧ ¬ y.2.shadow.Bad) fun y _ w => ⟨w.1, fun b => w.2 (.inr b)⟩).trans ?_
  rw [← mean_map _ (fun y : _ × Full p π => (y.1, y.2.shadow, y.2.gifts)) fun y => Common.ind (φ y.1 y.2.1.state ∧ ¬ y.2.1.Bad), proj]
  refine le_trans (run _ _ (fun _ => ind_le_one _) fun r r' e => ?_) (le_of_eq ((add_zero _).trans (one_mul _)))
  by_cases w : φ r.1 r.2.1.state ∧ ¬ r.2.1.Bad
  swap; · rw [ind_neg w]; exact zero_le
  obtain ⟨e, T, J⟩ := e.resolve_left w.2
  have iw := pass _ _ _ _ _ _ _ _ T J.noted w.2 w.1
  obtain ⟨y, s', t⟩ := r'
  obtain ⟨_, s, gf⟩ := r
  cases e
  have c := couple_blind (g := g) (ω := ω) (Γ := Γ) (H := H) (E := E) (t := t)
    (Blind.name y.1 s s'.state T.same).1 (Tri.name T.listed y.1)
  rw [← T.twin] at c
  rw [fixed_bind, mean_bind]
  refine (ind_le_one _).trans ((mean_const (lft g (name y.1).run s) 1).ge.trans (le_trans (c _ _ (fun _ => le_rfl) fun a a' e => ?_)
    (le_of_eq ((add_zero _).trans (one_mul _)))))
  obtain ⟨rfl, ⟨-, -, e1, e2⟩, -⟩ := e
  refine le_trans (ind_pos (iw (a.1.getD y.1.bare) fun b hb => ?_)).ge (Eq.ge (mean_pure _ _))
  have : a.1 = some b := by rw [e1, e2 (Option.isSome_iff_exists.2 ⟨b, hb⟩)]; exact hb
  rw [this]; rfl
end Gyre.Records

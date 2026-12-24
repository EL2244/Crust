import Gyre.Records.Statement.Keeps
import Gyre.Records.Proof.Standard
import Gyre.Records.Proof.Conceal
import Gyre.Records.Proof.ScrubTop
import Gyre.Records.Proof.RedrawTop
import Gyre.Records.Proof.RelabelTop
import Gyre.Records.Proof.Rare
import Gyre.Records.Proof.Count
import Gyre.Records.Proof.FollowAll
/-! # The steps of the proof for any event on the last state, and the claim on the key -/
noncomputable section
namespace Gyre.Records.Shape
open Common Classical Finset Function
open Gyre.Circuit (nth)
open Gyre.Engine (Setup Party Suite Coins)
open scoped ENNReal
variable {p : Setup} {π : Primitives} (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
  (φ : State p π → Prop) (𝒜 : Adversary p π)

/-- The chance of the event in game `g` on given seeds, keys and polynomials. It is zero if two link keys are equal. -/
def eventAt (g : Stage) (z : Seeds p.N π) (κ : Keys p) (ω : Coins p) : ℝ≥0∞ :=
  val ((𝒜 z.public).serve (host g z (nth κ) ω enc Γ H E) Mem.first) (fun y => ind (z.Apart ∧ φ y.2.state)) fun _ => none
def eventIn (g : Stage) : ℝ≥0∞ :=
  mean (Env.closed.law (seeds π)) fun z => mean (unif (Keys p)) fun κ => mean (unif (Coins p)) fun ω => eventAt enc Γ H E φ 𝒜 g z κ ω
theorem eventIn_ne_top (g) : eventIn enc Γ H E φ 𝒜 g ≠ ⊤ :=
  mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => val_le_one _ (fun _ => ind_le_one _) _
theorem eventAt_eq (g z κ ω) : eventAt enc Γ H E φ 𝒜 g z κ ω =
    mean (lawWith (hostAt z (nth κ) ω enc Γ H E g) (𝒜 z.public) Mem.start) fun r => ind (z.Apart ∧ φ r.2.1.state) := by
  rw [eventAt, val, runs, show laws = law₂ by funext x; cases x <;> rfl]
  exact mean_lawWith_serve (ro law₂) (host g z (nth κ) ω enc Γ H E) (𝒜 z.public) _ _ fun r => ind (z.Apart ∧ φ r.1.2.state)
variable {enc Γ H E φ 𝒜}

theorem event_split : chance p.C True (watched enc Γ H E φ 𝒜) ≤ (eventIn enc Γ H E φ 𝒜 0).toReal + π.slots ^ 2 * π.clash := by
  have e : chance p.C True (watched enc Γ H E φ 𝒜) = (mean (Env.closed.law (seeds π)) fun z => mean (Env.closed.law ((((𝒜 z.public).serve
      (answer enc Γ H E) ⟨[], [], [], []⟩).serve (keeps In.law) fun _ => none).serve (service p.C True True z) .empty))
      fun r => ind (φ r.1.1.2)).toReal := by
    have l {α : Type} (c : Prog Empty Keyed.Nil α) : Env.closed.law c = dist c := Env.law_fixed _ _
    simp only [l, chance, watched, aside, pr_closed, dist_bind, mean_bind, serve_map, Functor.map_map, dist_map, mean_map]
  rw [e]
  refine toReal_le_add_ofReal (eventIn_ne_top _ _ _ _ _ _ _) (mul_nonneg (by positivity) (Env.pr_nonneg _ _)) ?_
  refine le_trans ?_ (add_le_add le_rfl (seeds_apart p π))
  rw [eventIn, ← mean_add]
  refine mean_mono _ fun z _ => ?_
  by_cases hz : z.Apart
  swap; · exact le_add_left ((mean_ind_le_one _ _).trans (ind_pos hz).ge)
  refine le_add_right (le_of_eq ?_)
  rw [keeps_service z _ _ _ fun y : (Label p π × Bytes × Sig) × State p π => ind (φ y.2), within,
    ((Prog.Same.serve_host _ (answer_eq enc Γ H E) _).serve _ _) _ _ _, serve_serve_pair, mean_lawWith_map]
  refine (mean_lawWith_serve _ (hostWith z enc Γ H E _) _ _ _ fun r => ind (φ r.1.2.1)).trans ?_
  refine (keys_late z enc Γ H E _ _ _).trans (mean_congr _ fun κ _ => ?_)
  refine (mean_const (unif (Coins p)) _).symm.trans (mean_congr _ fun ω _ => ?_)
  refine (two_tables z enc Γ H E κ ω _ fun _ s => ind (φ s)).trans ?_
  rw [eventAt_eq]; simp only [hz, true_and]
  exact mean_lawWith_serve (ro law₂) (host 0 z (nth κ) ω enc Γ H E) (𝒜 z.public) _ _ fun r => ind (φ r.1.2.state)
theorem event_conceal (inj : Injective enc) {Q} (hQ : ∀ k, (𝒜 k).Calls Sum.isLeft Q) :
    (eventIn enc Γ H E φ 𝒜 0).toReal ≤ (eventIn enc Γ H E φ 𝒜 1).toReal + (4 * Q + 2 * π.slots ^ 2) / 2 ^ 256 := by
  refine toReal_le_add_ofReal (eventIn_ne_top _ _ _ _ _ _ _) (by positivity) ?_
  simp only [eventIn, eventAt_eq]
  have step (z : Seeds p.N π) (κ : Keys p) (ω) : mean (lawWith (hostAt z (nth κ) ω enc Γ H E 0) (𝒜 z.public) Mem.start)
      (fun r => ind (z.Apart ∧ φ r.2.1.state)) ≤ mean (lawWith (hostAt z (nth κ) ω enc Γ H E 1) (𝒜 z.public) Mem.start)
      fun r => ind (z.Apart ∧ φ r.2.1.state) + ind (z.Apart ∧ Guessed z (nth κ) r.2) := by
    by_cases ap : z.Apart
    · simp only [ap, true_and]
      exact ((two_tables z enc Γ H E κ ω (𝒜 z.public) fun _ s => ind (φ s)).trans (mean_lawWith_serve (ro law₂)
        (host 0 z (nth κ) ω enc Γ H E) (𝒜 z.public) _ _ fun r => ind (φ r.1.2.state))).symm.trans_le
        (untilGuess p π z κ ω enc Γ H E _ (𝒜 z.public) (fun _ s => ind (φ s)) inj ap fun _ _ => ind_le_one _)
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
theorem event_scrub {a} (ha : ∀ k, (𝒜 k).Calls Sum.isRight a) :
    (eventIn enc Γ H E φ 𝒜 1).toReal ≤ (eventIn enc Γ H E φ 𝒜 2).toReal + 2 * p.N * a / 2 ^ 256 := by
  have : eventIn enc Γ H E φ 𝒜 1 ≤ eventIn enc Γ H E φ 𝒜 2 + a * (p.N * (2 ^ 256)⁻¹) := by
    rw [eventIn, eventIn, ← mean_const (Env.closed.law (seeds π)) (a * _), ← mean_add]
    refine mean_mono _ fun z _ => ?_
    rw [← mean_const (unif (Keys p)) (a * _), ← mean_add]
    refine mean_mono _ fun keys _ => ?_
    rw [← mean_const (unif (Coins p)) (a * _), ← mean_add]
    exact mean_mono _ fun ω _ => scrub_run (ha _) (fun _ => ind_le_one _) ⟨.first _, fun _ h => (h rfl).elim⟩
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨eventIn_ne_top _ _ _ _ _ _ _, by finiteness⟩) this).trans ?_
  rw [ENNReal.toReal_add (eventIn_ne_top _ _ _ _ _ _ _) (by finiteness)]
  gcongr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [div_eq_mul_inv]
  have : (0 : ℝ) ≤ a * (p.N * (2 ^ 256)⁻¹) := by positivity
  linarith
theorem event_redraw (hr : p.rows ≤ 2 ^ 24) (inj : Injective enc) : (eventIn enc Γ H E φ 𝒜 2).toReal ≤ (eventIn enc Γ H E φ 𝒜 3).toReal := by
  refine ENNReal.toReal_mono (eventIn_ne_top _ _ _ _ _ _ _) (mean_mono _ fun z _ => mean_mono _ fun keys _ => mean_le _ fun ω _ => ?_)
  have fi := Fine.first (π := π) (nth keys)
  unfold eventAt
  rw [late_eq _ _ fi, val, runs, mean_lawWith_serve]
  have := Path.couples (fun x s t _ h => twin_step (z := z) (ω := ω) (Γ := Γ) (H := H) (E := E) hr inj x s t h)
    (path_any (ans := fun _ _ => True) (𝒜 z.public)) (s := (Mem.first, fun _ => none)) (t := (Mem.first, fun _ => none))
    ⟨rfl, rfl, rfl, fi, ⟨nofun, nofun⟩, fun _ _ => rfl, fun k sid i l _ => by simp [dealers, State.dealer, Mem.first],
      fun _ _ _ _ _ _ _ => .inl ⟨rfl, rfl⟩⟩
  simpa using this _ _ (fun _ => ind_le_one _) fun r r' h => ind_mono (by rw [h.2.2.state]; exact id)
theorem event_relabel [Countable π.kem.EK] (rows : p.rows ≤ 2 ^ 24) (inj : Injective enc) :
    (eventIn enc Γ H E φ 𝒜 3).toReal ≤ deepChance enc Γ H E 𝒜 fun _ m => φ m.shadow.state ∨ m.Bad := by
  rw [deep_eq]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)
    (mean_mono _ fun z _ => mean_mono _ fun keys _ => mean_mono _ fun ω _ => ?_)
  have e (c : Tabs p π ((Label p π × Bytes × Sig) × Mem p π)) (φ) : val c φ (fun _ => none) =
      mean (lazy Index.law (c.via fun a => call (R := Index.Out) (.inl a)) fun _ => none) φ := by
    rw [lazy_inl, lazy_eq_lawWith, mean_map, show (fun a => Index.law (.inl a : Index p π)) = laws by funext a; cases a <;> rfl]; rfl
  by_cases ap : z.Apart
  swap; · simp [eventAt, val, ap]
  rw [eventAt, e]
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
  rcases h with h | ⟨-, -, l, -⟩
  · exact ⟨ap, .inr (h.imp id .inl)⟩
  · exact ⟨ap, .inl (by rw [← l.side.state]; exact w.2)⟩
end Gyre.Records.Shape

namespace Gyre.Records
open Common Classical Function
open Gyre.Circuit (nth)
open Finset hiding image
open Gyre.Engine (Setup Party Suite Coins Poly)
open Gyre.Reshare (luck Short Bounded)
open Gyre.Keyed (Nil)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
  {φ : State p π → Prop} {ψ : Reshare.State p → Prop} {𝒜 : Adversary p π}

variable (Γ H E ψ) in
/-- The chance of an event on the last state of the ideal game. -/
def idealEvent (𝒜 : Reshare.Adversary p) : ℝ := (World.plain H E).Pr (do
  let (_, s, _) ← Reshare.play Γ H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
  pure (ψ s))
variable (enc φ ψ) in
/-- The event passes from a state of the parties to each ideal state that is tied to it. -/
def EventTied : Prop := ∀ g z wd ω gf s s' t, Tied g z ω enc (reader g z wd ω gf) s s' t → φ s.state → ψ t
theorem event_tracks (G : Γ.Good) (pass : EventTied enc φ ψ) {Q a} (ok : Fair p π enc 𝒜 Q a) (z : Seeds p.N π) (keys ω) (g : Whole p π) (ap : z.Apart) :
    mean (fixed g ((𝒜 z.public).serve (hostDeep z keys ω enc Γ H E) .start)) (fun y => ind (φ y.2.shadow.state ∧ ¬ y.2.Bad)) ≤
      mean (fixed g (rightRun Γ H E ω z keys enc 𝒜)) fun y => ind (ψ y.2) := by
  obtain ⟨hN, hr, _, hc, inj, _⟩ := ok
  obtain ⟨J, j₀, h⟩ := steps G p π enc H E z keys ω g hc hN hr inj
  have proj := lawWith_abs (h := fun x m => fixed g (hostDeep z keys ω enc Γ H E x m))
    (h' := hostNoted z keys ω enc Γ H E g) (fun m => (m.shadow, m.gifts)) (fixed_hostNoted z keys ω enc Γ H E g) (𝒜 z.public) .start
  have run := until_bad (h := hostNoted z keys ω enc Γ H E g)
    (h' := fun x u => rgt g ω Γ H E (respond z enc Γ H E keys x) u) (Bad := fun s => s.1.Bad)
    (Inv := fun s u => Tied g z ω enc (reader g z (widthOf Γ H E) ω s.2) s.1 u.1 u.2 ∧ J s.1 s.2)
    (fun x s b r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact (leaves_fixed ((Gains.hostSim z keys ω _ enc Γ H E x).out s.1) y hy).bad b)
    (fun x s u T nb => PMF.map_id (rgt g ω Γ H E _ u) ▸ Coupled.map (h x s.1 u.1 u.2 s.2 T.1 T.2 nb)) (𝒜 z.public)
    (s := (Full.start.shadow, 0)) (t := (Full.start.shadow, ⟨[], [], [], [], []⟩)) (.inr ⟨tied_start ap, j₀⟩)
  rw [fixed_serve, rightRun, fixed_bind, mean_bind, fixed_serve]
  refine (mean_ind_mono _ (E' := fun y => φ y.2.shadow.state ∧ ¬ y.2.shadow.Bad) fun y _ w => ⟨w.1, fun b => w.2 (.inr b)⟩).trans ?_
  rw [← mean_map _ (fun y : _ × Full p π => (y.1, y.2.shadow, y.2.gifts)) fun y => Common.ind (φ y.2.1.state ∧ ¬ y.2.1.Bad), proj]
  refine le_trans (run _ _ (fun _ => ind_le_one _) fun r r' e => ?_) (le_of_eq ((add_zero _).trans (one_mul _)))
  by_cases w : φ r.2.1.state ∧ ¬ r.2.1.Bad
  swap; · rw [ind_neg w]; exact zero_le
  obtain ⟨e, T, -⟩ := e.resolve_left w.2
  have iw := pass _ _ _ _ _ _ _ _ T w.1
  obtain ⟨y, s', t⟩ := r'
  obtain ⟨_, s, gf⟩ := r
  cases e
  have c := couple_blind (g := g) (ω := ω) (Γ := Γ) (H := H) (E := E) (t := t)
    (Blind.name y.1 s s'.state T.same).1 (Tri.name T.listed y.1)
  rw [← T.twin] at c
  rw [fixed_bind, mean_bind]
  refine (ind_le_one _).trans ((mean_const (lft g (name y.1).run s) 1).ge.trans (le_trans (c _ _ (fun _ => le_rfl) fun a a' e => ?_)
    (le_of_eq ((add_zero _).trans (one_mul _)))))
  obtain ⟨rfl, -⟩ := e
  exact (ind_pos iw).ge.trans (Eq.ge (mean_pure _ _))
theorem event_follows (G : Γ.Good) (pass : EventTied enc φ ψ) {Q a} (ok : Fair p π enc 𝒜 Q a) :
    deepChance enc Γ H E 𝒜 (fun _ m => φ m.shadow.state ∧ ¬ m.Bad) ≤ idealEvent Γ H E ψ (simulator enc Γ H E 𝒜) := by
  refine le_trans ?_ (pr_closed (Reshare.play (Q := Empty) (R := Nil) Γ H E (fun _ _ _ _ _ _ v z => pure (v, z)) ()
    (simulator enc Γ H E 𝒜) >>= fun y => pure (ψ y.2.1))).ge
  rw [deepChance, pr_closed]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) ?_
  simp only [Reshare.play, simulator_eq, dist_bind, dist_sample, dist_pure, mean_bind, mean_pure, serve_seq, closed_serve,
    serve_sample, bind_map_left, dist_aside_closed, dist_aside_sample]
  rw [mean_comm (unif (Coins p))]
  refine mean_mono _ fun z _ => ?_
  rw [mean_comm (unif (Coins p))]
  refine mean_mono _ fun keys _ => mean_mono _ fun ω _ => ?_
  rw [flat_run Γ H E ω z (nth keys) enc 𝒜 fun y => ind (ψ y.2), Env.law_random, Env.law_random]
  have (x : Index p π) : Countable x.Out := by
    rcases x with (x | x) | x | x <;> first | infer_instance | (cases x <;> infer_instance)
  by_cases ap : z.Apart
  · simp only [ap, true_and]
    exact lazy_le_of_fixed _ _ _ _ _ fun g => event_tracks G pass ok z (nth keys) ω g ap
  · exact mean_le _ fun y _ => by rw [ind_neg fun h => ap h.1]; exact zero_le
set_option exponentiation.threshold 600 in
/-- An event of the parties on the real service is at most as likely as its image in the ideal game, up to the terms of the primitives and guesses. -/
theorem event_le [Inhabited π.sig.Sig] (G : Γ.Good) (pass : EventTied enc φ ψ) {Q a} (ok : Fair p π enc 𝒜 Q a) :
    chance p.C False (watched enc Γ H E φ 𝒜) ≤
      idealEvent Γ H E ψ (simulator enc Γ H E 𝒜) + linkTerms (watched enc Γ H E φ 𝒜) + guesses p π Q a := by
  have ⟨_, hr, _, hc, inj, c, _⟩ := ok
  have := provides p.N π p.C (watched enc Γ H E φ 𝒜)
  have := Shape.event_split (enc := enc) (Γ := Γ) (H := H) (E := E) (φ := φ) (𝒜 := 𝒜)
  have := Shape.event_conceal (Γ := Γ) (H := H) (E := E) (φ := φ) inj fun k => (c k).1
  have := Shape.event_scrub (enc := enc) (Γ := Γ) (H := H) (E := E) (φ := φ) fun k => (c k).2
  have := Shape.event_redraw (Γ := Γ) (H := H) (E := E) (φ := φ) (𝒜 := 𝒜) hr inj
  have := Shape.event_relabel (Γ := Γ) (H := H) (E := E) (φ := φ) (𝒜 := 𝒜) hr inj
  have := deep_split (Γ := Γ) enc H E 𝒜 (fun _ m => φ m.shadow.state) fun _ m => m.Bad
  have := rare Γ p π enc H E 𝒜 0 0 Q a ok
  have := event_follows (H := H) (E := E) G pass ok
  rw [guesses, add_div, linkTerms]; dsimp only at *; linarith

variable (E) in
/-- The event of the claim on the key in the ideal game. -/
def IdealLoses (s : Reshare.State p) : Prop := ∃ x ∈ s.disk, x.2.1.Fit ∧ ¬ ∃ key : Pair, Short key ∧ x.2.1.key.2 = image (E x.2.1.key.1) key ∧
  ∀ name : Reshare.Name p, name.Fit → name.root = x.2.1.root → ∃ P : Fin (5 * 256) → Poly p, ∀ k, name.com.cut (P k) = P k ∧
    ((∃ j, (s.stored j name).isSome) → P k 0 = modq key.1 k) ∧ ∀ j v, (j, name, v) ∈ s.disk → v k = name.com.at (P k) j
theorem loses_passes : EventTied enc (State.Loses E) (IdealLoses E) := by
  rintro g z wd ω gf s s' t T ⟨a, fit, many, no⟩
  have across {j b v} (h : (j, b, v) ∈ s.state.disk) : ∃ b', trName s b = some b' ∧ (j, b', v) ∈ t.disk := by
    obtain ⟨⟨_, b', _⟩, hd, rfl, e, rfl⟩ := forall₂_left T.disk h
    exact ⟨b', e, hd⟩
  obtain ⟨i, hi⟩ := card_pos.1 (Nat.zero_lt_of_lt many)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hi).2
  obtain ⟨a', ea, ha⟩ := across (stored_mem hu)
  refine ⟨_, ha, (trName_fit ea).2 fit, fun ⟨key, short, img, all⟩ => no ⟨key, short, trName_key ea ▸ img, fun b fb root => ?_⟩⟩
  by_cases hb : ∃ j v, (j, b, v) ∈ s.state.disk
  · obtain ⟨j, v, hb⟩ := hb
    obtain ⟨b', eb, hb'⟩ := across hb
    obtain ⟨P, hP⟩ := all b' ((trName_fit eb).2 fb) (Option.some.inj ((trName_root eb).symm.trans (root ▸ trName_root ea)))
    rw [trName_com eb] at hP
    refine ⟨P, fun k => ⟨(hP k).1, (hP k).2.1 ⟨j, ?_⟩, fun j' v' h => ?_⟩⟩
    · rw [Reshare.State.stored, Option.isSome_map, List.find?_isSome]; exact ⟨_, hb', by simp⟩
    · obtain ⟨b'', e, h'⟩ := across h
      obtain rfl := Option.some.inj (e.symm.trans eb)
      exact (hP k).2.2 _ _ h'
  · refine ⟨fun k i => if i = 0 then modq key.1 k else 0, fun k => ⟨funext fun i => ?_, if_pos rfl, fun j v h => (hb ⟨j, v, h⟩).elim⟩⟩
    by_cases e : i = 0 <;> simp [Reshare.Committee.cut, e]
theorem keepsKey_of (G : Γ.Good) (h : ∀ (p : Setup) H E (𝒜 : Reshare.Adversary p) (qG a : ℕ), Bounded 𝒜 qG a →
    idealEvent Γ H E (IdealLoses E) 𝒜 ≤ (qG + p.T * a) * luck p) : KeepsKey Γ := fun p π _ enc H E 𝒜 Q a ok => by
  have h₁ := event_le (H := H) (E := E) G (loses_passes (E := E)) ok
  have h₂ := h p H E _ _ a (counts Γ p π enc H E 𝒜 0 0 Q a ok)
  rw [luck_eq] at h₂
  rw [oracleTerms]; dsimp only; linarith
end Gyre.Records

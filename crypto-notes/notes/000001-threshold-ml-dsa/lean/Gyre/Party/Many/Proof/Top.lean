import Gyre.Party.Many.Proof.Marks
import Gyre.Party.Many.Proof.Early
import Gyre.Party.Many.Proof.Seeded
import Gyre.Party.Bridge.Proof.Top
import Gyre.Records.Proof.TypedGiversTop
/-! # The translator plays the game with drawn secrets, from its steps -/
noncomputable section
namespace Gyre.Party.Many
variable [Width]
open Common Gyre.Circuit Classical Finset Function MeasureTheory
open scoped ENNReal
open Gyre.Engine (Setup Party)
open Gyre.Keyed (Key Digest Path)
open Gyre.Keyed.Typed (lazily fixedly asideLazily)
open Gyre.Records (Primitives Seeds Service Book Tag)
open Gyre.Records.Typed (In Code Counted)
open Gyre.Records.Typed.Givers (client marked)
open Gyre.Party.Bridge (drawn_outer whole_lazily InTab path_final path_serve path_up mean_joined calls_joined memo)
variable {p : Setup} {π : Primitives} {α : Type}
/-- A nonce as a draw of the program. -/
def drawnNonce : (x : Service p.N π ⊕ In p π) → Code p π (Two Service.Reply In.Out x)
  | .inr (.nonce ..) => sample (unif Digest)
  | x => call x
theorem law_fixedN (gt h) (c : Code p π α) (b) : lawWith (fixedN gt h) c b = lawWith (fixedly gt h) (c.via drawnNonce) b := by
  rw [lawWith_via, ← fixedly_eq]; congr 1; funext x b
  rcases x with x | x; swap; cases x
  all_goals first | exact (lawWith_call ..).symm | exact (lawWith_sample ..).symm
theorem law_freshly (h) (c : Code p π α) (b) : lawWith (freshly h) c b = lawWith (lazily In.law h) (c.via drawnNonce) b := by
  rw [lawWith_via, ← lazily_eq]; congr 1; funext x b
  rcases x with x | x; swap; cases x
  all_goals first | exact (lawWith_call ..).symm | exact (lawWith_sample ..).symm
theorem chance_real [Inhabited π.kem.EK] {enc mat Γ H E NG N} (𝒯 : Records.Typed.Adversary p π) : Records.chance p.C False (client enc mat Γ H E NG N 𝒯) =
    (mean (Env.closed.law (Records.seeds π)) fun z => mean (lawWith (lazily In.law (realSvc z))
      ((𝒯 z.public).serve (marked enc mat Γ H E z.public) (⟨[], [], [], [], []⟩, False)) (.empty, fun _ => none))
        fun r => Common.ind (Records.Typed.Won H E NG N r.1.1 r.1.2.1 ∨ r.1.2.2)).toReal := by
  rw [Records.chance, Env.Pr, Env.closed, Env.law_fixed, Env.law_fixed, ← mean_ind_true, KeyOnly.fixed_bind, mean_bind]
  refine congrArg _ (congrArg _ (funext fun z => ?_))
  rw [KeyOnly.fixed_map, fixed_serve, mean_map, ← lazily_eq]
  exact Records.Typed.Givers.client_mean (realSvc z) ..
theorem twin_le {κ : Fixed} {K : ℕ} {H E Ends} {𝒜 : Adversary p} {n a : ℕ} (z : Seeds p.N (primitives p κ K))
    (h1 : Counted enc (mat E) su H E (translator (p := p) κ K wd H E Ends 𝒜) n a) (h2 : (inner κ K wd H E Ends 𝒜 z.public).Calls Sum.isRight n) :
    mean (lawWith (lazily (fun x : Label × Input => unif x.1.Out) (under (lazily In.law (realSvc z)) (Records.Typed.answer enc (mat E) su H E z.public)))
      (inner κ K wd H E Ends 𝒜 z.public) ((⟨[], [], [], [], []⟩, .empty, fun _ => none), fun _ => none))
      (fun r => Common.ind (Twin κ r.2.1.1 ∨ r.1.2.twin)) ≤ (n + n : ℕ) ^ 2 / 2 ^ 512 := by
  refine (mean_joined (μ := Point.law) _ _ _ _ _ _ fun r : (_ × Desk p) × _ => Common.ind (Twin κ r.2 ∨ r.1.2.twin)).trans_le ?_
  rw [show Bridge.join (fun _ => none) (fun _ => none) = (fun _ => none : Tab (Point.Out (p := p) (π := primitives p κ K))) by funext z; cases z <;> rfl]
  refine le_trans (mean_mono _ fun r hr => ind_mono fun t => ?_) (collides_le (calls_joined (ν := fun x : Label × Input => unif x.1.Out) h2 ?_) _)
  · have := path_final r hr (path_serve (I := Named fun x => r.2.2 (.inl x)) (ans' := Tells r.2.2) (fun x s hs => ?_)
      (path_serve (I := fun U => ∀ c v, U c = some v → r.2.2 (.inr c) = some v) (fun x U hU => ?_) (marked_inner (F := r.2.2) 𝒜 z.public)
        fun _ _ h => by cases h) fun _ _ h => by simp at h)
    · exact t.elim (twin_collides this.2) this.1.1
    · rcases x with x | x
      · refine path_up ?_ (ans := InTab fun x => r.2.2 (.inl x)) (fun _ _ => trivial) fun _ _ => id
        rcases x with x | x
        · cases x <;> first | exact ⟨trivial, hs⟩ | exact ⟨trivial, fun _ a => ⟨a, hs⟩⟩ | exact ⟨trivial, fun _ _ => ⟨trivial, hs⟩⟩
        · exact (named _ z.public (.inr x) s hs).imp fun _ h => ⟨trivial, h⟩
      · exact ⟨trivial, fun _ a => ⟨a, hs⟩⟩
    · rcases x with x | x
      · exact ⟨trivial, fun _ a => ⟨a, hU⟩⟩
      · cases e : U x <;> simp only [memo, e]
        · refine ⟨trivial, fun v a => ⟨a, fun c w k => ?_⟩⟩
          by_cases d : c = x
          · subst d; simp only [update_self, Option.some.injEq] at k; exact k ▸ a
          · exact hU c w ((@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ d _ U).symm.trans k)
        · exact ⟨hU _ _ e, hU⟩
  · have := (h1 z.public).1
    rw [Records.Typed.served, translator, aside, Functor.map_map, serve_map] at this
    exact this.of_map
theorem game_eq {κ K H E Ends dec NG N} (𝒜 : Adversary p) : Drawn.game p κ K H E Ends dec wd NG N 𝒜 =
    (mean (unif Table) fun g => mean (unif (Fin p.N → Seed)) fun ids => mean (unif (Fin K → Seed)) fun kem =>
      mean (unif (Fin K → Seed → Seed32)) fun c => mean (Env.closed.law (Drawn.run κ H E Ends dec g ids ⟨kem, c⟩ NG N 𝒜)) fun r => Common.ind r).toReal := by
  simp only [← mean_bind]
  rw [mean_ind_true]
  simp only [← Env.law_sample_seq]; rfl
theorem seed_le {κ : Fixed} {K : ℕ} {H E Ends NG N} {𝒜 : Adversary p} {n a : ℕ} (z : Seeds p.N (primitives p κ K))
    (h1 : Counted enc (mat E) su H E (translator (p := p) κ K wd H E Ends 𝒜) n a) (h2 : (inner κ K wd H E Ends 𝒜 z.public).Calls Sum.isRight n) :
    mean (unif Table) (fun gp => mean (lawWith (freshly (realSvc z)) (tRun κ H E Ends gp z 𝒜) (.empty, fun _ => none)) fun r =>
      Common.ind ((Records.Typed.Won H E NG N (digestOf r.1.1.1.1, r.1.1.1.2) r.1.2.1 ∨ r.1.2.2) ∨ Twin κ r.1.2.1 ∨ r.1.1.2.twin)) ≤
    mean (lawWith (lazily In.law (realSvc z)) ((translator κ K wd H E Ends 𝒜 z.public).serve (marked enc (mat E) su H E z.public) (⟨[], [], [], [], []⟩, False))
      (.empty, fun _ => none)) (fun r => Common.ind (Records.Typed.Won H E NG N r.1.1 r.1.2.1 ∨ r.1.2.2)) + (n + n : ℕ) ^ 2 / 2 ^ 512 := by
  refine (mean_mono _ fun gp _ => fresh_le ((inner κ K wd H E Ends 𝒜 z.public).via (onTable κ gp)) z.public _ (φ := fun r => Common.ind
    ((Records.Typed.Won H E NG N (digestOf r.1.1.1, r.1.1.2) r.2.1 ∨ r.2.2) ∨ Twin κ r.2.1 ∨ r.1.2.twin)) fun _ => ind_le_one _).trans ?_
  rw [lazily_eq, mean_lawWith_serve, translator, lawWith_map, asideLazily, mean_map, mean_map]
  simp only [mean_lawWith_serve, lawWith_via]
  generalize hh : under (lazily In.law (realSvc z)) (marked enc (mat E) su H E z.public) = h
  have hosts (gp : Table) : (fun x t => lawWith h (onTable κ gp x) t) = fixedly (cover (fun _ => none) gp) h := by
    funext x t; cases x; exact lawWith_call ..; rfl
  simp only [hosts]
  generalize hc : inner κ K wd H E Ends 𝒜 z.public = c
  rw [whole_lazily (V := fun x : Label × Input => x.1.Out) h c]
  refine (mean_mono _ fun r _ => ind_or_le _ _).trans ?_
  rw [mean_add]
  subst hh hc
  refine add_le_add le_rfl (le_of_eq_of_le ?_ (twin_le z h1 h2))
  rw [← lawWith_abs (h := lazily (fun x : Label × Input => unif x.1.Out) (under (lazily In.law (realSvc z)) (marked enc (mat E) su H E z.public)))
    (fun u => ((u.1.1.1, u.1.2), u.2)) (fun x u => ?_) _ (((⟨[], [], [], [], []⟩, False), .empty, fun _ => none), fun _ => none), mean_map]
  rcases x with x | x
  · simp only [lazily, under, ← Records.Typed.Givers.same p _ enc (mat E) su H E z.public x u.1.1, lawWith_map, PMF.map_comp]; rfl
  · simp only [lazily, PMF.map_comp]; rfl
/-- On fixed tables, the game with drawn secrets wins no more often than the translator on the real service, or a twin appears, or two honest
identity keys are equal, or a link key is named early. -/
theorem drawn_le (hD : CouplesD) (hL : Links) {κ K H E Ends dec NG N} (𝒜 : Adversary p) (cd : Coded wd p) (sz : Sizes κ) (gd : Decoder.Good dec)
    {a : ℕ} (hc : ∀ k, Law.Calls (fun x => !(x matches .hash _)) (𝒜 k) a) (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table) :
    (mean (unif (Fin p.N → Seed)) fun ids => mean (unif (Fin K → Seed)) fun kem => mean (unif (Fin K → Seed → Seed32)) fun c =>
      mean (Env.closed.law (Drawn.run κ H E Ends dec (glued κ wd gt gp) ids ⟨kem, c⟩ NG N 𝒜)) fun r => Common.ind r) ≤
    (mean (Env.closed.law (Records.seeds (primitives p κ K))) fun z => mean (lawWith (fixedN gt (realSvc z)) (tRun κ H E Ends gp z 𝒜) .empty)
      fun r => Common.ind ((Records.Typed.Won H E NG N (digestOf r.1.1.1.1, r.1.1.1.2) r.1.2.1 ∨ r.1.2.2) ∨ Twin κ r.1.2.1 ∨ r.1.1.2.twin)) +
      .ofReal (alike p κ) + .ofReal (ahead p κ K a) := by
  rw [seeded]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (alike_le (K := K) κ)) le_rfl)
  rw [← mean_add, ← mean_add_const]
  refine mean_mono _ fun ids _ => ?_
  by_cases h : Apart (π := primitives p κ K) (publics κ ids)
  · refine le_trans ?_ (add_le_add le_self_add ((mean_comm ..).trans_le (mean_le (unif (Fin K → Seed → Seed32)) fun c _ =>
      early_le (κ := κ) (H := H) (E := E) (Ends := Ends) (dec := dec) (g := glued κ wd gt gp) ids c (hc (keys κ ids)))))
    rw [← mean_add]
    refine mean_mono _ fun kem _ => ?_
    rw [← mean_add_const]
    refine (mean_const (unif (Tag p.T → Fin K → Key)) _).ge.trans (mean_mono _ fun u _ => ?_)
    refine le_trans ?_ (add_le_add (hL p κ K H E Ends gt gp (seedsOf κ ids kem u) (linkAt κ gt gp)
      (fun y s => Records.Typed.Won H E NG N (digestOf y.1, y.2) s) 𝒜) le_rfl)
    rw [← mean_add]
    exact mean_mono _ fun c _ => hD p κ K H E Ends dec 𝒜 NG N gt gp ⟨⟨kem, c⟩, ids⟩ _ cd sz gd ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, h⟩
  · rw [ind_pos h]
    exact le_add_right (le_add_left (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _))
theorem translates_of (hT : Tables) (hD : CouplesD) (hL : Links) (hC : Counts wd) : Translates wd := by
  intro p κ K H E Ends dec 𝒜 NG N Q a F G cd sz gd bd
  have _ : ∀ x : In p (primitives p κ K), Countable x.Out := fun x => by cases x <;> infer_instance
  have _ : ∀ x : In p (primitives p κ K), DiscreteMeasurableSpace x.Out := fun _ => ⟨fun _ => trivial⟩
  obtain ⟨c1, c2⟩ := hC p κ K H E Ends 𝒜 Q a F G bd
  have pos : 0 ≤ alike p κ := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have pos' := ahead_nonneg p κ K a
  rw [game_eq, chance_real, twins, add_assoc, add_assoc]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) (by positivity) ?_
  rw [hT p κ K wd, ENNReal.ofReal_add (by positivity) (add_nonneg pos pos'), ENNReal.ofReal_add pos pos', ← add_assoc, ← add_assoc]
  refine (lintegral_mono fun gt => mean_mono _ fun gp _ => drawn_le hD hL 𝒜 cd sz gd (fun k => (bd k).2.1.law) gt gp).trans ?_
  simp only [mean_add_const]
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const, lintegral_const, lintegral_const, measure_univ, mul_one, mul_one]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  have e := drawn_outer (In.law (p := p)) ((unif Table).bind fun gp => (Env.closed.law (Records.seeds (n := p.N) (primitives p κ K))).map (gp, ·))
    (fun y => realSvc y.2) (fun y => (tRun κ H E Ends y.1 y.2 𝒜).via drawnNonce) .empty
    fun r => Common.ind ((Records.Typed.Won H E NG N (digestOf r.1.1.1.1, r.1.1.1.2) r.1.2.1 ∨ r.1.2.2) ∨ Twin κ r.1.2.1 ∨ r.1.1.2.twin)
  simp only [mean_bind, mean_map, ← law_fixedN, ← law_freshly] at e
  rw [e, mean_comm, ← mean_add_const]
  refine mean_mono _ fun z _ => (seed_le z c1 (c2 _)).trans (add_le_add le_rfl (le_of_eq ?_))
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, Nat.cast_add, two_mul]
end Gyre.Party.Many

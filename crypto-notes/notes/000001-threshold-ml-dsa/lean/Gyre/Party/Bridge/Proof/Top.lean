import Gyre.Party.Bridge.Proof.Marks
import Gyre.Party.Bridge.Proof.Mirror
import Common.Tools.Calls
/-! # The translator plays the game with drawn secrets, from its steps -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset Function MeasureTheory
open scoped ENNReal
open Gyre.Keyed (Key Digest Primitives Seeds Service Book Path)
open Gyre.Keyed.Typed
section General
variable {Q Q' Z Z' σ τ α A : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
theorem drawn_outer [∀ z, MeasurableSpace (V z)] [∀ z, DiscreteMeasurableSpace (V z)] [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z))
    (l : PMF A) (h : A → (x : Q) → σ → PMF (R x × σ)) (P : A → Prog (Q ⊕ Z) (Two R V) α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    ∫⁻ g, mean l (fun a => mean (lawWith (fixedly g (h a)) (P a) s) φ) ∂(Measure.infinitePi fun z => (ν z).toMeasure) =
      mean l fun a => mean (lawWith (lazily ν (h a)) (P a) (s, fun _ => none)) fun r => φ (r.1, r.2.1) := by
  have e := lazy_eq_integral ν (.draw l fun a => (P a).serve (drawing (h a)) s) φ fun _ => none
  simp only [avg_eq_mean, lazy, fixed, mean_bind, fixed_serve, fixed_drawing] at e
  refine e.symm.trans (congrArg _ (funext fun a => ?_))
  rw [lazy_eq_lawWith, mean_map, ← under_drawing]
  exact mean_lawWith_serve (ro ν) (drawing (V := V) (h a)) (P a) s _ fun r => φ r.1
/-- A finite table drawn whole is a table drawn as it is read. -/
theorem whole_lazily [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] {i : Fintype ((z : Z) → V z)} (h : (x : Q) → σ → PMF (R x × σ))
    (P : Prog (Q ⊕ Z) (Two R V) α) (s : σ) (T : Tab V) (φ : α × σ → ℝ≥0∞) :
    mean (@unif ((z : Z) → V z) i _) (fun g => mean (lawWith (fixedly (cover T g) h) P s) φ) =
      mean (lawWith (lazily (fun z => unif (V z)) h) P (s, T)) fun r => φ (r.1, r.2.1) := by
  induction P generalizing s T with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw l k ih => simp only [lawWith, mean_bind, ← ih]; exact mean_comm ..
  | ask x k ih =>
    rcases x with x | x <;> simp only [lawWith, mean_bind, lazily, fixedly, mean_map, mean_pure, ← ih]
    · exact mean_comm ..
    cases e : T x with
    | some v => rw [ro_some _ e, mean_pure]; simp only [cover, e, Option.getD_some]
    | none =>
      rw [ro_none _ e, mean_map]
      let q : ((z : Z) → V z) × V x ≃ ((z : Z) → V z) × V x := ⟨fun y => (update y.1 x y.2, y.1 x), fun y => (update y.1 x y.2, y.1 x),
        fun y => by simp, fun y => by simp⟩
      have h := mean_unif_equiv q fun y => mean (lawWith (fixedly (cover T y.1) h) (k (cover T y.1 x)) s) φ
      rw [mean_unif_prod, mean_unif_prod] at h
      simp only [mean_const, q, Equiv.coe_fn_mk, cover_update e] at h
      rw [← h, mean_comm]
      simp only [cover, update_self, Option.getD_some]
end General
variable {p : Setup} {π : Primitives} {α : Type}
/-- A nonce as a draw of the program. -/
def drawnNonce : (x : Service p.N π ⊕ In p π) → Code p π (Two Service.Reply In.Out x)
  | .inr (.nonce ..) => sample (unif Digest)
  | x => call x
theorem law_fixedN (gt h) (c : Code p π α) (b) : lawWith (fixedN gt h) c b = lawWith (fixedly gt h) (c.via drawnNonce) b := by
  rw [lawWith_via]; congr 1; funext x b
  rcases x with x | x; swap; cases x
  all_goals first | exact (lawWith_call ..).symm | exact (lawWith_sample ..).symm
theorem law_freshly (h) (c : Code p π α) (b) : lawWith (freshly h) c b = lawWith (lazily In.law h) (c.via drawnNonce) b := by
  rw [lawWith_via]; congr 1; funext x b
  rcases x with x | x; swap; cases x
  all_goals first | exact (lawWith_call ..).symm | exact (lawWith_sample ..).symm
theorem chance_real {enc mat Γ H E NG N} (𝒯 : Keyed.Typed.Adversary p π) : Keyed.chance p.C False (client enc mat Γ H E NG N 𝒯) =
    (mean (Env.closed.law (Keyed.seeds π)) fun z => mean (lawWith (lazily In.law (realSvc z)) (Keyed.Typed.served enc mat Γ H E 𝒯 z.public)
      (.empty, fun _ => none)) fun r => Common.ind (Keyed.Typed.Won H E NG N r.1.1 r.1.2)).toReal := by
  rw [Keyed.chance, Env.Pr, Env.closed, Env.law_fixed, Env.law_fixed, ← mean_ind_true, KeyOnly.fixed_bind, mean_bind]
  refine congrArg _ (congrArg _ (funext fun z => ?_))
  rw [KeyOnly.fixed_map, fixed_serve, mean_map, client, mean_lawWith_seq, asideLazily, mean_map]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨⟨name, m, σ⟩, s⟩, b, T⟩
  dsimp only
  split_ifs with hf
  · simp [Keyed.Typed.Won, hf, Common.ind]
  cases hk : s.disk.find? (·.name = name) with
  | none => simp [hk, hf, Keyed.Typed.Won, Common.ind]
  | some k =>
    obtain ⟨v, hv, hacc⟩ := accepts_fixed H E k.rho k.t m σ
    simp only [hk, mean_lawWith_seq, lawWith_closed, Env.closed, Env.law_fixed, hv, PMF.pure_map, mean_pure, mean_lawWith_pure, Keyed.Typed.Won]
    refine ind_congr ?_
    simp [hacc, hf]
theorem twin_le {κ : Fixed} {H E Ends} {𝒜 : Party.Adversary} {n a : ℕ} (z : Seeds p.N (prims κ))
    (h1 : Counted enc (mat E) su H E (translator (p := p) κ wd H E Ends 𝒜) n a) (h2 : (inner κ wd H E Ends 𝒜 z.public).Calls Sum.isRight n) :
    mean (lawWith (lazily (fun x : Label × Input => unif x.1.Out) (under (lazily In.law (realSvc z)) (Keyed.Typed.answer enc (mat E) su H E z.public)))
      (inner κ wd H E Ends 𝒜 z.public) ((⟨∅, none, [], [], [], [], false⟩, .empty, fun _ => none), fun _ => none))
      (fun r => Common.ind (Twin κ r.2.1.1 ∨ r.1.2.twin)) ≤ (n + n : ℕ) ^ 2 / 2 ^ 512 := by
  refine (mean_joined (μ := Point.law) _ _ _ _ _ _ fun r : (_ × Desk p) × _ => Common.ind (Twin κ r.2 ∨ r.1.2.twin)).trans_le ?_
  rw [show join (fun _ => none) (fun _ => none) = (fun _ => none : Tab (Point.Out (p := p) (π := prims κ))) by funext z; cases z <;> rfl]
  refine le_trans (mean_mono _ fun r hr => ind_mono fun t => ?_) (collides_le (calls_joined (ν := fun x : Label × Input => unif x.1.Out) h2 ?_) _)
  · have := path_final r hr (path_serve (I := Named fun x => r.2.2 (.inl x)) (ans' := Told r.2.2) (fun x s hs => ?_)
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
    rw [Keyed.Typed.served, translator, aside, Functor.map_map, serve_map] at this
    exact this.of_map
theorem game_eq {κ H E Ends NG N} (𝒜 : Party.Adversary) : Drawn.game (p := p) κ H E Ends wd NG N 𝒜 =
    (mean (unif Table) fun g => mean (Env.closed.law (Drawn.run (p := p) κ H E Ends g NG N 𝒜)) fun r => Common.ind r).toReal := by
  rw [← mean_bind, mean_ind_true, ← Env.law_sample_seq]; rfl
theorem seed_le {κ : Fixed} {H E Ends NG N} {𝒜 : Party.Adversary} {n a : ℕ} (z : Seeds p.N (prims κ))
    (h1 : Counted enc (mat E) su H E (translator (p := p) κ wd H E Ends 𝒜) n a) (h2 : (inner κ wd H E Ends 𝒜 z.public).Calls Sum.isRight n) :
    mean (unif Table) (fun gp => mean (lawWith (freshly (realSvc z)) (tRun κ H E Ends gp z 𝒜) (.empty, fun _ => none)) fun r =>
      Common.ind (Keyed.Typed.Won H E NG N (digestOf r.1.1.1.1, r.1.1.1.2) r.1.2 ∨ Twin κ r.1.2 ∨ r.1.1.2.twin)) ≤
    mean (lawWith (lazily In.law (realSvc z)) (Keyed.Typed.served enc (mat E) su H E (translator κ wd H E Ends 𝒜) z.public)
      (.empty, fun _ => none)) (fun r => Common.ind (Keyed.Typed.Won H E NG N r.1.1 r.1.2)) + (n + n : ℕ) ^ 2 / 2 ^ 512 := by
  refine (mean_mono _ fun gp _ => fresh_le ((inner κ wd H E Ends 𝒜 z.public).via (onTable κ gp)) z.public _ (φ := fun r =>
    Common.ind (Keyed.Typed.Won H E NG N (digestOf r.1.1.1, r.1.1.2) r.2 ∨ Twin κ r.2 ∨ r.1.2.twin)) fun _ => ind_le_one _).trans ?_
  rw [Keyed.Typed.served, mean_lawWith_serve, translator, lawWith_map, asideLazily, mean_map, mean_map]
  simp only [mean_lawWith_serve, lawWith_via]
  generalize hh : under (lazily In.law (realSvc z)) (Keyed.Typed.answer enc (mat E) su H E z.public) = h
  have hosts (gp : Table) : (fun x t => lawWith h (onTable κ gp x) t) = fixedly (cover (fun _ => none) gp) h := by
    funext x t; cases x; exact lawWith_call ..; rfl
  simp only [hosts]
  generalize hc : inner κ wd H E Ends 𝒜 z.public = c
  rw [whole_lazily (V := fun x : Label × Input => x.1.Out) h c]
  refine (mean_mono _ fun r _ => ind_or_le _ _).trans ?_
  rw [mean_add]
  subst hh hc
  exact add_le_add le_rfl (twin_le z h1 h2)
theorem translates_of (hT : Tables) (hD : CouplesD) (hC : CountsFor wd) : TranslatesFor wd := by
  intro p κ H E Ends 𝒜 NG N Q a F G ok cd sz bd
  have _ : ∀ x : In p (prims κ), Countable x.Out := fun x => by cases x <;> infer_instance
  have _ : ∀ x : In p (prims κ), DiscreteMeasurableSpace x.Out := fun _ => ⟨fun _ => trivial⟩
  obtain ⟨c1, c2⟩ := hC p κ H E Ends 𝒜 Q a F G ok bd
  rw [game_eq, chance_real, twins]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) (by positivity) ?_
  rw [hT p κ wd _ (by have := ok.1; omega)]
  refine (lintegral_mono fun gt => mean_mono _ fun gp _ => hD p κ H E Ends 𝒜 NG N Q a F G gt gp ok cd sz bd).trans ?_
  have e := drawn_outer (In.law (p := p)) ((unif Table).bind fun gp => (Env.closed.law (Keyed.seeds (n := p.N) (prims κ))).map (gp, ·))
    (fun y => realSvc y.2) (fun y => (tRun κ H E Ends y.1 y.2 𝒜).via drawnNonce) .empty
    fun r => Common.ind (Keyed.Typed.Won H E NG N (digestOf r.1.1.1.1, r.1.1.1.2) r.1.2 ∨ Twin κ r.1.2 ∨ r.1.1.2.twin)
  simp only [mean_bind, mean_map, ← law_fixedN, ← law_freshly] at e
  rw [e, mean_comm, ← mean_add_const]
  refine mean_mono _ fun z _ => (seed_le z c1 (c2 _)).trans (add_le_add le_rfl (le_of_eq ?_))
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, Nat.cast_add, two_mul]
end Gyre.Party.Bridge

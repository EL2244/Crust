import Gyre.Records.Proof.TypedGivers
import Gyre.Records.Proof.TypedRequests
/-! # The mark of a newcomer with typed inputs goes down to the newcomer with ideal digests: whole runs -/
noncomputable section
namespace Gyre.Records.Typed.Givers
open Common Classical Finset MeasureTheory Prog
open Gyre.Engine (Setup Party Suite gyre liftHost aside_serve)
open Gyre.Reshare (luck)
open Gyre.Keyed (Nil closed Digest)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {u : Book p.N π × Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare} {m m₀ : Prop}

variable (mat Γ H E g z enc enc₀) in
/-- Equal answers, related states and a mark below for each mark above, unless the record is bad. -/
def Kin (y : (α × State p π × Prop) × Book p.N π × Rec p π) (y' : (α × Desk p π) × (Records.State p π.bare × Prop) × Book p.N π.bare) : Prop :=
  y.2.2.2.bad ∨ (y.1.1 = y'.1.1 ∧ Rel mat Γ H E g z enc enc₀ y.1.2.1 y.2 y'.1.2 y'.2.1.1 y'.2.2 ∧ (y.1.2.2 → y'.2.1.2))
theorem mirrors (F : Fine Γ z z' enc enc₀) (mv) : Mirrors mat Γ H E g z z' enc enc₀ mv := by
  cases mv
  case draw => apply mirrors_draw F
  case start => apply mirrors_start F
  case receive => apply mirrors_receive F
  case deal => apply mirrors_deal F
  case test => apply mirrors_test F
  case answer => apply mirrors_answer F
  case parts => apply mirrors_parts F
  case sums => apply mirrors_sums F
  case coin => apply mirrors_coin F
  case vouch => apply mirrors_vouch F
  case pass => apply mirrors_pass F
  case release => apply mirrors_release F
  case take => apply mirrors_take F
  case message => apply mirrors_message F
  case vote => apply mirrors_vote F
  case disclose => apply mirrors_disclose F
  case attest => apply mirrors_attest F
  case approve => apply mirrors_approve F
  case endorse => apply mirrors_endorse F
  case certify => apply mirrors_certify F
  case status => apply mirrors_status
theorem kin_step (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) (k : m → m₀) (x) :
    Coupled (Kin mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (marked enc mat Γ H E z.public x (s, m)) u)
      (lawWith (host3 Γ H E g z enc₀) (respond z' enc mat Γ H E x d) ((t, m₀), b₀)) := by
  have base : Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (answer enc mat Γ H E z.public x s) u)
      (law2 Γ H E g z enc₀ (respond z' enc mat Γ H E x) d (t, b₀)) := by
    rcases x with x | mv
    exacts [alike_ask F h x, mirrors F mv s u d t b₀ h]
  rw [← same p π enc mat Γ H E z.public x (s, m), law1, lawWith_map, law2, ← law3_abs (m₀ := m₀)] at base
  refine (coupled_support base.of_map).mono (fun y y' ⟨q, hy, hy'⟩ => ?_) le_rfl le_rfl
  by_cases nb : y.2.2.2.bad
  · exact .inl nb
  obtain ⟨e, rel⟩ := q.resolve_left nb
  exact .inr ⟨e, rel, fun w => (above F x y hy nb w).elim (fun w => law3_stays _ (k w) y' hy') fun o => beneath F h o y' hy'⟩
theorem kin_run (F : Fine Γ z z' enc enc₀) (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α)
    (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) (k : m → m₀) :
    Coupled (Kin mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (A.serve (marked enc mat Γ H E z.public) (s, m)) u)
      (lawWith (host3 Γ H E g z enc₀) (A.serve (respond z' enc mat Γ H E) d) ((t, m₀), b₀)) := by
  induction A generalizing s u d t b₀ m m₀ with
  | ret a => exact Coupled.pure (.inr ⟨rfl, h, k⟩)
  | draw l f ih =>
    have := (Coupled.refl l).bind (Rel₂ := Kin mat Γ H E g z enc enc₀) (f := fun v => law1 mat Γ H E g z ((f v).serve (marked enc mat Γ H E z.public) (s, m)) u)
      (f' := fun v => lawWith (host3 Γ H E g z enc₀) ((f v).serve (respond z' enc mat Γ H E) d) ((t, m₀), b₀)) fun v _ e => by subst e; exact ih v h k
    rwa [one_mul, add_zero] at this
  | ask x f ih =>
    rw [← add_zero (0 : ℝ≥0∞)]
    refine coupled_seq (kin_step F h k x) ?_
    rintro ⟨⟨v, s', m'⟩, b, r⟩ ⟨⟨v', d'⟩, ⟨t', m₀'⟩, b₀'⟩ (bad | ⟨e, rel, k'⟩)
    · exact fun φ φ' _ hφ => by
        rw [one_mul, add_zero, ← mean_const (lawWith _ _ _) (mean _ φ)]
        exact mean_mono _ fun a' _ => mean_le _ fun a ha => hφ a a' (.inl (bad_stays F bad _ a ha))
    · obtain rfl : v = v' := e
      exact ih v rel k'

/-! ## The two games as means -/
omit [Inhabited π.kem.CT] in
theorem client_mean {σ : Type} (h : (x : Service p.N π) → σ → PMF (x.Reply × σ)) (NG N : ℕ) (𝒜 : Adversary p π) (pub) (b : σ) :
    mean (lawWith h (client enc mat Γ H E NG N 𝒜 pub) b) (fun r => ind r.1) =
      mean (lawWith (lazily In.law h) ((𝒜 pub).serve (marked enc mat Γ H E pub) (⟨[], [], [], [], []⟩, False)) (b, fun _ => none))
        (fun r => ind (Won H E NG N r.1.1 r.1.2.1 ∨ r.1.2.2)) := by
  rw [client, mean_lawWith_seq, asideLazily, mean_map]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨⟨name, m, σ⟩, s, mark⟩, b, T⟩
  dsimp only
  cases hk : s.disk.find? (·.1.name = name) with
  | none => simp [hk, Won, ind]
  | some k =>
    obtain ⟨k, s1⟩ := k
    obtain ⟨v, hv, hacc⟩ := accepts_fixed H E k.rho k.t m σ
    simp only [hk, mean_lawWith_seq, lawWith_closed, Env.closed, Env.law_fixed, hv, PMF.pure_map, mean_pure,
      mean_lawWith_pure, Won]
    refine ind_congr ?_
    simp [hacc]
omit [Inhabited π.kem.CT] [Inhabited π.kem.EK] in
theorem chance_mean (a : Prop) (B : Client p.N π) : chance p.C a B = (mean (Env.closed.law (seeds π)) fun z => mean (lawWith
    (fun x b => fixed (fun _ => ()) (service (Q := Empty) (R := Nil) p.C a a z x b)) (B z.public) .empty) fun r => ind r.1).toReal := by
  rw [chance, Env.Pr, Env.closed, Env.law_fixed, Env.law_fixed, ← mean_ind_true, KeyOnly.fixed_bind, mean_bind]
  refine congrArg _ (congrArg _ (funext fun z => ?_))
  rw [KeyOnly.fixed_map, fixed_serve, mean_map]
omit [Inhabited π.kem.CT] in
/-- The mark alone is below the wider game, at any caps. -/
theorem flagged_le (𝒜 : Adversary p π) (NG N : ℕ) (a : Prop) :
    chance p.C a (flagged enc mat Γ H E 𝒜) ≤ chance p.C a (client enc mat Γ H E NG N 𝒜) := by
  rw [chance_mean, chance_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) (mean_mono _ fun z _ => ?_)
  rw [client_mean, flagged, mean_lawWith_map, asideLazily, mean_map]
  exact mean_mono _ fun r _ => ind_mono fun h => .inr h
theorem wider (Γ : Suite) : Wider Γ := by
  intro p π _ enc mat H E 𝒜 NG N a
  rw [chance_mean, chance_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) (mean_mono _ fun z _ => ?_)
  rw [client_mean, Typed.client, mean_lawWith_seq, asideLazily, mean_map, served, ← serve_same _ (⟨[], [], [], [], []⟩, False), lawWith_map, mean_map]
  refine mean_mono _ fun ⟨⟨⟨name, m, σ⟩, s, mark⟩, b, T⟩ _ => ?_
  dsimp only
  cases hk : s.disk.find? (·.1.name = name) with
  | none => simp [ind]
  | some k =>
    obtain ⟨v, hv, hacc⟩ := accepts_fixed H E k.1.rho k.1.t m σ
    simp only [mean_lawWith_seq, lawWith_closed, Env.closed, Env.law_fixed, hv, PMF.pure_map, mean_pure, mean_lawWith_pure]
    exact ind_mono fun w => .inl ⟨k, hk, hacc.2 w.1, w.2⟩
omit [Inhabited π.kem.CT] [Inhabited π.kem.EK] in
theorem enrol_marked (l : List (Party p)) (t : Records.State p π.bare) (m : Prop) :
    (l.mapM fun i => call (R := Two Records.In.Out fun _ => Records.Sent p π.bare) (Sum.inr (Records.Move.enrol i ()))).serve
      (Records.Givers.marked enc₀ Γ H E) (t, m) = (fun y => (y.1, y.2, m)) <$> (l.mapM fun i =>
        call (R := Two Records.In.Out fun _ => Records.Sent p π.bare) (Sum.inr (Records.Move.enrol i ()))).serve (Records.answer enc₀ Γ H E) t := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons, serve_seq, serve_call, serve_pure, Records.Givers.marked, Records.Givers.misread, pure_bind, or_false, bind_map_left,
      _root_.map_bind, map_pure, ih]
theorem below_mean (NG N : ℕ) (𝒜 : Adversary p π) (zb : Seeds p.N π.bare) :
    (mean (Env.closed.law (seeds π)) fun z₀ => mean (lawWith (lazily In.law (lazily Records.In.law (svc zb)))
      ((below enc mat Γ H E 𝒜 z₀).serve (liftHost (Records.Givers.marked enc₀ Γ H E)) (⟨[], [], [], []⟩, False)) ((enrolled, fun _ => none), fun _ => none))
        (fun r => ind (WonBelow H E NG N (labelOf r.1.1) r.1.2.1 ∨ r.1.2.2))) ≤
    mean (lawWith (svc zb) (Records.Givers.client enc₀ Γ H E NG N (extractor enc mat Γ H E 𝒜) zb.public) .empty) (fun r => ind r.1) := by
  rw [Records.Givers.client, mean_lawWith_seq, asideLazily, mean_map, extractor, serve_seq, serve_closed, mean_lawWith_seq,
    mean_lawWith_map, lawWith_closed, mean_map]
  refine mean_mono _ fun z₀ _ => ?_
  dsimp only
  have e : enrolling p.C.toList Book.empty = (enrolled : Book p.N π.bare) := by
    simp only [enrolling, mem_toList, and_self]; rfl
  rw [serve_seq, mean_lawWith_seq, enrol_marked, mean_lawWith_map, enrol_list, mean_pure, e]
  dsimp only
  rw [aside_serve, asideLazily, mean_map, serve_seq, mean_lawWith_seq]
  refine mean_mono _ fun r _ => ?_
  rcases r with ⟨⟨⟨⟨a, y⟩, s⟩, t, mark⟩, ⟨b, TL⟩, TI⟩
  dsimp only
  rw [serve_pure, mean_lawWith_pure]
  dsimp only
  obtain ⟨v, hv, hacc⟩ := accepts_fixed H E (labelOf ((a, y), s)).1.bare.key.1 (labelOf ((a, y), s)).1.bare.key.2 y.1 y.2
  dsimp only [labelOf, junk] at hv hacc
  simp only [mean_lawWith_seq, lawWith_closed, Env.closed, Env.law_fixed, hv, PMF.pure_map, mean_pure, mean_lawWith_pure]
  refine ind_mono (Or.imp (fun w => ?_) .inr)
  simpa only [WonBelow, labelOf, junk, hacc] using w
omit [Inhabited π.kem.CT] [Inhabited π.kem.EK] in
theorem host3_fixed (X : Prog ((Records.In p π.bare ⊕ Records.Move p π.bare) ⊕ In p π) (Under p π) α) (t) (b : Book p.N π.bare) :
    lawWith (fixedly g.2 (fixedly g.1 (svc (lower z)))) (X.serve (liftHost (Records.Givers.marked enc₀ Γ H E)) t) b =
      (lawWith (host3 Γ H E g z enc₀) X (t, b)).map fun u => ((u.1, u.2.1), u.2.2) := by
  rw [lawWith_serve]
  congr 1
  congr 1
  funext x u
  rcases x with x | x
  · show (lawWith _ ((Records.Givers.marked enc₀ Γ H E x u.1).via _) u.2).map _ = (lawWith _ (Records.Givers.marked enc₀ Γ H E x u.1) u.2).map _
    rw [lawWith_via]
    congr 2
    funext y c
    rw [lawWith_call]; rfl
  · show (lawWith _ ((·, u.1) <$> call _) u.2).map _ = PMF.pure _
    rw [lawWith_map, lawWith_call]
    show PMF.map _ (PMF.map _ (PMF.pure _)) = _
    rw [PMF.pure_map, PMF.pure_map]
theorem reads_holds (G : Γ.Good) : Reads Γ := by
  intro p π _ _ enc enc₀ mat H E 𝒜 NG N Q a hp hk he he₀ hc hQ
  let _ : ∀ x : In p π, MeasurableSpace x.Out := fun _ => ⊤
  have _ : ∀ x : In p π, DiscreteMeasurableSpace x.Out := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ x : In p π, Countable x.Out := fun x => by cases x <;> infer_instance
  let _ : ∀ x : Records.In p π.bare, MeasurableSpace x.Out := fun _ => ⊤
  have _ : ∀ x : Records.In p π.bare, DiscreteMeasurableSpace x.Out := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ x : Records.In p π.bare, Countable x.Out := fun x => by cases x <;> infer_instance
  let γI := Measure.infinitePi fun x : In p π => (In.law x).toMeasure
  let γL := Measure.infinitePi fun x : Records.In p π.bare => (Records.In.law x).toMeasure
  let run (z : Seeds p.N π) := (𝒜 z.public).serve (marked enc mat Γ H E z.public) (⟨[], [], [], [], []⟩, False)
  let I1 (z : Seeds p.N π) : ℝ≥0∞ := ∫⁻ gI, ∫⁻ gL, mean (lawWith (host1 mat Γ H E (gL, gI) z) (run z) (.empty, Rec.empty))
    (fun r => ind ((Won H E NG N r.1.1 r.1.2.1 ∨ r.1.2.2) ∧ ¬ r.2.2.2.bad)) ∂γL ∂γI
  let I2 (z₀ : Seeds p.N π) (zb : Seeds p.N π.bare) : ℝ≥0∞ := ∫⁻ gI, ∫⁻ gL,
    mean (lawWith (host3 Γ H E (gL, gI) (join z₀ zb) enc₀) (below enc mat Γ H E 𝒜 z₀) ((⟨[], [], [], []⟩, False), enrolled))
      (fun r => ind (WonBelow H E NG N (labelOf r.1) r.2.1.1 ∨ r.2.1.2)) ∂γL ∂γI
  have left (z : Seeds p.N π) : mean (lawWith (svc z) (client enc mat Γ H E NG N 𝒜 z.public) .empty) (fun r => ind r.1) ≤
      I1 z + .ofReal (clashes p Q) := by
    have calls : (run z).Calls Sum.isRight Q := by
      have := (hc z.public).1
      rw [served, ← serve_same _ (⟨[], [], [], [], []⟩, False)] at this
      exact this.of_map
    rw [client_mean]
    refine (reroutes p π z.public mat Γ H E _ z (run z) Q (fun y => Won H E NG N y.1 y.2.1 ∨ y.2.2) hk calls hQ).trans (add_le_add (le_of_eq ?_) le_rfl)
    refine (drawnTwice Records.In.law In.law (svc z) ((run z).serve (router z.public mat Γ H E) Rec.empty) Book.empty
      (fun u => ind ((Won H E NG N u.1.1.1 u.1.1.2.1 ∨ u.1.1.2.2) ∧ ¬ u.1.2.2.bad))).trans ?_
    refine lintegral_congr fun gI => lintegral_congr fun gL => ?_
    rw [show fixedly gI (fixedly gL (svc z)) = fixedly (gL, gI).2 (fixedly (gL, gI).1 (svc z)) from rfl, router_fixed, mean_map]
  have right (zb : Seeds p.N π.bare) : (mean (Env.closed.law (seeds π)) fun z₀ => I2 z₀ zb) ≤
      mean (lawWith (svc zb) (Records.Givers.client enc₀ Γ H E NG N (extractor enc mat Γ H E 𝒜) zb.public) .empty) (fun r => ind r.1) := by
    refine le_trans (le_of_eq (congrArg _ (funext fun z₀ => Eq.symm ?_))) (below_mean NG N 𝒜 zb)
    refine (drawnTwice Records.In.law In.law (svc zb)
      ((below enc mat Γ H E 𝒜 z₀).serve (liftHost (Records.Givers.marked enc₀ Γ H E)) (⟨[], [], [], []⟩, False)) enrolled
      (fun u => ind (WonBelow H E NG N (labelOf u.1.1) u.1.2.1 ∨ u.1.2.2))).trans ?_
    refine lintegral_congr fun gI => lintegral_congr fun gL => ?_
    have e := host3_fixed (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (g := (gL, gI)) (z := join z₀ zb) (below enc mat Γ H E 𝒜 z₀) (⟨[], [], [], []⟩, False) enrolled
    rw [lower_join] at e
    rw [show fixedly gI (fixedly gL (svc zb)) = fixedly (gL, gI).2 (fixedly (gL, gI).1 (svc zb)) from rfl, e, mean_map]
  have follows (z₀ : Seeds p.N π) (zb : Seeds p.N π.bare) : I1 (join z₀ zb) ≤ I2 z₀ zb :=
    lintegral_mono fun gI => lintegral_mono fun gL => by
      refine ((kin_run (z := join z₀ zb) (z' := z₀) ⟨keeps, oneToOne, hp, shaped_of G, he, he₀, rfl, hk⟩ (𝒜 _) (rel_empty hk) id) _ _ (fun _ => ind_le_one _)
        fun r r' kin => ind_mono fun ⟨won, good⟩ => ?_).trans_eq (by rw [one_mul, add_zero]; rfl)
      obtain ⟨e, rel, k⟩ := kin.resolve_left good
      exact won.imp (fun w => by rw [labelOf, ← e]; exact rel.won _ w) k
  have hc0 : 0 ≤ clashes p Q := by unfold clashes; positivity
  have fin : (mean (Env.closed.law (seeds π.bare)) fun zb =>
      mean (lawWith (svc zb) (Records.Givers.client enc₀ Γ H E NG N (extractor enc mat Γ H E 𝒜) zb.public) .empty) fun r => ind r.1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _)
  rw [chance_eq, chance_eq]
  change (mean _ fun z => mean (lawWith (svc z) _ _) _).toReal ≤ (mean _ fun zb => mean (lawWith (svc zb) _ _) _).toReal + _
  rw [← ENNReal.toReal_ofReal hc0, ← ENNReal.toReal_add fin ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) ((mean_mono _ fun z _ => left z).trans ?_)
  rw [mean_add, mean_const, seeds_join]
  refine add_le_add ((mean_mono _ fun z₀ _ => mean_mono _ fun zb _ => follows z₀ zb).trans ?_) le_rfl
  rw [mean_comm]
  exact mean_mono _ fun zb _ => right zb

/-! ## The bounds -/
/-- The ideal service, then the extractor, then the simulator. -/
theorem down [Inhabited π.sig.Sig] (hP : Provides) (G : Γ.Good) (hS : Records.Givers.Hides Γ) {𝒜 : Adversary p π} {Q a : ℕ} (NG N : ℕ)
    (fair : Fair p π enc enc₀ mat Γ H E 𝒜 Q a) :
    let B := client enc mat Γ H E NG N 𝒜; let S := simulator enc₀ Γ H E (extractor enc mat Γ H E 𝒜)
    let Q' := (p.T + 1) * (Q + 3 * a); let a' := p.N + 5 * a
    chance p.C False B ≤ (World.plain H E).Pr (Reshare.Givers.game Γ H E NG N S) + linkTerms B + guesses p π.bare Q' a' + clashes p Q ∧
      Reshare.Bounded S (Q' + p.N * a') a' := by
  intro B S Q' a'
  have hQa : Q' + a' ≤ 2 ^ 300 := fair.small
  obtain ⟨hN, hr, hs, -, hk, hv, hp, he, he₀, hc, hQ, -, ht⟩ := fair
  have h1 := reads_holds G p π enc enc₀ mat H E 𝒜 NG N Q a hp hv he he₀ hc hQ
  obtain ⟨h2, hb⟩ := hS p π.bare enc₀ H E (extractor enc mat Γ H E 𝒜) NG N Q' a'
    ⟨hN, hr, hs, hk, he₀, counts p π enc mat Γ H E 𝒜 Q a fun k => ⟨(hc k).2.1, (hc k).2.2⟩, hQa, ht⟩
  have h4 := hP p.N π p.C B
  refine ⟨?_, hb⟩
  dsimp only [linkTerms]
  linarith
theorem unforgeable_of (hP : Provides) (hS : Records.Givers.Hides gyre) (hE : Reshare.Givers.Unforgeable) : Unforgeable := by
  intro p π _ _ _ enc enc₀ mat H E 𝒜 NG N Q a L fair hL W B S Q' a'
  obtain ⟨h1, hb⟩ := down hP Engine.gyreGood hS NG N fair
  have h3 := hE p H E S NG N (Q' + p.N * a') a' L hb hL
  have e : (((Q' + p.N * a' : ℕ) : ℝ) + (p.T : ℝ) * (a' : ℝ)) * luck p = ((Q' : ℝ) + (p.N + p.T) * a') * luck p := by
    push_cast; ring
  dsimp only at h3 ⊢
  linarith
omit [Inhabited π.kem.CT] in
theorem client_keys (kS kD : Bool) (NG N) (𝒜 : Adversary p π) {a} (ha : ∀ k, (𝒜 k).Calls Sum.isRight a) (k) :
    (client enc mat Γ H E NG N 𝒜 k).Calls (fun x => secret (p := p) kS kD (.inl x)) ((p.N * (kS.toNat + kD.toNat) + kS.toNat) * a) := by
  have h₀ : Keys kS kD (served enc mat Γ H E 𝒜 k) ((p.N * (kS.toNat + kD.toNat) + kS.toNat) * a) := Calls.serve (by
    rintro (x | mv) s
    · cases x <;> first | trivial | exact .map (.call_zero rfl _)
    · exact (Keys.drive ..).mono (by simp)) (ha k) _
  rw [served, ← serve_same _ (⟨[], [], [], [], []⟩, False)] at h₀
  refine Calls.bind_le (a := (p.N * (kS.toNat + kD.toNat) + kS.toNat) * a) (b := 0) (Calls.map (by
    simpa using Calls.serve (o' := fun x => secret (p := p) kS kD (.inl x)) (k := 1) (h := Common.keeps In.law) (by
      rintro (x | x) T
      · exact ((Calls.call (o := fun x => secret (p := p) kS kD (.inl x)) x).mono (by simp)).map
      · simp only [Common.keeps]; split; exacts [.pure .., .map (.sample _ _)]) h₀.of_map fun _ => none)) (fun ⟨⟨_, _, _⟩, s, _⟩ => ?_) le_rfl
  dsimp only
  split; exacts [(idle_closed _ 0).bind_le (fun _ => .pure _ 0) le_rfl, trivial]
theorem requests_holds (Γ : Suite) : Requests Γ := by
  intro p π _ _ enc mat H E 𝒜 NG N a ha B
  refine ⟨fun i vk => (idle_closed _ 0).bind_le (fun z => ?_) (zero_add _).le,
    fun t l x => (idle_closed _ 0).bind_le (fun z => (idle_closed _ 0).bind_le (fun y => ?_) (zero_add _).le) (zero_add _).le⟩
  · refine Calls.bind_le (b := 0) (Calls.serve (k := 1) (fun x s => .map (calls_serveWith true false _ _ _ (fun j m => ?_) (fun _ _ => .pure _ _) x _))
      (client_keys true false NG N 𝒜 ha _) _) (fun _ => trivial) (by simp)
    exact .ite (idle_closed _ _) (.ite (.pure _ _) (.call_one _))
  · exact Calls.map ((Calls.serve (o' := Sum.isRight) (k := 1) (fun x s => calls_serveWith false true _ _ _ (fun j m => idle_closed _ _)
      (fun _ _ => .ite (.map (.call_one _)) (.pure _ _)) x s) (client_keys false true NG N 𝒜 ha _) _).mono (by simp))
end Gyre.Records.Typed.Givers

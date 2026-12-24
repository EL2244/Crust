import Gyre.Links.Proof.HashDrawn
import Gyre.Engine.Proof.Served
import Common.KeyOnly.Proof.Fixed
/-! # The step to real digests, and the whole chain to the stock signer -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset Function MeasureTheory
open scoped BigOperators ENNReal

/-! ## Hosts beside oracles -/
section General
variable {X Q Z Z' σ α β : Type} {R : Q → Type} {RX : X → Type} {V : Z → Type} {V' : Z' → Type}

/-- Oracles drawn as they are read, under any host program whose only calls are theirs. -/
theorem drawnServed [∀ z, MeasurableSpace (V z)] [∀ z, DiscreteMeasurableSpace (V z)] [∀ z, Countable (V z)]
    (ν : (z : Z) → PMF (V z)) (k : (x : X) → σ → Prog Z V (RX x × σ)) (P : Prog X RX α) (s : σ) (T : Tab V)
    (φ : α × σ → ℝ≥0∞) :
    mean (lawWith (under (ro ν) k) P (s, T)) (fun r => φ (r.1, r.2.1)) =
      ∫⁻ g, mean (lawWith (fun x t => fixed (cover T g) (k x t)) P s) φ ∂Measure.infinitePi fun z => (ν z).toMeasure := by
  have e := lazy_eq_integral ν (P.serve k s) φ T
  have e2 := mean_lawWith_serve (ro ν) k P s T (fun r => φ r.1)
  rw [lazy_eq_lawWith, avg_eq_mean, mean_map] at e
  refine e2.symm.trans (e.trans (lintegral_congr fun g => ?_))
  rw [avg_eq_mean, fixed_serve]

/-- The host's draws, fixed values of the outer oracles, and calls of the inner ones. -/
def drawing2 (g : (z : Z') → V' z) (h : (x : Q) → σ → PMF (R x × σ)) :
    (x : (Q ⊕ Z) ⊕ Z') → σ → Prog Z V (Two (Two R V) V' x × σ)
  | .inl (.inl x), s => sample (h x s)
  | .inl (.inr z), s => (·, s) <$> call z
  | .inr z, s => pure (g z, s)

theorem under_drawing2 (ν : (z : Z) → PMF (V z)) (g : (z : Z') → V' z) (h : (x : Q) → σ → PMF (R x × σ)) :
    under (ro ν) (drawing2 (V := V) g h) = fixedly g (lazily ν h) := by
  funext x u
  rcases x with (x | z) | z
  · show (lawWith (ro ν) (sample (h x u.1)) u.2).map _ = (h x u.1).map _
    rw [lawWith_sample, PMF.map_comp]; rfl
  · show (lawWith (ro ν) ((·, u.1) <$> call (R := V) z) u.2).map _ = (ro ν z u.2).map _
    rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · exact PMF.pure_map _ _

theorem fixed_drawing2 (g' : (z : Z) → V z) (g : (z : Z') → V' z) (h : (x : Q) → σ → PMF (R x × σ)) :
    (fun x t => fixed g' (drawing2 (V := V) g h x t)) = fixedly g (fixedly g' h) := by
  funext x t
  rcases x with (x | z) | z
  · exact PMF.bind_pure _
  · rfl
  · rfl

/-- The inner oracles drawn whole, under fixed outer ones. -/
theorem drawnFixedly [∀ z, MeasurableSpace (V z)] [∀ z, DiscreteMeasurableSpace (V z)] [∀ z, Countable (V z)]
    (ν : (z : Z) → PMF (V z)) (g : (z : Z') → V' z) (h : (x : Q) → σ → PMF (R x × σ))
    (P : Prog ((Q ⊕ Z) ⊕ Z') (Two (Two R V) V') α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith (fixedly g (lazily ν h)) P (s, fun _ => none)) (fun r => φ (r.1, r.2.1)) =
      ∫⁻ g', mean (lawWith (fixedly g (fixedly g' h)) P s) φ ∂Measure.infinitePi fun z => (ν z).toMeasure := by
  rw [← under_drawing2 ν g h, drawnServed]
  refine lintegral_congr fun g' => ?_
  rw [← fixed_drawing2 g' g h]; rfl

/-- Two layers of oracles drawn as they are read are two tables drawn whole, the outer one first. -/
theorem drawnTwice [∀ z, MeasurableSpace (V z)] [∀ z, DiscreteMeasurableSpace (V z)] [∀ z, Countable (V z)]
    [∀ z, MeasurableSpace (V' z)] [∀ z, DiscreteMeasurableSpace (V' z)] [∀ z, Countable (V' z)]
    (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (h : (x : Q) → σ → PMF (R x × σ))
    (P : Prog ((Q ⊕ Z) ⊕ Z') (Two (Two R V) V') α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith (lazily ν' (lazily ν h)) P ((s, fun _ => none), fun _ => none)) (fun r => φ (r.1, r.2.1.1)) =
      ∫⁻ g', ∫⁻ g, mean (lawWith (fixedly g' (fixedly g h)) P s) φ ∂Measure.infinitePi (fun z => (ν z).toMeasure)
        ∂Measure.infinitePi fun z => (ν' z).toMeasure := by
  rw [drawnLazily ν' (lazily ν h) P (s, fun _ => none) (fun r => φ (r.1, r.2.1))]
  exact lintegral_congr fun g' => drawnFixedly ν g' h P s φ

/-- A program with no calls runs alike under every host. -/
theorem lawWith_empty {W : Empty → Type} (h : (x : Empty) → σ → PMF (W x × σ)) (c : Prog Empty W α) (s : σ) :
    lawWith h c s = (lawWith (fun x _ => x.elim) c ()).map fun r => (r.1, s) := by
  induction c with
  | ret a => exact (PMF.pure_map (fun r : α × Unit => (r.1, s)) (a, ())).symm
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih]
  | ask x k ih => exact x.elim

theorem lawWith_nocalls (h : (x : Empty) → σ → PMF (Nil x × σ)) (c : Prog Empty Nil α) (s : σ) :
    lawWith h c s = (Env.closed.law c).map (·, s) := by
  have e : Env.closed.law c = (lawWith (fun x _ => x.elim) c ()).map Prod.fst := by
    rw [Env.closed, Env.law_fixed, fixed_eq_lawWith, lawWith_empty (Env.fixed fun _ => ()).answer c (), PMF.map_comp]; rfl
  rw [lawWith_empty, e, PMF.map_comp]; rfl

theorem lawWith_closed {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (c : Prog Empty Nil α) (s : σ) :
    lawWith h (closed c) s = (Env.closed.law c).map (·, s) := by
  rw [closed, lawWith_via]; exact lawWith_nocalls _ c s

/-- Calls that the host answers with fixed values, one for each index. -/
theorem lawWith_each {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {n : ℕ} (f : Fin n → Prog Q R β) (v : Fin n → β) (s : σ)
    (hf : ∀ i, lawWith h (f i) s = .pure (v i, s)) : lawWith h (each n f) s = .pure (v, s) := by
  induction n with
  | zero => rw [each_zero, lawWith_pure, show (Fin.elim0 : Fin 0 → β) = v from funext fun i => i.elim0]
  | succ n ih =>
    rw [each_succ, lawWith_seq, hf 0, PMF.pure_bind, lawWith_seq, ih (fun i => f i.succ) (fun i => v i.succ) fun i => hf i.succ,
      PMF.pure_bind, lawWith_pure]
    congr; funext i; refine Fin.cases rfl (fun i => rfl) i

theorem law_closed_bind (c : Prog Empty Nil α) (f : α → Prog Empty Nil β) :
    Env.closed.law (c >>= f) = (Env.closed.law c).bind fun a => Env.closed.law (f a) := by
  refine ext_mean fun φ => ?_
  simp only [Env.mean_law, Env.closed, Env.fixed, mean_pure, mean_bind, mean_lawWith_seq]
end General

/-! ## Seeds and the service -/
section Seeds
variable {n : ℕ} {π : Primitives}
/-- The chance of a client, as a mean over seeds of its run with the service on those seeds. -/
theorem chance_eq (C : Finset (Fin n)) (B : Client n π) :
    chance C True B = (mean (Env.closed.law (seeds π)) fun z =>
      mean (lawWith (fun x b => fixed (fun _ => ()) (service (Q := Empty) (R := Nil) C True True z x b)) (B z.public) .empty)
        fun r => ind r.1).toReal := by
  rw [chance, Env.Pr, Env.closed, Env.law_fixed, Env.law_fixed, ← mean_ind_true, KeyOnly.fixed_bind, mean_bind]
  refine congrArg _ (congrArg _ (funext fun z => ?_))
  rw [KeyOnly.fixed_map, fixed_serve, mean_map]

/-- The identity keys of the first seeds beside the rest of the second. -/
def join (z₀ : Seeds n π) (zb : Seeds n π.bare) : Seeds n π := ⟨z₀.id, zb.kem, zb.link, zb.uniform⟩
theorem seeds_join (F : Seeds n π → ℝ≥0∞) : mean (Env.closed.law (seeds π)) F =
    mean (Env.closed.law (seeds π)) fun z₀ => mean (Env.closed.law (seeds π.bare)) fun zb => F (join z₀ zb) := by
  simp only [seeds, law_closed_bind, Env.law_pure, Env.law_sample, mean_bind, mean_pure, Primitives.bare, each_pure, join,
    mean_const]
end Seeds
theorem lower_join {p : Setup} {π : Primitives} (z₀ : Seeds p.N π) (zb : Seeds p.N π.bare) : lower (join z₀ zb) = zb := by
  rcases zb with ⟨id, kem, link, u⟩
  simp only [lower, join, Seeds.mk.injEq, and_true]
  funext i; rfl

/-! ## The parties with digests -/
section Left
variable {p : Setup} {π : Primitives} (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The stock verifier draws nothing. -/
theorem accepts_fixed (rho : Rho) (t : Vec 6 Fq) (m : Bytes) (σ : Sig) : ∃ v : Prop,
    fixed (fun _ => ()) (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (.of (rho, E rho) t) m σ) = .pure v ∧
      (Accepts H E rho t m σ ↔ v) := by
  obtain ⟨v, hv⟩ : ∃ v, fixed (fun _ => ()) (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55
    (.of (rho, E rho) t) m σ) = .pure v := ⟨_, rfl⟩
  refine ⟨v, hv, ?_⟩
  rw [Accepts, hv]
  constructor
  · intro h
    have : v ∈ (PMF.pure True).support := by rw [← h]; exact (PMF.mem_support_pure_iff v v).2 rfl
    exact of_eq_true ((PMF.mem_support_pure_iff _ _).1 this)
  · intro h
    rw [eq_true h]

theorem client_mean (NG N : ℕ) (𝒜 : Adversary p π) (z : Seeds p.N π) :
    mean (lawWith (svc z) (client enc Γ H E NG N 𝒜 z.public) .empty) (fun r => ind r.1) =
      mean (lawWith (lazily In.law (svc z)) (served enc Γ H E 𝒜 z.public) (.empty, fun _ => none))
        (fun r => ind (Won H E NG N r.1.1 r.1.2)) := by
  rw [client, mean_lawWith_seq, asideLazily, mean_map]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨⟨name, m, σ⟩, s⟩, b, T⟩
  simp only []
  cases hk : s.disk.find? (·.name = name) with
  | none => simp [hk, Won, ind]
  | some k =>
    obtain ⟨v, hv, hacc⟩ := accepts_fixed H E k.rho k.t m σ
    simp only [hk, mean_lawWith_seq, lawWith_closed, Env.closed, Env.law_fixed, hv, PMF.pure_map, mean_pure,
      mean_lawWith_pure, Won]
    refine ind_congr ?_
    simp [hacc]
end Left

/-! ## The router under fixed tables -/
section Router
variable {p : Setup} {π : Primitives} [Inhabited π.kem.CT]
/-- The router's call for one input. -/
def backR (c : Core p π) (x : In p π) :
    Prog ((Service p.N π ⊕ Links.In p π.bare) ⊕ In p π) (Two (Two Service.Reply Links.In.Out) In.Out) x.Out :=
  match c.route x with
  | some y => cast y.2 <$> call (R := Two (Two Service.Reply Links.In.Out) In.Out) (.inl (.inr y.1))
  | none => call (R := Two (Two Service.Reply Links.In.Out) In.Out) (.inr x)
theorem router_inr (x : In p π) (r : Rec p π) : router (.inr x) r = noteG backR x r := rfl

variable (g : Tables p π) (z : Seeds p.N π)
omit [Inhabited π.kem.CT] in
theorem back_fixed (c : Core p π) (x : In p π) (b : Book p.N π) :
    lawWith (fixedly g.2 (fixedly g.1 (svc z))) (backR c x) b = .pure (val g c x, b) := by
  unfold backR val
  cases h : c.route x with
  | some y => rw [lawWith_map, lawWith_call]; exact PMF.pure_map _ _
  | none => rw [lawWith_call]; rfl

theorem note_fixed (c : Core p π) (x : In p π) (b : Book p.N π) :
    lawWith (fixedly g.2 (fixedly g.1 (svc z))) (note backR x c) b =
      .pure ((val g (c.before x) x, c.after x (gammas g (c.before x) x) (val g (c.before x) x)), b) := by
  simp only [note]
  split
  · rename_i sid D h
    rw [lawWith_seq, lawWith_each (fixedly g.2 (fixedly g.1 (svc z)))
        (fun i => (h i).elim (pure 0) fun k => backR (c.before (.hash (.first sid D h))) (.deal sid i k.digests))
        (fun i => (h i).elim 0 fun k => val g (c.before (.hash (.first sid D h))) (.deal sid i k.digests)) b (fun i => by
        cases h i with
        | none => rfl
        | some k => exact back_fixed g z _ _ b),
      PMF.pure_bind, lawWith_seq, back_fixed, PMF.pure_bind, lawWith_pure]
    rfl
  · rename_i hx
    rw [lawWith_seq, lawWith_pure, PMF.pure_bind, lawWith_seq, back_fixed, PMF.pure_bind, lawWith_pure]
    have : gammas g (c.before x) x = 0 := by
      rcases x with _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _ | ⟨sid, D, h⟩ | _ | _ | _⟩ | _
      all_goals first | rfl | exact absurd rfl (hx _ _ _)
    rw [this]; rfl

/-- The router, with both tables fixed, runs as the parties with digests on those tables. -/
theorem router_fixed {α : Type} (P : Code p π α) (r : Rec p π) (b : Book p.N π) :
    lawWith (fixedly g.2 (fixedly g.1 (svc z))) (P.serve router r) b =
      (lawWith (host1 g z) P (b, r)).map fun u => ((u.1, u.2.2), u.2.1) := by
  rw [lawWith_serve]
  have e := lawWith_abs (fun u : Rec p π × Book p.N π => (u.2, u.1))
    (h := fun x u => (lawWith (fixedly g.2 (fixedly g.1 (svc z))) (router x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2))
    (h' := host1 g z) (fun x s => by
    rcases x with x | x
    · show ((lawWith _ ((·, s.1) <$> call _) s.2).map _).map _ = (svc z x s.2).map _
      rw [lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp]; rfl
    · rw [router_inr, noteG, lawWith_map, note_fixed, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl) P (r, b)
  rw [← e, PMF.map_comp]; rfl
end Router

/-! ## The extractor inside the game below -/
section Right
variable {p : Setup} {π : Primitives}
theorem serve_closed {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} (k : (x : Q) → σ → Prog Q' R' (R x × σ))
    (c : Prog Empty Nil α) (s : σ) : (closed (Q := Q) (R := R) c).serve k s = (·, s) <$> closed c := by
  induction c with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x f ih => exact x.elim

variable [Inhabited π.kem.CT] (enc : Text p π → Bytes) (enc₀ : Links.Text p π.bare → Bytes) (Γ : Suite) (H : Bytes → Out)
  (E : Rho → Mat)
/-- The extractor's seeds: its own, with the public link keys of the game below. -/
def exSeeds (z₀ : Seeds p.N π) (keys : Public p.N π.bare) : Seeds p.N π :=
  { z₀ with kem := fun i => ((keys i).2, (z₀.kem i).2) }
/-- The adversary with the extractor's code, before the name is read. -/
def below (𝒜 : Adversary p π) (z' : Seeds p.N π) :
    Prog ((Links.In p π.bare ⊕ Links.Move p π.bare) ⊕ In p π) (Below p π) ((Digest × Bytes × Sig) × Desk p π) :=
  (𝒜 z'.public).serve (respond z' enc) ⟨⟨[], [], []⟩, .empty, []⟩
/-- The label that the extractor reads. -/
def labelOf (y : (Digest × Bytes × Sig) × Desk p π) : Label p π.bare × Bytes × Sig :=
  ((y.2.core.label y.1.1).getD ⟨fun _ => none, ⟨∅, fun _ => none, []⟩, 0, 0⟩, y.1.2)

theorem links_client_mean (NG N : ℕ) (𝒜 : Adversary p π) (zb : Seeds p.N π.bare) :
    mean (lawWith (svc zb) (Links.client enc₀ Γ H E NG N (extractor enc 𝒜) zb.public) .empty) (fun r => ind r.1) =
      mean (Env.closed.law (seeds π)) fun z₀ =>
        mean (lawWith (lazily In.law (lazily Links.In.law (svc zb)))
          ((below enc 𝒜 (exSeeds z₀ zb.public)).serve (liftHost (Links.answer enc₀ Γ H E)) ⟨[], [], []⟩)
            ((.empty, fun _ => none), fun _ => none))
          (fun r => ind (WonBelow H E NG N (labelOf r.1.1) r.1.2)) := by
  rw [Links.client, mean_lawWith_seq, asideLazily, mean_map, extractor, serve_seq, serve_closed, mean_lawWith_seq,
    mean_lawWith_map, lawWith_closed, mean_map]
  refine congrArg _ (funext fun z₀ => ?_)
  dsimp only
  rw [aside_serve, asideLazily, mean_map, serve_seq, mean_lawWith_seq]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨⟨⟨a, y⟩, s⟩, t⟩, ⟨b, TL⟩, TI⟩
  dsimp only
  rw [serve_pure, mean_lawWith_pure]
  dsimp only
  obtain ⟨v, hv, hacc⟩ := accepts_fixed H E (labelOf ((a, y), s)).1.rho (labelOf ((a, y), s)).1.t y.1 y.2
  dsimp only [labelOf] at hv hacc
  simp only [mean_lawWith_seq, lawWith_closed, Env.closed, Env.law_fixed, hv, PMF.pure_map, mean_pure, mean_lawWith_pure]
  refine ind_congr ?_
  simp only [WonBelow, labelOf, hacc]

omit [Inhabited π.kem.CT] in
/-- The game below, with both tables fixed, on the host of the extractor's calls. -/
theorem host2_fixed (g : Tables p π) (z : Seeds p.N π) {α : Type}
    (X : Prog ((Links.In p π.bare ⊕ Links.Move p π.bare) ⊕ In p π) (Below p π) α) (t : Links.State p π.bare)
    (b : Book p.N π.bare) :
    lawWith (fixedly g.2 (fixedly g.1 (svc (lower z)))) (X.serve (liftHost (Links.answer enc₀ Γ H E)) t) b =
      (lawWith (host2 enc₀ Γ H E g z) X (t, b)).map fun u => ((u.1, u.2.1), u.2.2) := by
  rw [lawWith_serve]
  congr 1
  congr 1
  funext x u
  rcases x with x | x
  · show (lawWith _ ((Links.answer enc₀ Γ H E x u.1).via _) u.2).map _ = (lawWith _ (Links.answer enc₀ Γ H E x u.1) u.2).map _
    rw [lawWith_via]
    congr 2
    funext y c
    rw [lawWith_call]; rfl
  · show (lawWith _ ((·, u.1) <$> call _) u.2).map _ = PMF.pure _
    rw [lawWith_map, lawWith_call]
    show PMF.map _ (PMF.map _ (PMF.pure _)) = _
    rw [PMF.pure_map, PMF.pure_map]
end Right

/-! ## The step -/
/-- On the ideal service the parties with digests lose to the extractor but for a clash of digests. -/
theorem hashes_of (hR : Reroutes) (hF : Follows) (hC : Counts) : Hashes := by
  intro p π _ enc enc₀ Γ H E 𝒜 NG N Q a hp he he₀ hc hQ
  refine ⟨?_, hC p π enc 𝒜 Q a fun k => ⟨(hc k).2.1, (hc k).2.2⟩⟩
  let _ : ∀ x : In p π, MeasurableSpace x.Out := fun _ => ⊤
  have _ : ∀ x : In p π, DiscreteMeasurableSpace x.Out := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ x : In p π, Countable x.Out := fun x => by cases x <;> infer_instance
  let _ : ∀ x : Links.In p π.bare, MeasurableSpace x.Out := fun _ => ⊤
  have _ : ∀ x : Links.In p π.bare, DiscreteMeasurableSpace x.Out := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ x : Links.In p π.bare, Countable x.Out := fun x => by cases x <;> infer_instance
  let μI := Measure.infinitePi fun x : In p π => (In.law x).toMeasure
  let μL := Measure.infinitePi fun x : Links.In p π.bare => (Links.In.law x).toMeasure
  let I1 (z : Seeds p.N π) : ℝ≥0∞ := ∫⁻ gI, ∫⁻ gL, mean (lawWith (host1 (gL, gI) z) (served enc Γ H E 𝒜 z.public)
    (.empty, Rec.empty)) (fun r => ind (Won H E NG N r.1.1 r.1.2 ∧ ¬ r.2.2.2.bad)) ∂μL ∂μI
  let I2 (z₀ : Seeds p.N π) (zb : Seeds p.N π.bare) : ℝ≥0∞ := ∫⁻ gI, ∫⁻ gL,
    mean (lawWith (host2 enc₀ Γ H E (gL, gI) (join z₀ zb)) (below enc 𝒜 (exSeeds z₀ zb.public)) (⟨[], [], []⟩, .empty))
      (fun r => ind (WonBelow H E NG N (labelOf r.1) r.2.1)) ∂μL ∂μI
  have left (z : Seeds p.N π) : mean (lawWith (svc z) (client enc Γ H E NG N 𝒜 z.public) .empty) (fun r => ind r.1) ≤
      I1 z + .ofReal (clashes p Q) := by
    rw [client_mean]
    refine (hR p π _ z (served enc Γ H E 𝒜 z.public) Q (fun y => Won H E NG N y.1 y.2) hp (hc z.public).1 hQ).trans
      (add_le_add (le_of_eq ?_) le_rfl)
    have d := drawnTwice Links.In.law In.law (svc z) ((served enc Γ H E 𝒜 z.public).serve router Rec.empty) Book.empty
      (fun u => ind (Won H E NG N u.1.1.1 u.1.1.2 ∧ ¬ u.1.2.2.bad))
    refine d.trans ?_
    refine lintegral_congr fun gI => lintegral_congr fun gL => ?_
    rw [show fixedly gI (fixedly gL (svc z)) = fixedly (gL, gI).2 (fixedly (gL, gI).1 (svc z)) from rfl, router_fixed,
      mean_map]
  have right (zb : Seeds p.N π.bare) :
      mean (lawWith (svc zb) (Links.client enc₀ Γ H E NG N (extractor enc 𝒜) zb.public) .empty) (fun r => ind r.1) =
        mean (Env.closed.law (seeds π)) fun z₀ => I2 z₀ zb := by
    rw [links_client_mean]
    refine congrArg _ (funext fun z₀ => ?_)
    have d := drawnTwice Links.In.law In.law (svc zb)
      ((below enc 𝒜 (exSeeds z₀ zb.public)).serve (liftHost (Links.answer enc₀ Γ H E)) ⟨[], [], []⟩) Book.empty
      (fun u => ind (WonBelow H E NG N (labelOf u.1.1) u.1.2))
    refine d.trans ?_
    refine lintegral_congr fun gI => lintegral_congr fun gL => ?_
    have e := host2_fixed enc₀ Γ H E (gL, gI) (join z₀ zb) (below enc 𝒜 (exSeeds z₀ zb.public)) ⟨[], [], []⟩ .empty
    rw [lower_join] at e
    rw [show fixedly gI (fixedly gL (svc zb)) = fixedly (gL, gI).2 (fixedly (gL, gI).1 (svc zb)) from rfl, e, mean_map]
  have follows (z₀ : Seeds p.N π) (zb : Seeds p.N π.bare) : I1 (join z₀ zb) ≤ I2 z₀ zb :=
    lintegral_mono fun gI => lintegral_mono fun gL =>
      hF p π enc enc₀ Γ H E 𝒜 NG N (gL, gI) (join z₀ zb) (exSeeds z₀ zb.public) he he₀ rfl fun _ => rfl
  have hc0 : 0 ≤ clashes p Q := by unfold clashes; positivity
  have fin : (mean (Env.closed.law (seeds π.bare)) fun zb =>
      mean (lawWith (svc zb) (Links.client enc₀ Γ H E NG N (extractor enc 𝒜) zb.public) .empty) fun r => ind r.1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _)
  rw [chance_eq, chance_eq]
  change (mean _ fun z => mean (lawWith (svc z) _ _) _).toReal ≤ (mean _ fun zb => mean (lawWith (svc zb) _ _) _).toReal + _
  rw [← ENNReal.toReal_ofReal hc0, ← ENNReal.toReal_add fin ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) ?_
  calc (mean (Env.closed.law (seeds π)) fun z => mean (lawWith (svc z) (client enc Γ H E NG N 𝒜 z.public) .empty)
        fun r => ind r.1)
      ≤ mean (Env.closed.law (seeds π)) (fun z => I1 z + .ofReal (clashes p Q)) := mean_mono _ fun z _ => left z
    _ = (mean (Env.closed.law (seeds π)) fun z₀ => mean (Env.closed.law (seeds π.bare)) fun zb => I1 (join z₀ zb)) +
        .ofReal (clashes p Q) := by rw [mean_add, mean_const, seeds_join]
    _ ≤ (mean (Env.closed.law (seeds π)) fun z₀ => mean (Env.closed.law (seeds π.bare)) fun zb => I2 z₀ zb) +
        .ofReal (clashes p Q) :=
      add_le_add (mean_mono _ fun z₀ _ => mean_mono _ fun zb _ => follows z₀ zb) le_rfl
    _ = _ := by rw [mean_comm]; simp only [right]

set_option exponentiation.threshold 400 in
/-- Real links and digests: the ideal service, then the extractor, then the simulator, then the engine. -/
theorem unforgeable_of (hP : Provides) (hH : Hashes) (hS : Links.Hides gyre) (hE : Gyre.Engine.Unforgeable) : Unforgeable := by
  intro p π _ _ enc enc₀ H E 𝒜 NG N Q a L hp he he₀ hc hQ ha hL W B S Q'
  obtain ⟨h1, hcnt⟩ := hH p π enc enc₀ gyre H E 𝒜 NG N Q a hp he he₀ hc hQ
  have hQa : Q' + 3 * a ≤ 2 ^ 300 := by
    have hN : p.N + 1 ≤ 129 := by have := hp.1; omega
    have hm : Q' ≤ 129 * (2 ^ 250 + 2 * 2 ^ 250) := Nat.mul_le_mul hN (by omega)
    calc Q' + 3 * a ≤ 129 * (2 ^ 250 + 2 * 2 ^ 250) + 3 * 2 ^ 250 := by omega
      _ ≤ 2 ^ 300 := by norm_num
  obtain ⟨h2, hb⟩ := hS p π.bare enc₀ H E (extractor enc 𝒜) NG N Q' (3 * a) hp he₀ hcnt hQa
  have h3 := hE p H E S NG N (Q' + p.N * (3 * a)) (3 * a) L hp hb hL
  have h4 := hP p.N π p.C B
  have e : (((Q' + p.N * (3 * a) : ℕ) : ℝ) + (p.N : ℝ) * ((3 * a : ℕ) : ℝ)) * luck p = ((Q' : ℝ) + 6 * p.N * a) * luck p := by
    push_cast; ring
  simp only [] at h3
  linarith
end Gyre.Links.Hashed

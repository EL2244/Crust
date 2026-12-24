import Gyre.Records.Proof.TypedDrawn
import Gyre.Engine.Proof.Served
import Common.KeyOnly.Proof.Fixed
/-! # The step to typed inputs, from its three parts -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset Function MeasureTheory
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre liftHost aside_serve)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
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
  simp only [seeds, law_closed_bind, Env.law_pure, Env.law_sample, mean_bind, mean_pure, Primitives.bare, Keyed.Primitives.bare,
    each_pure, join, mean_const]
  rfl
end Seeds
theorem lower_join {p : Setup} {π : Primitives} (z₀ : Seeds p.N π) (zb : Seeds p.N π.bare) : lower (join z₀ zb) = zb := by
  rcases zb with ⟨id, kem, link, u⟩
  simp only [lower, join, Seeds.mk.injEq, and_true]
  funext i; rfl

/-! ## The parties with typed inputs -/
section Left
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out)
  (E : Rho → Mat)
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
    mean (lawWith (svc z) (client enc mat Γ H E NG N 𝒜 z.public) .empty) (fun r => ind r.1) =
      mean (lawWith (lazily In.law (svc z)) (served enc mat Γ H E 𝒜 z.public) (.empty, fun _ => none))
        (fun r => ind (Won H E NG N r.1.1 r.1.2)) := by
  rw [client, mean_lawWith_seq, asideLazily, mean_map]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨⟨name, m, σ⟩, s⟩, b, T⟩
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
end Left

/-! ## The router under fixed tables -/
section Router
variable {p : Setup} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
/-- The router's call for one input. -/
def backR (c : Core p π) (x : In p π) :
    Prog ((Service p.N π ⊕ Records.In p π.bare) ⊕ In p π) (Two (Two Service.Reply Records.In.Out) In.Out) x.Out :=
  match c.route x with
  | some y => (c.turn x ∘ cast y.2) <$> call (R := Two (Two Service.Reply Records.In.Out) In.Out) (.inl (.inr y.1))
  | none => call (R := Two (Two Service.Reply Records.In.Out) In.Out) (.inr x)
variable (pub : Public p.N π) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem router_inr (x : In p π) (r : Rec p π) : router pub mat Γ H E (.inr x) r = noteG pub mat Γ H E backR x r := rfl

variable (g : Tables p π) (z : Seeds p.N π)
omit [Inhabited π.kem.CT] [Inhabited π.kem.EK] in
theorem back_fixed (c : Core p π) (x : In p π) (b : Book p.N π) :
    lawWith (fixedly g.2 (fixedly g.1 (svc z))) (backR c x) b = .pure (val g c x, b) := by
  unfold backR val
  cases h : c.route x with
  | some y => rw [lawWith_map, lawWith_call]; exact PMF.pure_map _ _
  | none => rw [lawWith_call]; rfl
theorem steps_bind {α β : Type} (c : Prog (In p π × (ℕ → Ext Fq)) (fun y => y.1.Out) α) (f : α → Prog _ _ β) (r : Rec p π) :
    steps pub mat Γ H E g (c >>= f) r = steps pub mat Γ H E g (f (steps pub mat Γ H E g c r).1) (steps pub mat Γ H E g c r).2 := by
  induction c generalizing r with
  | ret a => rfl
  | draw l k ih => exact ih _ r
  | ask y k ih => exact ih _ _
omit [Inhabited π.kem.CT] [Inhabited π.kem.EK] in
theorem noDraw_expand (k : Core p π) (x : In p π) : NoDraw (expand k x) := by
  have bind {α β : Type} {c : Prog (In p π × (ℕ → Ext Fq)) (fun y => y.1.Out) α} {f : α → Prog _ _ β} (h : NoDraw c)
      (hf : ∀ a, NoDraw (f a)) : NoDraw (c >>= f) := by
    induction c with
    | ret a => exact hf a
    | draw => exact h.elim
    | ask y k ih => exact fun v => ih v (h v)
  have loop {ι : Type} {f : ι → Prog (In p π × (ℕ → Ext Fq)) (fun y => y.1.Out) (Ext Fq)} (h : ∀ i, NoDraw (f i)) (l : List ι) :
      NoDraw (l.mapM f) := by
    induction l with
    | nil => trivial
    | cons a l ih => rw [List.mapM_cons]; exact bind (h a) fun _ => bind ih fun _ => trivial
  unfold expand
  split
  · exact bind (loop (fun i => by exact fun _ _ => trivial) _) fun _ _ => trivial
  · exact fun _ => trivial
theorem steps_value (k : Core p π) (x : In p π) (r : Rec p π) : (steps pub mat Γ H E g (expand k x) r).1 = val g r.1 x := by
  unfold expand
  split
  · rw [steps_bind]; rfl
  · rfl
theorem steps_fixed {α : Type} {c : Prog (In p π × (ℕ → Ext Fq)) (fun y => y.1.Out) α} (hc : NoDraw c) (r : Rec p π)
    (b : Book p.N π) : lawWith (fixedly g.2 (fixedly g.1 (svc z)))
      (c.serve (fun y r => (fun v => (v, r.after pub mat Γ H E y.1 y.2 v)) <$> backR r.1 y.1) r) b = .pure (steps pub mat Γ H E g c r, b) := by
  induction c generalizing r with
  | ret a => rfl
  | draw => exact hc.elim
  | ask y k ih =>
    refine (lawWith_seq _ _ _ _).trans ?_
    rw [lawWith_map, back_fixed, PMF.pure_map, PMF.pure_bind]
    exact ih _ (hc _) _

/-- The router, with both tables fixed, runs as the parties with typed inputs on those tables. -/
theorem router_fixed {α : Type} (P : Code p π α) (r : Rec p π) (b : Book p.N π) :
    lawWith (fixedly g.2 (fixedly g.1 (svc z))) (P.serve (router z.public mat Γ H E) r) b =
      (lawWith (host1 mat Γ H E g z) P (b, r)).map fun u => ((u.1, u.2.2), u.2.1) := by
  rw [lawWith_serve]
  have e := lawWith_abs (fun u : Rec p π × Book p.N π => (u.2, u.1))
    (h := fun x u => (lawWith (fixedly g.2 (fixedly g.1 (svc z))) (router z.public mat Γ H E x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2))
    (h' := host1 mat Γ H E g z) (fun x s => by
    rcases x with x | x
    · show ((lawWith _ ((·, s.1) <$> call _) s.2).map _).map _ = (svc z x s.2).map _
      rw [lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp]; rfl
    · rw [router_inr, noteG, steps_fixed _ _ _ _ _ _ _ (noDraw_expand _ x), PMF.pure_map, PMF.pure_map, steps_value]; rfl) P (r, b)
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

variable [Inhabited π.kem.CT] [Inhabited π.kem.EK] (enc : Use × Digest → Bytes) (enc₀ : Records.Text p π.bare → Bytes) (mat : Rho → Vec 6 Fq → List Fq)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The adversary with the extractor's code, before the name is read. -/
def below (𝒜 : Adversary p π) (z' : Seeds p.N π) :
    Prog ((Records.In p π.bare ⊕ Records.Move p π.bare) ⊕ In p π) (Under p π) ((Digest × Bytes × Sig) × Desk p π) :=
  (𝒜 z'.public).serve (respond z' enc mat Γ H E) ⟨⟨[], [], []⟩, .empty, [], [], []⟩
/-- The label that the extractor reads. -/
def labelOf (y : (Digest × Bytes × Sig) × Desk p π) : Label p π.bare × Bytes × Sig :=
  ((y.2.core.label y.1.1).getD junk, y.1.2)

/-- The book below with the listed corrupt parties enrolled. -/
def enrolling (l : List (Party p)) (b : Book p.N π.bare) : Book p.N π.bare :=
  { b with enrolled := fun i => if i ∈ p.C ∧ i ∈ l then some () else b.enrolled i }
omit [Inhabited π.kem.CT] [Inhabited π.kem.EK] in
/-- The extractor's first moves enrol the listed corrupt parties below and change nothing else. -/
theorem enrol_list (zb : Seeds p.N π.bare) (l : List (Party p)) (t : Records.State p π.bare) (b : Book p.N π.bare) (T) :
    lawWith (lazily Records.In.law (svc zb)) ((l.mapM fun i => call (R := Two Records.In.Out fun _ => Records.Sent p π.bare)
      (Sum.inr (Records.Move.enrol i ()))).serve (Records.answer enc₀ Γ H E) t) (b, T) =
    .pure ((l.map fun _ => {}, t), enrolling l b, T) := by
  induction l generalizing b with
  | nil => simp only [enrolling, List.not_mem_nil, and_false, if_false]; rfl
  | cons a l ih =>
    have one : lawWith (lazily Records.In.law (svc zb)) (Records.answer enc₀ Γ H E (.inr (.enrol a ())) t) (b, T) =
        .pure (({}, t), enrolling [a] b, T) := by
      have e : (if a ∈ p.C ∧ b.enrolled a = none then { b with enrolled := update b.enrolled a (some ()) } else b) = enrolling [a] b := by
        rcases b with ⟨f, _, _, _⟩
        split_ifs with h <;> simp only [enrolling, List.mem_singleton, Book.mk.injEq, and_true] <;> funext i <;>
          by_cases hi : i = a
        · subst hi; simp [h.1]
        · simp [hi]
        · subst hi
          split_ifs with k
          · rcases hf : f i with _ | v
            · exact absurd ⟨k.1, hf⟩ h
            · rfl
          · rfl
        · simp [hi]
      rw [← e]
      show lawWith _ ((fun _ => (({} : Records.Sent p π.bare), t)) <$> Records.use (π := π.bare) (.enrol a ())) _ = _
      rw [lawWith_map, Records.use, lawWith_call]
      show PMF.map _ (PMF.map _ (PMF.pure _)) = _
      rw [PMF.pure_map, PMF.pure_map]
    have e : enrolling l (enrolling [a] b) = enrolling (a :: l) b := by
      simp only [enrolling, List.mem_singleton, List.mem_cons, Book.mk.injEq, and_true]
      funext i
      by_cases h₃ : i = a
      · subst h₃; by_cases h₁ : i ∈ p.C <;> simp [h₁]
      · simp [h₃]
    rw [List.mapM_cons, serve_seq, lawWith_seq, serve_call, one, PMF.pure_bind, serve_seq, lawWith_seq, ih, PMF.pure_bind, e]
    rfl
theorem links_client_mean (NG N : ℕ) (𝒜 : Adversary p π) (zb : Seeds p.N π.bare) :
    mean (lawWith (svc zb) (Records.client enc₀ Γ H E NG N (extractor enc mat Γ H E 𝒜) zb.public) .empty) (fun r => ind r.1) =
      mean (Env.closed.law (seeds π)) fun z₀ =>
        mean (lawWith (lazily In.law (lazily Records.In.law (svc zb)))
          ((below enc mat Γ H E 𝒜 z₀).serve (liftHost (Records.answer enc₀ Γ H E)) ⟨[], [], [], []⟩)
            ((enrolled, fun _ => none), fun _ => none))
          (fun r => ind (WonBelow H E NG N (labelOf r.1.1) r.1.2)) := by
  rw [Records.client, mean_lawWith_seq, asideLazily, mean_map, extractor, serve_seq, serve_closed, mean_lawWith_seq,
    mean_lawWith_map, lawWith_closed, mean_map]
  refine congrArg _ (funext fun z₀ => ?_)
  dsimp only
  have e : enrolling p.C.toList Book.empty = (enrolled : Book p.N π.bare) := by
    simp only [enrolling, mem_toList, and_self]; rfl
  rw [serve_seq, mean_lawWith_seq, enrol_list, mean_pure, e]
  dsimp only
  rw [aside_serve, asideLazily, mean_map, serve_seq, mean_lawWith_seq]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨⟨⟨a, y⟩, s⟩, t⟩, ⟨b, TL⟩, TI⟩
  dsimp only
  rw [serve_pure, mean_lawWith_pure]
  dsimp only
  obtain ⟨v, hv, hacc⟩ := accepts_fixed H E (labelOf ((a, y), s)).1.bare.key.1 (labelOf ((a, y), s)).1.bare.key.2 y.1 y.2
  dsimp only [labelOf, junk] at hv hacc
  simp only [mean_lawWith_seq, lawWith_closed, Env.closed, Env.law_fixed, hv, PMF.pure_map, mean_pure, mean_lawWith_pure]
  refine ind_congr ?_
  simp only [WonBelow, labelOf, junk, hacc]

omit [Inhabited π.kem.CT] [Inhabited π.kem.EK] in
/-- The game below, with both tables fixed, on the host of the extractor's calls. -/
theorem host2_fixed (g : Tables p π) (z : Seeds p.N π) {α : Type}
    (X : Prog ((Records.In p π.bare ⊕ Records.Move p π.bare) ⊕ In p π) (Under p π) α) (t : Records.State p π.bare)
    (b : Book p.N π.bare) :
    lawWith (fixedly g.2 (fixedly g.1 (svc (lower z)))) (X.serve (liftHost (Records.answer enc₀ Γ H E)) t) b =
      (lawWith (host2 Γ H E enc₀ g z) X (t, b)).map fun u => ((u.1, u.2.1), u.2.2) := by
  rw [lawWith_serve]
  congr 1
  congr 1
  funext x u
  rcases x with x | x
  · show (lawWith _ ((Records.answer enc₀ Γ H E x u.1).via _) u.2).map _ = (lawWith _ (Records.answer enc₀ Γ H E x u.1) u.2).map _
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
/-- On the ideal service the parties with typed inputs lose to the extractor but for a clash of digests. -/
theorem reads_of {Γ : Suite} (hR : Reroutes) (hF : Follows Γ) (hC : Counts) : Reads Γ := by
  intro p π _ _ enc enc₀ mat H E 𝒜 NG N Q a hp hk he he₀ hc hQ
  refine ⟨?_, hC p π enc mat Γ H E 𝒜 Q a fun k => ⟨(hc k).2.1, (hc k).2.2⟩⟩
  let _ : ∀ x : In p π, MeasurableSpace x.Out := fun _ => ⊤
  have _ : ∀ x : In p π, DiscreteMeasurableSpace x.Out := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ x : In p π, Countable x.Out := fun x => by cases x <;> infer_instance
  let _ : ∀ x : Records.In p π.bare, MeasurableSpace x.Out := fun _ => ⊤
  have _ : ∀ x : Records.In p π.bare, DiscreteMeasurableSpace x.Out := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ x : Records.In p π.bare, Countable x.Out := fun x => by cases x <;> infer_instance
  let μI := Measure.infinitePi fun x : In p π => (In.law x).toMeasure
  let μL := Measure.infinitePi fun x : Records.In p π.bare => (Records.In.law x).toMeasure
  let I1 (z : Seeds p.N π) : ℝ≥0∞ := ∫⁻ gI, ∫⁻ gL, mean (lawWith (host1 mat Γ H E (gL, gI) z) (served enc mat Γ H E 𝒜 z.public)
    (.empty, Rec.empty)) (fun r => ind (Won H E NG N r.1.1 r.1.2 ∧ ¬ r.2.2.2.bad)) ∂μL ∂μI
  let I2 (z₀ : Seeds p.N π) (zb : Seeds p.N π.bare) : ℝ≥0∞ := ∫⁻ gI, ∫⁻ gL,
    mean (lawWith (host2 Γ H E enc₀ (gL, gI) (join z₀ zb)) (below enc mat Γ H E 𝒜 z₀) (⟨[], [], [], []⟩, enrolled))
      (fun r => ind (WonBelow H E NG N (labelOf r.1) r.2.1)) ∂μL ∂μI
  have left (z : Seeds p.N π) : mean (lawWith (svc z) (client enc mat Γ H E NG N 𝒜 z.public) .empty) (fun r => ind r.1) ≤
      I1 z + .ofReal (clashes p Q) := by
    rw [client_mean]
    refine (hR p π z.public mat Γ H E _ z (served enc mat Γ H E 𝒜 z.public) Q (fun y => Won H E NG N y.1 y.2) hk (hc z.public).1 hQ).trans
      (add_le_add (le_of_eq ?_) le_rfl)
    have d := drawnTwice Records.In.law In.law (svc z) ((served enc mat Γ H E 𝒜 z.public).serve (router z.public mat Γ H E) Rec.empty) Book.empty
      (fun u => ind (Won H E NG N u.1.1.1 u.1.1.2 ∧ ¬ u.1.2.2.bad))
    refine d.trans ?_
    refine lintegral_congr fun gI => lintegral_congr fun gL => ?_
    rw [show fixedly gI (fixedly gL (svc z)) = fixedly (gL, gI).2 (fixedly (gL, gI).1 (svc z)) from rfl, router_fixed,
      mean_map]
  have right (zb : Seeds p.N π.bare) :
      mean (lawWith (svc zb) (Records.client enc₀ Γ H E NG N (extractor enc mat Γ H E 𝒜) zb.public) .empty) (fun r => ind r.1) =
        mean (Env.closed.law (seeds π)) fun z₀ => I2 z₀ zb := by
    rw [links_client_mean]
    refine congrArg _ (funext fun z₀ => ?_)
    have d := drawnTwice Records.In.law In.law (svc zb)
      ((below enc mat Γ H E 𝒜 z₀).serve (liftHost (Records.answer enc₀ Γ H E)) ⟨[], [], [], []⟩) enrolled
      (fun u => ind (WonBelow H E NG N (labelOf u.1.1) u.1.2))
    refine d.trans ?_
    refine lintegral_congr fun gI => lintegral_congr fun gL => ?_
    have e := host2_fixed enc₀ Γ H E (gL, gI) (join z₀ zb) (below enc mat Γ H E 𝒜 z₀) ⟨[], [], [], []⟩ enrolled
    rw [lower_join] at e
    rw [show fixedly gI (fixedly gL (svc zb)) = fixedly (gL, gI).2 (fixedly (gL, gI).1 (svc zb)) from rfl, e, mean_map]
  have follows (z₀ : Seeds p.N π) (zb : Seeds p.N π.bare) : I1 (join z₀ zb) ≤ I2 z₀ zb :=
    lintegral_mono fun gI => lintegral_mono fun gL =>
      hF p π enc enc₀ mat H E 𝒜 NG N (gL, gI) (join z₀ zb) z₀ hp hk he he₀ rfl
  have hc0 : 0 ≤ clashes p Q := by unfold clashes; positivity
  have fin : (mean (Env.closed.law (seeds π.bare)) fun zb =>
      mean (lawWith (svc zb) (Records.client enc₀ Γ H E NG N (extractor enc mat Γ H E 𝒜) zb.public) .empty) fun r => ind r.1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _)
  rw [chance_eq, chance_eq]
  change (mean _ fun z => mean (lawWith (svc z) _ _) _).toReal ≤ (mean _ fun zb => mean (lawWith (svc zb) _ _) _).toReal + _
  rw [← ENNReal.toReal_ofReal hc0, ← ENNReal.toReal_add fin ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) ?_
  calc (mean (Env.closed.law (seeds π)) fun z => mean (lawWith (svc z) (client enc mat Γ H E NG N 𝒜 z.public) .empty)
        fun r => ind r.1)
      ≤ mean (Env.closed.law (seeds π)) (fun z => I1 z + .ofReal (clashes p Q)) := mean_mono _ fun z _ => left z
    _ = (mean (Env.closed.law (seeds π)) fun z₀ => mean (Env.closed.law (seeds π.bare)) fun zb => I1 (join z₀ zb)) +
        .ofReal (clashes p Q) := by rw [mean_add, mean_const, seeds_join]
    _ ≤ (mean (Env.closed.law (seeds π)) fun z₀ => mean (Env.closed.law (seeds π.bare)) fun zb => I2 z₀ zb) +
        .ofReal (clashes p Q) :=
      add_le_add (mean_mono _ fun z₀ _ => mean_mono _ fun zb _ => follows z₀ zb) le_rfl
    _ = _ := by rw [mean_comm]; simp only [right]
set_option exponentiation.threshold 400 in
/-- The extractor's counts stay under the cap of the game below. -/
theorem Fair.small {p : Setup} {π : Primitives} [Inhabited π.kem.EK] {enc enc₀ mat Γ H E} {𝒜 : Adversary p π} {Q a : ℕ}
    (F : Fair p π enc enc₀ mat Γ H E 𝒜 Q a) : (p.T + 1) * (Q + 3 * a) + (p.N + 5 * a) ≤ 2 ^ 300 := by
  obtain ⟨hN, -, -, hT, -, -, -, -, -, -, hQ, ha, -⟩ := F
  have h₁ : (p.T + 1) * (Q + 3 * a) ≤ (2 ^ 20 + 1) * (2 ^ 250 + 3 * 2 ^ 250) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : p.N + 5 * a ≤ 2 ^ 20 + 5 * 2 ^ 250 := Nat.add_le_add hN (Nat.mul_le_mul_left _ ha)
  exact (Nat.add_le_add h₁ h₂).trans (by norm_num)
/-- The ideal service, then the extractor, then the simulator, then the engine. -/
theorem unforgeable_of (hP : Provides) (hR : Reads gyre) (hS : Records.Hides gyre) (hE : Reshare.Unforgeable) : Unforgeable := by
  intro p π _ _ _ enc enc₀ mat H E 𝒜 NG N Q a L fair hL W B S Q' a'
  have hQa : Q' + a' ≤ 2 ^ 300 := fair.small
  obtain ⟨hN, hr, hs, -, hk, hv, hp, he, he₀, hc, hQ, -, ht⟩ := fair
  obtain ⟨h1, hcnt⟩ := hR p π enc enc₀ mat H E 𝒜 NG N Q a hp hv he he₀ hc hQ
  obtain ⟨h2, hb⟩ := hS p π.bare enc₀ H E (extractor enc mat gyre H E 𝒜) NG N Q' a' ⟨hN, hr, hs, hk, he₀, hcnt, hQa, ht⟩
  have h3 := hE p H E S NG N (Q' + p.N * a') a' L hb hL
  have h4 := hP p.N π p.C B
  have e : (((Q' + p.N * a' : ℕ) : ℝ) + (p.T : ℝ) * (a' : ℝ)) * luck p = ((Q' : ℝ) + (p.N + p.T) * a') * luck p := by
    push_cast; ring
  dsimp only [linkTerms] at h3 ⊢
  linarith
end Gyre.Records.Typed

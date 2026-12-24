import Common.OracleGames.Proof.RelayTop
import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.Relabel
import Common.OracleGames.Proof.Move
import Common.OracleGames.Statement.HashChain
import Common.Tools.OracleTable
import Gyre.Engine.Proof.Oracle
/-! # A host on random oracles, as a player of the game HashChain -/
noncomputable section
namespace Gyre.Late.Chain
open Common Classical Function
open scoped ENNReal
variable {I X Y Z Q α β σ τ : Type} {O : I → Type} {V : Z → Type} {R : Q → Type}

theorem resample [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (z : Z) (f : ((z : Z) → V z) → ℝ≥0∞) :
    mean (unif ((z : Z) → V z)) f = mean (unif (V z)) fun v => mean (unif ((z : Z) → V z)) fun g => f (update g z v) := by
  let e : V z × ((z : Z) → V z) ≃ V z × ((z : Z) → V z) :=
    Involutive.toPerm (fun y => (y.2 z, update y.2 z y.1)) fun y => by simp
  have := mean_unif_equiv e fun y => f y.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact (mean_const _ _).symm.trans this.symm
def fix (g : (z : Z) → V z) : (x : X ⊕ Z) → Prog X (fun _ => Y) (Two (fun _ => Y) V x)
  | .inl x => call x | .inr z => pure (g z)
/-- Oracles on a finite set of points may be drawn whole at the start. -/
theorem early [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (h : X → τ → PMF (Y × τ))
    (c : Prog (X ⊕ Z) (Two (fun _ => Y) V) α) (T : Side V) (t : τ) (φ : α → ℝ≥0∞) :
    mean (lawWith h (down (fun z => unif (V z)) c T) t) (fun r => φ r.1.1) =
      mean (unif ((z : Z) → V z)) fun g => mean (lawWith h (c.via (fix (cover T g))) t) fun r => φ r.1 := by
  induction c generalizing T t with
  | ret a => exact (mean_pure _ _).trans ((mean_const _ _).symm.trans (congrArg _ (funext fun g => (mean_pure (a, t) fun r : α × τ => φ r.1).symm)))
  | draw l k ih =>
    refine (mean_bind _ _ _).trans ((congrArg _ (funext fun b => ih b T t)).trans ((mean_comm _ _ _).trans ?_))
    exact congrArg _ (funext fun g => by rw [Prog.draw_eq, via_bind, via_sample, mean_lawWith_sample_seq])
  | ask x k ih =>
    rcases x with x | z
    · refine (mean_bind _ _ _).trans ((congrArg _ (funext fun b : Y × τ => ih b.1 T b.2)).trans ((mean_comm _ _ _).trans ?_))
      exact congrArg _ (funext fun g => by rw [Prog.ask_eq, via_bind, via_call]; exact (mean_bind _ _ _).symm)
    · have e (g : (z : Z) → V z) : (Prog.ask (.inr z) k).via (fix g) = (k (g z)).via (fix (X := X) (Y := Y) g) := by
        rw [Prog.ask_eq, via_bind, via_call]; rfl
      simp only [e]
      rcases hT : T z with _ | v
      · rw [down_none _ k hT, resample z]
        refine (mean_bind _ _ _).trans (congrArg _ (funext fun v => (ih v _ t).trans (congrArg _ (funext fun g => ?_))))
        rw [cover_update hT, show cover (update T z (some v)) g z = v by simp [cover]]
      · rw [down_some _ k hT, ih v T t]
        exact congrArg _ (funext fun g => by rw [show cover T g z = v by simp [cover, hT]])

theorem lazy_ro (ν : (y : I) → PMF (O y)) (c : Prog I O α) (T : Tab O) : lazy ν c T = (lawWith (ro ν) c T).map Prod.fst :=
  lazy_eq_lawWith ν c T
theorem fixed_map (g : (y : I) → O y) (f : α → β) (c : Prog I O α) : fixed g (f <$> c) = (fixed g c).map f := by
  rw [← Env.law_fixed, ← Env.law_fixed, Env.law_map]
def laws [Fintype Y] [Nonempty Y] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] : (x : X ⊕ Z) → PMF (Two (fun _ => Y) V x)
  | .inl _ => unif Y | .inr z => unif (V z)
variable (e : I → X ⊕ Z) (m : (y : I) → Two (fun _ => Y) V (e y) → O y)
abbrev Code (O : I → Type) := Prog (Empty ⊕ I) (Two (fun _ => Unit) O)
def put (b : Bool) (g : (z : Z) → V z) : (x : X ⊕ Z) → Prog (Probe X ⊕ Empty) (Two (fun _ => Y) fun _ => Unit) (Two (fun _ => Y) V x)
  | .inl x => .ask (.inl (if b then .ask x else .look x)) fun y => .ret y
  | .inr z => pure (g z)
def carry (b : Bool) (g : (z : Z) → V z) : (y : Empty ⊕ I) →
    Prog (Probe X ⊕ Empty) (Two (fun _ => Y) fun _ => Unit) (Two (fun _ => Unit) O y)
  | .inl a => a.elim | .inr y => m y <$> put b g (e y)
def relay (o : Q → Bool) (h : (x : Q) → σ → Code O (R x × σ)) (s : σ) (g : (z : Z) → V z) : Relay R fun _ : Probe X => Y :=
  ⟨σ, Empty, fun _ => Unit, fun _ => .pure (), s, fun x s => (h x s).via (carry e m (o x) g)⟩
def val (γ : X → Y) (g : (z : Z) → V z) : (x : X ⊕ Z) → Two (fun _ => Y) V x | .inl x => γ x | .inr z => g z
def note (γ : X → Y) (D : Finset (X × Y)) : X ⊕ Z → Finset (X × Y) | .inl x => insert (x, γ x) D | .inr _ => D
/-- Fixed tables, with a record of the host's own calls. -/
def walk (γ : X → Y) (g : (z : Z) → V z) (b : Bool) : (y : Empty ⊕ I) → Finset (X × Y) → PMF (Two (fun _ => Unit) O y × Finset (X × Y))
  | .inl a, _ => a.elim
  | .inr y, D => .pure (m y (val γ g (e y)), if b then D else note γ D (e y))
def plain (g : (z : Z) → V z) : (y : Empty ⊕ I) → Prog X (fun _ => Y) (Two (fun _ => Unit) O y)
  | .inl a => a.elim | .inr y => m y <$> fix g (e y)
theorem walk_left (γ : X → Y) (g) (b : Bool) (c : Code O β) (D) :
    fixed γ (c.via (plain e m g)) = (lawWith (walk e m γ g b) c D).map Prod.fst := by
  induction c generalizing D with
  | ret a => exact (PMF.pure_map Prod.fst (a, D)).symm
  | draw l k ih =>
    rw [Prog.draw_eq, via_bind, via_sample, lawWith_sample_seq, PMF.map_bind]; exact congrArg _ (funext fun a => ih a D)
  | ask y k ih =>
    rcases y with a | y
    · exact a.elim
    · rw [Prog.ask_eq, via_bind, via_call, lawWith_call_seq, walk, PMF.pure_bind, ← ih, plain]
      generalize m y = f; generalize e y = x at f ⊢
      rcases x with x | z <;> rfl
theorem walk_right [Fintype Y] [Nonempty Y] (γ : X → Y) (g) (b : Bool) (c : Code O β) (D) (U) (f : (β × Side fun _ : Empty => Unit) × Finset (X × Y) → Prog X (fun _ => Y) α) :
    fixed γ ((down (fun _ : Empty => PMF.pure ()) (c.via (carry e m b g)) U).serve HashChain.answer D >>= f) =
      (lawWith (walk e m γ g b) c D).bind fun r => fixed γ (f ((r.1, U), r.2)) := by
  induction c generalizing D with
  | ret a => exact (PMF.pure_bind (a, D) fun r => fixed γ (f ((r.1, U), r.2))).symm
  | draw l k ih =>
    rw [Prog.draw_eq, via_bind, via_sample, lawWith_sample_seq, PMF.bind_bind]; exact congrArg _ (funext fun a => ih a D)
  | ask y k ih =>
    rcases y with a | y
    · exact a.elim
    · rw [Prog.ask_eq, via_bind, via_call, lawWith_call_seq, walk, PMF.pure_bind, ← ih, carry]
      generalize m y = f; generalize e y = x at f ⊢
      rcases x with x | z
      · cases b <;> rfl
      · cases b <;> rfl
variable [Fintype Y] [Nonempty Y] (o : Q → Bool) (h : (x : Q) → σ → Code O (R x × σ))
theorem outer (γ : X → Y) (g) (s₀ : σ) {J : σ → Finset (X × Y) → Prop} {bad : σ → Prop} {win : Finset (X × Y) → Prop}
    (keep : ∀ x s D, J s D → ∀ r ∈ (lawWith (walk e m γ g (o x)) (h x s) D).support, J r.1.2 r.2) (i : ∀ s D, J s D → bad s → win D)
    (p : Prog Q R α) (s : σ) (D) (U : Side fun _ : Empty => Unit) (hs : J s D) :
    mean (fixed γ ((p.serve h s).via (plain e m g))) (fun r => ind (bad r.2)) ≤
      mean (fixed γ (((relay e m o h s₀ g).go p s U).serve HashChain.answer D)) fun r => ind (win r.2) := by
  induction p generalizing s D U with
  | ret a => exact (mean_pure _ _).trans_le ((ind_mono (i s D hs)).trans_eq
      (mean_pure (a, D) fun r : α × Finset (X × Y) => ind (win r.2)).symm)
  | draw l k ih =>
    rw [Prog.draw_eq, serve_seq, serve_sample, via_bind, via_map, via_sample]
    exact (mean_bind _ _ _).trans_le ((mean_mono _ fun c _ => ih c s D U hs).trans_eq (mean_bind _ _ _).symm)
  | ask x k ih =>
    have e₁ : (relay e m o h s₀ g).go (.ask x k) s U = down (fun _ : Empty => PMF.pure ()) ((h x s).via (carry e m (o x) g)) U >>=
        fun r => (relay e m o h s₀ g).go (k r.1.1) r.1.2 r.2 := rfl
    rw [e₁, serve_seq, walk_right, Prog.ask_eq, serve_seq, serve_call, walk_left e m γ g (o x) _ D, lawWith_seq, mean_map, mean_bind, mean_bind]
    refine mean_mono _ fun r hr => ?_
    rw [← mean_map (f := Prod.fst) (g := fun r : α × σ => ind (bad r.2)), ← walk_left]
    exact ih r.1.1 r.1.2 r.2 U (keep x s D hs r hr)
/-- A bad last state, which the record of the host's own calls shows, is at most as likely as a win on that record. -/
theorem bad_le [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (ν : (y : I) → PMF (O y)) (he : Injective e)
    (hm : ∀ y, (laws (e y)).map (m y) = ν y)
    (s₀ : σ) {bad : σ → Prop} {win : ((z : Z) → V z) → Finset (X × Y) → Prop} (J : (X → Y) → ((z : Z) → V z) → σ → Finset (X × Y) → Prop)
    (keep : ∀ γ g x s D, J γ g s D → ∀ r ∈ (lawWith (walk e m γ g (o x)) (h x s) D).support, J γ g r.1.2 r.2)
    (i : ∀ γ g s D, J γ g s D → bad s → win g D) (hs : ∀ γ g, J γ g s₀ ∅) (p : Prog Q R α) :
    mean (Env.closed.law (aside ν (p.serve h s₀))) (fun y => ind (bad y.2)) ≤ mean (unif ((z : Z) → V z)) fun g =>
      mean (lazy (fun _ => unif Y) (((fun _ => ()) <$> (relay e m o h s₀ g).run p).serve HashChain.answer ∅) fun _ => none)
        fun r => ind (win g r.2) := by
  let P : Prog I O (α × σ) := (p.serve h s₀).via fun | .inl a => a.elim | .inr y => call y
  have e₁ : Env.closed.law (aside ν (p.serve h s₀)) = lazy ν P fun _ => none := by
    rw [Engine.law_aside, lazy_ro, lawWith_via]
    congr 2; funext y T
    rcases y with a | y
    exacts [a.elim, (lawWith_call (h := ro ν) y T).symm]
  let P' : Prog (X ⊕ Z) (Two (fun _ => Y) V) (α × σ) := P.via fun y => m y <$> call (e y)
  have e₂ : lazy ν P (fun _ => none) = lazy (fun _ => unif Y) (Prod.fst <$> P'.serve (keeps fun z => unif (V z)) fun _ => none) fun _ => none := by
    rw [moved, ← relabelled _ _ _ _ _ ν laws e m P he hm]
    congr 1
    · have := serve_still (fun y => m y <$> call (R := Two (fun _ => Y) V) (e y)) P ()
      simp only [Functor.map_map] at this
      exact (congrArg (Prod.fst <$> ·) this).trans (by rw [Functor.map_map]; exact id_map _)
    · funext x; rcases x with _ | _ <;> rfl
  rw [e₁, e₂, lazy_ro, mean_map, mean_lawWith_map, serve_keeps]
  refine (early _ P' _ _ fun y => ind (bad y.2)).trans_le (mean_mono _ fun g _ => ?_)
  rw [← mean_map (f := Prod.fst) (g := fun r : α × σ => ind (bad r.2)), ← lazy_ro]
  refine averaged _ _ _ _ _ _ _ _ _ fun γ => ?_
  have e₃ : P'.via (fix (cover (fun _ => none) g)) = (p.serve h s₀).via (plain e m g) := by
    rw [via_via, via_via]
    congr 1; funext y
    rcases y with a | y
    · exact a.elim
    · simp only [via_call, via_map]; rfl
  have := outer e m o h γ g s₀ (keep γ g) (i γ g) p s₀ ∅ (fun _ => none) (hs γ g)
  rw [e₃, Relay.run_eq, serve_map]
  refine this.trans_eq ?_
  show _ = mean _ _
  rw [fixed_map, mean_map]; rfl
end Gyre.Late.Chain

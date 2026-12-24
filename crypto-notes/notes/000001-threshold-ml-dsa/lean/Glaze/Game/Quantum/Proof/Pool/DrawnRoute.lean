import Glaze.Game.Quantum.Proof.Pool.Secrets
/-! # Seeds are drawn: routes for the calls below a desk -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Redrawn
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot lift)
open Finset hiding image
open Hybrid (PadOp Rest Paid)
open Common.Hop (Redraw.Call Redraw.Call.Reply Redraw.write)
open Sides (Hosts boxed)
open scoped ENNReal
variable {Γ : Setting} {α β γ Z Q Q' Q₀ : Type} {V : Z → Type} {R : Q → Type} {R' : Q' → Type} {R₀ : Q₀ → Type}

/-! ## Routes for the other calls -/
def up (r : (x : Q) → Prog Q' R' (R x)) : (x : Call (Cell₂ Γ) (Label Γ × Dig) Q) → On Γ R' (x.Reply Dig R)
  | .hash c => call (R := Call.Reply Dig R') (.hash c) | .extract t => call (R := Call.Reply Dig R') (.extract t) | .other x => lift (r x)
theorem via_up_call (p : On Γ R α) : p.via (up call) = p := by
  rw [show up call = call from funext fun x => by cases x <;> rfl, via_self]
theorem lift_up (r : (x : Q) → Prog Q' R' (R x)) (g : Prog Q R α) : (lift g : On Γ R α).via (up r) = lift (g.via r) := by
  simp only [lift, via_via, via_call, up]
theorem slot_up {o o'} {r : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Law.Plain o' (r x) 1) {f : On Γ R α} (u : Slot o 1 f) : Slot o' 1 (f.via (up r)) := by
  rcases u with ⟨c, m, rfl⟩ | ⟨g, u, rfl⟩
  · exact .inl ⟨c, m, rfl⟩
  refine .inr ⟨_, ?_, lift_up r g⟩
  cases g with
  | ret => trivial
  | draw => exact u.elim
  | ask x k =>
    have all (y) : ∃ v, k y = .ret v := by
      have := u.2.2 y
      cases e : k y with
      | ret v => exact ⟨v, rfl⟩
      | draw => rw [e] at this; exact this.elim
      | ask => rw [e] at this; exact absurd this.2.1 (by simp)
    choose v hv using all
    rw [funext hv]
    exact (plain_map v).2 (h x)
variable {H : Hosts R R'} {J : ℝ≥0∞ → H.σ → H.σ' → Prop} {r : (x : Q₀) → Prog Q R (R₀ x)} {r' : (x : Q₀) → Prog Q' R' (R₀ x)}
theorem sim_up (h : ∀ x e t t', J e t t' → H.Sim (fun e a b => a.1 = b.1 ∧ J e a.2 b.2) e (lift (r x) : On Γ R _) t (lift (r' x)) t')
    {p : On Γ R₀ α} {P : α → Prop} (u : Hybrid.Ends P p) {e t t'} (j : J e t t') :
    H.Sim (fun e a b => a.1 = b.1 ∧ P a.1 ∧ J e a.2 b.2) e (p.via (up r)) t (p.via (up r')) t' := by
  induction p generalizing e t t' with
  | ret a => exact .pure ⟨rfl, u, j⟩
  | draw l k ih => exact .draw fun b hb => ih b (u b hb) j
  | ask x k ih =>
    cases x with
    | hash c => exact .hash c fun y => ih y (u y) j
    | extract c => exact .extract c fun y => ih y (u y) j
    | other x => exact (h x e t t' j).bind fun _ a _ b _ v => by obtain ⟨rfl, v⟩ : a = b ∧ _ := v; exact ih a (u a) v
theorem twins_up (h : ∀ x e t t', J e t t' → H.Sim (fun e a b => a.1 = b.1 ∧ J e a.2 b.2) e (lift (r x) : On Γ R _) t (lift (r' x)) t')
    {o k} {f : On Γ R₀ α} (u : Slot o k f) {e t t'} (j : J e t t') : H.Twins J e (f.via (up r)) t (f.via (up r')) t' := by
  have := (sim_up h (.all f fun _ => trivial) j).mono (Rel₂ := fun e a b => a.1 = b.1 ∧ J e a.2 b.2) fun _ _ _ v => ⟨v.1, v.2.2⟩
  rcases u with ⟨c, m, rfl⟩ | ⟨g, -, rfl⟩
  exacts [.inl ⟨⟨c, m, rfl, rfl⟩, j⟩, .inr ⟨_, _, lift_up .., lift_up .., this⟩]
theorem sim_lift {Rel : ℝ≥0∞ → α × H.σ → β × H.σ' → Prop} {g : Prog Q R α} {g' : Prog Q' R' β} {μ : PMF γ} {f f' e t t'}
    (a : lawWith H.host g t = μ.map f) (b : lawWith H.host' g' t' = μ.map f') (h : ∀ y ∈ μ.support, Rel e (f y) (f' y)) :
    H.Sim Rel e (lift g : On Γ R α) t (lift g') t' := fun D d F F' _ _ le => by
  rw [Sides.law_lift, Sides.law_lift, a, b, Common.mean_map, Common.mean_map, ← mean_add_const]
  exact Common.mean_mono _ fun y m => le e _ _ _ _ d (h y m)

/-- One more entry in a table. -/
def put (T : Tab R) (z : Q) (v : R z) : Tab R := update T z (some v)
theorem put_self (T : Tab R) (z v) : put T z v z = some v := update_self ..
theorem put_ne (T : Tab R) {z y} (v) (n : y ≠ z) : put T z v y = T y := update_of_ne n ..
theorem ro_put (ν : (z : Q) → PMF (R z)) {z T} (h : T z = none) : ro ν z T = (ν z).map fun v => (v, put T z v) := ro_none ν h

/-! ## The points of seeds, below a desk and in the box -/
abbrev Floor (Γ : Setting) (Z : Type) := (Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ
abbrev Spot (Γ : Setting) := {z : Ora₂ Γ // z.Ans = Dig}
abbrev first (z : Ora₂ Γ) : Floor Γ Z := .inr (.inr (.inl (.inr z)))
abbrev Boxed (V : Z → Type) : Redraw.Call (Spot Γ) B32 ⊕ Floor Γ Z → Type := Two (Redraw.Call.Reply Dig) (Ground V)
def Seedy (z : Spot Γ) : Prop := (∃ a b c, z = ⟨.toss a b c, rfl⟩) ∨ ∃ a b c, z = ⟨.checkSeed a b c, rfl⟩
/-- Points of seeds go to the box. -/
def route : (x : Floor Γ Z) → Prog _ (Boxed (Γ := Γ) V) (Ground V x)
  | .inr (.inr (.inl (.inr (.toss a b c)))) => call (R := Boxed V) (.inl (.ask ⟨.toss a b c, rfl⟩))
  | .inr (.inr (.inl (.inr (.checkSeed a b c)))) => call (R := Boxed V) (.inl (.ask ⟨.checkSeed a b c, rfl⟩))
  | x => call (R := Boxed V) (.inr x)
/-- The written seeds of the box, as a list of the bureau. -/
def spread (W : Spot Γ → Option Dig) : (z : Ora₂ Γ) → Option z.Ans
  | .toss a b c => W ⟨.toss a b c, rfl⟩ | .checkSeed a b c => W ⟨.checkSeed a b c, rfl⟩ | _ => none
/-- Written seeds are read from the list. -/
def patch (W : Spot Γ → Option Dig) : (x : Floor Γ Z) → Prog _ (Ground (Γ := Γ) V) (Ground V x)
  | .inr (.inr (.inl (.inr z))) => (spread W z).elim (call (R := Ground V) (first z)) pure
  | x => call x
variable (ν : (z : Z) → PMF (V z))
theorem seedy_eq {z : Spot Γ} (h : Seedy z) : route (V := V) (first z.1) = .ask (.inl (.ask z)) (fun y => .ret (cast z.2.symm y)) ∧
    (∀ W, spread W z.1 = (W z).map (cast z.2.symm)) ∧ laws ν (first z.1) = (Common.unif Dig).map (cast z.2.symm) := by
  rcases h with ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩ <;> exact ⟨rfl, fun W => Option.map_id'.symm, (PMF.map_id _).symm⟩
theorem plain_eq {x : Floor Γ Z} (h : ∀ z, Seedy z → x ≠ first z.1) : route (V := V) x = call (R := Boxed V) (.inr x) ∧ ∀ W, patch (V := V) W x = call x := by
  rcases x with x | x | (x | z) | x <;> try exact ⟨rfl, fun _ => rfl⟩
  cases z
  case toss a b c => exact absurd rfl (h ⟨_, rfl⟩ (.inl ⟨a, b, c, rfl⟩))
  case checkSeed a b c => exact absurd rfl (h ⟨_, rfl⟩ (.inr ⟨a, b, c, rfl⟩))
  all_goals exact ⟨rfl, fun _ => rfl⟩
theorem patch_none : patch (Γ := Γ) (V := V) (fun _ => none) = call := funext fun x => by
  rcases x with x | x | (x | z) | x <;> try rfl
  cases z <;> rfl
theorem plain_route (x : Floor Γ Z) : Law.Plain (Sum.elim (· matches .ask _) fun _ => true) (route (V := V) x) 1 := by
  rcases x with x | x | (x | z) | x <;> try exact ⟨rfl, one_pos, fun _ => trivial⟩
  cases z <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
/-- The host of the box. -/
def redrawing (new : Bool) (m : ℕ) (ε : ℝ) : (x : Redraw.Call (Spot Γ) B32) → ℕ × (Spot Γ → Option Dig) →
    Prog (Spot Γ) (fun _ => Dig) (x.Reply Dig × ℕ × (Spot Γ → Option Dig))
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw p fun z => .draw (Common.unif (Fin z.1.length → Dig)) fun y => .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
theorem game_eq (new m ε) : Hop.Redraw.game (X := Spot Γ) (S := B32) Dig new m ε =
    Hop.box (fun _ => Common.unif Dig) (0, fun _ => none) (redrawing new m ε) fun _ => True := by
  unfold Hop.Redraw.game; congr 1; funext x s; cases x <;> rfl
abbrev Held (V : Z → Type) (Γ : Setting) := Tab (Ground (Γ := Γ) V) × (ℕ × (Spot Γ → Option Dig)) × Tab fun _ : Spot Γ => Dig
def inBox (new : Bool) (Qr : ℕ) : (x : Redraw.Call (Spot Γ) B32 ⊕ Floor Γ Z) → Held V Γ → PMF (Boxed V x × Held V Γ) :=
  boxed (laws ν) (fun _ => Common.unif Dig) (redrawing new (2 * Qr) (1 / 2 ^ 256))
/-- The tables of the box hold those of the oracles below the bureau. -/
structure Tabs (s : Held V Γ) (t : Tab (Ground (Γ := Γ) V)) : Prop where
  plain : ∀ x, (∀ z, Seedy z → x ≠ first z.1) → s.1 x = t x
  seeds : ∀ z, Seedy z → t (first z.1) = (s.2.2 z).map (cast z.2.symm)
theorem law_route (new Qr) (x : Floor Γ Z) {s : Held V Γ} {t} (h : Tabs s t) : ∃ (γ : Type) (μ : PMF γ) (f : γ → Ground V x × Held V Γ) (τ : γ → Tab (Ground V)),
    lawWith (inBox ν new Qr) (route x) s = μ.map f ∧ lawWith (ro (laws ν)) (patch s.2.1.2 x) t = μ.map (fun y => ((f y).1, τ y)) ∧
      ∀ y, (f y).2.2.1 = s.2.1 ∧ Tabs (f y).2 (τ y) := by
  by_cases c : ∃ z, Seedy z ∧ x = first z.1
  · obtain ⟨z, c, rfl⟩ := c
    obtain ⟨e₁, e₂, e₃⟩ := seedy_eq ν c
    have left : lawWith (inBox ν new Qr) (route (first z.1)) s = (lawWith (ro fun _ => Common.unif Dig) ((s.2.1.2 z).elim (call z) pure) s.2.2).map
        fun y => (cast z.2.symm y.1, s.1, s.2.1, y.2) := by
      rw [e₁]; simp only [lawWith, inBox, boxed, redrawing, lawWith_map, PMF.map_comp, PMF.bind_map]; rfl
    rw [left, patch, e₂]
    cases s.2.1.2 z with
    | some v => exact ⟨Unit, .pure (), fun _ => (cast z.2.symm v, s), fun _ => t, by simp [PMF.pure_map], by simp [PMF.pure_map], fun _ => ⟨rfl, h⟩⟩
    | none =>
      simp only [Option.elim_none, Option.map_none, lawWith_call]
      have u := h.seeds z c
      cases e : s.2.2 z with
      | some v =>
        rw [e] at u
        exact ⟨Unit, .pure (), fun _ => (cast z.2.symm v, s), fun _ => t, by rw [ro_some _ e]; simp [PMF.pure_map],
          by rw [ro_some _ u]; simp [PMF.pure_map], fun _ => ⟨rfl, h⟩⟩
      | none =>
        rw [e] at u
        refine ⟨Dig, Common.unif Dig, fun v => (cast z.2.symm v, s.1, s.2.1, put s.2.2 z v),
          fun v => put t (first z.1) (cast z.2.symm v), by rw [ro_put _ e, PMF.map_comp]; rfl,
          by rw [ro_put _ u, e₃, PMF.map_comp]; rfl, fun v => ⟨rfl, fun y n => (h.plain y n).trans (put_ne _ _ (n z c)).symm, fun y n => ?_⟩⟩
        by_cases d : y = z
        · subst d; simp only [put_self, Option.map_some]
        · exact (put_ne _ _ (by simpa using fun u => d (Subtype.ext u))).trans ((h.seeds y n).trans (congrArg _ (put_ne _ _ d).symm))
  · push Not at c
    obtain ⟨e₁, e₂⟩ := plain_eq (V := V) c
    rw [e₁, e₂, lawWith_call, lawWith_call, inBox, boxed]
    have u := h.plain x c
    cases e : t x with
    | some v =>
      rw [e] at u
      exact ⟨Unit, .pure (), fun _ => (v, s), fun _ => t, by rw [ro_some _ u]; simp [PMF.pure_map], by rw [ro_some _ e]; simp [PMF.pure_map],
        fun _ => ⟨rfl, h⟩⟩
    | none =>
      rw [e] at u
      refine ⟨_, laws ν x, fun v => (v, put s.1 x v, s.2), fun v => put t x v, by rw [ro_put _ u, PMF.map_comp]; rfl,
        ro_put _ e, fun v => ⟨rfl, fun y n => ?_, fun y n => (put_ne _ _ (c y n).symm).trans (h.seeds y n)⟩⟩
      by_cases d : y = x
      · subst d; simp only [put_self]
      · simp only [put_ne _ _ d]; exact h.plain y n

end Glaze.Game.Quantum.Pool.Seeds.Redrawn

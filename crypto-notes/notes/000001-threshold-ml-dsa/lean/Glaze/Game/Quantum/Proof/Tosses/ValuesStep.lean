import Glaze.Game.Quantum.Proof.Tosses.Plan
import Glaze.Game.Quantum.Proof.Sessions.HopsDesks
/-! # Values at totals: the host that reads a total and its value from cells, beside the staged host -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Valued
open Common Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open Sessions.Desks (Lock)
open scoped ENNReal
variable {P : Plan} {τ α β γ σ₁ σ₂ : Type}

/-! ## The host -/
/-- The bundles, and for each step a total and a value. -/
inductive Lot (P : Plan) | base (x : Bundle P) | name (s : P.S) | own (s : P.S)
abbrev Lot.Ans : Lot P → Type | .base x => x.Ans | .name _ => P.M | .own _ => P.V
abbrev On (P : Plan) := Prog (Lot P) Lot.Ans
def src : Source P (Lot.Ans (P := P)) := (bundles P).via fun x => call (R := Lot.Ans) (.base x)
def lot (s : P.S) : On P (P.M × P.V) := call (R := Lot.Ans) (.name s) >>= fun m => (m, ·) <$> call (R := Lot.Ans) (.own s)
def closing {Z : Type} {V : Z → Type} (σ : Source P V) (s : P.S) (k : P.κ) (r : P.Rnd) (z : State P) (w : P.S × P.M → Option P.V) (m : P.M) (v : P.V) :
    Prog Z V (P.Rnd × State P) :=
  (fun u => (r, { z with toss := w, done := update z.done s (some (k, v, u)) })) <$> if P.seeded s then answer σ z (.crs m) else pure default
def lotting (s : P.S) (j : P.Id) (k : P.κ) (c : P.Fp × P.W) (z : State P) : On P (P.Rnd × State P) :=
  sample (Common.unif P.Rnd) >>= fun r => if Settles (shown z s j k c r 0) s k then
    pieces src z s k (((P.who s).erase j).sort (· ≤ ·)) >>= fun o => lot s >>= fun y => closing src s k r (shown z s j k c r (named c o y.1)) z.toss y.1 y.2
  else (fun pad => (r, shown z s j k c r pad)) <$> sample (Common.unif P.W)
def naming : (x : Call P) → State P → On P (x.Ans × State P)
  | .reveal s j k, z => match z.vowed (s, j) with
    | some (_, some r) => pure (r, z)
    | some (c, none) => lotting s j k c z
    | none => pure (default, z)
  | x, z => host src false x z
theorem settling_eq {Z : Type} {V : Z → Type} (σ : Source P V) (a : Bool) (s j k c) (z : State P) : settling σ a false s j k c z =
    sample (Common.unif P.Rnd) >>= fun r => if Settles (shown z s j k c r 0) s k then
      pieces σ z s k (((P.who s).erase j).sort (· ≤ ·)) >>= fun o => sample (Common.unif P.M) >>= fun m =>
        (if a then sample P.μ else answer σ z (.toss s m)) >>= fun v =>
          closing σ s k r (shown z s j k c r (named c o m)) (if a then update z.toss (s, m) (some v) else z.toss) m v
    else (fun pad => (r, shown z s j k c r pad)) <$> sample (Common.unif P.W) := by
  unfold settling closing
  refine congrArg _ (funext fun r => ?_)
  by_cases e : P.seeded s <;> cases a <;> simp only [e, if_true, if_false, Bool.false_eq_true, false_and, bind_pure_comp, map_pure, pure_bind] <;> rfl

/-! ## Steps that agree -/
/-- Two steps give equal replies and related states, read in both directions. -/
def Both (Rel : σ₁ → σ₂ → Prop) (u : PMF (α × σ₁)) (u' : PMF (α × σ₂)) : Prop := Lock Rel u u' ∧ Lock (flip Rel) u' u
theorem Both.pure {Rel : σ₁ → σ₂ → Prop} {a : α} {s t} (h : Rel s t) : Both Rel (.pure (a, s)) (.pure (a, t)) := ⟨.pure h, .pure h⟩
theorem Both.bind {Rel : σ₁ → σ₂ → Prop} (q : PMF β) {f : β → PMF (α × σ₁)} {f' : β → PMF (α × σ₂)} (h : ∀ b, Both Rel (f b) (f' b)) :
    Both Rel (q.bind f) (q.bind f') := ⟨.bind q fun b => (h b).1, .bind q fun b => (h b).2⟩
variable (H : (c : Lot P) → τ → PMF (c.Ans × τ)) (g : (x : Bundle P) → x.Ans)
/-- The left program keeps the state of `H`, and has the distribution of the right one. -/
def Even (t : τ) (p : On P α) (p' : Prog (Bundle P) (Bundle.Ans P) α) : Prop := lawWith H p t = (fixed g p').map (·, t)
/-- The step of a host under `H`. -/
def step (p : On P (α × State P)) (t : τ) : PMF (α × State P × τ) := (lawWith H p t).map fun r => (r.1.1, r.1.2, r.2)
variable {H g} {t : τ}
theorem Even.pure (a : α) : Even H g t (pure a) (pure a) := (PMF.pure_map (·, t) a).symm
theorem Even.sample (q : PMF α) : Even H g t (sample q) (sample q) := by
  rw [Even, lawWith_sample]; exact congrArg _ (PMF.bind_pure q).symm
theorem Even.bind {p p'} {f : α → On P β} {f'} (h : Even H g t p p') (h' : ∀ a, Even H g t (f a) (f' a)) : Even H g t (p >>= f) (p' >>= f') := by
  rw [Even, lawWith_seq, h, fixed_bind, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext h')
theorem Even.map {p p'} (f : α → β) (h : Even H g t p p') : Even H g t (f <$> p) (f <$> p') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ => .pure _
theorem Even.ite {c : Prop} [Decidable c] {p q : On P α} {p' q'} (h : Even H g t p p') (h' : Even H g t q q') :
    Even H g t (if c then p else q) (if c then p' else q') := by split_ifs; exacts [h, h']
variable {Rel : State P × τ → State P → Prop}
theorem Even.both {p p'} {f : β → On P (α × State P)} {f'} (h : Even H g t p p') (h' : ∀ b, Both Rel (step H (f b) t) (fixed g (f' b))) :
    Both Rel (step H (p >>= f) t) (fixed g (p' >>= f')) := by
  rw [step, lawWith_seq, h, fixed_bind, PMF.bind_map, PMF.map_bind]
  exact .bind _ h'
theorem both_pure {a : α} {z z'} (h : Rel (z, t) z') : Both Rel (step H (pure (a, z)) t) (fixed g (pure (a, z'))) := by
  rw [step, lawWith_pure, PMF.pure_map]; exact .pure h
theorem Even.both_map {p p'} {f f' : β → α × State P} (h : Even H g t p p') (h' : ∀ b, (f b).1 = (f' b).1 ∧ Rel ((f b).2, t) (f' b).2) :
    Both Rel (step H (f <$> p) t) (fixed g (f' <$> p')) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  refine h.both fun b => ?_
  have := h' b
  generalize f b = y at this; generalize f' b = y' at this
  obtain ⟨a, z⟩ := y; obtain ⟨a', z'⟩ := y'
  obtain ⟨rfl, r⟩ : a = a' ∧ Rel (z, t) z' := this
  exact both_pure r

/-! ## What `H` has to meet -/
variable (H g) in
/-- `R t w D` says that the state `t` stands for the written values `w`, and that only steps in `D` have their cells read. -/
structure Fit (a : Bool) (R : τ → (P.S × P.M → Option P.V) → Set P.S → Prop) : Prop where
  site : ∀ x t, H (.base (.site x)) t = .pure (g (.site x), t)
  crs : ∀ m t, H (.base (.crs m)) t = .pure (g (.crs m), t)
  toss : ∀ t w D s m, R t w D → H (.base (.toss s m)) t = .pure ((w (s, m)).getD (g (.toss s m)), t)
  lot : ∀ t w D s, R t w D → s ∉ D → ∃ t' : P.M → P.V → τ, lawWith H (lot s) t = ((Common.unif P.M).bind fun m =>
      (if a then P.μ else .pure ((w (s, m)).getD (g (.toss s m)))).map fun v => ((m, v), t' m v)) ∧
    ∀ m v, R (t' m v) (if a then update w (s, m) (some v) else w) (insert s D)
variable {a : Bool} {R : τ → (P.S × P.M → Option P.V) → Set P.S → Prop} (fit : Fit H g a R) {w : P.S × P.M → Option P.V} {D : Set P.S} {z : State P}
include fit
theorem even_site (x) : Even H g t (call (R := Lot.Ans) (.base (.site x))) (call (R := Bundle.Ans P) (.site x)) :=
  (lawWith_call ..).trans ((fit.site x t).trans (PMF.pure_map (·, t) _).symm)
theorem even_commit (s j r) : Even (α := P.Fp × P.W) H g t (answer src z (.commit s j r)) (answer (bundles P) { z with toss := w } (.commit s j r)) := by
  simp only [answer]
  cases z.com (s, j, r)
  exacts [(even_site fit (s, j)).map fun y => (y.1 r, y.2 (y.1 r)), .pure _]
theorem even_crs (m) : Even (α := P.U) H g t (answer src z (.crs m)) (answer (bundles P) { z with toss := w } (.crs m)) := by
  simp only [answer]
  cases z.crs m
  exacts [(lawWith_call H (.base (.crs m)) t).trans ((fit.crs m t).trans (PMF.pure_map (·, t) _).symm), .pure _]
omit fit in
theorem fixed_toss (z : State P) (s m) : fixed (α := P.V) g (answer (bundles P) z (.toss s m)) = .pure ((z.toss (s, m)).getD (g (.toss s m))) := by
  simp only [answer]
  cases z.toss (s, m) <;> rfl
theorem even_toss (hz : z.toss = fun _ => none) (r : R t w D) (s m) :
    Even (α := P.V) H g t (answer src z (.toss s m)) (answer (bundles P) { z with toss := w } (.toss s m)) := by
  rw [Even, fixed_toss, PMF.pure_map]
  simp only [answer, hz]
  exact (lawWith_call H (.base (.toss s m)) t).trans (fit.toss t w D s m r)
theorem even_total (s k r) : ∀ l m, Even H g t (total src z s k r l m) (total (bundles P) { z with toss := w } s k r l m)
  | [], _ => .pure _
  | _ :: l, _ => (even_commit fit ..).bind fun _ => .ite (even_total s k r l _) (.pure _)
theorem even_expand (hz : z.toss = fun _ => none) (r : R t w D) (s m) : Even H g t (expand src z s m) (expand (bundles P) { z with toss := w } s m) :=
  (even_toss fit hz r s m).bind fun _ => .ite ((even_crs fit m).map _) (.pure _)
theorem even_piece (s k j) : Even H g t (piece src z s k j) (piece (bundles P) { z with toss := w } s k j) := by
  refine .map _ ?_
  dsimp only
  cases ((z.vowed (s, j)).bind (·.2)).bind fun r => z.com (s, j, r)
  exacts [(even_site fit (s, j)).map (·.2 (P.list s k j).1), .pure _]
theorem even_pieces (s k) : ∀ l, Even H g t (pieces src z s k l) (pieces (bundles P) { z with toss := w } s k l)
  | [] => .pure _
  | j :: l => (even_piece fit s k j).bind fun _ => (even_pieces s k l).map _
end Glaze.Game.Quantum.Tossing.Valued

import Refine.Nilas.Proof.Seeded.BoxEarly
/-! # The second step's late world is at most the ideal box

On the left, the second step's late world with its names read from cells (`tabled`) serves `L2`. On the right stands the
ideal box. The proof compares both, move by move, on states with lazily drawn tables. -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Result Common Common.Hop Rust nilas Classical Function Refine.Nilas.Code
open Rime.Keygen.Shown (any tableHost tabled late_le)
open scoped ENNReal
variable (weak : Bool) (K : ℕ)

namespace End
/-! ## Two laws, compared along a relation -/
theorem avg_bind2 {α β : Type} (p : PMF α) (f : α → PMF β) (F : β → ℝ≥0∞) : avg (p.bind f) F = avg p fun a => avg (f a) F :=
  avg_bind p f F
theorem avg_mono2 {α : Type} (p : PMF α) {F F' : α → ℝ≥0∞} (h : ∀ a, F a ≤ F' a) : avg p F ≤ avg p F' :=
  ENNReal.tsum_le_tsum fun a => by gcongr; exact h a
theorem avg_const2 {α : Type} (p : PMF α) (c : ℝ≥0∞) : avg p (fun _ => c) = c := by
  unfold avg; rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
/-- Every test of the left is at most a test of the right that dominates it along `R`. -/
def Cp {α β : Type} (R : α → β → Prop) (p : PMF α) (q : PMF β) : Prop :=
  ∀ F F' : _ → ℝ≥0∞, (∀ a b, R a b → F a ≤ F' b) → avg p F ≤ avg q F'
theorem cp_pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) : Cp R (PMF.pure a) (PMF.pure b) :=
  fun F F' u => by rw [avg_pure, avg_pure]; exact u a b h
theorem cp_bind {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop} {p : PMF α} {q : PMF β} {f : α → PMF γ}
    {g : β → PMF δ} (c : Cp R p q) (c' : ∀ a b, R a b → Cp R' (f a) (g b)) : Cp R' (p.bind f) (q.bind g) := fun F F' u => by
  rw [avg_bind2, avg_bind2]; exact c _ _ fun a b r => c' a b r F F' u
theorem cp_map {α β γ δ : Type} {R : γ → δ → Prop} {p : PMF α} {q : PMF β} {f : α → γ} {g : β → δ}
    (c : Cp (fun a b => R (f a) (g b)) p q) : Cp R (p.map f) (q.map g) := fun F F' u => by
  rw [avg_map, avg_map]; exact c _ _ fun a b r => u _ _ r
theorem cp_mono {α β : Type} {R R' : α → β → Prop} {p : PMF α} {q : PMF β} (c : Cp R p q) (h : ∀ a b, R a b → R' a b) :
    Cp R' p q := fun F F' u => c F F' fun a b r => u a b (h a b r)
theorem cp_same {α β γ : Type} {R : β → γ → Prop} (p : PMF α) {f : α → PMF β} {g : α → PMF γ} (c : ∀ a, Cp R (f a) (g a)) :
    Cp R (p.bind f) (p.bind g) := cp_bind (R := Eq) (fun _ _ u => avg_mono2 p fun a => u a a rfl) fun a _ e => e ▸ c a
/-- A draw on the left only. -/
theorem cp_left {α β γ : Type} {R : β → γ → Prop} (p : PMF α) {f : α → PMF β} {q : PMF γ} (c : ∀ a, Cp R (f a) q) :
    Cp R (p.bind f) q := fun F F' u => by
  rw [avg_bind2]; exact (avg_mono2 p fun a => c a F F' u).trans (avg_const2 p _).le
section Reads
variable {Z₁ Z₂ α β : Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type} {ν₁ : (z : Z₁) → PMF (V₁ z)} {ν₂ : (z : Z₂) → PMF (V₂ z)}
  {T : Tab V₁} {U : Tab V₂} {R : α × Tab V₁ → β × Tab V₂ → Prop}
/-- One read of a cell on each side, whose values agree. -/
theorem cp_ask {z₁ : Z₁} {z₂ : Z₂} (e : V₁ z₁ = V₂ z₂) (hν : (ν₁ z₁).map (cast e) = ν₂ z₂) (hT : (T z₁).map (cast e) = U z₂)
    {k₁ : V₁ z₁ → Prog Z₁ V₁ α} {k₂ : V₂ z₂ → Prog Z₂ V₂ β} (old : ∀ v, Cp R (lazyT ν₁ (k₁ v) T) (lazyT ν₂ (k₂ (cast e v)) U))
    (new : ∀ v, T z₁ = none → Cp R (lazyT ν₁ (k₁ v) (update T z₁ (some v)))
      (lazyT ν₂ (k₂ (cast e v)) (update U z₂ (some (cast e v))))) :
    Cp R (lazyT ν₁ (.ask z₁ k₁) T) (lazyT ν₂ (.ask z₂ k₂) U) := by
  cases h : T z₁ with
  | some v => rw [h] at hT; rw [lazyT_ask_some _ h, lazyT_ask_some _ hT.symm]; exact old v
  | none =>
    rw [h] at hT
    rw [lazyT_ask_none _ h, lazyT_ask_none _ hT.symm, ← hν, PMF.bind_map]
    exact cp_same _ fun v => new v h
/-- A first read on the left is a draw on the right. -/
theorem cp_draw {z : Z₁} (h : T z = none) {k₁ : V₁ z → Prog Z₁ V₁ α} {k₂ : V₁ z → Prog Z₂ V₂ β}
    (new : ∀ v, Cp R (lazyT ν₁ (k₁ v) (update T z (some v))) (lazyT ν₂ (k₂ v) U)) :
    Cp R (lazyT ν₁ (.ask z k₁) T) (lazyT ν₂ (.draw (ν₁ z) k₂) U) := by
  rw [lazyT_ask_none _ h, lazyT_draw]; exact cp_same _ new
/-- A read on the left alone. -/
theorem cp_skip {z : Z₁} {k₁ : V₁ z → Prog Z₁ V₁ α} {q : PMF (β × Tab V₂)}
    (new : ∀ v w, Cp R (lazyT ν₁ (k₁ v) (update T z w)) q) : Cp R (lazyT ν₁ (.ask z k₁) T) q := by
  cases h : T z with
  | some v => rw [lazyT_ask_some _ h]; simpa only [update_eq_self] using new v (T z)
  | none => rw [lazyT_ask_none _ h]; exact cp_left _ fun v => new v _
end Reads

/-! ## The two games -/
/-- The cells on the left: the layer's private ones and the box's. -/
abbrev ZL := Cell2 ⊕ Keyed.Cell Dig (Fin K) (Option Bytes)
abbrev VL : ZL K → Type := Two Cell2.Ans (Keyed.Cell.Ans (N := Dig) (H := Fin K) Y2)
def νL : (z : ZL K) → PMF (VL K z) := laws Cell2.law (Keyed.Cell.law law2)
abbrev SL := Desk2 K × List (Fin K × Dig)
def leftGame : Game Unit Ask.Reply Bool :=
  Game.on (νL K) (pure ((), (⟨⟨[], [], []⟩, [], []⟩, [])))
    (Law.nest (host2 weak K) (under Cell2.Ans (tableHost (N := Dig) (H := Fin K) (X := Option Bytes) (Y := Y2))))
    fun a s => pure (a && @decide ((fun _ : SL K => True) s) (Classical.propDecidable _))
theorem chance_left (B : Caller Ask.Reply) :
    (tabled (N := Dig) (H := Fin K) law2).chance ((L2 weak K).run B) = (leftGame weak K).chance B := by
  unfold tabled Hop.box
  rw [comp_on]
  rfl
theorem law_on {I Q α Z σ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (x : Q) (s : σ × Tab V) :
    (Game.on ν f h l).law x s = (lazyT ν (h x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := by
  simp only [Game.law, Game.on, raise_lower]

/-! ## The left's moves, written on its cells -/
abbrev PL := Prog (ZL K) (VL K)
def mark {H N : Type} (l : List (H × N)) (h : H) (n : N) : List (H × N) := if h ∈ l.map (·.1) then l else l ++ [(h, n)]
def holder {H N : Type} (l : List (H × N)) (n : N) : Option (H × N) := l.find? fun p => p.2 = n
def showL : List ℕ → List (ℕ × Dig) → List (Fin K × Dig) → PL K (List (ℕ × Dig) × List (Fin K × Dig))
  | [], a, l => .ret (a, l)
  | ℓ :: ls, a, l => if hℓ : ℓ < K then .ask (.inr (.name ⟨ℓ, hℓ⟩)) fun n => showL ls (a ++ [(ℓ, n)]) (mark l ⟨ℓ, hℓ⟩ n)
      else showL ls a l
def hostL : (x : Ask) → SL K → PL K (x.Reply × SL K)
  | .ask (false, z), s => let c := split (place weak false) z
    if Long (place weak false) z then match holder s.1.names c.1 with
      | some e => match s.1.desk.runAt e.1.val c.2 with
        | some (ℓ, body) => .ret (patch body (nameOf s.1.hedges ℓ), s)
        | none => .ask (.inl (.own1 e.1.val c.2)) fun y => .ret (y, s)
      | none => .ask (.inl (.base1 c.1 c.2)) fun y => .ret (y, s)
    else .ask (.inl (.spot (false, z))) fun y => .ret (y, s)
  | .ask (true, z), s => let c := split 64 z
    if Long 64 z then match holder s.2 c.1 with
      | some p => .ask (.inr (.own p.1 (some c.2))) fun y => .ret (y, s)
      | none => .ask (.inr (.base c.1 (some c.2))) fun y => .ret (y, s)
    else .ask (.inl (.spot (true, z))) fun y => .ret (y, s)
  | .share h r, s => if hv : s.1.desk.Share weak K h r then .ask (.inl (.body h r)) fun body =>
      .ask (.inr (.own ⟨s.1.desk.shares.length, hv.1⟩ none)) fun _ => .draw (unif Dig) fun hedge => .ret (patch body hedge,
        { s.1 with desk := { s.1.desk with shares := s.1.desk.shares ++ [(h, r, body)] } }, s.2) else .ret (0, s)
  | .nonce ℓ r, s => if s.1.desk.Nonce ℓ r then (if hℓ : ℓ < K then .ask (.inr (.own ⟨ℓ, hℓ⟩ (some r))) fun D =>
      .ret (D, { s.1 with desk := { s.1.desk with nonces := (ℓ, r, D) :: s.1.desk.nonces } }, s.2) else
      .ret (0, { s.1 with desk := { s.1.desk with nonces := (ℓ, r, 0) :: s.1.desk.nonces } }, s.2)) else .ret (0, s)
  | .show h, s => if hh : h < K then .ask (.inl (.name1 h)) fun n =>
      (showL K ((List.range s.1.desk.shares.length).filter (s.1.desk.Under h ·)) s.1.hedges s.2).bind fun u =>
      .ret ((n, fun ℓ => if s.1.desk.Under h ℓ then nameOf u.1 ℓ else 0),
        ⟨{ s.1.desk with shown := h :: s.1.desk.shown }, mark s.1.names ⟨h, hh⟩ n, u.1⟩, u.2) else .ret (0, s)
theorem serve_showAll (ls : List ℕ) (a : List (ℕ × Dig)) (l : List (Fin K × Dig)) : (showAll K ls a).serve
    (under Cell2.Ans (tableHost (N := Dig) (H := Fin K) (X := Option Bytes) (Y := Y2))) l = showL K ls a l := by
  induction ls generalizing a l with
  | nil => rfl
  | cons ℓ ls ih =>
    rw [showAll, showL]
    split
    · exact congrArg (Prog.ask _) (funext fun n => ih (a ++ [(ℓ, n)]) (mark l ⟨ℓ, ‹_›⟩ n))
    · exact ih ..
theorem nest_eq (x : Ask) (s : SL K) : Law.nest (host2 weak K)
    (under Cell2.Ans (tableHost (N := Dig) (H := Fin K) (X := Option Bytes) (Y := Y2))) x s = hostL weak K x s := by
  rcases x with ⟨_ | _, z⟩ | ⟨h, r⟩ | ⟨ℓ, r⟩ | h <;> simp only [Law.nest, host2, hostL]
  · split_ifs
    · rw [show s.1.names.find? (·.2 = (split (place weak false) z).1) = holder s.1.names (split (place weak false) z).1 by
        unfold holder; congr; funext; congr]
      rcases holder s.1.names _ with _ | e
      · rfl
      · dsimp only; rcases s.1.desk.runAt _ _ with _ | ⟨ℓ, body⟩ <;> rfl
    · rfl
  · split_ifs
    · show (_ <$> Prog.bind (second (tableHost (.ask _ _) s.2)) _) = _
      simp only [tableHost, holder]
      rcases s.2.find? _ with _ | p <;> rfl
    · rfl
  · split_ifs with hv hl
    · rfl
    · exact absurd hv.1 hl
    · rfl
  · split_ifs <;> rfl
  · by_cases hh : h < K
    · rw [dif_pos hh, dif_pos hh]
      refine congrArg (Prog.ask _) (funext fun n => ?_)
      have e : (if (⟨h, hh⟩ : Fin K) ∈ s.1.names.map (·.1) then s.1.names else s.1.names ++ [(⟨h, hh⟩, n)]) =
        mark s.1.names ⟨h, hh⟩ n := by unfold mark; congr
      rw [← e, ← serve_showAll]
      exact (congrArg (_ <$> ·) (serve_seq _ (showAll K _ s.1.hedges) _ s.2)).trans (map_bind ..)
    · rw [dif_neg hh, dif_neg hh]; rfl
end End
end Refine.Nilas.Seeded

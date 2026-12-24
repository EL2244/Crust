import Seed.Proof.EpochPost
/-! # The move: the target's draws trade places with a planted key -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Epoch.Frame
open Classical Finset Common Seed.Keys Seed.Phase
open scoped ENNReal
variable {S U V P Pr K G Col Y R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Kinds} {k k' f : ℕ}
  {p : Setup Zp S U V P} {w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C} [Fintype Pr] [Fintype R]
  [Fintype Col'] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype K'] [Fintype G'] [Nonempty G'] [Fintype I] [Fintype C] [Fintype Lb]
  {N B B' : ℕ} {ε η η' : ℝ}

theorem avg_plant {T₁ T₂ T₃ B₁ B₂ B₃ : Type} [Fintype T₁] [Fintype T₂] [Fintype T₃] [Fintype B₁] [Fintype B₂] [Fintype
    B₃]
    [Nonempty T₃] [Nonempty B₁] [Nonempty B₂] [Nonempty B₃] (φ : T₁ × B₁ → T₁ × B₁) (hφ : φ.Involutive)
    (ψ : T₂ × B₂ → T₂ × B₂) (hψ : ψ.Involutive) (get : T₃ → B₃) (put : T₃ → B₃ → T₃) (h1 : ∀ t c, get (put t c) = c)
    (h2 : ∀ t c, put (put t c) (get t) = t) (κ : B₁ → B₃ ≃ B₃) {FL : T₁ × T₂ × T₃ → ℝ≥0∞}
    {FR : T₁ × T₂ × B₁ × B₂ × B₃ → ℝ≥0∞}
    (h : ∀ a b c a' b' c', FL ((φ (a, a')).1, (ψ (b, b')).1, put c (κ a' c')) = FR (a, b, a', b', c')) :
    avg _ FL = avg _ FR := by
  simp only [avg_prod]
  rw [avg_invol φ hφ]
  refine avg_congr fun a => ?_
  refine .trans ?_ (avg_comm _)
  refine avg_congr fun a' => ?_
  rw [avg_invol ψ hψ]
  refine avg_congr fun b => avg_congr fun b' => ?_
  rw [← avg_put get put h1 h2, ← avg_const (T := T₃) (avg B₃ _)]
  refine avg_congr fun c => ?_
  rw [← avg_equiv (κ a')]
  exact avg_congr fun c' => h a b c a' b' c'

def putTail (r : w.seed.τ.Run) (v : V) (ft : w.FreshTails) (c : Fin 205 → Zp) : w.FreshTails :=
  Function.update ft r (Function.update (ft r) v fun i => if h : i.val < 205 then c ⟨i, h⟩ else ft r v i)
theorem get_put {r v} (h : 205 ≤ p.t v) (ft : w.FreshTails) (c) : Setup.tail205 p (putTail r v ft c r v) = c := by
  funext i
  simp [putTail, Setup.tail205, lt_of_lt_of_le i.2 h]
theorem put_put {r v} (ft : w.FreshTails) (c) : putTail r v (putTail r v ft c) (Setup.tail205 p (ft r v)) = ft := by
  simp only [putTail, Function.update_idem, Function.update_self, Function.update_eq_self_iff]
  refine funext fun i => ?_
  split_ifs <;> simp [Setup.tail205]
/-- The signs of the view u trade places with the bits. -/
def swapOne (a : KeyV R → Zp) (u : R) (y : (KeyV R → Bool) × (Fin 8192 → Bool)) : (KeyV R → Bool) × (Fin 8192 → Bool) :=
  (flipTo a y.1 (Function.update (signed a y.1) u (resign (signed a y.1 u, y.2)).1), (resign (signed a y.1 u, y.2)).2)
attribute [local irreducible] resign
theorem signed_one (a : KeyV R → Zp) (u y) :
    signed a (swapOne a u y).1 = Function.update (signed a y.1) u (resign (signed a y.1 u, y.2)).1 := funext fun u' =>
  signed_flipTo (by
    by_cases h : u' = u
    · rw [h, Function.update_self]; exact (resign_sq (signed a y.1 u, y.2)).trans (signed_sq a _ u)
    · rw [Function.update_of_ne h]; exact signed_sq a _ u')
theorem swapOne_invol (a : KeyV R → Zp) (u) : (swapOne a u).Involutive := fun y => by
  have e : resign (signed a (swapOne a u y).1 u, (swapOne a u y).2) = (signed a y.1 u, y.2) := by
    rw [signed_one, Function.update_self]; exact resign_resign (signed a y.1 u, y.2)
  rw [swapOne, e, signed_one, Function.update_idem, Function.update_eq_self]
  exact Prod.ext (flipTo_back a y.1 _) rfl
def swapDigits (u : R) (y : (KeyV R → Zp) × (Fin 44 → Zp)) : (KeyV R → Zp) × (Fin 44 → Zp) :=
  (fun v => if v.1 = u then v.2.elim (fun _ => y.1 v) y.2 else y.1 v, fun l => y.1 (u, .inr l))
theorem swapDigits_invol (u : R) : (swapDigits u).Involutive := fun y => by
  refine Prod.ext (funext fun ⟨u', o⟩ => ?_) (funext fun l => by simp [swapDigits])
  by_cases h : u' = u
  · subst h; cases o <;> simp [swapDigits]
  · simp [swapDigits, h]

variable (hw : w.Ok N B B' ε η η') {θ θ' : Left R} {e : w.keys.Draws} {τ : w.keys.State} {m : Member Zp w.keys.τ}
include hw
theorem target_sign (fl fr a u) :
    (valsOf (Game.target (w := w.game θ) (Game.redraw e fl fr) a) u).1 = signed a fl u := funext fun x =>
  if_pos ⟨w.slots (u, x), by
    change w.keys.base.square _ = _
    rw [hw.maps.square, w.slots.injective.extend_apply]⟩
theorem target_digit (fl fr a u l) : Game.target (w := w.game θ) (Game.redraw e fl fr) a (u, .inr l) = fr (u, .inr l) :=
  if_neg fun ⟨s, h⟩ => by
    change w.keys.base.square _ = _ at h
    rw [hw.maps.square] at h
    by_cases c : ∃ q, w.slots q = s
    · obtain ⟨q, rfl⟩ := c
      rw [w.slots.injective.extend_apply] at h
      cases h
    · rw [Function.extend_apply' _ _ _ c] at h
      cases h
/-- On true squares, the list that the swapped target gives is the planted one. -/
theorem planted_list (a : KeyV R → Zp) (u : R) (fl fr b ω o) (T T' : R × Fin 205 → Zp) (hT : ∀ q, q.1 ≠ u → T q = T' q)
    (hu : Setup.HasKey ((valsOf a u).1 * (valsOf a u).1) → ∀ g, T (u, g) = pack (cbd b 0) g - o g) :
    let t := Game.target (w := w.game θ) (Game.redraw e (swapOne a u (fl, b)).1 (swapDigits u (fr, ω)).1) a
    let t' := Game.target (w := w.game θ') (Game.redraw e fl fr) a
    let y := (w.game θ).squaresOf a; let ω' (l : R × Fin 44) := if l.1 = u then ω l.2 else t' (l.1, .inr l.2)
    (fun l => t (w.keys.base.digit l)) = ω' ∧ (valsOf t u).2 = ω ∧
    secret (valsOf t u).1 = ((secret (valsOf t' u).1).map fun _ => cbd b) ∧
    w.keys.base.lin y ω' (t, T) =
      w.keys.base.lin y ω' (aimAt w.slots y (t', T') u ((w.kem.keyOf (rho ω) (cbd b)).1.2, o)) := by
  intro t t' y ω'
  have d1 : (fun l => t (w.keys.base.digit l)) = ω' := funext fun l => by
    rw [hw.maps.digit]
    simp only [t, t', ω', target_digit hw, swapDigits, Sum.elim_inr]
  have d2 : (valsOf t u).2 = ω := funext fun l => by simp [valsOf, t, target_digit hw, swapDigits]
  have d3 : secret (valsOf t u).1 = (secret (valsOf t' u).1).map fun _ => cbd b := by
    rw [target_sign hw, target_sign hw, signed_one, Function.update_self, secret_resign]
  have sq : ∀ u', (valsOf t u').1 * (valsOf t u').1 = (valsOf a u').1 * (valsOf a u').1 := fun u' => by
    rw [target_sign hw, signed_sq]
  have ey : (w.game θ).squaresOf t = y := funext fun s => by
    by_cases c : ∃ q, w.slots q = s
    · obtain ⟨⟨u', x⟩, rfl⟩ := c
      exact (congrFun (Keyish.squares (w := w.game θ) hw.maps t u') x).trans
        ((congrFun (sq u') x).trans (congrFun (Keyish.squares (w := w.game θ) hw.maps a u') x).symm)
    · simp only [y, Game.squaresOf, hw.maps.square, Function.extend_apply' _ _ _ c, Option.map_none]
  refine ⟨d1, d2, d3, hw.maps.only _ _ _ _ ?_⟩
  rw [aims]
  funext u'
  by_cases h : u' = u
  · subst h
    rw [Function.update_self]
    split_ifs with c
    · have hk : Setup.HasKey ((valsOf a u').1 * (valsOf a u').1) := Keyish.squares (w := w.game θ) hw.maps a u' ▸ c.1
      have : secret (valsOf t u').1 = some (cbd b) := by
        rw [d3, secret_pos (a := (valsOf t' u').1) (by rw [target_sign hw, signed_sq]; exact hk)]; rfl
      have g := (Keyish.gives (w := w.game θ) hw.maps t T u').2 _ this
      rw [ey, show (fun l => t ((w.game θ).base.digit l)) = ω' from d1, d2] at g
      exact g.trans (Prod.ext rfl (funext fun g => by dsimp only; rw [hu hk, sub_sub_cancel]))
    · exact if_neg c
  · rw [Function.update_of_ne h]
    exact keyEntries_congr _ _ _ _ (by rw [target_sign hw, target_sign hw, signed_one, Function.update_of_ne h])
      fun g => hT (u', g) h
end Seed.Epoch.Frame

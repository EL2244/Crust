import Ml87.Glaze.MoulinUnaided.Statement.EngineOuter
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Real
-- A copy of `MoulinUnaided.Proof.EngineWire.Outer`, cut to what is used here, with no constant changed.
/-! # Splitting a random oracle into two halves -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open scoped ENNReal

section
variable {O H X X' Y Y' Q σ α β : Type} {RO : O → Type} {R : Q → Type} [Fintype Y] [Nonempty Y] [Fintype Y'] [Nonempty Y'] (E : Env O RO)
abbrev rand (X Y : Type) [Fintype Y] [Nonempty Y] := under E.answer (keeps (V := RO) fun _ : X => unif Y)
def lift (X' Y' : Type) : (x : O ⊕ H × X) → Prog (O ⊕ H × (X ⊕ X')) (Two RO fun _ => Y × Y') (Two RO (fun _ => Y) x)
  | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1, .inl y.2)) fun r => .ret r.1
def Halves (T : H × (X ⊕ X') → Option (Y × Y')) (T₁ : H × X → Option Y) (T₂ : H × X' → Option Y') : Prop :=
  (∀ h x, (T (h, .inl x)).map (·.1) = T₁ (h, x)) ∧ ∀ h x, (T (h, .inr x)).map (·.2) = T₂ (h, x)
variable {T : H × (X ⊕ X') → Option (Y × Y')} {T₁ : H × X → Option Y} {T₂ : H × X' → Option Y'}
theorem upd {A B : Type} (T : A → B) (x z : A) (v : B) :
    @update _ _ (fun a b => propDecidable (a = b)) T x v z = if z = x then v else T z := by
  split_ifs with c
  exacts [c ▸ @update_self _ _ (_) _ _ _, update_other T c v]
theorem half_left (h : Halves T T₁ T₂) (y : H × X) (e) : Coupled (fun r r' => r.1.1 = r'.1 ∧ Halves r.2.1 r'.2.1 T₂ ∧ r.2.2 = r'.2.2) 1 0
    (rand E _ (Y × Y') (.inr (y.1, .inl y.2)) (T, e)) (rand E _ Y (.inr y) (T₁, e)) := by
  have k := h.1 y.1 y.2
  cases hT : T (y.1, .inl y.2) with
  | some v => rw [rand, rand, under_keeps_some E hT, under_keeps_some E (x := y) (v := v.1) (by rw [← k, hT]; rfl)]; exact .pure ⟨rfl, h, rfl⟩
  | none =>
    rw [rand, rand, under_keeps_none E hT, under_keeps_none E (x := y) (by rw [← k, hT]; rfl)]
    intro F F' _ hF
    rw [mean_map, mean_map, one_mul, add_zero, mean_unif_prod]
    refine mean_mono _ fun a _ => mean_le _ fun b _ => hF _ _ ⟨rfl, ⟨fun g x => ?_, fun g x => ?_⟩, rfl⟩ <;> simp only [upd]
    · by_cases c : (g, x) = y
      · subst c; simp
      · rw [if_neg c, if_neg (by rintro ⟨⟩; exact c rfl)]; exact h.1 g x
    · rw [if_neg (by simp)]; exact h.2 g x
theorem half_right (h : Halves T T₁ T₂) (y : H × X') (e) : Coupled (fun r r' => r.1.2 = r'.1 ∧ Halves r.2.1 T₁ r'.2 ∧ r.2.2 = e) 1 0
    (rand E _ (Y × Y') (.inr (y.1, .inr y.2)) (T, e)) (value (unif Y') T₂ y) := by
  have k := h.2 y.1 y.2
  cases hT : T (y.1, .inr y.2) with
  | some v => rw [rand, under_keeps_some E hT, value_some_r (y := v.2) _ (by rw [← k, hT]; rfl)]; exact .pure ⟨rfl, h, rfl⟩
  | none =>
    rw [rand, under_keeps_none E hT, value_none_r _ (by rw [← k, hT]; rfl)]
    intro F F' _ hF
    rw [mean_map, mean_map, one_mul, add_zero, mean_unif_prod, mean_comm]
    refine mean_mono _ fun a _ => mean_le _ fun b _ => hF _ _ ⟨rfl, ⟨fun g x => ?_, fun g x => ?_⟩, rfl⟩ <;> simp only [upd]
    · rw [if_neg (by simp)]; exact h.1 g x
    · by_cases c : (g, x) = y
      · subst c; simp
      · rw [if_neg c, if_neg (by rintro ⟨⟩; exact c rfl)]; exact h.2 g x
theorem lift_le (h : Halves T T₁ T₂) (q : Prog (O ⊕ H × X) (Two RO fun _ => Y) β) (e) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Halves r.2.1 r'.2.1 T₂ ∧ r.2.2 = r'.2.2) 1 0
      (lawWith (rand E _ (Y × Y')) (q.via (lift X' Y')) (T, e)) (lawWith (rand E _ Y) q (T₁, e)) := by
  rw [lawWith_via]
  have := Coupled.run (h := fun x t => lawWith (rand E _ (Y × Y')) (lift X' Y' x) t) (h' := rand E _ Y) (c := fun _ => 0) (κ := 1) (δ := 0)
    (Inv := fun _ u u' => Halves u.1 u'.1 T₂ ∧ u.2 = u'.2) le_rfl (fun x s t _ _ hi => ?_) (spent_zero q) (s := (T, e)) (t := (T₁, e)) ⟨h, rfl⟩
  · simpa using this
  obtain ⟨T, e⟩ := s; obtain ⟨T₁, _⟩ := t; obtain ⟨h, rfl⟩ := hi
  simp only [pow_zero, mul_zero]
  rcases x with y | y
  · rw [show lawWith _ (lift X' Y' (.inl y)) _ = _ from lawWith_call _ (Sum.inl y) _, rand, rand, under_keeps_inl, under_keeps_inl]
    exact coupled_map (.refl _) fun r _ e => e ▸ ⟨rfl, h, rfl⟩
  · rw [show lift X' Y' (.inr y) = (·.1) <$> call (Sum.inr (y.1, .inl y.2)) from rfl, lawWith_map, lawWith_call,
      ← PMF.map_id (rand E _ Y ..)]
    exact coupled_map (half_left E h y e) fun _ _ => id
variable (net : (x : Q) → σ → Prog (O ⊕ H × X) (Two RO fun _ => Y) (R x × σ))
def wide : (x : Q ⊕ H × X') → σ → Prog (O ⊕ H × (X ⊕ X')) (Two RO fun _ => Y × Y') (Two R (fun _ => Y') x × σ)
  | .inl x, z => (net x z).via (lift X' Y')
  | .inr y, z => .ask (.inr (y.1, .inr y.2)) fun r => .ret (r.2, z)
theorem wide_le (p : Prog (Q ⊕ H × X') (Two R fun _ => Y') α) (last : α × σ → Prog (O ⊕ H × X) (Two RO fun _ => Y) Prop) (s : σ)
    (h : Halves T T₁ fun _ : H × X' => (none : Option Y')) (e) :
    mean (lawWith (rand E _ (Y × Y')) (p.serve (wide net) s >>= fun r => (last r).via (lift X' Y')) (T, e)) (fun r => ind r.1) ≤
      mean (lawWith (rand E _ Y) ((aside (fun _ => unif Y') p).serve net s >>= last) (T₁, e)) fun r => ind r.1 := by
  rw [mean_lawWith_seq, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_serve, aside, mean_lawWith_map, mean_lawWith_serve]
  have := Coupled.run (h := under (rand E _ (Y × Y')) (wide net)) (h' := under (under (rand E _ Y) net) (keeps fun _ => unif Y'))
    (c := fun _ => 0) (κ := 1) (δ := 0) (Inv := fun _ u u' => u.1 = u'.2.1 ∧ Halves u.2.1 u'.2.2.1 u'.1 ∧ u.2.2 = u'.2.2.2) le_rfl
    (fun x s t _ _ hi => ?_) (spent_zero p) (s := (s, T, e)) (t := (fun _ => none, s, T₁, e)) ⟨rfl, h, rfl⟩
  · refine (this _ (fun r => mean (lawWith (rand E _ Y) (last (r.1, r.2.2.1)) r.2.2.2) fun r => ind r.1)
      (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by simp)
    rintro ⟨a, z, T, e⟩ ⟨_, T₂, _, T₁, _⟩ ⟨rfl, _, rfl, h, rfl⟩
    simpa using (lift_le E h (last (a, z)) e).mean_fst_le (fun _ _ r => r.1) ind_le_one
  obtain ⟨z, T, e⟩ := s; obtain ⟨T₂, _, T₁, _⟩ := t; obtain ⟨rfl, h, rfl⟩ := hi
  simp only [pow_zero, mul_zero]
  rcases x with x | y
  · simp only [under, wide, keeps, lawWith_map, lawWith_call, PMF.map_comp]
    exact coupled_map (lift_le E h (net x z) e) fun r r' c => ⟨congrArg Prod.fst c.1, congrArg Prod.snd c.1, c.2⟩
  · have l : under (rand E _ (Y × Y')) (wide net) (.inr y) (z, T, e) =
        (rand E _ (Y × Y') (.inr (y.1, .inr y.2)) (T, e)).map fun r => (r.1.2, z, r.2) := by
      rw [under, show wide net (.inr y) z = (fun r => (r.2, z)) <$> call (Sum.inr (y.1, .inr y.2)) from rfl, lawWith_map, lawWith_call,
        PMF.map_comp]; rfl
    have r : under (under (rand E _ Y) net) (keeps fun _ => unif Y') (.inr y) (T₂, z, T₁, e) =
        (value (unif Y') T₂ y).map fun r => (r.1, r.2, z, T₁, e) := by
      cases k : T₂ y with
      | some v => rw [value_some_r _ k, PMF.pure_map]; exact under_keeps_some ⟨_, .pure (z, T₁, e), _⟩ k _
      | none => rw [value_none_r _ k, PMF.map_comp]; exact under_keeps_none ⟨_, .pure (z, T₁, e), _⟩ k _
    rw [l, r]
    exact coupled_map (half_right E h y e) fun r r' c => ⟨c.1, rfl, c.2⟩
end

variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ)
end MoulinUnaided.EngineWire

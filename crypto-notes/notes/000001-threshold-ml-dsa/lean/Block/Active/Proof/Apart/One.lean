import Block.Active.Proof.Apart.Plan
import Block.Active.Proof.Wire.IdealLink
/-! # From the game with cut sides to the first game of the plan -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Apart
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Function
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)

section
variable {Q Q₁ Q₂ Q₃ σ₁ σ₂ σ₃ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type}
theorem flat_three (g : (x : Q) → σ₁ → Prog Q₁ R₁ (R x × σ₁)) (h : (x : Q₁) → σ₂ → Prog Q₂ R₂ (R₁ x × σ₂))
    (m : (x : Q₂) → σ₃ → Prog Q₃ R₃ (R₂ x × σ₃)) (p : Prog Q R β) (a b c) : ((p.serve g a).serve h b).serve m c =
      (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$> p.serve (fun x (v : σ₁ × σ₂ × σ₃) =>
        (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((g x v.1).serve h v.2.1).serve m v.2.2) (a, b, c) := by
  induction p using Prog.induction_do generalizing a b c with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, bind_map_left, _root_.map_bind, ih]
theorem left_serve {h : (x : Q₁) → σ₁ → Prog Q₂ R₂ (R₁ x × σ₁)} {g : (x : Q) → Prog Q₁ R₁ (R x)} {g' : (x : Q) → Prog Q₂ R₂ (R x)}
    (e : ∀ x t, (g x).serve h t = (·, t) <$> g' x) (p : Prog Q R β) (t) : (p.via g).serve h t = (·, t) <$> p.via g' := by
  rw [serve_via, ← serve_still]; exact congrArg (p.serve · t) (funext₂ e)
theorem serve_constants (h : (x : Q) → σ₁ → Prog Q₁ R₁ (R x × σ₁)) (t) : (constants (G := G)).serve h t = (·, t) <$> constants := by
  have (p : M (Crs G)) : (draws p : Prog Q R _).serve h t = (·, t) <$> draws p := by
    induction p with
    | ret a => rfl
    | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
    | ask x k ih => cases x; exacts [ih _, congrArg (Prog.draw _) (funext ih), congrArg (Prog.draw _) (funext ih)]
  rw [constants, constants, serve_seq, this, bind_map_left, _root_.map_bind]; rfl
theorem ask_serve (h : (x : Q) → σ₁ → Prog Q₁ R₁ (R x × σ₁)) (x) (f : R x → β) (t) :
    (Prog.ask x fun r => .ret (f r)).serve h t = (fun r => (f r.1, r.2)) <$> h x t := rfl
theorem link_ask {P : α → β → Prop} (x : Q) {f : R x → Prog Q R α} {f' : R x → Prog Q R β} (h : ∀ r, Link P (f r) (f' r)) :
    Link P (.ask x f) (.ask x f') := Link.right (call x) h
theorem link_same {γ : Type} {P : α → β → Prop} (p : Prog Q R γ) {f : γ → α} {f' : γ → β} (h : ∀ r, P (f r) (f' r)) :
    Link P (f <$> p) (f' <$> p) := .map ((Link.refl p).mono fun _ _ e => e ▸ h _)
theorem link_below {p p' : Prog Q R Prop} (h : Link (fun a b => a → b) p p') : p.Below p' := fun σ g t => by
  simpa using h σ g t (fun r => ind r.1) (fun r => ind r.1) (fun _ => ind_le_one _) fun _ _ r => ind_mono r.1
end

/-- The second record of sides has the same cuts and fewer reads. -/
def Fewer (c : Cut G) (T T' : Sides G) : Prop := T.cut = c ∧ T'.cut = c ∧ T'.read ≤ T.read ∧ (T'.late → T.late)
theorem Fewer.mark {c : Cut G} {T T' : Sides G} (h : Fewer c T T') (i k) : Fewer c (T.mark i k) (T'.mark i k) :=
  ⟨h.1, h.2.1, fun j y => Or.imp_left (h.2.2.1 j y), h.2.2.2⟩
theorem Fewer.left {c : Cut G} {T T' : Sides G} (h : Fewer c T T') (i k) : Fewer c (T.mark i k) T' :=
  ⟨h.1, h.2.1, fun j y r => .inl (h.2.2.1 j y r), h.2.2.2⟩
theorem Fewer.more {c : Cut G} {T T' : Sides G} (h : Fewer c T T') (p) : Fewer (c ⊔ p) (T.more p) (T'.more p) :=
  ⟨congrArg (· ⊔ p) h.1, congrArg (· ⊔ p) h.2.1, h.2.2.1, Or.imp h.2.2.2 fun ⟨i, k, a, b⟩ => ⟨i, k, a, h.2.2.1 i k b⟩⟩
theorem primitives_keyed (x : Prim Γ) (hx : ∀ y, x ≠ .toss y) (k t) : primitives x (k, t) = (fun r => (r.1, r.2, t)) <$> keyed x k := by
  cases x with
  | toss y => exact absurd rfl (hx y)
  | key => rfl
  | _ => simp only [keyed, primitives, Functor.map_map]
theorem bottom_prim (x : Prim Γ) (hx : ∀ y, x ≠ .toss y) (z : Base K Γ) :
    bottom ρ s K (.inl (.inr x)) z = .ask (.inr x) fun r => .ret (r, z) := by cases x <;> first | rfl | exact absurd rfl (hx _)
theorem ground_prim (x : Prim Γ) (hx : ∀ y, x ≠ .toss y) (z : Held Γ) : Named.ground (F := F) ρ s (.inl (.inr x)) z = (fun r => (r.1, z.1, r.2, z.2.2)) <$>
    (primitives x z.2.1).via fun y => .ask (.inr (x.reader, .inl y.2)) fun r => .ret r.1 := by
  cases x <;> first | rfl | exact absurd rfl (hx _)
theorem mark_inl (p : Prog K.Z K.V β) (T : Sides G) : (p.via fun y => .ask (.inl y) .ret : Named.Open K Γ (fun _ : Cut G => Unit) β).serve marking T =
    (·, T) <$> (p.via fun y => .ask (.inl y) .ret : One K Γ β) := left_serve (by exact fun _ _ => rfl) p T
theorem one_inl (p : Prog K.Z K.V β) (u) : (p.via fun y => .ask (.inl y) .ret : Prims K Γ β).serve (primOne K) u =
    (·, u) <$> (p.via fun y => .ask (.inl y) .ret : One K Γ β) := left_serve (by exact fun _ _ => rfl) p u
def Low (c : Cut G) (v : Held Γ × K.σ × Sides G) (u : Base K Γ × Named Γ × Sides G) : Prop :=
  u.1 = ((v.1.1, v.2.1), v.1.2.1.2, v.1.2.2) ∧ u.2.1 = v.1.2.1.1 ∧ Fewer c v.2.2 u.2.2
abbrev topOf := Named.atop (Γ := Γ) (RX := fun _ : Cut G => Unit) K
theorem link_bottom (c : Cut G) (x) (v : Held Γ × K.σ × Sides G) (u : Base K Γ × Named Γ × Sides G) (h : Low K c v u) :
    Link (fun r r' => r.1 = r'.1 ∧ Low K c r.2 r'.2)
      ((fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((Named.ground ρ s x v.1).serve (topOf K) v.2.1).serve marking v.2.2)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (bottom ρ s K x u.1).serve (primOne K) u.2) := by
  obtain ⟨⟨z, ⟨k, t⟩, n⟩, w, T⟩ := v; obtain ⟨b, k', T'⟩ := u
  obtain ⟨rfl, rfl, h⟩ : b = ((z, w), t, n) ∧ k' = k ∧ Fewer c T T' := h
  dsimp only
  rename' k' => k
  have prim (x : Prim Γ) (hx : ∀ y, x ≠ .toss y) : Link (fun r r' => r.1 = r'.1 ∧ Low K c r.2 r'.2)
      ((fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((((fun r => (r.1, z, r.2, n)) <$> (primitives x (k, t)).via fun y =>
        .ask (.inr (x.reader, .inl y.2)) fun r => .ret r.1 : Named.Lines F Γ (x.Ans × Held Γ)).serve (topOf K) w).serve marking T))
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (Prog.ask (.inr x) fun r => .ret (r, (((z, w), t, n) : Base K Γ)) : Prims K Γ _).serve (primOne K) (k, T')) := by
    rw [ask_serve, primitives_keyed x hx, via_map, serve_map, serve_map, serve_map, serve_map,
      left_serve (g' := fun y => .ask (.inr (.inr (x.reader, .inl y.2))) fun r => .ret r.1) (fun _ _ => rfl), serve_map, serve_via, primOne]
    simp only [Functor.map_map]
    refine .map ((Link.run (I := Fewer c) (fun y T T' f => ?_) _ h).mono fun r r' e => ⟨congrArg Prod.fst e.1, rfl, (congrArg Prod.snd e.1).symm, e.2⟩)
    obtain rfl := f.1
    rw [f.2.1]
    exact link_ask _ fun r => .pure ⟨rfl, f.mark x.reader (handle y.2)⟩
  rcases x with (x | x) | y
  · simp only [Named.ground, bottom, serve_map, Functor.map_map]
    rw [serve_via, show (fun x w => (Prog.ask (Sum.inl x) .ret : Named.Lines F Γ _).serve (topOf K) w) =
      fun x w => (K.around x w).via fun y => .ask (.inl y) .ret from funext₂ fun x w => serve_call .., ← via_serve, mark_inl, one_inl]
    simp only [Functor.map_map]
    exact link_same _ fun r => ⟨rfl, rfl, rfl, h⟩
  · by_cases hx : ∀ y, x ≠ .toss y
    · rw [bottom_prim ρ s K x hx, ground_prim ρ s x hx]
      exact prim x hx
    obtain ⟨x, rfl⟩ : ∃ y, x = .toss y := by simpa using hx
    simp only [Named.ground, bottom, serve_map, closed_serve, Functor.map_map]
    exact link_same _ fun r => ⟨rfl, rfl, rfl, h⟩
  · exact link_same (sample _) fun r => ⟨rfl, rfl, rfl, h⟩
def Mid (c : Cut G) (v : (Desk G × Held Γ) × K.σ × Sides G) (u : Floor K Γ × Named Γ × Sides G) : Prop :=
  u.1.1 = v.1.1 ∧ Low K c (v.1.2, v.2) (u.1.2, u.2)
theorem link_padding (c : Cut G) (p : Named.Padding F Γ β) (v : (Desk G × Held Γ) × K.σ × Sides G) (u) (h : Mid K c v u) :
    Link (fun r r' => r.1.1.1 = r'.1 ∧ Mid K c (r.1.1.2, r.1.2, r.2) r'.2)
      (((p.serve (Named.carried ρ L s) v.1).serve (topOf K) v.2.1).serve marking v.2.2)
      ((p.via fun | .inl y => .ask (.inl (.inl y)) .ret | .inr y => .ask (.inr (y.1.filter (c · y.2.handle), y.2)) .ret).serve (hostOne ρ L s K) u) := by
  rw [flat_three, serve_via, ← id_map (p.serve _ u)]
  refine .map (Link.run (I := Mid K c) (fun y v u h => ?_) p h)
  obtain ⟨⟨d, z⟩, w, T⟩ := v; obtain ⟨⟨_, b⟩, u⟩ := u; obtain ⟨rfl, h⟩ := h
  rcases y with y | ⟨i, y⟩
  · refine Link.same ?_ (.refl _) (.of_eq (serve_call ..))
    simp only [Named.carried, hostOne, core, serve_map, Functor.map_map]
    rw [flat_three, serve_serve_pair]
    simp only [Functor.map_map]
    exact .map ((Link.run (link_bottom ρ s K c) _ h).mono fun r r' e => ⟨congrArg Prod.fst e.1, (congrArg Prod.snd e.1).symm, e.2⟩)
  · obtain ⟨h1, h2, f⟩ := h
    obtain rfl := f.1
    exact link_ask _ fun r => .pure ⟨rfl, rfl, h1, h2, f.left ..⟩
attribute [local irreducible] constants in
theorem toOne : ToOne := fun G α F Γ Φ ρ L K A => link_below <| by
  rw [game, Named.game, gameOne, play, serve_seq, serve_constants, bind_map_left, _root_.map_bind]
  refine .right _ fun s => ?_
  erw [serve_seq, mark_inl, bind_map_left, _root_.map_bind]
  refine .right _ fun y => ?_
  erw [serve_seq, _root_.map_bind, serve_serve_pair, serve_map, serve_serve_pair, bind_map_left, bind_map_left, bind_map_left]
  refine (Link.run (I := fun (v : (Whole Γ × K.σ) × Sides G) (u : (Book Γ × Cut G) × Floor K Γ × Named Γ × Sides G) =>
    u.1.1 = v.1.1.1 ∧ Mid K u.1.2 (v.1.1.2, v.1.2, v.2) u.2) (fun x v u h => ?_) (A (y.1, s))
    (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, id⟩)).bind ?_
  · obtain ⟨⟨⟨b, z⟩, w⟩, T⟩ := v; obtain ⟨⟨_, c⟩, u⟩ := u; obtain ⟨rfl, h⟩ := h
    rcases x with x | p
    · simp only [Named.host, Named.lines, padded, serve_map, Functor.map_map]
      exact .map ((link_padding ρ L s K c _ (z, w, T) u h).mono fun r r' e => ⟨congrArg Prod.fst e.1, (congrArg Prod.snd e.1).symm, e.2⟩)
    · exact .pure ⟨rfl, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.more p⟩
  · rintro ⟨a, ⟨w, k⟩, T⟩ ⟨_, b, ⟨d, _⟩, n, T'⟩ ⟨rfl, -, -, rfl, -, f⟩
    simp only [serve_map, mark_inl, Functor.map_map]
    exact link_same _ fun r => And.imp_right (mt f.2.2.2)
end MoulinBlock.EngineWire.Apart

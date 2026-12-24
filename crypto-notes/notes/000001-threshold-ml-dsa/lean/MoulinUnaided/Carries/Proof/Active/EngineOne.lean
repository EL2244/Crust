import MoulinUnaided.Carries.Proof.Active.EnginePlan
import MoulinUnaided.Proof.Active.EngineOne
/-! # From the game with cut sides to the first game of the plan -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart
open Common Common.Channels Moulin.Engine Classical Function
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)

theorem bottom_primC (x : Prim Γ) (hx : ∀ y, x ≠ .toss y) (z : Base K Γ) :
    bottomC ρ s K (.inl (.inr x)) z = .ask (.inr x) fun r => .ret (r, z) := by cases x <;> first | rfl | exact absurd rfl (hx _)
theorem ground_primC (x : Prim Γ) (hx : ∀ y, x ≠ .toss y) (z : Held Γ) : Named.groundC (F := F) ρ s (.inl (.inr x)) z = (fun r => (r.1, z.1, r.2, z.2.2)) <$>
    (primitives x z.2.1).via fun y => .ask (.inr (x.reader, .inl y.2)) fun r => .ret r.1 := by
  cases x <;> first | rfl | exact absurd rfl (hx _)
theorem link_bottomC (c : Cut G) (x) (v : Held Γ × K.σ × Sides G) (u : Base K Γ × Named Γ × Sides G) (h : Low K c v u) :
    Link (fun r r' => r.1 = r'.1 ∧ Low K c r.2 r'.2)
      ((fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((Named.groundC ρ s x v.1).serve (topOf K) v.2.1).serve marking v.2.2)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (bottomC ρ s K x u.1).serve (primOne K) u.2) := by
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
  · simp only [Named.groundC, bottomC, serve_map, Functor.map_map]
    rw [serve_via, show (fun x w => (Prog.ask (Sum.inl x) .ret : Named.Lines F Γ _).serve (topOf K) w) =
      fun x w => (K.around x w).via fun y => .ask (.inl y) .ret from funext₂ fun x w => serve_call .., ← via_serve, mark_inl, one_inl]
    simp only [Functor.map_map]
    exact link_same _ fun r => ⟨rfl, rfl, rfl, h⟩
  · by_cases hx : ∀ y, x ≠ .toss y
    · rw [bottom_primC ρ s K x hx, ground_primC ρ s x hx]
      exact prim x hx
    obtain ⟨x, rfl⟩ : ∃ y, x = .toss y := by simpa using hx
    simp only [Named.groundC, bottomC, serve_map, closed_serve, Functor.map_map]
    exact link_same _ fun r => ⟨rfl, rfl, rfl, h⟩
  · exact link_same (sample _) fun r => ⟨rfl, rfl, rfl, h⟩
theorem link_paddingC (c : Cut G) (p : Named.Padding F Γ β) (v : (Desk G × Held Γ) × K.σ × Sides G) (u) (h : Mid K c v u) :
    Link (fun r r' => r.1.1.1 = r'.1 ∧ Mid K c (r.1.1.2, r.1.2, r.2) r'.2)
      (((p.serve (Named.carriedC ρ L s) v.1).serve (topOf K) v.2.1).serve marking v.2.2)
      ((p.via fun | .inl y => .ask (.inl (.inl y)) .ret | .inr y => .ask (.inr (y.1.filter (c · y.2.handle), y.2)) .ret).serve (hostOneC ρ L s K) u) := by
  rw [flat_three, serve_via, ← id_map (p.serve _ u)]
  refine .map (Link.run (I := Mid K c) (fun y v u h => ?_) p h)
  obtain ⟨⟨d, z⟩, w, T⟩ := v; obtain ⟨⟨_, b⟩, u⟩ := u; obtain ⟨rfl, h⟩ := h
  rcases y with y | ⟨i, y⟩
  · refine Link.same ?_ (.refl _) (.of_eq (serve_call ..))
    simp only [Named.carriedC, hostOneC, coreC, serve_map, Functor.map_map]
    rw [flat_three, serve_serve_pair]
    simp only [Functor.map_map]
    exact .map ((Link.run (link_bottomC ρ s K c) _ h).mono fun r r' e => ⟨congrArg Prod.fst e.1, (congrArg Prod.snd e.1).symm, e.2⟩)
  · obtain ⟨h1, h2, f⟩ := h
    obtain rfl := f.1
    exact link_ask _ fun r => .pure ⟨rfl, rfl, h1, h2, f.left ..⟩
attribute [local irreducible] constants in
theorem toOneC : ToOneC := fun G α F Γ Φ ρ L K A => link_below <| by
  rw [gameC, Named.gameC, gameOneC, play, serve_seq, serve_constants, bind_map_left, _root_.map_bind]
  refine .right _ fun s => ?_
  erw [serve_seq, mark_inl, bind_map_left, _root_.map_bind]
  refine .right _ fun y => ?_
  erw [serve_seq, _root_.map_bind, serve_serve_pair, serve_map, serve_serve_pair, bind_map_left, bind_map_left, bind_map_left]
  refine (Link.run (I := fun (v : (Whole Γ × K.σ) × Sides G) (u : (Book Γ × Cut G) × Floor K Γ × Named Γ × Sides G) =>
    u.1.1 = v.1.1.1 ∧ Mid K u.1.2 (v.1.1.2, v.1.2, v.2) u.2) (fun x v u h => ?_) (A (y.1, s))
    (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, id⟩)).bind ?_
  · obtain ⟨⟨⟨b, z⟩, w⟩, T⟩ := v; obtain ⟨⟨_, c⟩, u⟩ := u; obtain ⟨rfl, h⟩ := h
    rcases x with x | p
    · simp only [Named.hostC, Named.linesC, padded, serve_map, Functor.map_map]
      exact .map ((link_paddingC ρ L s K c _ (z, w, T) u h).mono fun r r' e => ⟨congrArg Prod.fst e.1, (congrArg Prod.snd e.1).symm, e.2⟩)
    · exact .pure ⟨rfl, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.more p⟩
  · rintro ⟨a, ⟨w, k⟩, T⟩ ⟨_, b, ⟨d, _⟩, n, T'⟩ ⟨rfl, -, -, rfl, -, f⟩
    simp only [serve_map, mark_inl, Functor.map_map]
    exact link_same _ fun r => And.imp_right (mt f.2.2.2)
end MoulinUnaided.EngineWire.Apart

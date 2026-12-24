import Graupel.Keygen.Quantum.Proof.Early.MidCore
import MoulinUnaided.Proof.EngineWire.IdealEarly
/-! # The second game against the compiler over the network, and rows that are read early -/
noncomputable section
namespace MoulinUnaided.EngineWire.At
open Common Moulin.Engine Classical Finset Function
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} [X : Tossing Γ.plan] {ρ : Rules G} {L : Limits} (S : Crs (naming L G).N) (K : After F α)
/-- The compiler's host over the network and the later game. -/
def idl (ρ : Rules G) (x : Op F ⊕ Prim Γ) (t : IdlSt K Γ) : Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × IdlSt K Γ) :=
  (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((compiling L S x t.1).serve (net ρ ((naming L G).str S)) t.2.1).serve K.around t.2.2
variable {S K}
theorem link_op {x : Op F} {n w k} {z : Tables Γ} {p} (h : Link Joint p ((relay x n).serve (net ρ ((naming L G).str S)) w)) :
    Link (fun r r' => r.1 = r'.1 ∧ Paired S K r.2 r'.2) ((fun r => (r.1.1, (r.1.2, r.2), z, filled S)) <$> p.serve K.around k)
      (idl S K ρ (.inl x) ((n, z), w, k)) := by
  simp only [idl, compiling, serve_map, Functor.map_map]
  exact .map ((h.serve K.around k).mono fun _ _ r => ⟨r.1.1, r.1.2, r.2, rfl, rfl⟩)
theorem link_tables {x : Prim Γ} {n w' w k} {z : Tables Γ} (h : Alike n w' w)
    (e : ∀ {Q : Type} {R : Q → Type} (g : (y : Moulin.Engine.Move F) → World G → Prog Q R (y.Reply × World G)),
      ((simulated L S x z).serve g w).Same ((·, w) <$> sample (tables x z))) :
    Link (fun r r' => r.1 = r'.1 ∧ Paired S K r.2 r'.2) ((fun r => (r.1, (w', k), r.2, filled S)) <$> sample (tables x z))
      (idl S K ρ (.inr x) ((n, z), w, k)) := by
  simp only [idl, compiling, serve_map, Functor.map_map]
  refine Link.same ?_ (.refl _) (((e _).serve K.around k).map _)
  exact .right (sample _) fun _ => .pure ⟨rfl, h, rfl, rfl, rfl⟩
set_option maxRecDepth 4000 in
theorem link_late (hG : G.Ok) {n w' w k} {z : Tables Γ} (h : Alike n w' w) {s e i d c} (hv : z.toss.vowed ((s, e), i) = some (c, none)) :
    Link (fun r r' => r.1 = r'.1 ∧ Paired S K r.2 r'.2) (late ρ (base₀ S) L K s e i d c ((w', k), z, filled S))
      (idl S K ρ (.inr (.toss (.reveal (s, e) i d))) ((n, z), w, k)) := by
  simp only [idl, compiling, simulated, tossing, hv, late, serve_map, Functor.map_map, serve_seq, move, serve_call, net_look,
    pure_bind, serve_sample, bind_map_left, map_bind]
  refine ((link_coin h e d).serve K.around k).bind ?_
  rintro ⟨⟨y', u'⟩, k⟩ ⟨⟨y, u⟩, _⟩ ⟨⟨hy, hu⟩, rfl⟩
  refine .right _ fun v => .right _ fun m => ?_
  have look : (u'.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))) = u.runs.map shown := hu.look
  dsimp only at hy ⊢
  rw [look, hy]
  by_cases e2 : e = .two
  · rw [if_pos e2, plant_filled S hG, written_planted S hG]
    refine Link.same ?_ (Prog.Same.sample_pure _ _) (.refl _)
    exact .right (sample _) fun _ => .pure ⟨rfl, hu, rfl, rfl, rfl⟩
  · rw [if_neg e2, X.unseeded (s := (s, e)) (fun x => e2 x.1) i d c _ (planted L S _ _ _) m]
    refine Link.same ?_ (Prog.Same.sample_pure _ _) (.refl _)
    exact .right (sample _) fun _ => .pure ⟨rfl, hu, rfl, rfl, rfl⟩
set_option maxRecDepth 4000 in
theorem link_hyb (hG : G.Ok) (hρ : ρ.Ok) (x : Op F ⊕ Prim Γ) (a b) (h : Paired S K a b) :
    Link (fun r r' => r.1 = r'.1 ∧ Paired S K r.2 r'.2) (hyb ρ (base₀ S) L K x a) (idl S K ρ x b) := by
  obtain ⟨⟨w', k⟩, z, T⟩ := a
  obtain ⟨⟨n, _⟩, w, _⟩ := b
  obtain ⟨h, rfl, rfl, rfl⟩ := h
  rcases x with (x | _ | ⟨j, t, W⟩ | ⟨c, r, held, v, y⟩ | ⟨c, v⟩) | x
  · exact link_op (link_base h x)
  · exact link_op (link_look h)
  · show Link _ (sample (cited (base₀ S) L t (filled S)) >>= fun y => (fun r => (r.1.1, (r.1.2, r.2), z, y.2)) <$>
      (ofCoins (plain ρ (base₀ S) (.start j t y.1) w')).serve K.around k) _
    rw [cited_filled S hG]
    refine Link.same ?_ (Prog.Same.sample_pure _ _) (.refl _)
    have := link_start (F := F) (s := base₀ S) (St := (naming L G).str S) hρ h j t ((naming L G).str S t).W W rfl
    exact link_op this
  · exact link_op (link_step h c r held v y)
  · exact link_op (link_pass h c v)
  rcases x with ⟨e, i, j, d, x⟩ | ⟨e, j, i, d, x, t⟩ | ⟨s, i, j, m⟩ | ⟨s, i, m⟩ | x | ⟨m, i, j, y⟩
  · refine link_tables h fun g => ?_
    simp only [simulated, tables]
    split_ifs
    exacts [same_pure _ (·, w), same_map _ _ (·, w)]
  · exact link_tables h fun g => same_pure _ (·, w)
  · refine link_tables h fun g => ?_
    simp only [simulated, tables]
    split_ifs
    exacts [same_pure _ (·, w), same_map _ _ (·, w)]
  · exact link_tables h fun g => same_pure _ (·, w)
  swap
  · exact link_tables h fun g => same_pure _ (·, w)
  rcases x with x | ⟨s, j⟩ | ⟨⟨s, e⟩, i, d⟩ | ⟨s, d, r⟩
  case reveal =>
    show Link _ (match z.toss.vowed ((s, e), i) with
      | some (c, none) => late ρ (base₀ S) L K s e i d c ((w', k), z, filled S)
      | _ => (fun r => (r.1, (w', k), r.2, filled S)) <$> sample (tables (.toss (.reveal (s, e) i d)) z)) _
    split
    · exact link_late hG h ‹_›
    · rename_i no
      refine link_tables h fun g => ?_
      rw [simulated, tossing]
      split
      · exact (no _ ‹_›).elim
      · exact same_map _ _ (·, w)
  all_goals exact link_tables h fun g => same_map _ _ (·, w)
attribute [local irreducible] Early
variable {s : Crs G} {q : ℕ × ℕ × Prop}
set_option maxRecDepth 4000 in
theorem early_late (n e i d c w) (z : Tables Γ) : Early matrix q fun T => late ρ s L K n e i d c (w, z, T) := by
  unfold late
  dsimp only
  refine .pre _ fun d => .pre _ fun v => .pre _ fun u => Early.swap
    (f := fun u T => (fun r => (r.1, (d.1.2, d.2), { z with toss := r.2 }, T)) <$>
      sample (X.opening (n, e) i _ c (mix e d.1.1 v) u z.toss)) ?_ fun u => .none _ _ _ _
  split_ifs
  exacts [swaps_plant _ _ _, .pure _]
set_option maxRecDepth 4000 in
theorem early_hyb (x : Op F ⊕ Prim Γ) (w) (z : Tables Γ) : Early matrix q fun T => hyb ρ s L K x (w, z, T) := by
  have op (x : Op F) : Early matrix q fun T => (fun r => (r.1.1, (r.1.2, r.2), z, T)) <$> (ofCoins (plain ρ s x w.1)).serve K.around w.2 :=
    .none _ _ _ _
  have pr (x : Prim Γ) : Early (Q := K.Z) (R := K.V) matrix q fun T => (fun r => (r.1, w, r.2, T)) <$> sample (tables x z) :=
    .none _ _ _ _
  rcases x with (x | _ | ⟨j, t, W⟩ | ⟨c, r, held, v, y⟩ | ⟨c, v⟩) | x
  · exact op (.base x)
  · exact op .look
  · have e : (fun T => hyb ρ s L K (.inl (.start j t W)) (w, z, T)) = fun T => sample (cited s L t T) >>= fun y =>
        (fun r => (r.1.1, (r.1.2, r.2), z, y.2)) <$> (ofCoins (plain ρ s (.start j t y.1) w.1)).serve K.around w.2 := funext fun _ => rfl
    rw [e]
    have op' (W : Party G → Matrix) : Early matrix q fun T => (fun r : (Option (Said G) × World G) × K.σ => (r.1.1, (r.1.2, r.2), z, T)) <$>
        (ofCoins (plain ρ s (.start j t W) w.1)).serve K.around w.2 := .none _ _ _ _
    exact Early.swap (swaps_cited t) op'
  · exact op (.step c r held v y)
  · exact op (.pass c v)
  rcases x with _ | _ | _ | _ | (x | ⟨s, j⟩ | ⟨⟨n, e⟩, i, d⟩ | ⟨s, d, r⟩) | _
  case reveal =>
    show Early _ _ fun T => match z.toss.vowed ((n, e), i) with
      | some (c, none) => late ρ s L K n e i d c (w, z, T)
      | _ => (fun r => (r.1, w, r.2, T)) <$> sample (tables (.toss (.reveal (n, e) i d)) z)
    split
    exacts [early_late _ _ _ _ _ _ _, pr _]
  all_goals exact pr _
theorem early_serve (p : Code F Γ β) (w) (z : Tables Γ) : Early matrix q fun T => p.serve (hyb ρ s L K) (w, z, T) := by
  induction p generalizing w z with
  | ret a => exact .none (pure ()) (fun _ => a) (fun _ => w) fun _ => z
  | draw l f ih => exact .pre (sample l) fun b => ih b w z
  | ask x f ih => exact (early_hyb x w z).bind fun b w z => ih b w z
end MoulinUnaided.EngineWire.At

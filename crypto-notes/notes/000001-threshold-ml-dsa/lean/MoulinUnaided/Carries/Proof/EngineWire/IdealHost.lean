import MoulinUnaided.Carries.Proof.EngineWire.IdealMoves
import MoulinUnaided.Proof.EngineWire.IdealHost
/-! # The second game with all rows set, against the compiler over the network -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} {ρ : Rules G} {L : Limits} (S : Crs (naming L G).N) (K : After F α)

/-- The compiler's host over the network and the later game. -/
def idlC (ρ : Rules G) (x : Op F ⊕ Prim Γ) (t : IdlSt K Γ) : Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × IdlSt K Γ) :=
  (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((compiling L S x t.1).serve (netC ρ ((naming L G).str S)) t.2.1).serve K.around t.2.2
variable {S K}
theorem link_opC {x : Op F} {n w k} {z : Tables Γ} {p} (h : Link Joint p ((relay x n).serve (netC ρ ((naming L G).str S)) w)) :
    Link (fun r r' => r.1 = r'.1 ∧ Paired S K r.2 r'.2) ((fun r => (r.1.1, (r.1.2, r.2), z, filled S)) <$> p.serve K.around k)
      (idlC S K ρ (.inl x) ((n, z), w, k)) := by
  simp only [idlC, compiling, serve_map, Functor.map_map]
  exact .map ((h.serve K.around k).mono fun _ _ r => ⟨r.1.1, r.1.2, r.2, rfl, rfl⟩)
theorem link_tablesC {x : Prim Γ} {n w' w k} {z : Tables Γ} (h : Alike n w' w)
    (e : ∀ {Q : Type} {R : Q → Type} (g : (y : Moulin.Engine.Move F) → World G → Prog Q R (y.Reply × World G)),
      ((simulated L S x z).serve g w).Same ((·, w) <$> sample (tables x z))) :
    Link (fun r r' => r.1 = r'.1 ∧ Paired S K r.2 r'.2) ((fun r => (r.1, (w', k), r.2, filled S)) <$> sample (tables x z))
      (idlC S K ρ (.inr x) ((n, z), w, k)) := by
  simp only [idlC, compiling, serve_map, Functor.map_map]
  refine Link.same ?_ (.refl _) (((e _).serve K.around k).map _)
  exact .right (sample _) fun _ => .pure ⟨rfl, h, rfl, rfl, rfl⟩
set_option maxRecDepth 4000 in
theorem link_lateC (hG : G.Ok) {n w' w k} {z : Tables Γ} (h : Alike n w' w) {s e i d c} (hv : z.toss.vowed ((s, e), i) = some (c, none)) :
    Link (fun r r' => r.1 = r'.1 ∧ Paired S K r.2 r'.2) (lateC ρ (base₀ S) L K s e i d c ((w', k), z, filled S))
      (idlC S K ρ (.inr (.toss (.reveal (s, e) i d))) ((n, z), w, k)) := by
  simp only [idlC, compiling, simulated, tossing, hv, lateC, serve_map, Functor.map_map, serve_seq, move, serve_call, net_lookC,
    pure_bind, serve_sample, bind_map_left, map_bind]
  refine ((link_coinC h e d).serve K.around k).bind ?_
  rintro ⟨⟨y', u'⟩, k⟩ ⟨⟨y, u⟩, _⟩ ⟨⟨hy, hu⟩, rfl⟩
  refine .right _ fun v => .right _ fun m => ?_
  have look : (u'.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))) = u.runs.map shown := hu.look
  dsimp only at hy ⊢
  rw [look, hy]
  by_cases e2 : e = .two
  · rw [if_pos e2, plant_filled S hG, written_planted S hG]
    refine Link.same ?_ (Prog.Same.sample_pure _ _) (.refl _)
    exact .right (sample _) fun _ => .pure ⟨rfl, hu, rfl, rfl, rfl⟩
  · rw [if_neg e2, opening_unseeded (P := Γ.plan) (s := (s, e)) (fun x => e2 x.1) i d c _ (planted L S _ _ _) m]
    refine Link.same ?_ (Prog.Same.sample_pure _ _) (.refl _)
    exact .right (sample _) fun _ => .pure ⟨rfl, hu, rfl, rfl, rfl⟩
set_option maxRecDepth 4000 in
theorem link_hybC (hG : G.Ok) (hρ : ρ.Ok) (x : Op F ⊕ Prim Γ) (a b) (h : Paired S K a b) :
    Link (fun r r' => r.1 = r'.1 ∧ Paired S K r.2 r'.2) (hybC ρ (base₀ S) L K x a) (idlC S K ρ x b) := by
  obtain ⟨⟨w', k⟩, z, T⟩ := a
  obtain ⟨⟨n, _⟩, w, _⟩ := b
  obtain ⟨h, rfl, rfl, rfl⟩ := h
  rcases x with (x | _ | ⟨j, t, W⟩ | ⟨c, r, held, v, y⟩ | ⟨c, v⟩) | x
  · exact link_opC (link_baseC h x)
  · exact link_opC (link_lookC h)
  · show Link _ (sample (cited (base₀ S) L t (filled S)) >>= fun y => (fun r => (r.1.1, (r.1.2, r.2), z, y.2)) <$>
      (ofCoins (plainC ρ (base₀ S) (.start j t y.1) w')).serve K.around k) _
    rw [cited_filled S hG]
    refine Link.same ?_ (Prog.Same.sample_pure _ _) (.refl _)
    have := link_startC (F := F) (s := base₀ S) (St := (naming L G).str S) hρ h j t ((naming L G).str S t).W W rfl
    exact link_opC this
  · exact link_opC (link_stepC h c r held v y)
  · exact link_opC (link_passC h c v)
  rcases x with ⟨e, i, j, d, x⟩ | ⟨e, j, i, d, x, t⟩ | ⟨s, i, j, m⟩ | ⟨s, i, m⟩ | x | ⟨m, i, j, y⟩
  · refine link_tablesC h fun g => ?_
    simp only [simulated, tables]
    split_ifs
    exacts [same_pure _ (·, w), same_map _ _ (·, w)]
  · exact link_tablesC h fun g => same_pure _ (·, w)
  · refine link_tablesC h fun g => ?_
    simp only [simulated, tables]
    split_ifs
    exacts [same_pure _ (·, w), same_map _ _ (·, w)]
  · exact link_tablesC h fun g => same_pure _ (·, w)
  swap
  · exact link_tablesC h fun g => same_pure _ (·, w)
  rcases x with x | ⟨s, j⟩ | ⟨⟨s, e⟩, i, d⟩ | ⟨s, d, r⟩
  case reveal =>
    show Link _ (match z.toss.vowed ((s, e), i) with
      | some (c, none) => lateC ρ (base₀ S) L K s e i d c ((w', k), z, filled S)
      | _ => (fun r => (r.1, (w', k), r.2, filled S)) <$> sample (tables (.toss (.reveal (s, e) i d)) z)) _
    split
    · exact link_lateC hG h ‹_›
    · rename_i no
      refine link_tablesC h fun g => ?_
      rw [simulated, tossing]
      split
      · exact (no _ ‹_›).elim
      · exact same_map _ _ (·, w)
  all_goals exact link_tablesC h fun g => same_map _ _ (·, w)
end MoulinUnaided.EngineWire

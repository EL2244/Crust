import Glaze.Game.Quantum.Proof.Wire.Plan
/-! # From the second game to the network, over any ideal host for tosses -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Anew
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
open scoped ENNReal
section
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} [Tosser Γ.plan] {ρ : Rules G} {L : Limits} (S : Crs (naming L G).N) (K : After F α)
/-- The compiler's host over the network and the later game. -/
def idl (ρ : Rules G) (x : Op F ⊕ Prim Γ) (t : IdlSt K Γ) : Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × IdlSt K Γ) :=
  (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((compiling L S x t.1).serve (net ρ ((naming L G).str S)) t.2.1).serve K.around t.2.2
variable {S K}
theorem link_op {x : Op F} {n w k} {z : Tables Γ} {p} (h : Link Joint p ((relay x n).serve (net ρ ((naming L G).str S)) w)) :
    Link (fun r r' => r.1 = r'.1 ∧ Paired S K r.2 r'.2) ((fun r => (r.1.1, (r.1.2, r.2), z, filled S)) <$> p.serve K.around k)
      (idl S K ρ (.inl x) ((n, z), w, k)) := by
  simp only [idl, compiling, Common.serve_map, Functor.map_map]
  exact .map ((h.serve K.around k).mono fun _ _ r => ⟨r.1.1, r.1.2, r.2, rfl, rfl⟩)
theorem link_tables {x : Prim Γ} {n w' w k} {z : Tables Γ} (h : Alike n w' w)
    (e : ∀ {Q : Type} {R : Q → Type} (g : (y : Moulin.Engine.Move F) → World G → Prog Q R (y.Reply × World G)),
      ((simulated L S x z).serve g w).Same ((·, w) <$> sample (tables x z))) :
    Link (fun r r' => r.1 = r'.1 ∧ Paired S K r.2 r'.2) ((fun r => (r.1, (w', k), r.2, filled S)) <$> sample (tables x z))
      (idl S K ρ (.inr x) ((n, z), w, k)) := by
  simp only [idl, compiling, Common.serve_map, Functor.map_map]
  refine Link.same ?_ (.refl _) (((e _).serve K.around k).map _)
  exact .right (sample _) fun _ => .pure ⟨rfl, h, rfl, rfl, rfl⟩
set_option maxRecDepth 4000 in
theorem link_late (hG : G.Ok) {n w' w k} {z : Tables Γ} (h : Alike n w' w) {s e i d c} (hv : z.toss.vowed ((s, e), i) = some (c, none)) :
    Link (fun r r' => r.1 = r'.1 ∧ Paired S K r.2 r'.2) (late ρ (base₀ S) L K s e i d c ((w', k), z, filled S))
      (idl S K ρ (.inr (.toss (.reveal (s, e) i d))) ((n, z), w, k)) := by
  simp only [idl, compiling, simulated, tossing, hv, late, Common.serve_map, Functor.map_map, serve_seq, move, serve_call, net_look,
    pure_bind, serve_sample, bind_map_left, _root_.map_bind]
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
  · rw [if_neg e2, Tosser.unseeded (P := Γ.plan) (s := (s, e)) (fun x => e2 x.1) i d c _ (planted L S _ _ _) m]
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
end
section
attribute [local irreducible] Early
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} [Tosser Γ.plan] {ρ : Rules G} {L : Limits} {s : Crs G} {K : After F α} {q : ℕ × ℕ × Prop}
set_option maxRecDepth 4000 in
theorem early_late (n e i d c w) (z : Tables Γ) : Early matrix q fun T => late ρ s L K n e i d c (w, z, T) := by
  unfold late
  dsimp only
  refine .pre _ fun d => .pre _ fun v => .pre _ fun u => Early.swap
    (f := fun u T => (fun r => (r.1, (d.1.2, d.2), { z with toss := r.2 }, T)) <$>
      sample (Tosser.opening (P := Γ.plan) (n, e) i _ c (mix e d.1.1 v) u z.toss)) ?_ fun u => .none _ _ _ _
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
end
variable {G : Setup} {Γ : Suite G} [Tosser Γ.plan] {F : Face G} {α β : Type} (ρ : Rules G) (L : Limits) (K : After F α) (W : F.I × Crs G → Code F Γ α)
attribute [local irreducible] crs
theorem hybFrom_early (s T q) : (sample (value matrix T q) >>= fun y => hybFrom ρ L K W s y.2).Same (hybFrom ρ L K W s T) := by
  unfold hybFrom
  refine (Prog.Same.sample_comm (value matrix T q) K.init fun y i => _).trans (Prog.Same.right _ fun i => ?_)
  rw [← LawfulMonad.bind_assoc]
  refine ((early_serve _ _ _ T).left _).trans ?_
  rw [LawfulMonad.bind_assoc]
  refine Prog.Same.right _ fun r => ?_
  rw [bind_map_left]
  dsimp only
  exact Prog.Same.sample_const _ _
def idlFrom (S : Crs (naming L G).N) : Prog K.Z K.V Prop := K.init >>= fun y =>
  (W (y.1, base₀ S)).serve (idl S K ρ) ((fun _ => none, fresh Γ), ⟨[], [], [], []⟩, y.2) >>= fun r =>
    (· = true) <$> K.last r.1 r.2.2.2
theorem link_from (hG : G.Ok) (hρ : ρ.Ok) (S) : Link Eq (hybFrom ρ L K W (base₀ S) (filled S)) (idlFrom ρ L K W S) :=
  .right _ fun _ => (Link.run (link_hyb hG hρ) _ ⟨⟨rfl, fun _ _ _ _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩, rfl, rfl, rfl⟩).bind fun _ _ h => by
    rw [h.1, h.2.2.1]; exact .refl _
theorem play_shared : (Engine.Shared.game (naming L G) ρ K).play (compile L W) =
    (decide ·) <$> ((draws crs : Prog K.Z K.V _) >>= idlFrom ρ L K W) := by
  simp only [Game.play, Hop.play, Engine.Shared.game, Engine.Shared.under, (Hop.plays.1 _ _ _).1]
  refine (LawfulMonad.bind_assoc (m := Prog K.Z K.V) _ _ _).trans ?_
  rw [_root_.map_bind]
  refine congrArg _ (funext fun S => ?_)
  rw [idlFrom, LawfulMonad.bind_assoc, _root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  have e (p : Net F α) (w k) : p.serve (fun x (t : (Crs (naming L G).N × Mode F) × World G × K.σ) =>
      (fun r : (x.Reply × World G) × K.σ => (r.1.1, t.1, r.1.2, r.2)) <$>
        (ofCoins (Engine.Shared.answer ρ ((naming L G).str t.1.1) t.1.2 x t.2.1)).serve K.around t.2.2) ((S, Engine.Shared.real ρ), w, k) =
      (fun r => (r.1.1, (S, Engine.Shared.real ρ), r.1.2, r.2)) <$> (p.serve (net ρ ((naming L G).str S)) w).serve K.around k := by
    induction p generalizing w k with
    | ret a => rfl
    | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b w k)
    | ask x f ih =>
      show (_ <$> _ >>= _) = _ <$> Prog.serve _ (net ρ _ x w >>= _) k
      rw [serve_seq, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih ..)
  have e' (p : Code F Γ α) (z w k) : ((p.serve (compiling L S) z).serve (net ρ ((naming L G).str S)) w).serve K.around k =
      (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$> p.serve (idl S K ρ) (z, w, k) := by
    induction p generalizing z w k with
    | ret a => rfl
    | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b z w k)
    | ask x f ih =>
      show Prog.serve _ (Prog.serve _ (compiling L S x z >>= _) w) k = _ <$> (idl S K ρ x (z, w, k) >>= _)
      rw [serve_seq, serve_seq, idl, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih ..)
  erw [pure_bind]
  dsimp only
  erw [e]
  simp only [compile, Common.serve_map, _root_.map_bind, Functor.map_map, decide_true, Bool.and_true, Bool.decide_eq_true]
  erw [e', bind_map_left, bind_map_left]
  rfl
theorem ideals_from (hG : G.Ok) (hρ : ρ.Ok) :
    (Env.random K.ν).Pr (hybGame ρ L K W) ≤ (Engine.Shared.game (naming L G) ρ K).chance (compile L W) := by
  rw [chance_decide ρ K _ _ (play_shared ρ L K W), hybGame]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_draws, law_draws]
  simp only [law_sampled]
  rw [mean_crs (L := L) hG (fun s T => (Env.random K.ν).law (hybFrom ρ L K W s T) True) fun s T q => ?_]
  · refine mean_mono _ fun S _ => ?_
    rw [← Env.ofReal_pr, ← Env.ofReal_pr]
    exact ENNReal.ofReal_le_ofReal ((link_from ρ L _ W hG hρ S).pr _)
  · rw [← (hybFrom_early ρ L K W s T q).env_law, law_sampled]
theorem ideals : Ideals := fun _ _ _ _ _ ρ L K W hG hρ => ideals_from ρ L K W hG hρ
end MoulinUnaided.EngineWire.Anew

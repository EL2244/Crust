import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.IdealMoves
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Plant
-- A copy of `MoulinUnaided.Proof.EngineWire.IdealHost`, cut to what is used here, with no constant changed.
/-! # The second game with all rows set, against the compiler over the network -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} {ρ : Rules G} {L : Limits} (S : Crs (naming L G).N) (K : After F α)

/-- The constant matrices among all names. -/
def consts (G : Setup) (g : Fin ((L.tries + 1) * (128 * 2)) → Matrix) : Matrices := fun k => g (slot L 0 k (Marked L G k))
/-- The rows that the string holds. -/
def filled : Rows G := fun y => if y.1 = 0 ∧ (y.2.2 ↔ Marked L G y.2.1) then some (nth (consts G S.W) y.2.1)
  else if y.1 ≤ L.tries ∧ y.2.1 < 128 then some (S.W (slot L y.1 y.2.1 y.2.2)) else none
abbrev base₀ : Crs G := (naming L G).str S ⟨.make L.first⟩
theorem slot_rem (a k : ℕ) (b : Prop) : slot L (a % (L.tries + 1)) k b = slot L a k b := by
  unfold slot; congr 2; exact Fin.ext (Nat.mod_mod _ _)
theorem base_W (hG : G.Ok) (j : Party G) : (base₀ S).W j = S.W (slot L 0 (G.point j - 1) (Marked L G (G.point j - 1))) := by
  by_cases h : j ∈ G.on L.first
  · refine congrArg S.W ((if_pos h).trans (congrArg (slot L 0 _) ?_))
    refine propext ⟨fun c => ⟨j, mem_inter.2 ⟨h, c⟩, rfl⟩, fun ⟨i, hi, e⟩ => ?_⟩
    have := hG.1 i; have := hG.1 j
    exact point_inj hG (mem_inter.1 hi).1 h (by omega) ▸ (mem_inter.1 hi).2
  · exact congrArg S.W (if_neg h)
theorem plant_filled (hG : G.Ok) (a : ℕ) (l u) : plant (a % (L.tries + 1)) l u (filled S) =
    .pure (written (fun j => S.W (slot L a (G.point j - 1) (j ∈ G.C))) l u, filled S) :=
  plant_set fun j _ => by
    have := hG.1 j
    rw [← slot_rem, filled, row]
    dsimp only
    split_ifs with h1 h2
    · rw [nth, dif_pos (by omega), h1.1, propext h1.2]; rfl
    · rfl
    · exact absurd ⟨Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos _)), by omega⟩ h2
theorem cited_filled (hG : G.Ok) (t : Task G) : cited (base₀ S) L t (filled S) = .pure (((naming L G).str S t).W, filled S) := by
  have e (home no : ℕ) : (fun j => if j ∈ G.on home then nth (written (fun j => S.W (slot L no (G.point j - 1) (j ∈ G.C)))
      ((G.on home).sort (· ≤ ·)) 0) (G.point j - 1) else (base₀ S).W j) = fun j => S.W (if j ∈ G.on home then
        slot L no (G.point j - 1) (j ∈ G.C) else slot L 0 (G.point j - 1) (Marked L G (G.point j - 1))) := by
    funext j
    by_cases h : j ∈ G.on home
    · exact (if_pos h).trans ((nth_written hG _ h).trans (congrArg S.W (if_pos h).symm))
    · exact (if_neg h).trans ((base_W S hG j).trans (congrArg S.W (if_neg h).symm))
  obtain ⟨c | ⟨P, home, no, k⟩ | ⟨P, home, no, k⟩⟩ := t
  · rw [cited]
    dsimp only
    split_ifs with h
    · subst h; rfl
    · simp only [plant_filled S hG, PMF.pure_map, e]; rfl
  all_goals simp only [cited, plant_filled S hG, PMF.pure_map, e]; rfl
theorem written_planted (hG : G.Ok) (a : ℕ) (t : Task G) (u : Matrices) :
    written (fun j => S.W (slot L a (G.point j - 1) (j ∈ G.C))) (t.new.sort (· ≤ ·)) u = planted L S a t u := by
  funext k
  unfold planted
  split_ifs with h
  · refine (written_at ((mem_sort _).2 h.choose_spec.1) h.choose_spec.2 fun i hi => ?_).trans (by rw [h.choose_spec.2]; rfl)
    have h1 := (mem_sort _).1 hi
    have h2 := h.choose_spec.1
    generalize h.choose = j at h2
    unfold Task.new at h1 h2
    cases e : t.to with
    | none => rw [e] at h1; cases h1
    | some c => rw [e] at h1 h2; exact point_inj hG h1 h2
  · exact written_other fun j hj e => h ⟨j, (mem_sort _).1 hj, e⟩
theorem opening_unseeded {P : Tosses.Plan} {s : P.S} (h : ¬ P.seeded s) (j k c v u u' z) :
    Tosses.opening s j k c v u z = Tosses.opening s j k c v u' z := by simp only [Tosses.opening, if_neg h]
abbrev IdlSt (Γ : Suite G) := ((ℕ → Option ℕ) × Tables Γ) × World G × K.σ
/-- The compiler's host over the network and the later game. -/
def idl (ρ : Rules G) (x : Op F ⊕ Prim Γ) (t : IdlSt K Γ) : Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × IdlSt K Γ) :=
  (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((compiling L S x t.1).serve (net ρ ((naming L G).str S)) t.2.1).serve K.around t.2.2
def Paired (a : HybSt K Γ) (b : IdlSt K Γ) : Prop := Alike b.1.1 a.1.1 b.2.1 ∧ a.1.2 = b.2.2 ∧ a.2.1 = b.1.2 ∧ a.2.2 = filled S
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
theorem same_map {Q β γ δ : Type} {R : Q → Type} (l : PMF β) (f : β → γ) (g : γ → δ) :
    ((fun a => g (f a)) <$> sample l : Prog Q R δ).Same (g <$> sample (l.map f)) := (Prog.Same.sample_map l f fun a => pure (g a)).symm
theorem same_pure {Q β δ : Type} {R : Q → Type} (a : β) (g : β → δ) :
    (pure (g a) : Prog Q R δ).Same (g <$> sample (.pure a)) := (Prog.Same.sample_pure a fun a => pure (g a)).symm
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
  · rw [if_neg e2, opening_unseeded (P := Γ.plan) (s := (s, e)) (fun x => e2 x.1) i d c _ (planted L S _ _ _) m]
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
end MoulinUnaided.EngineWire

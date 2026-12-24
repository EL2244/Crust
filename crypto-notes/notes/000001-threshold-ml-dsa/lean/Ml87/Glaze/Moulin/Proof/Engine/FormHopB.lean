import Ml87.Glaze.Moulin.Proof.Engine.FormHopA
-- A copy of `Moulin.Proof.Engine.FormHopB`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Moulin.Engine.Hiding.Hop
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] family elt hidden each poly drawYm drawCu drawGa drawGm drawCover

attribute [local irreducible] co onCo Scene.exchange Scene.products Scene.middle last toss pos Coin.unif flat

def padOf (x : FirstDraws G) : Field G → O
  | .cm g => D.hide x.w g + Fin.append (six x.ym) x.gm g
  | .line .ca => D.plain x.w .ca + x.e .ca
  | .line (.cb g) => D.plain x.w (.cb g) + x.e (.cb g)
  | _ => 0
theorem low_zero (g : Fin 42) : low 0 g = 0 := by unfold low; simpa using strand_smul 128 g 0 0
theorem nth_zero {β : Type} [Zero β] {m : ℕ} (i : ℕ) : nth (0 : Fin m → β) i = 0 := by unfold nth; split_ifs <;> rfl
theorem append_zero (g : Fin 42) : Fin.append (six 0) (0 : Fin 36 → O) g = 0 := by
  refine Fin.addCases (m := 6) (n := 36) (fun i => ?_) (fun i => ?_) g
  · rw [Fin.append_left]; unfold six poly; simp [nth_zero]
  · rw [Fin.append_right]; rfl
theorem pos_pos (N : ℕ) (x : O) : pos N (pos N x) = pos N x := pos_congr (cong_pos N x)
theorem first_pad (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) (loose : Inputs) (X : Fin 86 → O)
    (ym : Fin 3 → Fin 256 → ℤ) (cu : Fin 3 → Fin 8 → ℤ) (gm : Fin 36 → O) (u : Field G → O) :
    D.first (full (sec j n b c loose) X ym cu gm) (padded u 0) = D.first (sec j n b c loose)
      (padded (fun f => pos (modOf f) (padOf D (full (sec j n b c loose) X ym cu gm) f + u f)) 0) := by
  funext f
  unfold Scene.first
  rcases f with (_ | _ | _ | g | _ | _) | _ | _ | _ | g | _ | _ | _ <;>
    simp only [Scene.plain, Scene.hide, padded, padOf, modOf, Relation.mod, full, sec, coverW, coverE, part, noise, mul_zero,
      add_zero, zero_add, smul_zero, low_zero, append_zero, pos_pos, Pi.zero_apply]
theorem In_nth {X : Fin 86 → O} (hX : ∀ i, In (strides i) (X i)) {i : ℕ} (h : 2 ≤ i) (h' : i < 86) : In 128 (nth X i) := by
  have := hX ⟨i, h'⟩
  simp only [strides, show ¬ i < 2 by omega, if_false] at this
  simpa only [nth, h', dite_true] using this
theorem In_padOf (x : FirstDraws G) {X : Fin 86 → O} (hX : ∀ i, In (strides i) (X i)) (ym : Fin 3 → Fin 256 → ℤ)
    (cu ga : Fin 3 → Fin 8 → ℤ) {uG : Fin 36 → O} (hu : ∀ c, In 128 (uG c)) (f : Field G) :
    In f.stride (padOf D (full x X ym cu (masks cu ga uG)) f) := by
  have h128 : 128 ∣ 16384 := by norm_num
  have hz : ∀ f : Field G, In f.stride 0 := fun f => In_zero (by
    rcases f with l | _ | _ | _ | _ | _ | l | l <;> (try cases l) <;> simp [Field.stride, Relation.stride, Part.stride])
  rcases f with (_ | _ | _ | g | _ | _) | _ | _ | _ | g | _ | _ | _
  case line.ca => exact (In_iff (one_dvd _)).2 fun i h => absurd (one_dvd i) h
  case line.cb =>
    exact ((In_low _ g).add h128 ((In_nth hX (by omega) (by omega)).smul h128 _)).add h128 (In_nth hX (by omega) (by omega))
  case cm =>
    refine ((In_low _ g).add h128 (In_nth hX (by omega) (by omega))).add h128 ?_
    refine Fin.addCases (m := 6) (n := 36) (fun i => ?_) (fun i => ?_) g
    · rw [Fin.append_left]; exact In_six _ _
    · rw [Fin.append_right]
      refine (hu i).add h128 ?_
      rw [← zsmul_one]; exact (In_one h128).smul h128 _
  all_goals exact hz _

theorem midB_draw {pad : O} (x : FirstDraws G) {q : PartyProg G (Fin 3 → Fin 256 → ℤ)} (hq : Quiet q) :
    Alike (midB D j pad x (.lift q)) (OptionT.lift q >>= fun ym => midB D j pad x (pure ym)) := by
  unfold midB
  simp only [pure_bind]
  have h := quiet_lift hq
  exact Alike.pull h _ fun g => Alike.pull h _ fun c => Alike.pull h _ fun r => Alike.pull h _ fun _ => .refl _
def tailM (x : FirstDraws G) (k : Hidden strides) (ym : Fin 3 → Fin 256 → ℤ) (cu : Fin 3 → Fin 8 → ℤ) (gm : Fin 36 → O)
    (m : Field G → O) : Steps G (Kept G) :=
  D.exchange j 1 { body.ring := m } >>= fun r => midB r.2 j (Engine.padOf r.1.held) x (pure ym) >>= fun t =>
    toss >>= last j x m t k cu gm
attribute [local irreducible] midB
theorem late_draws (a : Draws G) (m : Field G → O) : Alike (OptionT.lift drawYm >>= fun ym => OptionT.lift drawCu >>= fun cu =>
    OptionT.lift drawGa >>= fun ga => OptionT.lift drawGm >>= fun uG => tailM D j (a.sec j) a.k ym cu (masks cu ga uG) m)
    (D.exchange j 1 { body.ring := m } >>= fun r => tailB r.2 j (Engine.padOf r.1.held) a m) := by
  have hY := quiet_lift (quiet_drawYm (G := G)); have hC := quiet_lift (quiet_drawCu (G := G))
  have hA := quiet_lift (quiet_drawGa (G := G)); have hM := quiet_lift (quiet_drawGm (G := G))
  unfold tailM tailB lastB
  refine Alike.symm ?_
  refine (Alike.pull hY _ fun r : Got G × Scene G =>
    ((midB_draw r.2 j _ quiet_drawYm).bind fun _ => .refl _).trans (.of_eq (bind_assoc _ _ _))).trans ?_
  refine (Alike.refl _).bind fun ym => ?_
  refine (Alike.pull hC _ fun r => Alike.pull hC _ fun t => Alike.pull hC _ fun c => .refl _).trans ((Alike.refl _).bind fun cu => ?_)
  refine (Alike.pull hA _ fun r => Alike.pull hA _ fun t => Alike.pull hA _ fun c => .refl _).trans ((Alike.refl _).bind fun ga => ?_)
  exact Alike.pull hM _ fun r => Alike.pull hM _ fun t => Alike.pull hM _ fun c => .refl _
theorem form_b : Alike (formA D j) (formB D j) := by
  simp only [formA_eq, formB, draws, bind_assoc, pure_bind]
  refine Alike.bind (.refl _) fun n => Alike.bind (.refl _) fun b => Alike.bind (.refl _) fun c =>
    Alike.bind (.refl _) fun loose => Alike.bind_of ends_covers fun k hk => ?_
  have hf := quiet_lift (quiet_flat (G := G))
  have inside : ∀ T : (Field G → O) → _ → _ → _ → _ → Steps G (Kept G), Alike (OptionT.lift flat >>= fun u =>
      OptionT.lift drawYm >>= fun ym => OptionT.lift drawCu >>= fun cu => OptionT.lift drawGa >>= fun ga =>
        OptionT.lift drawGm >>= fun uG => T u ym cu ga uG) (OptionT.lift drawYm >>= fun ym => OptionT.lift drawCu >>= fun cu =>
      OptionT.lift drawGa >>= fun ga => OptionT.lift drawGm >>= fun uG => OptionT.lift flat >>= fun u => T u ym cu ga uG) :=
    fun T => (Alike.swap hf _ _).trans <| (Alike.refl _).bind fun ym => (Alike.swap hf _ _).trans <|
      (Alike.refl _).bind fun cu => (Alike.swap hf _ _).trans <| (Alike.refl _).bind fun ga => Alike.swap hf _ _
  refine (inside _).trans (Alike.trans ?_ ((inside fun u ym cu ga uG => tailM D j (sec j n b c loose) k ym cu
    (masks cu ga uG) (D.first (sec j n b c loose) (padded u 0))).symm.trans ((Alike.refl _).bind fun u =>
      late_draws D j ⟨n, b, c, loose, k, u⟩ _)))
  refine (Alike.refl _).bind fun ym => (Alike.refl _).bind fun cu => (Alike.refl _).bind fun ga =>
    Alike.bind_of ends_drawGm fun uG hu => ?_
  refine Alike.trans (.of_eq (bind_congr fun u => ?_)) (Alike.law quiet_flat quiet_flat _
    (flat_shift _ (In_padOf D (sec j n b c loose) hk ym cu ga hu) (funext fun f => by
      rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl)) _)
  rw [← first_pad]
  rfl
end Moulin.Engine.Hiding.Hop

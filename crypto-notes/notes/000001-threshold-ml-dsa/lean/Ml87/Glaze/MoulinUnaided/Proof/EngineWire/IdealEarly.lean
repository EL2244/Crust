import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.IdealHost
-- A copy of `MoulinUnaided.Proof.EngineWire.IdealEarly`, cut to what is used here, with no constant changed.
/-! # A row may be read early -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
section
variable {X Y β γ δ A B Q : Type} {R : Q → Type} (μ : PMF Y) (q : X)

/-- The step commutes with a read of the table at `q`. -/
def Commutes (P : (X → Option Y) → PMF (β × (X → Option Y))) : Prop := ∀ T,
  (value μ T q).bind (fun y => P y.2) = (P T).bind fun r => (value μ r.2 q).map fun y => (r.1, y.2)
variable {μ q}
theorem Commutes.pure (b : β) : Commutes μ q fun T => .pure (b, T) := fun T => by rw [PMF.pure_bind]; rfl
theorem Commutes.bind {P : (X → Option Y) → PMF (β × (X → Option Y))} {P' : β → (X → Option Y) → PMF (γ × (X → Option Y))}
    (h : Commutes μ q P) (h' : ∀ b, Commutes μ q (P' b)) : Commutes μ q fun T => (P T).bind fun r => P' r.1 r.2 := fun T => by
  rw [← PMF.bind_bind, h, PMF.bind_bind, PMF.bind_bind]
  exact congrArg _ (funext fun r => by rw [PMF.bind_map, ← h']; rfl)
theorem Commutes.value (p : X) : Commutes μ q (value μ · p) := fun T => by
  by_cases e : p = q
  · subst e
    refine bind_congr_support _ fun y hy => ?_
    show EngineWire.value μ y.2 p = _
    rw [value_some (mem_value hy).1.1, PMF.pure_map]
  · simp only [EngineWire.value, PMF.bind_map, PMF.map_comp, comp_def, update_of_ne e, update_of_ne (Ne.symm e)]
    simp only [PMF.map, comp_def]
    rw [PMF.bind_comm]
    simp only [update_comm e]
/-- The same for programs whose result ends with the table. -/
def Early (μ : PMF Y) (q : X) (f : (X → Option Y) → Prog Q R (β × A × B × (X → Option Y))) : Prop := ∀ T,
  (sample (value μ T q) >>= fun y => f y.2).Same
    (f T >>= fun r => (fun y => (r.1, r.2.1, r.2.2.1, y.2)) <$> sample (value μ r.2.2.2 q))
theorem Early.none (g : Prog Q R δ) (m : δ → β) (a : δ → A) (b : δ → B) :
    Early μ q fun T => (fun d => (m d, a d, b d, T)) <$> g := fun T => by
  simp only [bind_map_left]
  exact Prog.Same.sample_comm (value μ T q) g fun y d => pure (m d, a d, b d, y.2)
theorem Early.pre (g : Prog Q R δ) {f : δ → (X → Option Y) → Prog Q R (β × A × B × (X → Option Y))} (h : ∀ d, Early μ q (f d)) :
    Early μ q fun T => g >>= fun d => f d T := fun T => by
  rw [bind_assoc]
  exact (Prog.Same.sample_comm (value μ T q) g fun y d => f d y.2).trans (.right _ fun d => h d T)
theorem Early.swap {P : (X → Option Y) → PMF (δ × (X → Option Y))} (hP : Commutes μ q P)
    {f : δ → (X → Option Y) → Prog Q R (β × A × B × (X → Option Y))} (h : ∀ d, Early μ q (f d)) :
    Early μ q fun T => sample (P T) >>= fun r => f r.1 r.2 := fun T => by
  rw [bind_assoc]
  refine (Prog.Same.sample_bind (value μ T q) (fun y => P y.2) fun r => f r.1 r.2).symm.trans ?_
  rw [hP]
  exact (Prog.Same.sample_bind _ _ _).trans (Prog.Same.right _ fun r => (Prog.Same.sample_map _ _ _).trans (h r.1 r.2))
theorem Early.bind {f : (X → Option Y) → Prog Q R (β × A × B × (X → Option Y))} (h : Early μ q f)
    {g : β → A → B → (X → Option Y) → Prog Q R (γ × A × B × (X → Option Y))} (h' : ∀ b x y, Early μ q (g b x y)) :
    Early μ q fun T => f T >>= fun r => g r.1 r.2.1 r.2.2.1 r.2.2.2 := fun T => by
  rw [← bind_assoc, bind_assoc (f T)]
  refine ((h T).left _).trans ?_
  rw [bind_assoc]
  refine .right _ fun r => ?_
  rw [bind_map_left]
  exact h' _ _ _ _
end
attribute [local irreducible] Early
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} {ρ : Rules G} {L : Limits} {s : Crs G} {K : After F α} {q : ℕ × ℕ × Prop}
theorem swaps_plant (a : ℕ) (l : List (Party G)) (u) : Commutes matrix q (plant a l u) := by
  induction l generalizing u with
  | nil => exact .pure u
  | cons j l ih => exact Commutes.bind (P' := fun y => plant a l fun k => if G.point j = k + 1 then y else u k) (.value (row a j)) fun y => ih _
theorem swaps_cited (t : Task G) : Commutes matrix q (cited s L t) := by
  obtain ⟨c | ⟨P, home, no, k⟩ | ⟨P, home, no, k⟩⟩ := t
  · by_cases h : c = L.first
    · rw [show cited s L ⟨.make c⟩ = fun T => .pure (s.W, T) from funext fun _ => if_pos h]; exact .pure _
    · rw [show cited s L ⟨.make c⟩ = _ from funext fun _ => if_neg h]
      exact Commutes.bind (P' := fun (u : Matrices) T => .pure (fun j => if j ∈ G.on c then nth u (G.point j - 1) else s.W j, T))
        (swaps_plant (0 % (L.tries + 1)) ((G.on c).sort (· ≤ ·)) 0) fun u => .pure _
  all_goals
    exact Commutes.bind (P' := fun (u : Matrices) T => .pure (fun j => if j ∈ G.on home then nth u (G.point j - 1) else s.W j, T))
      (swaps_plant (no % (L.tries + 1)) ((G.on home).sort (· ≤ ·)) 0) fun u => .pure _
set_option maxRecDepth 4000 in
theorem early_late (n e i d c w) (z : Tables Γ) : Early matrix q fun T => late ρ s L K n e i d c (w, z, T) := by
  unfold late
  dsimp only
  refine .pre _ fun d => .pre _ fun v => .pre _ fun u => Early.swap
    (f := fun u T => (fun r => (r.1, (d.1.2, d.2), { z with toss := r.2 }, T)) <$>
      sample (Tosses.opening (P := Γ.plan) (n, e) i _ c (mix e d.1.1 v) u z.toss)) ?_ fun u => .none _ _ _ _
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
end MoulinUnaided.EngineWire

import Frm.PubSeedShow
namespace Frm.Pub
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig
variable {K X Y In HX HY Pt H B A C : Type}
attribute [local irreducible] Dist.bind

theorem le_kernel {R R' : Res H B A C} (I : R.σ → Prop) (κ : R.σ → Dist R'.σ) (mass : ∀ s, (κ s).mass = 1)
    (init : ∀ (F : R.σ → Rat) G, (∀ s, I s → F s ≤ (κ s).E G) → R.init.E F ≤ R'.init.E G)
    (step : ∀ s q (F : (B ⊕ C) × R.σ → Rat) (G : (B ⊕ C) × R'.σ → Rat), I s → (∀ a t, I t → F (a, t) ≤ (κ t).E fun u => G (a, u)) →
      (R.sys.step s q).E F ≤ (κ s).E fun u => (R'.sys.step u q).E G) : Le 0 R R' := fun α T g hg => by
  have key : ∀ (T : Prog (H ⊕ A) (B ⊕ C) α) s, I s → (T.run R.sys.step s).E (fun r => g r.1) ≤
      (κ s).E fun u => (T.run R'.sys.step u).E fun r => g r.1 := fun T => by
    induction T with
    | ret x => exact fun s _ => by simp only [E_ret]; rw [E_const, mass, Rat.one_mul]; exact Rat.le_refl
    | ask q k ih => intro s i; simp only [E_ask]; exact step s q _ _ i fun a t j => ih a t j
    | coin d k ih => intro s i; simp only [E_coin]; rw [E_comm]; exact E_mono _ fun b => ih b s i
  rw [Rat.add_zero, E_out, E_out]
  exact init _ _ (key T)

/-- The values drawn so far, and l for the others. -/
def over (slot : Nat → Option (List Pt × X)) (l : List X) : List X := l.mapIdx fun g x => ((slot g).map (·.2)).getD x
theorem over_none (l : List X) : over (fun _ => (none : Option (List Pt × X))) l = l :=
  List.ext_getElem (by simp [over]) fun _ _ _ => by simp [over]
theorem over_put (slot : Nat → Option (List Pt × X)) {g} (h : slot g = none) (W x) (l : List X) :
    over (put slot g (some (W, x))) l = over slot (l.set g x) :=
  List.ext_getElem (by simp [over]) fun k _ _ => by
    by_cases e : k = g
    · subst e; simp [over, put, h]
    · simp [over, put, e, List.getElem_set_ne (Ne.symm e)]
theorem over_some {slot : Nat → Option (List Pt × X)} {g z} (h : slot g = some z) {l : List X} (hl : g < l.length) (x0 : X) :
    (over slot l).getD g x0 = z.2 := by simp [over, List.getD, List.getElem?_eq_getElem hl, h]

variable [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (n : Nat)
def sets (s : Std.SSt Pt X) : Nat → Option (List Pt) := fun g => (s.slot g).map (·.1)
def drawn (s : Std.SSt Pt X) (l : List X) : (Nat → Option (List Pt)) × Sig.SSt Pt X :=
  (sets s, { x := s.k, ks := over s.slot l, given := s.given, sets := sets s, hand := s.handed })

/-- Values drawn at new are values drawn at the start. -/
theorem hidden_drawn (hu : S.uX ≠ []) : Realizes 0 (hidden (Pt := Pt) S n) (simDrawn Pt Y n) (src S (fun _ => false) n) := by
  have m := mass_unif hu
  refine le_kernel (R := hidden S n) (R' := (simDrawn Pt Y n).on (src S (fun _ => false) n))
    (fun s : Std.SSt Pt X => (∀ g, s.slot g ≠ none → g < n) ∧ ∀ g i, (g, i) ∈ s.handed → s.slot g ≠ none)
    (fun s => (iid (unif S.uX) n).map (drawn s)) (fun _ => (Unif.map_mass _ _).trans (iid_mass m n)) (fun F G h => ?_) ?_
  · refine le2 (E_map _ _ _) ((E_map _ _ _).trans (E_bind _ _ _)) (E_mono _ fun x => Rat.le_trans (h _ ⟨fun _ e => absurd rfl e, nofun⟩)
      (le_of_eq' ((E_map _ _ _).trans (Eq.trans (E_congr _ fun l => ?_) (E_map _ _ _).symm))))
    simp only [drawn, over_none]; rfl
  · intro (s : Std.SSt Pt X) q F G i h0
    have h : ∀ a (t : Std.SSt Pt X), ((∀ g, t.slot g ≠ none → g < n) ∧ ∀ g i, (g, i) ∈ t.handed → t.slot g ≠ none) →
        F (a, t) ≤ (iid (unif S.uX) n).E fun l => G (a, drawn t l) := fun a t j => Rat.le_trans (h0 a t j) (le_of_eq' (E_map _ _ _))
    refine le2 rfl (E_map _ _ _) ?_
    have adv : ∀ l q, (((simDrawn Pt Y n).on (src S (fun _ => false) n)).sys.step (drawn s l) (.inr q)).E G =
        (((simDrawn Pt Y n).step (sets s) q).run (src S (fun _ => false) n).adv (drawn s l).2).E fun r => G (.inr r.1.1, (r.1.2, r.2)) :=
      fun l q => (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
    rcases q with ⟨j, _ | g⟩ | (_ | j | ⟨g, W⟩ | ⟨g, j⟩)
    · exact le2 ((E_map _ _ _).trans (E_pure _ _)) (E_congr _ fun l => (E_map2 _ _ _ _).trans (src_hon S n _ _ _ _)) (h _ s i)
    · refine le2 ((E_map _ _ _).trans (E_pure _ _)) (E_congr _ fun l => (E_map2 _ _ _ _).trans (src_hon S n _ _ _ _))
        (Rat.le_trans (h _ s i) (E_mono_supp fun l hl => le_of_eq' (congrArg (fun a => G (.inl a, drawn s l)) ?_)))
      simp only [drawn]; split
      · next c =>
        obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (i.2 g j c)
        rw [over_some e (iid_length _ _ hl ▸ i.1 g (i.2 g j c))]; simp only [sets, e, if_pos c]; rfl
      · next c => exact (if_neg c).symm
    · exact le2 ((E_map _ _ _).trans (E_pure _ _)) (E_congr _ fun l => (adv l _).trans ((E_ask _ _ _ _ _).trans
        ((src_adv S n _ _ _ _).trans (E_ret _ _ _ _)))) (h _ s i)
    · exact le2 ((E_map _ _ _).trans (E_pure _ _)) (E_congr _ fun l => (adv l _).trans ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans
        (src_adv S n _ _ _ _)))) (h _ { s with given := j :: s.given } i)
    · have e : g < n ∧ sets s g = none ↔ g < n ∧ s.slot g = none := by simp [sets]
      refine le2 (E_map _ _ _) (E_congr _ fun l => adv l _) ?_
      simp only [simDrawn]
      by_cases c : g < n ∧ s.slot g = none
      · refine le2 (congrArg (Dist.E · _) (if_pos c)) (E_congr _ fun l => congrArg (fun P => (Prog.run _ P _).E _) (if_pos (e.2 c))) ?_
        refine le2 (E_map _ _ _) ((E_congr _ fun l => (E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (src_adv S n _ _ _ _))).trans
          (iid_resample m n g c.1 _)) (E_mono _ fun x => Rat.le_trans (h _ { s with slot := put s.slot g (some (W, x)) }
            ⟨fun k y => ?_, fun k j y => ?_⟩) (le_of_eq' (E_congr _ fun l => ?_)))
        · by_cases z : k = g
          · exact z ▸ c.1
          · exact i.1 k (by simpa [put, z] using y)
        · dsimp only [put]; split
          · nofun
          · exact i.2 k j y
        · have : sets { s with slot := put s.slot g (some (W, x)) } = put (sets s) g (some W) :=
            funext fun k => by simp only [sets, put]; split <;> rfl
          simp only [drawn, this, over_put _ c.2]
          exact Eq.symm (Eq.trans (congrArg (fun z : Option Y × Sig.SSt Pt X => G (.inr (.inr true), (put (sets s) g (some W), z.2))) (if_pos (e.2 c))) rfl)
      · refine le2 (congrArg (Dist.E · _) (if_neg c)) (E_congr _ fun l => congrArg (fun P => (Prog.run _ P _).E _) (if_neg fun y => c (e.1 y))) ?_
        exact le2 (E_pure _ _) (E_congr _ fun l => E_ret _ _ _ _) (h _ s i)
    · have e : (∃ W, sets s g = some W ∧ j ∈ W) ↔ ∃ z, s.slot g = some z ∧ j ∈ z.1 := by
        unfold sets; cases s.slot g <;> simp
      refine le2 (E_map _ _ _) (E_congr _ fun l => adv l _) ?_
      simp only [simDrawn]
      by_cases c : ∃ z, s.slot g = some z ∧ j ∈ z.1
      · refine le2 (congrArg (Dist.E · _) (if_pos c)) (E_congr _ fun l => congrArg (fun P => (Prog.run _ P _).E _) (if_pos (e.2 c))) ?_
        refine le2 (E_pure _ _) (E_congr _ fun l => (E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (src_adv S n _ _ _ _)))
          (Rat.le_trans (h _ { s with handed := (g, j) :: s.handed } ⟨i.1, fun k j' y => ?_⟩) (le_of_eq' (E_congr _ fun l => ?_)))
        · rcases List.mem_cons.1 y with y | y
          · cases y; obtain ⟨z, a, -⟩ := c; rw [a]; nofun
          · exact i.2 k j' y
        · exact Eq.symm (Eq.trans (congrArg (fun z : Option Y × Sig.SSt Pt X => G (.inr (.inr true), (sets s, z.2))) (if_pos (e.2 c))) rfl)
      · refine le2 (congrArg (Dist.E · _) (if_neg c)) (E_congr _ fun l => congrArg (fun P => (Prog.run _ P _).E _) (if_neg fun y => c (e.1 y))) ?_
        exact le2 (E_pure _ _) (E_congr _ fun l => E_ret _ _ _ _) (h _ s i)

end Frm.Pub

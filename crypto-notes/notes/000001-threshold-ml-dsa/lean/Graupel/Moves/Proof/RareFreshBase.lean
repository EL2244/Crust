import Graupel.Moves.Proof.RareLook
import Graupel.Moves.Proof.RareSane
/-! # Values that are read for the first time

Before a call, a list names inputs under hidden names that were not read so far, each with a set of values. The chance that
such a value falls in its set is at most the sum of the weights of these sets. -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare.Fresh
open Classical Finset Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT)

/-- A name, an input and a set of values, and the same with the value that was read. -/
abbrev Aim (L : Line) (kem : Kem) := (_ : Label L kem.CT) × (y : PrfIn kem.CT) × Set y.Ans
abbrev Shot (L : Line) (kem : Kem) := (b : Aim L kem) × b.2.1.Ans
def Aim.weight (b : Aim L kem) : ℝ≥0∞ := mean b.2.1.dist fun a => ind (a ∈ b.2.2)
def shoot : List (Aim L kem) → Prog (Spot L kem.CT) Spot.Ans (List (Shot L kem))
  | [] => pure []
  | b :: l => call (cell b.1 b.2.1) >>= fun a => (⟨b, a⟩ :: ·) <$> shoot l
theorem eval_shoot (g : Table L kem) (l : List (Aim L kem)) : eval g (shoot l) = l.map fun b => ⟨b, g (cell b.1 b.2.1)⟩ := by
  induction l with
  | nil => rfl
  | cons b l ih => exact (eval_bind ..).trans ((eval_map ..).trans (by rw [ih]; rfl))
theorem noDraw_shoot (l : List (Aim L kem)) : NoDraw (shoot l) := by
  induction l with
  | nil => trivial
  | cons b l ih => exact noDraw_bind (noDraw_call _) fun _ => noDraw_map _ ih
variable (aims : St L kem → Door L kem → List (Aim L kem))
/-- The stores with the list of named values. -/
def aiming : Host L kem (St L kem × List (Shot L kem)) := fun x t =>
  booked F x t.1 >>= fun r => (fun l => (r.1, r.2, l ++ t.2)) <$> shoot (aims t.1 x)
def aimed (g : Table L kem) : Fn L kem (St L kem × List (Shot L kem)) := fun x t =>
  ((step F g x t.1).1, (step F g x t.1).2, (aims t.1 x).map (fun b => ⟨b, g (cell b.1 b.2.1)⟩) ++ t.2)
theorem ev_aiming (g) : ev g (aiming F aims) = aimed F aims g := by
  funext x t; simp only [ev, aiming, eval_bind, eval_map, eval_shoot, aimed, ← ev_booked]
theorem noDraw_aiming (x t) : NoDraw (aiming F aims x t) := noDraw_bind (noDraw_booked ..) fun _ => noDraw_map _ (noDraw_shoot _)
/-- The input was not read under the name, which is hidden. -/
def Unread (v : Vault L kem) (h : Label L kem.CT) (y : PrfIn kem.CT) : Prop := v.Hidden h ∧ ∀ k, .used h k y true ∉ v.log
variable {F aims} {κ : Pairs L kem} {Q : ℕ} {ρ : Room L} {s : St L kem} {x : Door L kem} {g : Table L kem}
theorem step_log : (step F g x s).2.1.log = news F g .own x s.1 ++ s.1.log := turn_log ..
theorem Unread.back {h y} (a : Sane κ Q ρ s) (o : ρ.Lets x) (u : Unread (step F g x s).2.1 h y) : Unread s.1 h y := by
  have m (b) (i : b ∈ s.1.fallen) : b ∈ (step F g x s).2.1.fallen := ((a.step F g o).fallen b).2 <| by
    have := (a.fallen b).1 i
    cases x <;> first | exact this | exact List.mem_cons_of_mem _ this
  exact ⟨⟨mt (m _) u.1.1, mt (m _) u.1.2⟩, fun k i => u.2 k (step_log ▸ List.mem_append_right _ i)⟩
variable (new : ∀ ρ s x, Sane κ Q ρ s → ρ.Lets x → ∀ b ∈ aims s x, ¬ Coined b.2.1 ∧ Unread s.1 b.1 b.2.1)
include new
/-- The run with the value a at one point hits there only if the run without it names a set that holds a. -/
theorem aimed_update (h y) (a : PrfIn.Ans y) {p : Prog (Visit L kem) Visit.Reply Bool} (tame : Meek ρ p) (sane : Sane κ Q ρ s) :
    walk (looked (aimed F aims (update g (cell h y) a))) (fun t => ind (∃ S a', ⟨⟨h, y, S⟩, a'⟩ ∈ t.2 ∧ a' ∈ S)) p (s, []) ≤
      walk (looked (aimed F aims g)) (fun t => ind (∃ S a', ⟨⟨h, y, S⟩, a'⟩ ∈ t.2 ∧ a ∈ S)) p (s, []) := by
  let Miss (t : St L kem × List (Shot L kem)) := ¬ ∃ S a', (⟨⟨h, y, S⟩, a'⟩ : Shot L kem) ∈ t.2 ∧ a' ∈ S
  have miss {x t} (n : Miss t) (z : ∀ S, ⟨h, y, S⟩ ∈ aims t.1 x → a ∉ S) : Miss (aimed F aims (update g (cell h y) a) x t).2 := by
    rintro ⟨S, a', m, i⟩
    rcases List.mem_append.1 m with m | m
    · obtain ⟨b, j, e⟩ := List.mem_map.1 m
      cases e; exact z S j (by simpa using i)
    · exact n ⟨S, a', m, i⟩
  have dead {ρ t t'} (d : Sane κ Q ρ t.1 ∧ Miss t ∧ ¬ (¬ Coined y ∧ Unread t.1.1 h y)) : Above Bool (aimed F aims (update g (cell h y) a))
      (aimed F aims g) (fun t => ind (∃ S a', ⟨⟨h, y, S⟩, a'⟩ ∈ t.2 ∧ a' ∈ S)) (fun t => ind (∃ S a', ⟨⟨h, y, S⟩, a'⟩ ∈ t.2 ∧ a ∈ S)) ρ t t' :=
    .dead (fun ρ t => Sane κ Q ρ t.1 ∧ Miss t ∧ ¬ (¬ Coined y ∧ Unread t.1.1 h y)) (fun _ _ d => ind_neg d.2.1)
      (fun ρ x t o ⟨sane, n, d⟩ => ⟨sane.step F _ o, miss n fun S m _ => d (new ρ _ x sane o _ m), fun z => d ⟨z.1, z.2.back sane o⟩⟩) d
  refine look_sim (fun ρ t t' => t.1 = t'.1 ∧ Sane κ Q ρ t.1 ∧ Miss t) (fun _ t _ r => (ind_neg r.2.2).trans_le zero_le) ?_
    (fun ρ x t t' o ⟨e, sane, n⟩ => ?_) tame ⟨rfl, sane, by simp [Miss]⟩
  · rintro ρ k x ⟨s, _⟩ ⟨_, _⟩ ⟨⟨⟩, sane, n⟩
    exact (Classical.em (s.1.Hidden h)).imp (ask_update · a) fun u => dead ⟨sane, n, fun z => u z.2.1⟩
  by_cases w : ∃ S, ⟨h, y, S⟩ ∈ aims t.1 x ∧ a ∈ S
  · obtain ⟨S, m, i⟩ := w
    exact .inr (.won (fun _ => ind_le_one _) (fun t => ∃ S a', ⟨⟨h, y, S⟩, a'⟩ ∈ t.2 ∧ a ∈ S) (fun _ z => (ind_pos z).ge)
      (fun _ _ ⟨S, a', m, i⟩ => ⟨S, a', List.mem_append_right _ m, i⟩) ⟨S, _, List.mem_append_left _ (List.mem_map.2 ⟨_, e ▸ m, rfl⟩), i⟩)
  have n' := miss n fun S m i => w ⟨S, m, i⟩
  by_cases u : ¬ Coined y ∧ Unread (step F (update g (cell h y) a) x t.1).2.1 h y
  · have := step_update (l := t.1.2) (u.2.back sane o).1 u.1 (fun k i => u.2.2 k (step_log ▸ List.mem_append_left _ i)) (g (cell h y))
    rw [update_idem, update_eq_self] at this
    have z : step F (update g (cell h y) a) x t.1 = step F g x t'.1 := this.symm.trans (congrArg _ e)
    exact .inl ⟨congrArg (·.1) z, congrArg (·.2) z, sane.step F _ o, n'⟩
  exact .inr (dead ⟨sane.step F _ o, n', u⟩)
/-- **First reads.** If each event of the class P comes with a named value that falls in its set, and each call names sets of
weight at most c, then the class has chance at most c for each call. -/
theorem fresh_le (P : List (Mark L kem.CT) → Prop) (c : ℝ≥0∞) (J : Table L kem → Room L → St L kem → Prop)
    (keep : ∀ g ρ s x, Sane κ Q ρ s → J g ρ s → ρ.Lets x → J g (ρ.next x) (step F g x s).2)
    (cover : ∀ g ρ s x, Sane κ Q ρ s → J g ρ s → ρ.Lets x → P (added F g x s ++ s.2) → P s.2 ∨ ∃ b ∈ aims s x, g (cell b.1 b.2.1) ∈ b.2.2)
    (weigh : ∀ g ρ s x, Sane κ Q ρ s → J g ρ s → ρ.Lets x → ((aims s x).map Aim.weight).sum ≤ (!x.asks).toNat * c)
    {p : Prog (Visit L kem) Visit.Reply Bool} (tame : Meek ρ p) (sane : Sane κ Q ρ s) (j : ∀ g, J g ρ s) (n : ¬ P s.2) :
    run Spot.law (looking (booked F)) p s (fun s => ind (P s.2)) ≤ ρ.m * c := by
  have nd := noDraw_looking (noDraw_aiming F aims)
  let φ (z : Label L kem.CT × PrfIn kem.CT) (t : St L kem × List (Shot L kem)) := ind (∃ S a', ⟨⟨z.1, z.2, S⟩, a'⟩ ∈ t.2 ∧ a' ∈ S)
  let ψ (z : Label L kem.CT × PrfIn kem.CT) (t : St L kem × List (Shot L kem)) :=
    (t.2.map fun b => if z = (b.1.1, b.1.2.1) then b.1.weight else 0).sum
  calc _ ≤ run Spot.law (looking (aiming F aims)) p (s, []) fun t => ∑' z, φ z t := run_le (noDraw_looking (noDraw_booked F)) nd fun g => by
        rw [ev_looking, ev_looking, ev_booked, ev_aiming, look_abs (f' := aimed F aims g) Prod.fst (fun _ _ => rfl) p (s, [])]
        refine look_inv (fun ρ t => Sane κ Q ρ t.1 ∧ J g ρ t.1 ∧ (P t.1.2 → ∃ b ∈ t.2, b.2 ∈ b.1.2.2)) (fun _ t i => ?_)
          (fun ρ x t o ⟨a, b, i⟩ => ⟨a.step F g o, keep g ρ _ x a b o, fun z => ?_⟩) tame ⟨sane, j g, fun z => absurd z n⟩
        · by_cases z : P t.1.2
          · obtain ⟨⟨⟨h, y, S⟩, a⟩, m, i⟩ := i.2.2 z
            exact (ind_le_one _).trans ((ind_pos ⟨S, a, m, i⟩).ge.trans (ENNReal.le_tsum (f := (φ · t)) (h, y)))
          · exact (ind_neg z).trans_le zero_le
        · rcases cover g ρ _ x a b o z with z | ⟨b, m, z⟩
          · obtain ⟨b, m, z⟩ := i z; exact ⟨b, List.mem_append_right _ m, z⟩
          · exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨b, m, rfl⟩), z⟩
    _ ≤ run Spot.law (looking (aiming F aims)) p (s, []) fun t => ∑' z, ψ z t := by
        rw [run_tsum, run_tsum]
        refine ENNReal.tsum_le_tsum fun ⟨h, y⟩ => run_redraw nd nd (cell h y) fun g => ?_
        simp only [ev_looking, ev_aiming]
        refine (mean_mono _ fun a _ => aimed_update new h y a tame sane).trans ((mean_walk ..).trans_le (walk_mono (fun t => ?_) ..))
        simp only [ψ]
        induction t.2 with
        | nil => simp
        | cons b l ih =>
          refine (mean_mono _ fun a _ => (ind_mono (p' := (∃ S a', (⟨⟨h, y, S⟩, a'⟩ : Shot L kem) = b ∧ a ∈ S) ∨ _) fun ⟨S, a', m, i⟩ =>
            (List.mem_cons.1 m).imp (⟨S, a', ·, i⟩) (⟨S, a', ·, i⟩)).trans (ind_or_le ..)).trans ((mean_add ..).trans_le (add_le_add ?_ ih))
          by_cases e : ∃ S a', (⟨⟨h, y, S⟩, a'⟩ : Shot L kem) = b
          · obtain ⟨S, a', rfl⟩ := e
            exact (mean_mono _ fun a _ => ind_mono fun ⟨_, _, e, i⟩ => by cases e; exact i).trans (if_pos rfl).ge
          · exact (mean_le _ fun a _ => (ind_neg fun ⟨S, a', i, _⟩ => e ⟨S, a', i⟩).le).trans zero_le
    _ ≤ _ := run_le_const nd fun g => by
        have sum (l : List (Shot L kem)) : ∑' z : Label L kem.CT × PrfIn kem.CT,
            (l.map fun b => if z = (b.1.1, b.1.2.1) then b.1.weight else 0).sum = (l.map (·.1.weight)).sum := by
          induction l with
          | nil => simp
          | cons b l ih => simp only [List.map_cons, List.sum_cons, ENNReal.tsum_add, ih, tsum_ite_eq]
        rw [ev_looking, ev_aiming]
        refine look_bound (fun ρ' t => Sane κ Q ρ' t.1 ∧ J g ρ' t.1 ∧ (t.2.map (·.1.weight)).sum + ρ'.m * c ≤ ρ.m * c)
          (fun _ t i => (sum _).trans_le (le_self_add.trans i.2.2)) (fun ρ' x t o ⟨a, b, i⟩ => ⟨a.step F g o, keep g ρ' _ x a b o, ?_⟩)
          tame ⟨sane, j g, by simp⟩
        simp only [aimed, List.map_append, List.sum_append, List.map_map]
        refine le_trans ?_ i
        rw [add_comm (List.sum _), add_assoc]
        refine add_le_add_right ((add_le_add_left (weigh g ρ' _ x a b o) _).trans ?_) _
        rw [← add_mul, ← Nat.cast_add, show (ρ'.next x).m = ρ'.m - (!x.asks).toNat from rfl, Nat.add_sub_cancel' o.2.2.1]
end Graupel.Reshare.Moves.Rare.Fresh

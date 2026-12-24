import Glaze.Game.Quantum.Proof.Tosses.SettledBase
/-! # With no second opening, readers may be given the value that the last opening settles -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common Common.Hop Classical Finset
open Function hiding eval
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open Sessions.Desks (won good averages_won won_ne_top)
open scoped ENNReal
namespace Settling
variable {P : Plan} {Z : Type} {V : Z → Type} {σ : Source P V} {g : (z : Z) → V z} {z : State P}

/-- The state with no settled toss. -/
def bare (z : State P) : State P := { z with done := fun _ => none }
theorem answer_bare (x : Hash P) : answer σ (bare z) x = answer σ z x := by cases x <;> rfl
theorem total_bare {s k r} : ∀ l m, total σ (bare z) s k r l m = total σ z s k r l m
  | [], _ => rfl
  | j :: l, m => by simp only [total, total_bare l]; rfl
theorem twice_bare {s r} : ∀ l, twice σ (bare z) s r l = twice σ z s r l
  | [] => rfl
  | j :: l => by simp only [twice, twice_bare l]; rfl
theorem mean_fixed_map {α β : Type} (f : α → β) (p : Prog Z V α) (F : β → ℝ≥0∞) : mean (fixed g (f <$> p)) F = mean (fixed g p) fun a => F (f a) := by
  rw [fixed_map, mean_map]
theorem mean_fixed_bind {α β : Type} (p : Prog Z V α) (f : α → Prog Z V β) (F : β → ℝ≥0∞) :
    mean (fixed g (p >>= f)) F = mean (fixed g p) fun a => mean (fixed g (f a)) F := by rw [fixed_bind, mean_bind]
theorem mean_fixed_sample {α : Type} (p : PMF α) (F : α → ℝ≥0∞) : mean (fixed g (sample p : Prog Z V α)) F = mean p F :=
  congrArg (mean · F) (PMF.bind_pure p)
theorem mean_fixed_pure {α : Type} (a : α) (F : α → ℝ≥0∞) : mean (fixed g (pure a : Prog Z V α)) F = F a := mean_pure ..
theorem mean_quiet {α : Type} {p : Prog Z V α} (h : NoDraw p) (F : α → ℝ≥0∞) : mean (fixed g p) F = F (eval g p) := by rw [fixed_eval g h, mean_pure]
/-- A flag that is set stays, so the game is lost. -/
theorem lost (p : Prog (Call P) (Call.Ans P) Bool) (z : State P) {b : Prop} (hb : b) :
    val (fun x s => fixed g (flagged σ x s)) (good (¬ ·.2)) p (z, b) = 0 := by
  refine le_zero_iff.1 ((val_le_falls (fun s : State P × Prop => ind (¬ s.2)) (fun a s => ind_mono And.right) (fun x s => ?_) p _).trans_eq (ind_neg (not_not.2 hb)))
  rw [Hop.avg_eq_mean]
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  iterate 3 exact (mean_fixed_map ..).trans_le (mean_le _ fun _ _ => le_rfl)
  exact (mean_fixed_bind ..).trans_le (mean_le _ fun _ _ => (mean_fixed_map ..).trans_le (mean_le _ fun _ _ => ind_mono fun h u => h (.inl u)))
/-- The pad that a uniform total gives is uniform. -/
def naming (c : P.Fp × P.W) (o : P.M) : P.M ≃ P.W := (Equiv.subRight o).trans (P.enc.trans (Equiv.subLeft c.2))
variable (q : Quiet σ) (fac : ∀ a r, (eval g (σ.com a r)).2 = eval g (σ.pad a (eval g (σ.com a r)).1))
include q
theorem step_open (I : Inv σ g z) {s j k c} (h : z.vowed (s, j) = some (c, none)) (F F' : P.Rnd × State P → ℝ≥0∞)
    (hF : ∀ r z', Inv σ g z' → F (r, bare z') ≤ F' (r, z')) :
    (mean (Common.unif P.Rnd) fun r => mean (Common.unif P.W) fun pad => F (r, bare (shown z s j k c r pad))) ≤
      mean (fixed g (settling σ false false s j k c z)) F' := by
  rw [settling, mean_fixed_bind, mean_fixed_sample]
  refine mean_mono _ fun r _ => ?_
  by_cases last : Settles (shown z s j k c r 0) s k
  swap
  · rw [if_neg last, mean_fixed_map, mean_fixed_sample]; exact mean_mono _ fun pad _ => hF _ _ (I.show h r pad)
  rw [if_pos last, mean_fixed_bind, mean_quiet (quiet_pieces q z s k _), mean_fixed_bind, mean_fixed_sample,
    ← mean_unif_congr (naming c (eval g (pieces σ z s k (((P.who s).erase j).sort (· ≤ ·)))))]
  refine mean_mono _ fun m _ => (hF r _ (I.settle h last m)).trans_eq ?_
  generalize eval g (pieces σ z s k (((P.who s).erase j).sort (· ≤ ·))) = o
  generalize shown z s j k c r (named c o m) = z'
  by_cases e : P.seeded s <;>
    simp only [e, Bool.false_eq_true, if_false, if_true, false_and, mean_fixed_bind, mean_fixed_pure, expand, eval_bind, eval_map, eval_pure,
      mean_quiet (quiet_answer q z' (.toss s m)), mean_quiet (quiet_answer q z' (.crs m))]
include fac
theorem step (x : Call P) (I : Inv σ g z) (b : Prop) (F : x.Ans × State P × Prop → ℝ≥0∞) (F' : x.Ans × State P → ℝ≥0∞)
    (hF : ∀ r z' b, Inv σ g z' → F (r, bare z', b) ≤ F' (r, z')) (dead : ∀ r z' (b : Prop), b → F (r, z', b) = 0) :
    mean (fixed g (flagged σ x (bare z, b))) F ≤ mean (fixed g (staged σ false false x z)) F' := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · simp only [flagged, veiled, staged, host, mean_fixed_map, answer_bare]
    exact mean_mono _ fun y _ => hF _ _ _ I
  · simp only [flagged, veiled, staged, host, mean_fixed_map, show (bare z).vowed = z.vowed from rfl]
    rcases e : z.vowed (s, j) with _ | c
    swap; · exact (mean_fixed_pure ..).trans_le ((hF _ _ _ I).trans_eq (mean_fixed_pure ..).symm)
    by_cases l : j ∈ P.late s
    · simp only [l, Bool.false_eq_true, not_true, or_self, if_false, mean_fixed_map]
      exact mean_mono _ fun _ _ => hF _ _ _ (I.vow e (by simpa using l))
    · simp only [l, not_false_eq_true, or_true, if_true, vow, mean_fixed_bind, mean_fixed_pure, answer_bare]
      exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => hF _ _ _ (I.vow e (by simpa using l))
  · simp only [flagged, veiled, staged, mean_fixed_map, show (bare z).vowed = z.vowed from rfl]
    rcases e : z.vowed (s, j) with _ | ⟨c, _ | r⟩
    · exact (mean_fixed_pure ..).trans_le ((hF _ _ _ I).trans_eq (mean_fixed_pure ..).symm)
    · refine le_of_eq_of_le ?_ (step_open q I e (fun y => F (y.1, y.2, b)) F' fun r z' => hF r z' b)
      simp only [mean_fixed_bind, mean_fixed_sample, mean_fixed_pure]; rfl
    · exact (mean_fixed_pure ..).trans_le ((hF _ _ _ I).trans_eq (mean_fixed_pure ..).symm)
  · simp only [flagged, veiled, staged, host, mean_fixed_map, mean_fixed_bind, total_bare, twice_bare,
      mean_quiet (quiet_twice q z s r _), mean_quiet (quiet_total q z s k r _ _), show (bare z).done s = none from rfl]
    by_cases hb : eval g (twice σ z s r ((P.who s).sort (· ≤ ·)))
    · exact (mean_le _ fun _ _ => (dead _ _ _ (.inr hb)).le).trans zero_le
    rcases ht : eval g (total σ z s k r ((P.who s).sort (· ≤ ·)) 0) with _ | m
    · simp only [mean_fixed_pure]; exact hF _ _ _ I
    have same : (mean (fixed g (some <$> expand σ (bare z) s m)) fun a => F (a, bare z, b ∨ eval g (twice σ z s r ((P.who s).sort (· ≤ ·))))) ≤
        mean (fixed g (some <$> expand σ z s m)) fun a => F' (a, z) := mean_mono _ fun _ _ => hF _ _ _ I
    rcases hd : z.done s with _ | ⟨k', v⟩
    · exact same
    dsimp only
    split_ifs with c
    · subst c
      refine same.trans_eq ?_
      rw [mean_fixed_map, mean_quiet (quiet_expand q z s m), read_done fac I hd ht hb, mean_fixed_pure]
    · exact same
theorem val_le (p : Prog (Call P) (Call.Ans P) Bool) : ∀ z b, Inv σ g z →
    val (fun x s => fixed g (flagged σ x s)) (good (¬ ·.2)) p (bare z, b) ≤ val (fun x s => fixed g (staged σ false false x s)) (good fun _ => True) p z := by
  induction p with
  | ret a => exact fun z b _ => by rw [val_ret, val_ret]; exact ind_mono fun h => ⟨h.1, trivial⟩
  | draw l k ih => exact fun z b I => by rw [val_draw, val_draw]; exact mean_mono _ fun a _ => ih a z b I
  | ask x k ih =>
    intro z b I
    rw [val_ask, val_ask]
    exact step q fac x I b _ _ (fun r z' b => ih r z' b) fun r z' b hb => lost (k r) z' hb
end Settling
theorem settled : Settled := fun P _ _ B _ _ _ _ => by
  show (game₃ P).chance B ≤ (gameAt P false false).chance B
  rw [game₃, gameAt, Moment.chance_box, Moment.chance_box]
  refine ENNReal.toReal_mono won_ne_top ((averages_won ..).le' (averages_won ..) fun g => ?_)
  exact Settling.val_le (σ := points P) ⟨fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩ (fun _ _ => rfl) (B ()) (.init P) False
    Settling.inv_init
end Glaze.Game.Quantum.Tossing

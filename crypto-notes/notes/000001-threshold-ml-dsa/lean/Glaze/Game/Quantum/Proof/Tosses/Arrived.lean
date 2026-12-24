import Glaze.Game.Quantum.Proof.Tosses.Plan
/-! # The last game is the ideal host: a uniform total with its pad is a uniform pad with its total -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Arriving
open Common hiding box
open Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses Sessions.Desks
open scoped ENNReal
variable {P : Plan} {Z α β : Type} {V : Z → Type} {σ : Source P V} {g : (z : Z) → V z}

/-! ## Only late holders wait to open -/
theorem leaves_all {E : β → Prop} {f : α → Prog Z V β} (h : ∀ a, Leaves E (f a)) (p : Prog Z V α) : Leaves E (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask z k ih => exact ih
theorem leaves_fixed {E : α → Prop} {p : Prog Z V α} (h : Leaves E p) : ∀ a ∈ (fixed g p).support, E a := by
  induction p with
  | ret a => intro b hb; cases (PMF.mem_support_pure_iff ..).1 hb; exact h
  | draw q k ih => intro b hb; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih y (h y) b hb
  | ask z k ih => exact ih _ (h _)
def Waits (z : State P) : Prop := ∀ s j c, z.vowed (s, j) = some (c, none) → j ∈ P.late s
theorem Waits.put {z z' : State P} (w : Waits z) {s j c o} (e : z'.vowed = update z.vowed (s, j) (some (c, o))) (l : o = none → j ∈ P.late s) : Waits z' := by
  intro s' j' c' h
  rw [e] at h
  by_cases a : (s', j') = (s, j)
  · cases a; rw [update_self] at h; cases h; exact l rfl
  · rw [update_of_ne a] at h; exact w _ _ _ h
theorem waits_host (x : Call P) {z : State P} (w : Waits z) : Leaves (Waits ·.2) (host σ false x z) := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact leaves_map _ fun _ => w
  · simp only [host]
    rcases z.vowed (s, j) with _ | c
    · dsimp only
      by_cases l : j ∈ P.late s
      · rw [if_neg (by simpa using l)]
        exact leaves_map _ fun c => w.put (c := c) (o := none) rfl fun _ => l
      · rw [if_pos (.inr l)]
        refine leaves_all (fun x => leaves_all (fun r => leaves_all (fun y => ?_) _) _) _
        exact w.put (o := some r) rfl nofun
    · exact w
  · simp only [host]
    rcases z.vowed (s, j) with _ | ⟨c, _ | r⟩
    · exact w
    · refine leaves_all (fun v => leaves_all (fun u => leaves_all (fun r => leaves_all (fun pad => ?_) _) _) _) _
      have a : Waits (shown z s j k c r pad) := w.put (o := some r) rfl nofun
      dsimp only
      by_cases l : Settles (shown z s j k c r pad) s k
      · rw [if_pos l]; refine leaves_all (fun m => ?_) _; exact a
      · rw [if_neg l]; exact a
    · exact w
  · exact leaves_map _ fun _ => w

/-! ## Pieces at fixed oracles -/
/-- The piece of `j`, if `d` gives the pads of fingerprints. -/
def part (d : P.S × P.Id → P.Fp → P.W) (z : State P) (s : P.S) (k : P.κ) (j : P.Id) : P.M := P.enc.symm ((P.list s k j).2 -
  (((z.vowed (s, j)).bind (·.2)).bind fun r => z.com (s, j, r)).elim (d (s, j) (P.list s k j).1) (·.2))
variable {d : P.S × P.Id → P.Fp → P.W} (hd : ∀ a f, fixed g (σ.pad a f) = .pure (d a f))
include hd
theorem fixed_piece (z : State P) (s k j) : fixed g (piece σ z s k j) = .pure (part d z s k j) := by
  simp only [piece, part, fixed_map]
  cases ((z.vowed (s, j)).bind (·.2)).bind fun r => z.com (s, j, r)
  exacts [by rw [Option.elim, hd, PMF.pure_map]; rfl, PMF.pure_map ..]
theorem fixed_pieces (z : State P) (s k) : ∀ l, fixed g (pieces σ z s k l) = .pure (l.map (part d z s k)).sum
  | [] => rfl
  | j :: l => by
    rw [pieces, fixed_bind, fixed_piece hd, PMF.pure_bind, fixed_map, fixed_pieces z s k l, PMF.pure_map, List.map_cons, List.sum_cons]
theorem fixed_sorted (z : State P) (s k) (S : Finset P.Id) : fixed g (pieces σ z s k (S.sort (· ≤ ·))) = .pure (∑ i ∈ S, part d z s k i) := by
  rw [fixed_pieces hd, ((sort_perm_toList ..).map _).sum_eq, Finset.sum_map_toList]
omit hd
variable {z : State P} {s : P.S} {j : P.Id} {k : P.κ} {c : P.Fp × P.W}
theorem settles_shown (r r' pad pad') : Settles (shown z s j k c r pad) s k ↔ Settles (shown z s j k c r' pad') s k :=
  forall₂_congr fun i _ => by by_cases e : i = j <;> simp [shown, e]
theorem sum_shown (l : j ∈ P.late s) {r pad} (h : Settles (shown z s j k c r pad) s k) :
    ∑ i ∈ P.who s, part d (shown z s j k c r pad) s k i = ∑ i ∈ (P.who s).erase j, part d z s k i + P.enc.symm (c.2 - pad) := by
  have e : c = P.list s k j := by simpa [shown] using (h j l).2
  rw [← sum_erase_add _ _ (P.among s l)]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have ne := ne_of_mem_erase hi
    simp [part, shown, ne]
  · simp [part, shown, ← e]
/-- Totals and pads match one to one. -/
def naming (c : P.Fp × P.W) (o : P.M) : P.M ≃ P.W := ((Equiv.subRight o).trans P.enc).trans (Equiv.subLeft c.2)
theorem mean_four {A B C D : Type} (p : PMF A) (q : PMF B) (p' : PMF C) (q' : PMF D) (G : A → B → C → D → ℝ≥0∞) :
    (mean p' fun v => mean q' fun u => mean p fun r => mean q fun m => G r m v u) =
      mean p fun r => mean q fun m => mean p' fun v => mean q' fun u => G r m v u := by
  simp only [mean_comm q' p, mean_comm p' p, mean_comm q' q, mean_comm p' q]
theorem fixed_once (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
theorem fixed_draw (p : PMF α) (f : α → Prog Z V β) : fixed g (sample p >>= f) = p.bind fun a => fixed g (f a) := rfl
include hd in
theorem mean_settling (l : j ∈ P.late s) (F : P.Rnd × State P → ℝ≥0∞) : mean (fixed g (settling σ true true s j k c z)) F =
    mean (fixed g (sample P.μ >>= fun v => sample P.ν >>= fun u => Tossing.opening σ s j k c v u z)) F := by
  simp only [settling, Tossing.opening, fixed_draw, mean_bind]
  by_cases h : Settles (shown z s j k c default 0) s k
  · have h' (r pad) := (settles_shown default r 0 pad).1 h
    simp only [if_pos (h' _ _), fixed_bind, fixed_sorted hd, PMF.pure_bind, sum_shown l (h' _ _), fixed_pure, mean_pure, if_true]
    generalize ∑ i ∈ (P.who s).erase j, part d z s k i = o
    simp only [← mean_unif_congr (naming c o)]
    rw [mean_four]
    have e (m : P.M) : o + P.enc.symm (c.2 - naming c o m) = m := by simp [naming]
    simp only [e, mean_bind, fixed_once]
    refine congrArg _ (funext fun r => congrArg _ (funext fun m => congrArg _ (funext fun v => ?_)))
    by_cases a : P.seeded s
    · simp only [a, if_true, fixed_draw, mean_bind, fixed_pure, true_and, mean_pure]; rfl
    · simp only [a, if_false, pure_bind, fixed_pure, mean_pure, false_and, and_false, mean_const]; rfl
  · have h' (r pad) := mt (settles_shown r default pad 0).1 h
    simp only [if_neg (h' _ _), fixed_map, mean_map, fixed_pure, mean_pure, mean_const, fixed_once]
end Arriving
open Common hiding box
open Common.Hop Arriving Sessions.Desks
theorem arrived : Arrived := fun P _ _ B _ _ _ _ => by
  refine (Moment.chance_box ..).trans_le (le_of_le_of_eq (ENNReal.toReal_mono won_ne_top ?_) (Moment.chance_box ..).symm)
  refine (averages_won ..).le' (averages_won ..) fun g => val_le_rel (fun s t => s = t ∧ Waits s) (fun _ _ _ e => e.1 ▸ le_rfl) ?_ _ _ _ ⟨rfl, nofun⟩
  rintro x z _ F F' ⟨rfl, w⟩ hF
  have e : Common.avg (fixed g (staged (points P) true true x z)) F = Common.avg (fixed g (host (points P) false x z)) F := by
    rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
    iterate 2 rfl
    swap; · rfl
    simp only [staged, host]
    rcases e : z.vowed (s, j) with _ | ⟨c, _ | r⟩
    exacts [rfl, mean_settling (d := fun a f => g (.pad a f)) (fun _ _ => rfl) (w _ _ _ e) F, rfl]
  exact e.trans_le (avg_le_avg fun r hr => hF r.1 r.2 r.2 ⟨rfl, leaves_fixed (waits_host x w) r hr⟩)
end Glaze.Game.Quantum.Tossing

import MoulinTables.Proof.Keys.Hosts
import MoulinTables.Proof.Two.Floor
import MoulinTables.Proof.Two.Figures

/-! # Many keys: the chances add -/
noncomputable section
namespace MoulinTables.Keys
open Common Common.KeyOnly Function Classical
open MoulinCores (Costs costs_iff)
open scoped ENNReal
variable {G : ℕ} (s : Fin G → Setup)

abbrev States := (g : Fin G) → (s g).State
/-- All keys. -/
def allHost (key : Fin G → Key) : (x : Bytes ⊕ (g : Fin G) × (s g).Call) → States s →
    P (Two (fun _ => Out) (fun x => (s x.1).Reply x.2) x × States s)
  | .inl x, st => (·, st) <$> call x
  | .inr x, st => (fun r => (r.1, update st x.1 r.2)) <$> (s x.1).whole (key x.1) x.2 (st x.1)
/-- All keys but `g`. -/
def otherHost (g : Fin G) (key : Fin G → Key) : (x : Bytes ⊕ (g : Fin G) × (s g).Call) → States s →
    Prog (Bytes ⊕ (s g).Call) (Two (fun _ => Out) (s g).Reply) (Two (fun _ => Out) (fun x => (s x.1).Reply x.2) x × States s)
  | .inl x, st => (·, st) <$> call (R := Two (fun _ => Out) (s g).Reply) (.inl x)
  | .inr ⟨j, x⟩, st => if e : j = g then (fun r => (by subst e; exact r, st)) <$>
        call (R := Two (fun _ => Out) (s g).Reply) (.inr (e ▸ x)) else
      (fun r => (r.1, update st j r.2)) <$> ((s j).whole (key j) x (st j)).via fun y => call (R := Two (fun _ => Out) (s g).Reply) (.inl y)

theorem gameKeyed_eq (A : Keyed s) : gameKeyed s A = (do
    let key ← sample (each G fun _ => ideal Stock.key); let r ← A.serve (allHost s key) fun g => (s g).start
    won (s r.1.1) (key r.1.1) r.1.2 (r.2 r.1.1)) := by
  unfold gameKeyed
  refine congrArg _ (funext fun key => ?_)
  congr 2
theorem atKey_eq (g : Fin G) (A : Keyed s) : atKey s g A = (do
    let key ← sample (each G fun _ => ideal Stock.key); (·.1.2) <$> A.serve (otherHost s g key) fun g => (s g).start) := by
  unfold atKey
  refine congrArg _ (funext fun key => ?_)
  congr 2

variable (H : Bytes → Out) (A : Keyed s)
/-- The run of the adversary against the key `g` is the run with all keys. -/
theorem run_key (g : Fin G) (k : Fin G → Key) (k₀ : Key) :
    (fixed (V := fun _ => Out) H ((A.serve (otherHost s g k) fun g => (s g).start).serve (oneHost (s g) k₀) (s g).start)).map
      (fun r => (r.1.1, update r.1.2 g r.2)) =
    fixed (V := fun _ => Out) H (A.serve (allHost s (update k g k₀)) fun g => (s g).start) := by
  rw [fixed_lawWith]
  refine (serve_onto (g := H) _ (otherHost s g k) (allHost s (update k g k₀)) (fun s t => update s g t)
    (fun _ _ => True) ?_ A _ (s g).start trivial).1.trans (by rw [update_eq_self])
  rintro (x | ⟨j, c⟩) u t -
  · rw [← fixed_lawWith]
    exact ⟨PMF.pure_map .., fun _ _ => trivial⟩
  · refine ⟨?_, fun _ _ => trivial⟩
    rw [← fixed_lawWith, otherHost, allHost, fixed_map]
    by_cases e : j = g
    · subst e
      rw [dif_pos rfl, update_self, update_self, serve_map, serve_call, fixed_map, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun r => by simp only [comp_apply, update_idem])
    · rw [dif_neg e, update_of_ne e, update_of_ne e, ← via_map, passes, fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun r => by simp only [comp_apply, update_comm e])

theorem fixed_keys : fixed (V := fun _ => Out) H (gameKeyed s A) True ≤
    ∑ g, fixed (V := fun _ => Out) H ((s g).game (atKey s g A)) True := by
  have one (g : Fin G) (k₀ : Key) : mean (fixed (V := fun _ => Out) H ((atKey s g A).serve (oneHost (s g) k₀) (s g).start))
      (fun r => fixed (V := fun _ => Out) H (won (s g) k₀ r.1 r.2) True) =
      mean (each G fun _ => ideal Stock.key) fun k =>
        mean (fixed (V := fun _ => Out) H (A.serve (allHost s (update k g k₀)) fun g => (s g).start)) fun r =>
          fixed (V := fun _ => Out) H (won (s g) k₀ r.1.2 (r.2 g)) True := by
    rw [atKey_eq]
    show mean (PMF.bind _ fun k => fixed H (Prog.serve _ ((·.1.2) <$> A.serve (otherHost s g k) _) _)) _ = _
    simp only [mean_bind]
    refine mean_congr _ fun k _ => ?_
    rw [← run_key, KeyOnly.mean_map', serve_map, fixed_map, KeyOnly.mean_map']
    simp only [update_self]
  simp only [gameKeyed_eq, game_whole, fixed_bind, fixed_sample, bind_true, one]
  refine le_trans (mean_mono _ fun k _ => mean_mono _ fun r _ => Finset.single_le_sum
    (f := fun g => fixed (V := fun _ => Out) H (won (s g) (k g) r.1.2 (r.2 g)) True) (fun _ _ => zero_le) (Finset.mem_univ r.1.1)) ?_
  simp only [mean_sum]
  refine Finset.sum_le_sum fun g _ => le_of_eq ?_
  rw [mean_each_update _ g]; simp only [update_self]

/-- All lists of all keys are short. -/
def AllShort (st : States s) : Prop := ∀ g, Short (s g) (st g)
def refuseAll (x : (g : Fin G) × (s g).Call) : (s x.1).Reply x.2 := refuse (s x.1) x.2
theorem allShort_update {st : States s} (i : AllShort s st) {j : Fin G} {t : (s j).State} (h : Short (s j) t) : AllShort s (update st j t) := fun g => by
  by_cases e : g = j
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact i g
theorem all_keeps (key) (x st) (i : AllShort s st) : Leaves (AllShort s ·.2) (allHost s key x st) := by
  rcases x with x | ⟨j, x⟩
  · exact fun _ => i
  · exact leaves_mapped (whole_kept _ 0 _ x _ (i j)).2 fun _ h => allShort_update s i h
theorem other_keeps (g key) (x st) (i : AllShort s st) : Leaves (AllShort s ·.2) (otherHost s g key x st) := by
  rcases x with x | ⟨j, x⟩
  · exact fun _ => i
  · rw [otherHost]
    split
    · exact fun _ => i
    · exact leaves_mapped (leaves_via (whole_kept _ 0 _ x _ (i j)).2 _) fun _ h => allShort_update s i h
/-- The other keys cost at most the price of one call, or of 544 calls of the hash. -/
theorem costs_other (g : Fin G) {c : Bytes ⊕ (s g).Call → ℕ} {j n : ℕ} (hj : ∀ x, c (.inl x) ≤ j) (h4 : 544 * j ≤ n) (hn : ∀ x, c (.inr x) ≤ n)
    (key : Fin G → Key) (x : (g : Fin G) × (s g).Call) (st : States s) (i : AllShort s st) : Costs c (otherHost s g key (.inr x) st) n := by
  obtain ⟨l, x⟩ := x
  rw [otherHost]
  split
  · exact Costs.map (Costs.call (hn _))
  · exact Costs.map (Costs.via (c := fun _ => j) (fun _ => Costs.call (hj _)) ((whole_kept _ j _ x _ (i l)).1.le h4))

end MoulinTables.Keys

namespace MoulinTables
open Common Common.KeyOnly Keys
open MoulinCores (Costs costs_iff bits)

theorem eachKey : EachKey := by
  intro G s A
  refine ⟨MoulinCores.Profiles.lift_sum _ _ fun H => fixed_keys s H A, fun h m hl hr g => ?_⟩
  rw [atKey_eq]
  refine ⟨costs_iff.1 fun key _ => ?_, costs_iff.1 fun key _ => ?_⟩
  · refine (Counted.serve_kept (I := AllShort s) ?_ (Costs.two hl hr 1 544) _ fun g => short_start _).map.le (by omega)
    rintro (x | x) st i
    · exact ⟨(Costs.call le_rfl).map, other_keeps s g key _ _ i⟩
    · exact ⟨costs_other s g (j := 1) (fun _ => le_rfl) le_rfl (fun _ => Nat.zero_le _) key x st i, other_keeps s g key _ _ i⟩
  · refine (Counted.serve_kept (I := AllShort s) ?_ (Costs.two hl hr 0 1) _ fun g => short_start _).map.le (by omega)
    rintro (x | x) st i
    · exact ⟨(Costs.call le_rfl).map, other_keeps s g key _ _ i⟩
    · exact ⟨costs_other s g (j := 0) (fun _ => le_rfl) (by omega) (fun _ => le_rfl) key x st i, other_keeps s g key _ _ i⟩

theorem unforgeableKeyed (h₃ : Unforgeable) (n₃ : InNumbers) (h₂ : Two.Unforgeable) (n₂ : Two.InNumbers) : UnforgeableKeyed := by
  intro G s A h m ok hl hr h' y
  obtain ⟨a, b⟩ := eachKey G s A
  have one (t : Setup) (B : t.Adversary) (o : t.Ok) (l : Law.Calls Sum.isLeft B h') (r : Law.Calls Sum.isRight B m) :
      let y : ℝ := World.rom.nma65 true (t.forger B) + (h' + 2 ^ 18 * (m + 1)) ^ 2 * bits 512
      Pr (t.game B) ≤ t.row.floor t.tries h' m + t.factor * y ^ (1 - 1 / 256 : ℝ) ∧
      ∀ a : ℝ, Pr (t.game B) ≤ t.row.floor t.tries h' m + 2 ^ (t.extra + a / 256) * max y (bits a) := by
    cases t with
    | three p C C' Q => exact ⟨h₃ p C C' Q B h' m o.1 o.2.1 o.2.2.1 o.2.2.2 ⟨l, r⟩, fun a => n₃ p C C' Q B h' m a o.1 o.2.1 o.2.2.1 o.2.2.2 ⟨l, r⟩⟩
    | two p C C' Q => exact ⟨h₂ p C C' Q B h' m o.1 o.2.1 o.2.2.1 o.2.2.2 ⟨l, r⟩, fun a => n₂ p C C' Q B h' m a o.1 o.2.1 o.2.2.1 o.2.2.2 ⟨l, r⟩⟩
  exact ⟨a.trans (Finset.sum_le_sum fun g _ => (one _ _ (ok g) (b h m hl hr g).1 (b h m hl hr g).2).1),
    fun x => a.trans (Finset.sum_le_sum fun g _ => (one _ _ (ok g) (b h m hl hr g).1 (b h m hl hr g).2).2 x)⟩

end MoulinTables

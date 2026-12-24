import LateApproval.Statement.Keys
import LateApproval.Proof.Gate
import MoulinTables.Proof.Keys.Hosts

/-! # Many keys: the chances add -/
noncomputable section
namespace LateApproval.Keys
open Common Common.KeyOnly Function Classical
open MoulinTables (Setup)
open MoulinTables.Keys (leaves_mapped Short short_start)
open MoulinCores (Costs costs_iff)
open scoped ENNReal

/-! ## One key -/
theorem whole_eq (key : Key) (s : Setup) (x : Call s) (t : State s) : whole key s x t =
    (fun r => (r.1.1, r.1.2, r.2)) <$> ((door s).step (.inr x) t.1).serve (MoulinTables.Keys.oneHost s key) t.2 := by
  unfold whole
  congr 2
theorem whole_kept (key : Key) (j : ℕ) (s : Setup) (x : Call s) (t : State s) (i : Short s t.2) :
    Costs (fun _ => j) (whole key s x t) (544 * j) ∧ Leaves (Short s ·.2.2) (whole key s x t) := by
  rw [whole_eq]
  rcases x with x | a
  · rcases (door s).step_cases x t.1 with ⟨-, e⟩ | ⟨y, -, -, e⟩ <;> rw [e]
    · have := MoulinTables.Keys.whole_kept key j s x t.2 i
      rw [serve_map, serve_call]
      exact ⟨this.1.map.map, leaves_mapped (leaves_mapped this.2 fun _ h => h) fun _ h => h⟩
    · exact ⟨trivial, i⟩
  · exact ⟨trivial, i⟩
/-- One key behind its gate, with the hash beside it. -/
def oneHost (s : Setup) (key : Key) : (x : Bytes ⊕ Call s) → State s → P (Two (fun _ => Out) (Reply s) x × State s)
  | .inl x, t => (·, t) <$> call x
  | .inr x, t => whole key s x t
/-- The win. -/
def won (ν : Notion) (s : Setup) (key : Key) (a : Bytes × Sig) (t : State s) : P Prop := do
  pure ((← accepts call 55 key.pub.pk a.1 a.2) ∧ New ν s t a.1)
theorem gated_whole {α : Type} (s : Setup) (key : Key) (A : Announcer (profile s) s.Reply α) :
    ((door s).gated A).serve (MoulinTables.Keys.oneHost s key) s.start =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> A.serve (oneHost s key) ({}, s.start) := by
  rw [Door.gated, serve_serve_pair]
  congr 2
  funext x u
  rcases x with x | x
  · rfl
  · exact (whole_eq ..).symm
theorem game_whole (ν : Notion) : ∀ (s : Setup) (A : Announcer (profile s) s.Reply (Bytes × Sig)), game ν s A = (do
    let key ← sample (ideal Stock.key); let r ← A.serve (oneHost s key) ({}, s.start); won ν s key r.1 r.2)
  | .three p C C' Q, A => by
    show Three.game C C' Q ν A = _
    unfold Three.game MoulinTables.around
    refine congrArg _ (funext fun key => ?_)
    have e := gated_whole (.three p C C' Q) key A
    rw [serve_serve_pair, bind_map_left]
    refine (congrArg (· >>= _) (Eq.trans ?_ e)).trans ((bind_map_left ..).trans rfl)
    congr 1
    funext x u
    rcases x with x | x <;> rfl
  | .two p C C' Q, A => by
    show Two.game C C' Q ν A = _
    unfold Two.game MoulinTables.Two.around
    refine congrArg _ (funext fun key => ?_)
    have e := gated_whole (.two p C C' Q) key A
    rw [serve_serve_pair, bind_map_left]
    refine (congrArg (· >>= _) (Eq.trans ?_ e)).trans ((bind_map_left ..).trans rfl)
    congr 1
    funext x u
    rcases x with x | x <;> rfl
theorem passes {α : Type} (s : Setup) (k : Key) (x : P α) (t) :
    (x.via fun y => call (R := Two (fun _ => Out) (Reply s)) (.inl y)).serve (oneHost s k) t = (·, t) <$> x := by
  induction x with
  | ret a => rfl
  | draw x f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)

/-! ## All keys -/
variable {G : ℕ} (s : Fin G → Setup)
abbrev States := (g : Fin G) → State (s g)
abbrev starts : States s := fun g => ({}, (s g).start)
def allHost (key : Fin G → Key) : (x : Bytes ⊕ (g : Fin G) × Call (s g)) → States s →
    P (Two (fun _ => Out) (fun x => Reply (s x.1) x.2) x × States s)
  | .inl x, st => (·, st) <$> call x
  | .inr x, st => (fun r => (r.1, update st x.1 r.2)) <$> whole (key x.1) (s x.1) x.2 (st x.1)
/-- All keys but one. -/
def otherHost (g : Fin G) (key : Fin G → Key) : (x : Bytes ⊕ (g : Fin G) × Call (s g)) → States s →
    Announcer (profile (s g)) (s g).Reply (Two (fun _ => Out) (fun x => Reply (s x.1) x.2) x × States s)
  | .inl x, st => (·, st) <$> call (R := Two (fun _ => Out) (Reply (s g))) (.inl x)
  | .inr ⟨j, x⟩, st => if e : j = g then (fun r => (by subst e; exact r, st)) <$>
        call (R := Two (fun _ => Out) (Reply (s g))) (.inr (e ▸ x)) else
      (fun r => (r.1, update st j r.2)) <$> (whole (key j) (s j) x (st j)).via fun y => call (R := Two (fun _ => Out) (Reply (s g))) (.inl y)
variable (ν : Notion)
theorem gameKeyed_eq (A : Keyed s) : gameKeyed s ν A = (do
    let key ← sample (each G fun _ => ideal Stock.key); let r ← A.serve (allHost s key) (starts s)
    won ν (s r.1.1) (key r.1.1) r.1.2 (r.2 r.1.1)) := by
  unfold gameKeyed
  refine congrArg _ (funext fun key => ?_)
  congr 2
theorem atKey_eq (g : Fin G) (A : Keyed s) : atKey s g A = (do
    let key ← sample (each G fun _ => ideal Stock.key); (·.1.2) <$> A.serve (otherHost s g key) (starts s)) := by
  unfold atKey
  refine congrArg _ (funext fun key => ?_)
  congr 2

variable (H : Bytes → Out) (A : Keyed s)
/-- The run of the adversary against one key is the run with all keys. -/
theorem run_key (g : Fin G) (k : Fin G → Key) (k₀ : Key) :
    (fixed (V := fun _ => Out) H ((A.serve (otherHost s g k) (starts s)).serve (oneHost (s g) k₀) ({}, (s g).start))).map
      (fun r => (r.1.1, update r.1.2 g r.2)) =
    fixed (V := fun _ => Out) H (A.serve (allHost s (update k g k₀)) (starts s)) := by
  rw [fixed_lawWith]
  refine (serve_onto (g := H) _ (otherHost s g k) (allHost s (update k g k₀)) (fun s t => update s g t)
    (fun _ _ => True) ?_ A _ (starts s g) trivial).1.trans (by rw [update_eq_self])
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

theorem fixed_keys : fixed (V := fun _ => Out) H (gameKeyed s ν A) True ≤
    ∑ g, fixed (V := fun _ => Out) H (game ν (s g) (atKey s g A)) True := by
  have one (g : Fin G) (k₀ : Key) : mean (fixed (V := fun _ => Out) H ((atKey s g A).serve (oneHost (s g) k₀) ({}, (s g).start)))
      (fun r => fixed (V := fun _ => Out) H (won ν (s g) k₀ r.1 r.2) True) =
      mean (each G fun _ => ideal Stock.key) fun k =>
        mean (fixed (V := fun _ => Out) H (A.serve (allHost s (update k g k₀)) (starts s))) fun r =>
          fixed (V := fun _ => Out) H (won ν (s g) k₀ r.1.2 (r.2 g)) True := by
    rw [atKey_eq]
    show mean (PMF.bind _ fun k => fixed H (Prog.serve _ ((·.1.2) <$> A.serve (otherHost s g k) _) _)) _ = _
    simp only [mean_bind]
    refine mean_congr _ fun k _ => ?_
    rw [← run_key, KeyOnly.mean_map', serve_map, fixed_map, KeyOnly.mean_map']
    simp only [update_self]
  simp only [gameKeyed_eq, game_whole, fixed_bind, fixed_sample, bind_true, one]
  refine le_trans (mean_mono _ fun k _ => mean_mono _ fun r _ => Finset.single_le_sum
    (f := fun g => fixed (V := fun _ => Out) H (won ν (s g) (k g) r.1.2 (r.2 g)) True) (fun _ _ => zero_le) (Finset.mem_univ r.1.1)) ?_
  simp only [mean_sum]
  refine Finset.sum_le_sum fun g _ => le_of_eq ?_
  rw [mean_each_update _ g]; simp only [update_self]
/-- **The chances add.** -/
theorem chances_add : Pr (gameKeyed s ν A) ≤ ∑ g, Pr (game ν (s g) (atKey s g A)) :=
  MoulinCores.Profiles.lift_sum _ _ fun H => fixed_keys s ν H A

/-! ## Counts -/
/-- All lists of all keys are short. -/
def AllShort (st : States s) : Prop := ∀ g, Short (s g) (st g).2
theorem other_keeps (g key) (x st) (i : AllShort s st) : Leaves (AllShort s ·.2) (otherHost s g key x st) := by
  rcases x with x | ⟨j, x⟩
  · exact fun _ => i
  · rw [otherHost]
    split
    · exact fun _ => i
    · refine leaves_mapped (leaves_via (whole_kept _ 0 _ x _ (i j)).2 _) fun r h g => ?_
      by_cases e : g = j
      · subst e; simpa only [update_self] using h
      · simpa only [update_of_ne e] using i g
/-- The other keys cost at most the price of one call, or of 544 calls of the hash. -/
theorem costs_other (g : Fin G) {c : Bytes ⊕ Call (s g) → ℕ} {j n : ℕ} (hj : ∀ x, c (.inl x) ≤ j) (h4 : 544 * j ≤ n) (hn : ∀ x, c (.inr x) ≤ n)
    (key : Fin G → Key) (x : (g : Fin G) × Call (s g)) (st : States s) (i : AllShort s st) : Costs c (otherHost s g key (.inr x) st) n := by
  obtain ⟨l, x⟩ := x
  rw [otherHost]
  split
  · exact Costs.map (Costs.call (hn _))
  · exact Costs.map (Costs.via (c := fun _ => j) (fun _ => Costs.call (hj _)) ((whole_kept _ j _ x _ (i l)).1.le h4))
theorem atKey_calls {h m : ℕ} (hl : Law.Calls Sum.isLeft A h) (hr : Law.Calls Sum.isRight A m) (g : Fin G) :
    Law.Calls (beside Sum.isLeft) (atKey s g A) (h + 544 * m) ∧ Law.Calls (beside Sum.isRight) (atKey s g A) m := by
  rw [atKey_eq]
  refine ⟨costs_iff.1 fun key _ => ?_, costs_iff.1 fun key _ => ?_⟩
  · refine (MoulinTables.Counted.serve_kept (I := AllShort s) ?_ (Costs.two hl hr 1 544) _ fun g => short_start _).map.le (by omega)
    rintro (x | x) st i
    · exact ⟨(Costs.call le_rfl).map, other_keeps s g key _ _ i⟩
    · exact ⟨costs_other s g (j := 1) (fun _ => le_rfl) le_rfl (by rintro (_ | _) <;> exact Nat.zero_le _) key x st i, other_keeps s g key _ _ i⟩
  · refine (MoulinTables.Counted.serve_kept (I := AllShort s) ?_ (Costs.two hl hr 0 1) _ fun g => short_start _).map.le (by omega)
    rintro (x | x) st i
    · exact ⟨(Costs.call le_rfl).map, other_keeps s g key _ _ i⟩
    · exact ⟨costs_other s g (j := 0) (fun _ => le_rfl) (by omega) (by rintro (_ | _); exacts [le_rfl, Nat.zero_le _]) key x st i,
        other_keeps s g key _ _ i⟩

end LateApproval.Keys

namespace LateApproval
open Common Common.KeyOnly Keys
open MoulinTables (Setup)

theorem eachKey : EachKey := fun _ s ν A => ⟨chances_add s ν A, fun _ _ hl hr => atKey_calls s A hl hr⟩
theorem unforgeableKeyed_of (calls : AddsNoCall) (h₃ : Three.Unforgeable) (h₂ : Two.Unforgeable) : UnforgeableKeyed := by
  intro G s ν A h m ok hl hr h' x
  have one (t : Setup) (B : Announcer (profile t) t.Reply (Bytes × Sig)) (o : t.Ok) (l : Law.Calls (beside Sum.isLeft) B h')
      (r : Law.Calls (beside Sum.isRight) B m) :
      Within (Pr (game ν t B)) 0 t.row t.tries h' m (World.rom.nma65 true (forger m t ((door t).shut B))) := by
    have l := (calls _ _ _ _ (door t) B _ _).1 l
    have r := (calls _ _ _ _ (door t) B _ _).1 r
    cases t with
    | three p C C' Q => exact h₃ p C C' Q ν B h' m o.1 o.2.1 o.2.2.1 o.2.2.2 ⟨l, r⟩
    | two p C C' Q => exact h₂ p C C' Q ν B h' m o.1 o.2.1 o.2.2.1 o.2.2.2 ⟨l, r⟩
  have each (g : Fin G) := one _ _ (ok g) (atKey_calls s A hl hr g).1 (atKey_calls s A hl hr g).2
  exact ⟨(chances_add s ν A).trans (Finset.sum_le_sum fun g _ => (each g).1.trans_eq (zero_add _)),
    fun a => (chances_add s ν A).trans (Finset.sum_le_sum fun g _ => ((each g).2 a).trans_eq (zero_add _))⟩

end LateApproval

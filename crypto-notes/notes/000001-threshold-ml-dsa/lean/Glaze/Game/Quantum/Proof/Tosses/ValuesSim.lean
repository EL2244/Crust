import Glaze.Game.Quantum.Proof.Tosses.ValuesStep
/-! # Values at totals: each step settles once, so its cells are fresh -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Valued
open Common Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open Sessions.Desks (Lock good)
open scoped ENNReal
variable {P : Plan} {τ : Type}

/-- All late holders of the step have opened. -/
def Over (z : State P) (s : P.S) : Prop := ∀ i ∈ P.late s, ∃ c r, z.vowed (s, i) = some (c, some r)
/-- Only late holders wait, and a holder with a view has opened. -/
structure Sound (z : State P) (D : Set P.S) : Prop where
  toss : z.toss = fun _ => none
  pending : ∀ s j c, z.vowed (s, j) = some (c, none) → j ∈ P.late s
  opened : ∀ s i, z.opened (s, i) ≠ none → ∃ c r, z.vowed (s, i) = some (c, some r)
  ended : ∀ s ∈ D, Over z s
variable {z : State P} {D : Set P.S}
theorem Sound.vowed (h : Sound z D) {s j c o} (e : z.vowed (s, j) = none) (l : o = none → j ∈ P.late s) :
    Sound { z with vowed := update z.vowed (s, j) (some (c, o)) } D := by
  have keep {p y} (u : z.vowed p = some y) : update z.vowed (s, j) (some (c, o)) p = some y := by
    rw [update_of_ne (by rintro rfl; simp [e] at u), u]
  refine ⟨h.toss, fun s' j' c' u => ?_, fun s' i u => ?_, fun s' m i hi => ?_⟩
  · by_cases q : (s', j') = (s, j)
    · cases q
      simp only [update_self, Option.some.injEq, Prod.mk.injEq] at u
      exact l u.2
    · exact h.pending s' j' c' (by simpa only [update_of_ne q] using u)
  · obtain ⟨c', r, u⟩ := h.opened s' i u; exact ⟨c', r, keep u⟩
  · obtain ⟨c', r, u⟩ := h.ended s' m i hi; exact ⟨c', r, keep u⟩
theorem Sound.shown (h : Sound z D) (s j k c r pad) : Sound (shown z s j k c r pad) D := by
  have keep {p} (u : ∃ c r, z.vowed p = some (c, some r)) : ∃ c' r', update z.vowed (s, j) (some (c, some r)) p = some (c', some r') := by
    by_cases q : p = (s, j)
    · exact ⟨c, r, by rw [q, update_self]⟩
    · rwa [update_of_ne q]
  refine ⟨h.toss, fun s' j' c' u => ?_, fun s' i u => ?_, fun s' m i hi => keep (h.ended s' m i hi)⟩
  · by_cases q : (s', j') = (s, j)
    · cases q; simp [Tossing.shown] at u
    · exact h.pending s' j' c' (by simpa only [Tossing.shown, update_of_ne q] using u)
  · by_cases q : (s', i) = (s, j)
    · exact ⟨c, r, by rw [q]; exact update_self ..⟩
    · exact keep (h.opened s' i (by simpa only [Tossing.shown, update_of_ne q] using u))
theorem Sound.fresh (h : Sound z D) {s j c} (e : z.vowed (s, j) = some (c, none)) : s ∉ D := fun m => by
  obtain ⟨c', r, u⟩ := h.ended s m j (h.pending s j c e)
  simp [e] at u
theorem Sound.settle (h : Sound z D) {s j k c r} (l : Settles (Tossing.shown z s j k c r 0) s k) (pad d) :
    Sound { Tossing.shown z s j k c r pad with toss := z.toss, done := d } (insert s D) := by
  have u := h.shown s j k c r pad
  refine ⟨h.toss, u.pending, u.opened, ?_⟩
  rintro s' (rfl | m)
  exacts [fun i hi => u.opened s' i (by rw [show (Tossing.shown z s' j k c r pad).opened (s', i) = _ from (l i hi).1]; simp), u.ended s' m]

variable {H : (c : Lot P) → τ → PMF (c.Ans × τ)} {g : (x : Bundle P) → x.Ans} {a : Bool} {R : τ → (P.S × P.M → Option P.V) → Set P.S → Prop}
variable (R) in
/-- The states agree but for the written values. -/
def Tied (u : State P × τ) (z' : State P) : Prop := ∃ w D, z' = { u.1 with toss := w } ∧ R u.2 w D ∧ Sound u.1 D
theorem both_lotting (fit : Fit H g a R) {t w} (r : R t w D) (h : Sound z D) {s j k c} (e : z.vowed (s, j) = some (c, none)) :
    Both (Tied R) (step H (lotting s j k c z) t) (fixed g (settling (bundles P) a false s j k c { z with toss := w })) := by
  rw [settling_eq, lotting]
  refine (Even.sample _).both fun x => ?_
  by_cases l : Settles (shown z s j k c x 0) s k
  swap
  · rw [if_neg l, if_neg (by exact l)]
    exact (Even.sample _).both_map fun pad => ⟨rfl, w, D, rfl, r, h.shown ..⟩
  rw [if_pos l, if_pos (by exact l)]
  refine (even_pieces fit s k _).both fun o => ?_
  obtain ⟨t', law, next⟩ := fit.lot t w D s r (h.fresh e)
  rw [step, lawWith_seq, law, PMF.bind_bind, PMF.map_bind, fixed_bind, show fixed g (sample (Common.unif P.M)) = Common.unif P.M from PMF.bind_pure _]
  refine Both.bind _ fun m => ?_
  have val : fixed (α := P.V) g (if a then sample P.μ else answer (bundles P) { z with toss := w } (.toss s m)) =
      if a then P.μ else .pure ((w (s, m)).getD (g (.toss s m))) := by
    cases a
    exacts [fixed_toss _ s m, PMF.bind_pure _]
  rw [fixed_bind, val, PMF.bind_map, PMF.map_bind]
  refine Both.bind _ fun v => ?_
  refine Even.both_map (t := t' m v) (.ite (even_crs (z := shown z s j k c x (named c o m)) (w := w) fit m) (.pure _)) fun u => ?_
  exact ⟨rfl, _, _, rfl, next m v, h.settle l _ _⟩
theorem both_step (fit : Fit H g a R) (x : Call P) (u : State P × τ) (z' : State P) (tied : Tied R u z') :
    Both (Tied R) (Common.under H naming x u) (fixed g (staged (bundles P) a false x z')) := by
  obtain ⟨z, t⟩ := u
  obtain ⟨w, D, rfl, r, h⟩ := tied
  dsimp only at r h
  have same : Tied R (z, t) { z with toss := w } := ⟨w, D, rfl, r, h⟩
  show Both _ (step H (naming x z) t) _
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, o⟩
  · refine Even.both_map (p := answer src z x) (p' := answer (bundles P) { z with toss := w } x) ?_ fun _ => ⟨rfl, same⟩
    cases x
    exacts [even_commit fit .., even_toss fit h.toss r .., even_crs fit _]
  · simp only [naming, staged, host]
    rcases e : z.vowed (s, j) with _ | c
    swap; · exact both_pure same
    dsimp only
    by_cases l : false = true ∨ j ∉ P.late s
    · rw [if_pos l, if_pos l]
      exact (Even.sample _).both fun x => (Even.sample _).both fun y => (even_commit fit ..).both fun _ =>
        both_pure ⟨w, D, rfl, r, h.vowed e nofun⟩
    · rw [if_neg l, if_neg l]
      exact (Even.sample _).both_map fun c => ⟨rfl, w, D, rfl, r, h.vowed e fun _ => by simpa using l⟩
  · simp only [naming, staged]
    rcases e : z.vowed (s, j) with _ | ⟨c, _ | y⟩
    exacts [both_pure same, both_lotting fit r h e, both_pure same]
  · refine Even.both_map ((even_total fit s k o _ _).bind fun y => ?_) fun _ => ⟨rfl, same⟩
    rcases y with _ | m
    · exact .pure _
    show Even H g t (match some m, z.done s with | none, _ => _ | some m, some (k', v) => _ | some m, none => _)
      (match some m, z.done s with | none, _ => _ | some m, some (k', v) => _ | some m, none => _)
    rcases z.done s with _ | ⟨k', v⟩
    exacts [(even_expand fit h.toss r s m).map _, .ite (.pure _) ((even_expand fit h.toss r s m).map _)]
theorem sound_init : Sound (.init P) ∅ := ⟨rfl, nofun, fun _ _ u => absurd rfl u, nofun⟩
/-- The two hosts give one value. -/
theorem val_eq (fit : Fit H g a R) {t} (r : R t (fun _ => none) ∅) (p : Prog (Call P) (Call.Ans P) Bool) :
    val (Common.under H naming) (good fun _ => True) p (.init P, t) =
      val (fun x z => fixed g (staged (bundles P) a false x z)) (good fun _ => True) p (.init P) :=
  have first : Tied R (.init P, t) (.init P) := ⟨_, _, rfl, r, sound_init⟩
  le_antisymm (val_le_rel (fin := good fun _ => True) (fin' := good fun _ => True) (Tied R) (fun _ _ _ _ => le_rfl) (fun x u z' F F' k => (both_step fit x u z' k).1 F F') p _ _ first)
    (val_le_rel (fin := good fun _ => True) (fin' := good fun _ => True) (flip (Tied R)) (fun _ _ _ _ => le_rfl) (fun x z' u F F' k => (both_step fit x u z' k).2 F F') p _ _ first)
end Glaze.Game.Quantum.Tossing.Valued

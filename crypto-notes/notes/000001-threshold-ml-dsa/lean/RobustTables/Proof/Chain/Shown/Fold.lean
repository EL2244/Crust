import RobustTables.Proof.Chain.Shown.Keeps

/-! # The run for `u` with `e_u` shown early: both games are the inner game of one caller -/
noncomputable section
namespace RobustTables.Shown
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course Run
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open Run.Fold hiding moved_cases whole whole_hash whole_pass whole_move whole_turn whole_keeps true_step blank_step Inv All trueOf blankOf inv_start
variable {β α : Type} {U : Sets p.Party p.f} {val : Under → Under} {key : Key} {s : X.State} {br : Prop} {D : Cut}

omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
/-- A move other than a pass is played as a move other than a pass. -/
theorem moved_cases (Y : X.Course) (x : X.Move) : (∃ j b K, x = .pass j b K) ∨ ∃ (y : X.Move) (f : y.Reply → x.Reply), (∀ j b K, y ≠ .pass j b K) ∧
    ∀ (σ Q : Type) (R : Q → Type) (play : (x : X.Move) → σ → Prog Q R (x.Reply × σ)) (s : σ),
      shownMoved Y play x s = (fun r => (f r.1, r.2)) <$> play y s := by
  have same (y : X.Move) {σ Q : Type} {R : Q → Type} (m : Prog Q R (y.Reply × σ)) : m = (fun r => (id r.1, r.2)) <$> m := (id_map m).symm
  cases x with
  | pass j b K => exact .inl ⟨j, b, K, rfl⟩
  | _ => exact .inr ⟨_, id, nofun, fun _ _ _ _ _ => same _ _⟩

/-! ## The caller over the inner game -/
abbrev All (Y : X.Course) (C : Finset p.Party) (β : Type) := ((X.State × β) × Prop × Cut) × Pub Y C × Priv Y C
variable (U val) (N : ℕ) (key) (g : Run.Base X β)
/-- The holders and the inner game as one host. -/
def whole : (x : Y.Calls C) → All Y C β → PMF (x.Reply × All Y C β) := under (world U val) (outer U N key g)
variable (s br D) (t : β) (w : Pub Y C × Priv Y C)
theorem whole_hash (z : Bytes) (ψ) : mean (whole U val key N g (.inl z) (((s, t), br, D), w)) ψ =
    mean (g (.inl (.inl (.inl z))) t) fun r => ψ (r.1, ((s, r.2), br, D), w) := by
  simp only [whole, under, outer, mean_map, mean_lawWith_map, mean_lawWith_sample]
theorem whole_pass (j b K) (ψ) : mean (whole U val key N g (.inr (.inl (.pass j b K))) (((s, t), br, D), w)) ψ =
    ψ ((), ((s, t), br, leaving (Y := Y) (C := C) D (.inr (.inl (.pass j b K)))), w) := by
  simp only [whole, under, outer, shownMoved, mean_map, mean_lawWith_map, mean_lawWith_pure]
theorem whole_move {x y : X.Move} {f : y.Reply → x.Reply} (e : ∀ (σ Q : Type) (R : Q → Type) (play : (x : X.Move) → σ → Prog Q R (x.Reply × σ)) (s : σ),
    shownMoved Y play x s = (fun r => (f r.1, r.2)) <$> play y s) (ψ) : mean (whole U val key N g (.inr (.inl x)) (((s, t), br, D), w)) ψ =
    mean (lawWith g (move C U.1 N key y s) t) fun r => ψ (f r.1.1, ((r.1.2, r.2), br, leaving (Y := Y) (C := C) D (.inr (.inl x))), w) := by
  simp only [whole, under, outer, e, mean_map, mean_lawWith_map, mean_lawWith_sample]
theorem whole_turn (x : Y.Turn C) (ψ) : let D' := leaving D (.inr (.inr x)); mean (whole U val key N g (.inr (.inr x)) (((s, t), br, D), w)) ψ =
    mean (world U val ⟨unnamed s.1 D', (trueUnder key s.2.2).less X D', x⟩ w) fun r => r.1.2.elim (ψ (r.1.1, ((s, t), br, D'), r.2)) fun y =>
      mean (lawWith g (move C U.1 N key (.pass y.1 y.2.1 y.2.2.first.2) s) t) fun q => ψ (r.1.1, ((q.1.2, q.2), br ∨ BreaksRead s D' y.2.1 y.2.2, D'), r.2) := by
  simp only [whole, under, outer, mean_map]
  refine (mean_lawWith_call_seq ..).trans (mean_congr _ fun r _ => ?_)
  rcases r with ⟨⟨r, _ | y⟩, w'⟩
  · exact mean_pure _ _
  · simp only [Option.elim, mean_lawWith_map, mean_lawWith_sample]

variable {U val N key g}
/-- The invariant, on the whole state. -/
abbrev Holds (key : Key) (a : All Y C β) : Prop := Inv key a.1.1.1 a.1.2.1 a.1.2.2 a.2.1
theorem whole_keeps (hX : Parted X) (hN : Noted X C) (x : Y.Calls C) (a : All Y C β) (h : Holds key a) : ∀ r ∈ (whole U val key N g x a).support, Holds key r.2 := by
  obtain ⟨⟨⟨s, t⟩, br, D⟩, w⟩ := a
  have zero {γ : Type} (l : PMF γ) (f : γ → ℝ≥0∞) (k : ∀ a ∈ l.support, f a = 0) : mean l f = 0 :=
    le_antisymm (mean_le _ fun a ha => (k a ha).le) zero_le
  have play (y : X.Move) := (hN β g U.1 N key).2 y s t h.kept
  have h' := h.leave hX x
  refine fun r hr => not_not.1 ((mean_ind_eq_zero _ fun r => ¬ Holds key r.2).1 ?_ r hr)
  rcases x with z | x | x
  · rw [whole_hash]; exact zero _ _ fun _ _ => ind_neg (not_not.2 h)
  · rcases moved_cases Y x with ⟨j, b, K, rfl⟩ | ⟨y, f, no, e⟩
    · rw [whole_pass]; exact ind_neg (not_not.2 h')
    · rw [whole_move (e := e)]
      exact zero _ _ fun q hq => ind_neg (not_not.2 (h'.move (play y q hq).1 (play y q hq).2.1 fun j b K k => (no j b K k).elim))
  · rw [whole_turn]
    refine zero _ _ fun q hq => ?_
    have m := world_moved q hq
    have k := h'.step m fun b e => (offers_grow q hq b e).elim (h'.cut b) (by rintro ⟨o, rfl⟩; simp [leaving])
    rcases q with ⟨⟨q, _ | y⟩, w'⟩
    · exact ind_neg (not_not.2 k)
    · obtain ⟨hy, G, e⟩ := m.passed y rfl
      refine zero _ _ fun q hq => ind_neg (not_not.2 ((k.breaks hy (m.ground _ G e)).move (play _ q hq).1 (play _ q hq).2.1 ?_))
      rintro j b K ⟨⟩
      exact ⟨_, hy, rfl⟩
theorem holds_start (hN : Noted X C) (g : Run.Base X β) (C' : Finset p.Party) (t : β) : Holds (Y := Y) (C := C) key (((({}, {}, {}), t), False, fun _ => none), {}, {}) :=
  ⟨(hN β g C' 0 key).1, nofun, fun _ h => (h rfl).elim, nofun, nofun⟩

/-! ## Both games -/
def trueOf (a : All Y C β) : (X.State × Y.Track × Prop × Cut) × β × Tools Y C := ((a.1.1.1, track a.2.1 a.2.2, a.1.2), a.1.1.2, tools a.2.1 a.2.2)
def blankOf (a : All Y C β) : (Notebook X × Y.Track × Cut) × (X.State × β) × Tools Y C := ((noteOf a.1.1.1, track a.2.1 a.2.2, a.1.2.2), a.1.1, tools a.2.1 a.2.2)
theorem true_step (hX : Parted X) (hR : Run.Reads Y C U) (x : Y.Calls C) (a : All Y C β) (h : Holds key a) (ψ) :
    mean (under (machine g) (Course.shownHost U N key) x (trueOf a)) ψ = mean (whole U id key N g x a) fun r => ψ (r.1, trueOf r.2) := by
  obtain ⟨⟨⟨s, t⟩, br, D⟩, P, S⟩ := a
  have h' := h.leave hX x
  rcases x with z | x | x
  · rw [whole_hash]
    simp only [under, Course.shownHost, trueOf, mean_map, mean_lawWith_map, law_lift, lawWith_call]
  · rcases moved_cases Y x with ⟨j, b, K, rfl⟩ | ⟨y, f, -, e⟩
    · rw [whole_pass]
      simp only [under, Course.shownHost, trueOf, shownMoved, mean_map, mean_lawWith_map, mean_lawWith_pure]
    · rw [whole_move (e := e)]
      simp only [under, Course.shownHost, trueOf, e, mean_map, mean_lawWith_map, law_lift]
  · rw [whole_turn]
    simp only [under, Course.shownHost, trueOf, mean_map, mean_lawWith_seq]
    refine (running_mean g S hR h'.agree x t _).trans (mean_congr _ fun r _ => ?_)
    rcases r with ⟨⟨r, _ | y⟩, w⟩
    · exact mean_pure _ _
    · simp only [Option.elim, mean_lawWith_map, law_lift, mean_map]

theorem blank_step (hX : Parted X) (hN : Noted X C) (hR : Run.Reads Y C U) (x : Y.Calls C) (a : All Y C β) (h : Holds key a) (ψ) :
    mean (under (machine (holders C U N key g)) (Course.shownFeigned U) x (blankOf a)) ψ = mean (whole U blank key N g x a) fun r => ψ (r.1, blankOf r.2) := by
  obtain ⟨⟨⟨s, t⟩, br, D⟩, P, S⟩ := a
  have h' := h.leave hX x
  have play (y : X.Move) := (hN β g U.1 N key).2 y s t h.kept
  rcases x with z | x | x
  · rw [whole_hash]
    simp only [under, Course.shownFeigned, blankOf, mean_map, mean_lawWith_map, law_lift, lawWith_call, holders, lift, via_call, machine]
  · rcases moved_cases Y x with ⟨j, b, K, rfl⟩ | ⟨y, f, -, e⟩
    · rw [whole_pass]
      simp only [under, Course.shownFeigned, blankOf, shownMoved, mean_map, mean_lawWith_map, mean_lawWith_pure]
    · rw [whole_move (e := e)]
      simp only [under, Course.shownFeigned, blankOf, e, mean_map, mean_lawWith_map, law_lift, lawWith_call, holders]
      exact mean_congr _ fun q hq => by rw [(play y q hq).2.2]
  · rw [whole_turn]
    simp only [under, Course.shownFeigned, blankOf, mean_map, mean_lawWith_seq]
    refine (running_mean (holders C U N key g) S hR h'.agree_blank x (s, t) _).trans (mean_congr _ fun r _ => ?_)
    rcases r with ⟨⟨r, _ | y⟩, w⟩
    · exact mean_pure _ _
    · simp only [Option.elim, mean_lawWith_map, law_lift, mean_map, lawWith_call, holders, under]
      exact mean_congr _ fun q hq => by rw [(play (.pass y.1 y.2.1 y.2.2.first.2) q hq).2.2]

theorem foldTrue_of (hX : Parted X) (hN : Noted X C) (hR : Run.Reads Y C U) : FoldTrue Y C U := fun β α N key g P t F _ => by
  have start := holds_start (Y := Y) (key := key) hN g U.1 t
  rw [mean_lawWith_serve, caller, mean_lawWith_serve]
  refine (mean_abs (h := whole U id key N g) trueOf (Inv := Holds key) (whole_keeps hX hN) (true_step hX hR) P start _).le.trans (mean_mono _ fun r hr => ?_)
  have k := lawWith_inv (Inv := Holds key) (whole_keeps hX hN) P start r hr
  by_cases c : r.2.2.2.Foul ∨ r.2.2.1.Broken
  · rw [if_pos c]
    split
    · exact le_rfl
    · apply_assumption
  · rw [if_neg c, if_neg fun q => c (q.imp id k.broken)]
    exact le_rfl

theorem foldBlank_of (hX : Parted X) (hN : Noted X C) (hR : Run.Reads Y C U) (hD : DrawnLaw Y C) : FoldBlank Y C U := fun β α N key g P t => ext_mean fun φ => by
  have start := holds_start (Y := Y) (key := key) hN g U.1 t
  have e := mean_abs (h := whole U blank key N g) blankOf (Inv := Holds key) (whole_keeps hX hN) (blank_step hX hN hR) P start fun r => φ (r.1, r.2.2.1)
  rw [mean_map, mean_map, caller, mean_lawWith_serve, Firm.played, mean_lawWith_serve, unshown, mean_lawWith_map, hD, mean_map, mean_lawWith_serve]
  refine e.symm.trans ?_
  simp only [blankOf, noteOf_start]
  rfl

end RobustTables.Shown

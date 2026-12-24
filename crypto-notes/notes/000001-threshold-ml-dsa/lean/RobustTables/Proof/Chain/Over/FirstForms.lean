import RobustTables.Proof.Chain.Over.Plan

/-! # The short form of the right side: its two kinds of moves -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {σ : Type}
  {code : F.Dg → Bytes} {g : Fns Y E} {sd : Side R C σ} {key : Key}
namespace Short

theorem form_batch (k : (x : Batch.Turn Y E) → Right Y E → PMF (x.Reply × Right Y E)) {y : Batch.Turn Y E} (h : Rides y) (r : HallR E R σ) :
    formBy code g sd key k (.batch y) r = (k y r.1).map fun a => (a.1, a.2, r.2) := by
  cases y with
  | cover => exact h.elim
  | move m => cases m <;> first | rfl | exact h.elim
  | _ => rfl
/-- The moves that the batches do not answer. -/
def Other (x : Act E R) : Prop := ∀ y, x = .batch y → ¬ Rides y
theorem kinds (x : Act E R) : (∃ y, x = .batch y ∧ Rides y) ∨ Other x := by
  by_cases h : ∃ y, x = .batch y ∧ Rides y
  exacts [.inl h, .inr fun y e r => h ⟨y, e, r⟩]
theorem other_cases {x : Act E R} (h : Other x) : (∃ a, x = .batch (.cover a)) ∨ (∃ j b K, x = .batch (.move (.pass j b K))) ∨ (∃ y, x = .run y) ∨
    ∃ j c, x = .told j c := by
  cases x with
  | run y => exact .inr (.inr (.inl ⟨y, rfl⟩))
  | told j c => exact .inr (.inr (.inr ⟨j, c, rfl⟩))
  | batch y =>
    have n := h y rfl
    cases y with
    | cover a => exact .inl ⟨a, rfl⟩
    | move m => cases m <;> first | exact .inr (.inl ⟨_, _, _, rfl⟩) | exact (n trivial).elim
    | _ => exact (n trivial).elim
theorem form_other {x : Act E R} (h : Other x) (k k' : (x : Batch.Turn Y E) → Right Y E → PMF (x.Reply × Right Y E)) :
    formBy code g sd key k x = formBy code g sd key k' x := by
  rcases other_cases h with ⟨a, rfl⟩ | ⟨j, b, K, rfl⟩ | ⟨y, rfl⟩ | ⟨j, c, rfl⟩ <;> rfl

/-- A move of the run in the game does not read the copy. -/
theorem inGame_copy (x : R.Turn C) (s s' : Copy Y E) (w : Y.firm.State) (z : Rest R σ) :
    inGame g sd key x ((s', w), z) = (inGame g sd key x ((s, w), z)).map fun a => (a.1, (s', a.2.1.2), a.2.2) := by
  rw [inGame, inGame, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun a => ?_)
  obtain ⟨⟨a, T, _ | y⟩, u⟩ := a <;> rfl
theorem inGame_keeps (x : R.Turn C) (r : HallR E R σ) : ∀ a ∈ (inGame g sd key x r).support, a.2.1.1 = r.1.1 ∧ a.2.1.2.2 = r.1.2.2 := by
  intro a m
  obtain ⟨⟨⟨b, T, _ | y⟩, u⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m <;> exact ⟨rfl, rfl⟩
/-- The copy with another record ahead of the message. -/
def fronted (s : Copy Y E) (G : Y.firm.Front) : Copy Y E := { s with home := { s.home with front := G } }
/-- Two copies with one memory of the holders and the same states of runs give the same results, and only the record ahead of the message changes. -/
def Alike (s s' : Copy Y E) (w : Y.firm.State) {α : Type} (a b : α × HallR E R σ) : Prop :=
  a.1 = b.1 ∧ b.2.2 = a.2.2 ∧ b.2.1.2 = a.2.1.2 ∧ a.2.1.2.2 = w.2 ∧ ∃ G, a.2.1.1 = fronted s G ∧ b.2.1.1 = { s' with home := (fronted s G).home }
section
variable {s s' : Copy Y E} (hh : s'.home = s.home) (w : Y.firm.State) (z : Rest R σ)
include hh
theorem alike_still {α : Type} (a : α) : Alike s s' w (a, (s, w), z) (a, (s', w), z) :=
  ⟨rfl, rfl, rfl, rfl, s.home.front, rfl, by show s' = { s' with home := s.home }; rw [← hh]⟩
theorem alike_game {α : Type} (x : R.Turn C) (f : x.Reply × HallR E R σ → α × HallR E R σ) (f' : x.Reply × HallR E R σ → α × HallR E R σ)
    (h : ∀ a w' z', w'.2 = w.2 → Alike s s' w (f (a, (s, w'), z')) (f' (a, (s', w'), z'))) :
    Coupled (Alike s s' w) 1 0 ((inGame g sd key x ((s, w), z)).map f) ((inGame g sd key x ((s', w), z)).map f') := by
  rw [inGame_copy x s s', PMF.map_comp]
  refine MoulinCores.coupled_maps _ fun a m => ?_
  obtain ⟨u, v⟩ := inGame_keeps x _ a m
  obtain ⟨a, ⟨t, w'⟩, z'⟩ := a
  obtain rfl : t = s := u
  exact h a w' z' v
theorem alike_plain (x : R.Turn C) : Coupled (Alike s s' w) 1 0 (inGame g sd key x ((s, w), z)) (inGame g sd key x ((s', w), z)) := by
  have := alike_game (g := g) (sd := sd) (key := key) hh w z x id id fun a w' z' e =>
    ⟨rfl, rfl, rfl, e, s.home.front, rfl, by show s' = { s' with home := s.home }; rw [← hh]⟩
  rwa [PMF.map_id, PMF.map_id] at this
theorem run_alike (hs : s'.func.stand = s.func.stand) (x : R.Turn C) :
    Coupled (Alike s s' w) 1 0 (runBy code g sd key x ((s, w), z)) (runBy code g sd key x ((s', w), z)) := by
  cases x with
  | ask y => exact alike_plain hh w z (.ask y)
  | fix y => exact alike_plain hh w z (.fix y)
  | offer b o =>
    simp only [runBy]
    rw [hh]
    split_ifs
    exacts [alike_plain hh w { z with cut := update z.cut b (some ((z.cut b).getD (spare s.home b))) } (.offer b (offerOn s.home (spare s.home b) o)), Coupled.pure (alike_still hh w z _)]
  | start j b x =>
    simp only [runBy, hh, hs]
    split_ifs
    exacts [alike_plain hh w z (.start j b x), Coupled.pure (alike_still hh w z _)]
  | reply j b y =>
    simp only [runBy, hh]
    split_ifs
    · exact alike_game hh w z (.reply j b y) _ _ fun a w' z' e => ⟨rfl, rfl, rfl, e, s.home.front, rfl, by show s' = { s' with home := s.home }; rw [← hh]⟩
    · exact Coupled.pure (alike_still hh w z _)
  | root j b ρ =>
    simp only [runBy, hh]
    split_ifs
    exacts [alike_plain hh w z (.root j b ρ), Coupled.pure (alike_still hh w z _)]
  | list j b l =>
    simp only [runBy, hh]
    split_ifs
    · refine alike_game hh w z (.list j b l) _ _ fun a w' z' e => ⟨rfl, rfl, rfl, e, ?_⟩
      dsimp only
      split_ifs
      · exact ⟨_, rfl, by rw [Copy.note, hh]; rfl⟩
      · exact ⟨s.home.front, rfl, by show s' = { s' with home := s.home }; rw [← hh]⟩
    · exact Coupled.pure (alike_still hh w z _)
theorem other_alike (hs : s'.func.stand = s.func.stand) {x : Act E R} (h : Other x) (k k' : (x : Batch.Turn Y E) → Right Y E → PMF (x.Reply × Right Y E)) :
    Coupled (Alike s s' w) 1 0 (formBy code g sd key k x ((s, w), z)) (formBy code g sd key k' x ((s', w), z)) := by
  rcases other_cases h with ⟨a, rfl⟩ | ⟨j, b, K, rfl⟩ | ⟨y, rfl⟩ | ⟨j, c, rfl⟩
  · exact Coupled.pure (alike_still hh w z _)
  · exact Coupled.pure (alike_still hh w z _)
  · exact run_alike hh w z hs y
  · exact Coupled.pure (alike_still hh w z _)
end
/-- Each value on the left side of an exact coupling has a partner. -/
theorem partner {α β : Type} {Rel : α → β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') {a} (m : a ∈ μ.support) : ∃ b, Rel a b := by
  by_contra n
  have := c (fun x => ind (x = a)) (fun _ => 0) (fun _ => ind_le_one _) fun x b r => by
    rw [ind_neg]; rintro rfl; exact n ⟨b, r⟩
  rw [mean_const, mul_zero, add_zero, mean_ind, nonpos_iff_eq_zero] at this
  exact (PMF.mem_support_iff _ _).1 m ((PMF.toOuterMeasure_apply_singleton μ a).symm.trans this)
theorem other_keeps {x : Act E R} (h : Other x) (k : (x : Batch.Turn Y E) → Right Y E → PMF (x.Reply × Right Y E)) (r : HallR E R σ) :
    ∀ a ∈ (formBy code g sd key k x r).support, a.2.1.2.2 = r.1.2.2 ∧ ∃ G, a.2.1.1 = fronted r.1.1 G := fun a m => by
  obtain ⟨⟨s, w⟩, z⟩ := r
  obtain ⟨b, -, -, -, e, G, u, -⟩ := partner (other_alike rfl w z rfl h k k) m
  exact ⟨e, G, u⟩
theorem final_le (o : Ora Y) (won B y) : final o key won B y ≤ 1 := by
  unfold final; split_ifs
  exacts [le_rfl, PMF.coe_le_one ..]

end Short
end RobustTables.Chain.Onto

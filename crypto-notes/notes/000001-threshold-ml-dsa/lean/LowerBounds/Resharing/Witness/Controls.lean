import LowerBounds.Resharing.Witness.Private
import LowerBounds.Resharing.Main
/-! # A witness for the class, and a control for each premise

In the mode `reveal` the small system lies in the class with `p = 1` and `δ = 0`, and one party of three forges with
certainty, where two sign. Each other mode breaks one premise and keeps the rest, and there no passive attacker with one
party forges with chance above `1/|K|`. The field is any finite field in which 2 and 3 are not zero. -/
noncomputable section
namespace LowerBounds.Resharing.Toy
open Classical
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Fintype K]

theorem mem_μ {md : Mode} {w : World (T K)} (hw : w ∈ (sys K md).μ.support) : ∃ x, world md x = w := by
  obtain ⟨x, -, rfl⟩ := (PMF.support_map _ _ ▸ hw : w ∈ world md '' _)
  exact ⟨x, rfl⟩

theorem rest_spec {F : Finset (Fin 3)} (hF : F.card = 1) :
    (rest F).1 ≠ (rest F).2 ∧ (rest F).1 ∉ F ∧ (rest F).2 ∉ F := by
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hF
  fin_cases j <;> simp [rest]

/-- (P1) at `p = 1` for a schedule on which the dealing step serves the parties outside `F`. -/
theorem signs_of (h2 : (2 : K) ≠ 0) (md : Mode) {F : Finset (Fin 3)} (hF : F.card = 1) (sch : Schedule (T K))
    (hs : Unapproved () sch) (hmd : md = .reveal ∨ md = .links ∨ md = .wait ∨ md = .stay ∨ Prompt F sch) :
    (sys K md).P1 F () sch (order F) 1 := by
  obtain ⟨hab, ha, hb⟩ := rest_spec hF
  refine ⟨fun p pick oks h => ?_, le_of_eq (((sys K md).Pr_zero ?_).trans (tsub_self _).symm)⟩
  · simp only [order, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> cases h
    exacts [⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩]
  rintro w hw ω - ⟨hstop, hno⟩
  obtain ⟨x, rfl⟩ := mem_μ hw
  have inv := runFor_ind md sch (fun c => Inv x c ∧ (md = .stay → ∀ i, Has x c i) ∧
      ((c.host (.old ())).done = true → ∀ i, i ∉ F → Has x c i))
    (fun c ce ⟨h1, h2, h3⟩ => ⟨inv_apply md x c ce h1 _ (hs c), fun h i => has_apply md x c ce h1 _ i (h2 h i),
      done_apply md x c ce h1 _ _ h3 fun o pick oks he i hi => by
        rcases hmd with h | h | h | h | h
        exacts [by simp [h], by simp [h], by simp [h], .inl (h2 h i), .inr (.inl (h c o pick oks he i hi))]⟩)
    sch.D (world md x).coins (world md x).start
    ⟨inv_start md x, fun h i => .inl (by simp [world, h]), fun h => by simp [world] at h⟩
  have hc : Inv x ((sys K md).atD sch (world md x)) := ⟨inv.1.poly, inv.1.mine, inv.1.queue, inv.1.board⟩
  exact hno ⟨x.1, two_sign md x _ h2 hc hab (inv.2.2 hstop _ ha) (inv.2.2 hstop _ hb) ω, by simp [sys, world]⟩

/-- (P2) at `δ = 0`, unless the old party waits for all. -/
theorem leaves (md : Mode) (hmd : md ≠ .wait) {L : Finset (Fin 3)} (hL : L.card = 1) :
    (sys K md).P2 L (late L) 0 ∧ Unapproved () (late L : Schedule (T K)) := by
  obtain ⟨hab, ha, hb⟩ := rest_spec hL
  refine ⟨⟨fun c i hi pick oks h => ?_, le_of_eq ((tsub_zero _).trans ((sys K md).Pr_one ?_).symm)⟩,
    fun c p pick oks h => by cases h; simp⟩
  · simp only [Schedule.at, late, Ev.act.injEq] at h
    split_ifs at h <;> simp at h
    exacts [ha (h.1 ▸ hi), hb (h.1 ▸ hi)]
  · rintro w hw ω -
    obtain ⟨x, rfl⟩ := mem_μ hw
    have hn : need md = 2 := by cases md <;> first | rfl | exact absurd rfl hmd
    have hcard : 2 ≤ (Finset.univ.filter (Said (K := K) [(.new (rest L).1, none), (.new (rest L).2, none)])).card := by
      rw [← Finset.card_pair hab]
      exact Finset.card_le_card fun j hj => by simpa [Said] using hj
    simp [sys, System.atD, late, runFor, Schedule.at, Cfg.apply, rule, stepNew, stepOld, world, hab.symm, hn, hcard]

/-- Nothing waits for a late party, unless the old party leaves shares on links. -/
theorem nothing_waits (md : Mode) (hmd : md ≠ .links) (L : Finset (Fin 3)) (sch : Schedule (T K))
    (hL : KeepsLate L sch) (hs : Unapproved () sch) (Z : Finset (Fin 3)) (ord : List (Ev (T K))) :
    (sys K md).P3a L Z sch ord := by
  intro w hw i hi
  obtain ⟨x, rfl⟩ := mem_μ hw
  have inv := runFor_ind md sch (fun c => c.queue (.new i) = [] ∧ ¬ Said c.board i) (fun c ce ⟨h1, h2⟩ => by
    have hl := hL c i hi
    have hu := hs c
    generalize sch.at c = e at hl hu
    cases e with
    | tick => exact ⟨h1, h2⟩
    | act p pick oks =>
      obtain rfl := oks_nil (hu p pick oks rfl)
      have hp : Party.new i ≠ p := fun h => hl pick [] (h ▸ rfl)
      unfold Said at h2 ⊢
      cases p with
      | new j =>
        refine ⟨by simp [Cfg.apply, rule, stepNew, hp, h1], ?_⟩
        simp only [Cfg.apply, List.mem_append, h2, false_or, List.mem_map, Prod.mk.injEq, not_exists, not_and]
        exact fun _ _ h => absurd h.symm hp
      | old o =>
        refine ⟨?_, by simp [Cfg.apply, h2]⟩
        simp only [Cfg.apply, rule, stepOld, if_neg hp]
        split_ifs <;> simp [h1, hmd, Said]
        rintro a ha rfl; exact h2 ha)
    sch.D (world md x).coins (world md x).start ⟨rfl, by simp [Said, world]⟩
  rw [show ((sys K md).atD sch (world md x)).queue (.new i) = [] from inv.1]
  simp

theorem empty_start (md : Mode) (hmd : md ≠ .stay) (L : Finset (Fin 3)) : (sys K md).P3b L := by
  intro w hw i _
  obtain ⟨x, rfl⟩ := mem_μ hw
  exact ⟨by simp [world, sys, hmd], rfl, rfl⟩

/-- With revealed shares the system lies in the class, at `f = 1`, `p = 1` and `δ = 0`, for any horizon from 3. -/
def inClass (h2 : (2 : K) ≠ 0) (n : ℕ) : InClass (sys K .reveal) 1 1 0 where
  horizon := n + 3
  order F _ _ := order F
  signs F _ sch hF _ hs := signs_of h2 _ hF sch hs (.inl rfl)
  texts := ∅
  late := late
  leave _ hL := ⟨Nat.le_add_left 3 n, (leaves _ (by simp) hL).1, fun _ _ => (leaves .reveal (by simp) hL).2⟩
  empty := {0}
  card_empty := rfl
  start := empty_start _ (by simp) _
  inbox _ _ := nothing_waits _ (by simp) _ _ (leaves (K := K) .reveal (by simp) rfl).1.1
    (leaves .reveal (by simp) rfl).2 _ _

/-- **Witness.** With revealed shares, the network and one party of three forge with certainty. -/
theorem witness (h2 : (2 : K) ≠ 0) (n : ℕ) : (inClass h2 n).Falls (fun _ => idealSign) {1} () 1 := by
  simpa using resharing_ideal _ _ _ _ _ _ _ _ _ _ _ (sys K .reveal) (fun k _ _ s => s = k) 1 1 0 (inClass h2 n) {1} ()
    (fun w hw => by obtain ⟨x, rfl⟩ := mem_μ hw; rfl) (fun _ _ => rfl) le_rfl rfl (by simp [inClass]) (by simp [inClass])

/-- (P1) holds at `p = 1` for every silent party and every schedule with no approval. -/
def SignsAlways (K : Type) [Field K] [Fintype K] (md : Mode) : Prop :=
  ∀ F sch, F.card = 1 → Unapproved () sch → (sys K md).P1 F () sch (order F) 1
/-- (P2) holds at `δ = 0` for every late party. -/
def Leaves (K : Type) [Field K] [Fintype K] (md : Mode) : Prop := ∀ L, L.card = 1 → (sys K md).P2 L (late L) 0
/-- (P3a) holds on every schedule with no approval that keeps a party late. -/
def NothingWaits (K : Type) [Field K] [Fintype K] (md : Mode) : Prop :=
  ∀ L Z sch ord, KeepsLate L sch → Unapproved () sch → (sys K md).P3a L Z sch ord

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

/-- **Control for (P3a): shares left on private links.** The other premises hold, and one party cannot forge. -/
theorem control_links : SignsAlways K .links ∧ Leaves K .links ∧ (∀ L, (sys K .links).P3b L) ∧ Safe K .links :=
  ⟨fun _ sch hF hs => signs_of h2 _ hF sch hs (by simp), fun _ hL => (leaves _ (by simp) hL).1,
    empty_start _ (by simp), safe h2 h3 (by simp)⟩

/-- **Control for (P2): the old party waits for all.** The other premises hold, and one party cannot forge. -/
theorem control_wait : SignsAlways K .wait ∧ NothingWaits K .wait ∧ (∀ L, (sys K .wait).P3b L) ∧ Safe K .wait :=
  ⟨fun _ sch hF hs => signs_of h2 _ hF sch hs (by simp), fun L Z sch ord h hs => nothing_waits _ (by simp) L sch h hs Z ord,
    empty_start _ (by simp), safe h2 h3 (by simp)⟩

/-- **Control for (P4): bounded delays.** (P1) holds on the schedules that are prompt for the parties outside `F`,
the other premises hold, and one party cannot forge. -/
theorem control_drop : (∀ F sch, F.card = 1 → Unapproved () sch → Prompt F sch → (sys K .drop).P1 F () sch (order F) 1) ∧
    Leaves K .drop ∧ NothingWaits K .drop ∧ (∀ L, (sys K .drop).P3b L) ∧ Safe K .drop :=
  ⟨fun _ sch hF hs hp => signs_of h2 _ hF sch hs (by simp [hp]), fun _ hL => (leaves _ (by simp) hL).1,
    fun L Z sch ord h hs => nothing_waits _ (by simp) L sch h hs Z ord, empty_start _ (by simp), safe h2 h3 (by simp)⟩

/-- **Control for (P3b): parties that hold shares already.** The other premises hold, and one party cannot forge. -/
theorem control_stay : SignsAlways K .stay ∧ Leaves K .stay ∧ NothingWaits K .stay ∧ Safe K .stay :=
  ⟨fun _ sch hF hs => signs_of h2 _ hF sch hs (by simp), fun _ hL => (leaves _ (by simp) hL).1,
    fun L Z sch ord h hs => nothing_waits _ (by simp) L sch h hs Z ord, safe h2 h3 (by simp)⟩

end LowerBounds.Resharing.Toy

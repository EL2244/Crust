import LowerBounds.Seeds.Statement.LeftOut
/-! # Held looks like crashed: the induction -/
namespace LowerBounds.Seeds.LeftOut
variable {ι S D : Type} [DecidableEq ι] (R : Code ι S D) (U : Finset ι) (θ : ℕ)

/-- A message that the hold lets through. -/
def free (m : Msg ι D) : Bool := !(m.src ∈ U && θ ≤ m.sent)

/-- The hold run `c` and the crash run `c'` agree outside `U`, up to held messages. -/
structure Same (c c' : Cfg ι S D) : Prop where
  state : ∀ p ∉ U, c.state p = c'.state p
  queue : ∀ p ∉ U, (c.queue p).filter (free U θ) = c'.queue p
  clock : c.clock = c'.clock
  late : θ ≤ c.clock

theorem same_inside {c c' : Cfg ι S D} (h : Same U θ c c') {p : ι} (hp : p ∈ U) (pick : ι → ℕ → Bool) :
    Same U θ (c.apply R (.act p pick)) c' := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, h.clock, h.late⟩
  · have : q ≠ p := fun e => hq (e ▸ hp)
    simp [Cfg.apply, this, h.state q hq]
  · have : q ≠ p := fun e => hq (e ▸ hp)
    simp only [Cfg.apply, if_neg this, List.filter_append, h.queue q hq]
    rw [List.filter_eq_nil_iff.2, List.append_nil]
    intro m hm
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
    simp [free, hp, h.late]

theorem same_outside {c c' : Cfg ι S D} (h : Same U θ c c') (e : Ev ι) (he : e.by U = false) :
    Same U θ (c.apply R (e.hold U θ)) (c'.apply R e) := by
  cases e with
  | tick => exact ⟨h.state, h.queue, by simp [Ev.hold, Cfg.apply, h.clock], h.late.trans (Nat.le_succ _)⟩
  | act p pick =>
    have hp : p ∉ U := by simpa [Ev.by] using he
    have hin : (c.queue p).filter (fun m => pick m.src m.sent && !(m.src ∈ U && θ ≤ m.sent)) =
        (c'.queue p).filter fun m => pick m.src m.sent := by
      rw [← h.queue p hp, List.filter_filter]; rfl
    simp only [Ev.hold, Cfg.apply, hin, h.state p hp, h.clock]
    refine ⟨fun q hq => ?_, fun q hq => ?_, rfl, h.clock ▸ h.late⟩
    · by_cases e : q = p
      · simp [e]
      · simp [e, h.state q hq]
    · simp only [List.filter_append]
      congr 1
      · split_ifs with e
        · rw [← h.queue p hp, List.filter_filter, List.filter_filter]
          refine List.filter_congr fun m _ => ?_
          simp only [free]
          cases pick m.src m.sent <;> cases (decide (m.src ∈ U) && decide (θ ≤ m.sent)) <;> rfl
        · exact h.queue q hq
      · refine List.filter_eq_self.2 fun m hm => ?_
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
        simp [free, hp]

theorem by_hold (e : Ev ι) : (e.hold U θ).by U = e.by U := by cases e <;> rfl

theorem same_run : ∀ (hold crash : List (Ev ι)) (c c' : Cfg ι S D), Same U θ c c' → Crash U crash →
    Holds U θ crash hold → Same U θ (run R c hold) (run R c' crash)
  | [], crash, c, c', h, _, hh => by
    obtain rfl : crash = [] := by simpa [Holds] using hh.symm
    exact h
  | e :: hold, crash, c, c', h, hc, hh => by
    cases he : e.by U with
    | true =>
      cases e with
      | tick => cases he
      | act p pick =>
        exact same_run hold crash _ _ (same_inside R U θ h (by simpa [Ev.by] using he) pick) hc
          (by simpa [Holds, he] using hh)
    | false =>
      cases crash with
      | nil => simp [Holds, he] at hh
      | cons e' crash =>
        simp only [Holds, List.filter_cons, he, Bool.not_false, if_true, List.map_cons, List.cons.injEq] at hh
        obtain ⟨rfl, hh⟩ := hh
        exact same_run hold crash _ _ (same_outside R U θ h e' (hc e' List.mem_cons_self))
          (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hh

theorem held_holds : ClaimHeld := by
  intro ι S D _ R U c crash hold h0 hc hh
  have := same_run R U c.clock hold crash c c ⟨fun _ _ => rfl, fun p _ => List.filter_eq_self.2 fun m hm => by
    by_cases hu : m.src ∈ U
    · simp [free, h0 p m hm hu]
    · simp [free, hu], rfl, le_rfl⟩ hc hh
  exact ⟨this.state, this.clock⟩

theorem leftOut_holds : ClaimLeftOut := by
  intro ι S D Fld Val Ω _ V U A C R X q opn late start crash hold s s' hA hV d1 d2 hq hrun hdone hO hU ω later t
  have same := (held_holds ι S D X.code U (start ω) (crash ω) (hold ω) (hrun ω).1 (hrun ω).2.1 (hrun ω).2.2).1
  obtain ⟨e1, e2, e3⟩ := X.reads (s' ω) (s ω) same
  obtain ⟨f1, f2, f3⟩ := (hdone ω).1 (hold ω) later (e1.2 (hdone ω).2)
  have e4 : (fun a : A => s' ω a) = fun a : A => s ω a := funext fun a => same a (Finset.disjoint_left.1 hA a.2)
  refine ⟨f1, fun x hx => ?_⟩
  rw [e4, show X.value t = X.value (s ω) from f2.trans e2]
  refine hO ω _ hV _ (by rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, hq]) fun i hi => ?_
  split_ifs with b
  exacts [(hU ω i b).symm, (show X.field t = X.field (s ω) from f3.trans e3) ▸ hx i (by simpa [b] using hi)]

theorem drop_holds : ClaimDrop := by
  intro f k h1 h2
  omega

end LowerBounds.Seeds.LeftOut

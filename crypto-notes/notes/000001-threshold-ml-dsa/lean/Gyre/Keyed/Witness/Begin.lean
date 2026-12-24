import Gyre.Keyed.Witness.Follow
/-! # Witness at 3 of 4: three honest parties start, deal and test -/
noncomputable section
namespace Gyre.Keyed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset

abbrev P4 : Setup := Engine.Witness.four
abbrev T4 : Primitives := toy True 0
def Dh : Finset (Party P4) := {0, 1, 2}
def M4 : Members P4 := fun i => if i ∈ Dh then some i.val else none
def L4 : List (Party P4) := [0, 1, 2]
def fresh4 (i : Party P4) : Proc P4 T4 := ⟨i, .keygen, ((), ()), none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, []⟩
abbrev sid4 : Batch P4 T4 := (.keygen, M4)
variable {enc : Text P4 T4 → Bytes} {z : Seeds P4.N T4} {g : (x : In P4 T4) → x.Out} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem start_ok (i : Party P4) (s : State P4 T4) (hi : i ∉ P4.C) (hl : s.procs.length < P4.procs) :
    Ends z g (fun r => r.2 = { s with procs := s.procs ++ [fresh4 i] }) (drive enc Γ H E (.start i .keygen) s) := by
  unfold drive
  simp only [if_pos (⟨hi, hl, trivial⟩ : i ∉ P4.C ∧ s.procs.length < P4.procs ∧ True)]
  exact ⟨trivial, fun _ _ => rfl⟩
theorem deal_ok {n : ℕ} {s : State P4 T4} {x : Proc P4 T4} (hx : s.procs[n]? = some x) (h1 : x.members = none)
    (h2 : M4 x.party = some n) :
    Ends z g (fun r => ∃ y, r.2 = { s with procs := s.procs.set n y } ∧ r.1.head = y.own ∧ y.members = some (M4, fun _ => ()) ∧
      y.own = some (headOf z g (x.job, M4) x.party y.out) ∧ y.objected = x.objected ∧ y.party = x.party ∧
      y.mine = (fun t => (pointsOf' g (x.job, M4) x.party y.out t).at x.party) ∧
      y = { x with members := some (M4, fun _ => ()), out := y.out, coins := y.coins, own := y.own, mine := y.mine })
      (drive enc Γ H E (.deal n M4 (fun _ => ()) (fun _ => some ()) fun _ => none) s) := by
  unfold drive; simp only [Move.proc]; rw [hx]
  exact Path.map (deals enc h1 h2 (by decide) (by decide) (by decide) (fun _ => ()) ()) fun r ⟨a, b, c, d, e, f, h⟩ =>
    ⟨r.2, rfl, c, a, b, d, e, f, h⟩
theorem test_ok {n : ℕ} {s : State P4 T4} {x : Proc P4 T4} (hx : s.procs[n]? = some x) (hm : x.members = some (M4, fun _ => ()))
    (hh : x.halted = false) (hs : x.script = none) (k : Party P4 → Party P4 → Key) (hD : x.party ∈ Dh)
    (own : x.own = some (headOf z g sid4 x.party (k x.party))) (clean : x.objected = ∅)
    (mine : x.mine = fun t => (pointsOf' g sid4 x.party (k x.party) t).at x.party) (hj : x.job = .keygen)
    (sound : ∀ i l, T4.opens (z.kem l).2 (z.link i l).1 = (z.link i l).2) :
    Ends z g (fun r => ∃ y, r.2 = { s with procs := s.procs.set n y } ∧
      y.script = some ⟨Dh, fun i => if i ∈ Dh then some (headOf z g sid4 i (k i)) else none, []⟩ ∧
      (∀ i ∈ Dh, y.points i = fun t => (pointsOf' g sid4 i (k i) t).at x.party) ∧
      y = { x with keys := y.keys, points := y.points, script := y.script })
      (drive enc Γ H E (.test n Dh (fun i => if i ∈ Dh then some (headOf z g sid4 i (k i)) else none) (fun _ => some ()) fun _ => none) s) := by
  unfold drive; simp only [Move.proc]; rw [hx]; simp only [hm, Option.elim]
  unfold step
  generalize place Γ H E s x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  rw [if_neg (by simp [hh, hs]), hj]
  exact Path.map (passes enc Engine.Witness.roomy_four.1 sound (fun i hi => by revert hi; decide +revert) (by decide) (by decide) k hD own clean mine ())
    fun r ⟨a, b, c⟩ => ⟨r.2, rfl, a, b, by rw [c, hj, hm]⟩
variable (enc Γ H E) in
/-- The three honest parties start, deal on one list and test the three headers. -/
def begin4 : Code P4 T4 (State P4 T4) := do
  let s ← run enc Γ H E [.start 0 .keygen, .start 1 .keygen, .start 2 .keygen] ⟨[], [], []⟩
  let d0 ← drive enc Γ H E (.deal 0 M4 (fun _ => ()) (fun _ => some ()) fun _ => none) s
  let d1 ← drive enc Γ H E (.deal 1 M4 (fun _ => ()) (fun _ => some ()) fun _ => none) d0.2
  let d2 ← drive enc Γ H E (.deal 2 M4 (fun _ => ()) (fun _ => some ()) fun _ => none) d1.2
  let h : Party P4 → Option (Head P4 T4) := fun i => if i = 0 then d0.1.head else if i = 1 then d1.1.head else if i = 2 then d2.1.head else none
  run enc Γ H E (L4.map fun j => .test j.val Dh h (fun _ => some ()) fun _ => none) d2.2
/-- The headers of the three dealers on the keys `k`. -/
def heads4 (z : Seeds P4.N T4) (g : (x : In P4 T4) → x.Out) (k : Party P4 → Party P4 → Key) : Party P4 → Option (Head P4 T4) :=
  fun i => if i ∈ Dh then some (headOf z g sid4 i (k i)) else none
/-- A process that has dealt, with keys `k i`. -/
structure Dealt (z : Seeds P4.N T4) (g : (x : In P4 T4) → x.Out) (k : Party P4 → Party P4 → Key) (i : Party P4) (y : Proc P4 T4) : Prop where
  party : y.party = i
  job : y.job = .keygen
  members : y.members = some (M4, fun _ => ())
  halted : y.halted = false
  script : y.script = none
  objected : y.objected = ∅
  said : y.said = []
  own : y.own = some (headOf z g sid4 i (k i))
  mine : y.mine = fun t => (pointsOf' g sid4 i (k i) t).at i
/-- The state after the test of member `i` at place `n`. -/
def Tst (z : Seeds P4.N T4) (g : (x : In P4 T4) → x.Out) (k : Party P4 → Party P4 → Key) (s : State P4 T4) (n : ℕ) (i : Party P4)
    (s' : State P4 T4) : Prop :=
  ∃ w, s' = { s with procs := s.procs.set n w } ∧ w.party = i ∧ w.job = .keygen ∧
    w.members = some (M4, fun _ => ()) ∧ w.halted = false ∧ w.said = [] ∧ w.script = some ⟨Dh, heads4 z g k, []⟩ ∧
    ∀ l ∈ Dh, w.points l = fun t => (pointsOf' g sid4 l (k l) t).at i
theorem test_dealt {n : ℕ} {s : State P4 T4} {y : Proc P4 T4} {k i} (hx : s.procs[n]? = some y) (d : Dealt z g k i y) (hi : i ∈ Dh)
    (sound : ∀ i l, T4.opens (z.kem l).2 (z.link i l).1 = (z.link i l).2) :
    Ends z g (fun r => Tst z g k s n i r.2)
      (drive enc Γ H E (.test n Dh (heads4 z g k) (fun _ => some ()) fun _ => none) s) := by
  have := test_ok (enc := enc) (Γ := Γ) (H := H) (E := E) hx d.members d.halted d.script k (d.party ▸ hi) (d.party ▸ d.own)
    d.objected (d.party ▸ d.mine) d.job sound
  refine Path.imp this fun r ⟨w, a, b, c, e⟩ => ⟨w, a, ?_, ?_, ?_, ?_, ?_, b, fun l hl => d.party ▸ c l hl⟩ <;> rw [e]
  exacts [d.party, d.job, d.members, d.halted, d.said]
/-- After the tests: the processes of the three members. -/
def Begun (z : Seeds P4.N T4) (g : (x : In P4 T4) → x.Out) (k : Party P4 → Party P4 → Key) (base : Party P4 → Proc P4 T4)
    (s : State P4 T4) : Prop :=
  ∀ j ∈ L4, s.procs[j.val]? = some (base j) ∧ (base j).party = j ∧ (base j).job = .keygen ∧
    (base j).members = some (M4, fun _ => ()) ∧ (base j).halted = false ∧ (base j).said = [] ∧
    (base j).script = some ⟨Dh, heads4 z g k, []⟩ ∧ ∀ i ∈ Dh, (base j).points i = fun t => (pointsOf' g sid4 i (k i) t).at j
theorem begins (sound : ∀ i l, T4.opens (z.kem l).2 (z.link i l).1 = (z.link i l).2) :
    Ends z g (fun s => ∃ k base, Begun z g k base s) (begin4 enc Γ H E) := by
  unfold begin4
  refine Path.bind (ends_run_eq (start_ok 0 ⟨[], [], []⟩ (by decide) (by decide)) (ends_run_eq (start_ok 1 _ (by decide) (by decide))
    (ends_run_eq (start_ok 2 _ (by decide) (by decide)) (ends_pure rfl)))) fun s e => ?_
  subst e
  refine Path.bind (deal_ok (n := 0) (x := fresh4 0) rfl rfl (by decide)) fun d0 ⟨y0, a0, b0, c0, o0, _, p0, m0, q0⟩ => ?_
  refine Path.bind (deal_ok (n := 1) (x := fresh4 1) (by rw [a0]; rfl) rfl (by decide)) fun d1 ⟨y1, a1, b1, c1, o1, _, p1, m1, q1⟩ => ?_
  refine Path.bind (deal_ok (n := 2) (x := fresh4 2) (by rw [a1, a0]; rfl) rfl (by decide)) fun d2 ⟨y2, a2, b2, c2, o2, _, p2, m2, q2⟩ => ?_
  let k : Party P4 → Party P4 → Key := fun i => if i = 0 then y0.out else if i = 1 then y1.out else y2.out
  have hh : (fun i : Party P4 => if i = 0 then d0.1.head else if i = 1 then d1.1.head else if i = 2 then d2.1.head else none) =
      heads4 z g k := by
    funext i; simp only [heads4, b0, b1, b2, o0, o1, o2, k]
    fin_cases i <;> simp [Dh, fresh4] <;> rfl
  simp only [hh]
  have dealt (i : Party P4) (y : Proc P4 T4) (hk : y.out = k i) (hq : y = { fresh4 i with members := some (M4, fun _ => ()), out := y.out, coins := y.coins, own := y.own, mine := y.mine })
      (ho : y.own = some (headOf z g ((fresh4 i).job, M4) (fresh4 i).party y.out))
      (hm : y.mine = fun t => (pointsOf' g ((fresh4 i).job, M4) (fresh4 i).party y.out t).at (fresh4 i).party) : Dealt z g k i y := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | (rw [hq]; rfl) | skip
    · rw [ho, hk]; rfl
    · rw [hm, hk]; rfl
  have D0 := dealt 0 y0 rfl q0 o0 m0
  have D1 := dealt 1 y1 rfl q1 o1 m1
  have D2 := dealt 2 y2 rfl q2 o2 m2
  simp only [L4, List.map_cons, List.map_nil]
  refine ends_run_cons (test_dealt (n := 0) (s := d2.2) (by rw [a2, a1, a0]; simp) D0 (by decide) sound) fun s₁ ⟨w0, e0, f0⟩ => ?_
  refine ends_run_cons (test_dealt (n := 1) (s := s₁) (by rw [e0, a2, a1, a0]; simp) D1 (by decide) sound) fun s₂ ⟨w1, e1, f1⟩ => ?_
  refine ends_run_cons (test_dealt (n := 2) (s := s₂) (by rw [e1, e0, a2, a1, a0]; simp) D2 (by decide) sound) fun s₃ ⟨w2, e2, f2⟩ => ?_
  refine ⟨k, fun j => if j = 0 then w0 else if j = 1 then w1 else w2, fun j hj => ?_⟩
  simp only [L4, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact ⟨by rw [e2, e1, e0, a2, a1, a0]; simp, f0⟩
  · exact ⟨by rw [e2, e1, e0, a2, a1, a0]; simp, f1⟩
  · exact ⟨by rw [e2, e1, e0, a2, a1, a0]; simp, f2⟩
end Gyre.Keyed.Witness


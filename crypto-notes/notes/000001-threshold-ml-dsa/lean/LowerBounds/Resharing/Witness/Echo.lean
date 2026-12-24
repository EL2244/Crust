import LowerBounds.Resharing.Main
/-! # A second witness: a late party that needs a private message from the coalition

Party 1 is late. Party 0 sends it its share as a private echo and then erases it, as in sharings where others rebuild
a late party's share. The key is the sum of that share and the share of party 0. Signing needs the echo, so the order must
deliver it. (P3a) holds since party 0 sent it, and party 0 forges with certainty. -/
noncomputable section
namespace LowerBounds.Resharing.Echo
open Classical

/-- Data says whether it is an echo, and holds one bit. -/
abbrev T : Sorts :=
  { N := 3, Old := Unit, Text := Unit, Data := Bool × Bool, Token := Unit, State := Bool × Option Bool, Coin := Unit,
    SignCoin := Unit, Oracle := Unit, Str := Bool, Pub := Unit, Key := Bool }

def sign : T.P → T.Sign := fun _ _ _ o => ([], o)
/-- Party 1 takes its share from the echo and adds another party's share. The others echo once, and send
their own share on approval. -/
def rule : Rule T := fun q s inp =>
  if q = .new 1 then
    let e := s.2.or ((inp.inbox.find? (·.data.1)).map (·.data.2))
    ((false, e), ⟨[], [], [], e.bind fun v => (inp.inbox.find? (!·.data.1)).map fun m => xor v m.data.2⟩)
  else ((s.1, none), ⟨s.2.toList.map (fun e => (.new 1, (true, e))) ++
    if () ∈ inp.oks then [(.new 1, (false, s.1))] else [], [], [], none⟩)
/-- Parties 0 and 2 hold the share `x.1`, and the value `x.2` to echo. -/
def world (x : Bool × Bool) : World T :=
  ⟨xor x.2 x.1, (), ⟨fun q => if q = .new 1 then (false, none) else (x.1, some x.2), fun _ => [], fun _ => [], [], (), 0,
    none⟩, sign, fun _ => ((), ())⟩
def sys : System T where
  rule := rule
  verify := fun k _ _ s => s = k
  μ := (PMF.uniformOfFintype (Bool × Bool)).map world
  κ := .pure fun _ => ((), ())
  init := fun _ => (false, none)
  stopped := fun _ => True
/-- Party 0 takes one step, in which it sends the echo. -/
def once : Schedule T := ⟨fun _ _ _ => .act (.new 0) (fun _ _ => true) [], 1⟩
def order : List (Ev T) := [.act (.new 0) (fun _ _ => true) [()], .act (.new 1) (fun _ _ => true) [()]]

/-- **Witness.** All premises of the bound for one schedule hold with no loss, and party 0 forges with certainty. -/
theorem witness_echo : sys.P1 {2} () once order 1 ∧ sys.P2 {1} once 0 ∧ sys.P3a {1} ({1} ∪ {2})ᶜ once order ∧
    sys.P3b {1} ∧ 1 ≤ sys.forges ({1} ∪ {2})ᶜ once () (sys.replay (fun _ => sign) order) := by
  have mem : ∀ {w}, w ∈ sys.μ.support → ∃ x, world x = w := by simp [sys]
  have ne : (Party.new 0 : T.P) ≠ .new 1 := by simp
  have h1 : sys.P1 {2} () once order 1 := by
    refine ⟨fun p pick oks h => ?_, le_of_eq ((sys.Pr_zero ?_).trans (tsub_self _).symm)⟩
    · simp only [order, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> cases h
      exacts [⟨_, by decide, rfl⟩, ⟨_, by decide, rfl⟩]
    · rintro w hw ω - ⟨-, hno⟩
      obtain ⟨x, rfl⟩ := mem hw
      refine hno ⟨xor x.2 x.1, ?_, by simp [sys, world]⟩
      simp [System.after, System.atD, once, Schedule.at, runFor, run, Cfg.apply, sys, rule, world, order, ne]
  have h2 : sys.P2 {1} once 0 := ⟨fun c i hi pick oks h => by
      cases Finset.mem_singleton.1 hi; simp [Schedule.at, once] at h,
    le_of_eq ((tsub_zero _).trans (sys.Pr_one fun _ _ _ _ => trivial).symm)⟩
  have h3 : sys.P3a {1} ({1} ∪ {2})ᶜ once order := by
    intro w hw i hi y hy _
    obtain ⟨x, rfl⟩ := mem hw
    cases Finset.mem_singleton.1 hi
    simp [System.atD, once, Schedule.at, runFor, Cfg.apply, sys, rule, world, ne] at hy
    exact decide_eq_true ⟨0, by decide, by rw [hy]⟩
  have h4 : sys.P3b {1} := by
    intro w hw i hi
    obtain ⟨x, rfl⟩ := mem hw
    cases Finset.mem_singleton.1 hi
    exact ⟨by simp [world, sys], rfl, rfl⟩
  have hs : ∀ w ∈ sys.μ.support, w.sign = (fun _ => sign) w.pub := fun w hw => by obtain ⟨x, rfl⟩ := mem hw; rfl
  refine ⟨h1, h2, h3, h4, ?_⟩
  simpa using resharing T sys {1} {2} () once order (fun _ => sign) 1 0 0 0 le_rfl h1 h2 h3 h4
    (simulates_zero sys hs _ _ _) (unnoticed_zero sys hs (fun _ _ _ _ _ _ _ _ => rfl) _ _ _)

end LowerBounds.Resharing.Echo

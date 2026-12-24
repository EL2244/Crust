import Frm.TestProg
import Frm.AdTag
/-! Tests of sums under pairwise pads and of dealt tags with adaptive corruptions, over the integers. -/
namespace Frm.Test.AdPads
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ad Frm.Ad.Pad
variable {H B A C N D : Type}

abbrev halts (h : H) : (H ⊕ A) × Option (B ⊕ C) := (.inl h, none)
abbrev ask (h : H) (b : B) : ((H ⊕ Int) ⊕ A) × Option ((B ⊕ Unit) ⊕ C) := hon (.inl h) (.inl b)
abbrev corrupt (i : Int) : ((H ⊕ Int) ⊕ A) × Option ((B ⊕ Unit) ⊕ C) := hon (.inr i) (.inr ())
abbrev net (n : N) (d : D) : (H ⊕ (N ⊕ A) ⊕ Unit) × Option (B ⊕ (D ⊕ C) ⊕ List Int) := adv (.inl (.inl n)) (.inl (.inl d))
abbrev low (a : A) (c : C) : (H ⊕ (N ⊕ A) ⊕ Unit) × Option (B ⊕ (D ⊕ C) ⊕ List Int) := adv (.inl (.inr a)) (.inl (.inr c))
abbrev fit (c : List Int) : Prop := c.length ≤ 1

/-- Party i has the share x + ω i. Label 0 gives x from the parties 1, 2, 3, label 1 gives 2 x from 1, 2, and label 2 gives 0 from party 1. -/
def line : Sum.Par Int (Fin 3) Int Int Int where
  W l := [[1, 2, 3], [1, 2], [1]][l]
  z l := [2, 2, 1][l]
  φ l x := [1, 2, 0][l] * x
  ψ l i s := [if i = 1 then 3 else if i = 2 then -3 else 1, if i = 1 then 4 else -2, 0][l] * s
  base _ x := x
  sh ω i := ω * i
  nodup := by decide
  mem := by decide
  add _ _ := Int.mul_add _
  shAdd _ _ := Int.add_mul _ _
  recover l ω x := by match l with | 0 | 1 | 2 => simp <;> omega
/-- It holds the value 7 and logs requests of parties that are not corrupted. The adversary reads a counter and the number of corruptions. -/
def desk : Host Int (Fin 3) Int (Int × Fin 3) Bool Unit Nat where
  σ := List (Int × Fin 3) × Nat
  init := .pure ([], 0)
  hon c s q := .pure (if q.1 ∈ c then (false, s) else (true, (q :: s.1, s.2)))
  adv c s _ := .pure (s.2 + 10 * c.length, (s.1, s.2 + 1))
  val _ := 7
  log s := s.1
  keepH _ _ _ _ h := by cases supp_pure h; split <;> simp
  keepA _ _ _ _ h := by cases supp_pure h; simp
def pads : Pads Int Int := fun i j => 10 * i + j

/-- A corrupt set is safe if every value has a sharing that vanishes on it and every set keeps an honest member. A label is done once all its
honest members have asked and there is one. -/
theorem safe_done : (Sum.Safe line [-1] ∧ ¬ Sum.Safe line [2] ∧ ¬ Sum.Safe line [-1, 4] ∧ ¬ Sum.Safe line [1]) ∧
    Sum.Done line [1] [(2, 1)] 1 ∧ ¬ Sum.Done line [] [(2, 1)] 1 ∧ ¬ Sum.Done line [1] [(2, 0)] 1 ∧ ¬ Sum.Done line [1, 2] [(2, 1)] 1 := by
  refine ⟨⟨⟨fun x => ⟨x, by simp [line]; omega⟩, fun l => ⟨1, by revert l; decide⟩⟩, fun h => ?_, fun h => ?_, fun h => absurd (h.2 2) (by decide)⟩,
    by simp [Sum.Done, line]⟩ <;> obtain ⟨κ, h⟩ := h.1 1 <;> simp [line] at h <;> omega

/-- The data are those of a scheme for sums with the labels true and false. -/
def IsPar (W : Bool → List Int) (z : Bool → Int) (φ : Bool → Int → Int) (ψ : Bool → Int → Int → Int) (sh : Int → Int → Int) : Prop :=
  ∃ P : Sum.Par Int Bool Int Int Int, P.W = W ∧ P.z = z ∧ P.φ = φ ∧ P.ψ = ψ ∧ P.base = (fun _ x => x) ∧ P.sh = sh

/-- Refused are a set with a repeat, a named party outside its set, images or sharings that do not add, and images that do not add up to the value. -/
theorem par_sides : IsPar (fun _ => [1, 2]) (fun _ => 1) (fun _ x => 2 * x) (fun _ _ s => s) (fun ω i => ω * (3 - 2 * i)) ∧
    ¬ IsPar (cond · [1] [1, 1]) (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ => 0) ∧
    ¬ IsPar (fun _ => [1]) (cond · 1 2) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ => 0) ∧
    ¬ IsPar (fun _ => [1]) (fun _ => 1) (fun _ x => x * x) (fun _ _ s => s * s) (fun _ _ => 0) ∧
    ¬ IsPar (fun _ => [1]) (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 0) (fun ω _ => ω * ω) ∧
    ¬ IsPar (fun _ => [1]) (fun _ => 1) (fun _ x => 2 * x) (fun _ _ s => s) fun _ _ => 0 := by
  refine ⟨⟨⟨_, _, _, _, _, _, by decide, by decide, fun _ _ _ _ => by rfl, fun _ _ _ => by exact Int.add_mul .., fun _ ω x => by simp; omega⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals rintro ⟨⟨_, _, _, _, _, _, a, b, c, d, e⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact absurd (a false) (by decide)
  · exact absurd (b false) (by decide)
  · exact absurd (c true 1 1 2) (by decide)
  · exact absurd (d 1 2 1) (by decide)
  · exact absurd (e true 0 1) (by decide)

/-- A counter to which honest calls add a and calls of the adversary add b, with the value v and the log l, is a host. -/
def IsHost (a b : Nat) (v : Nat → Nat) (l : Nat → List (Int × Nat)) : Prop := ∃ Z : Host Int Nat Nat Unit Unit Unit Unit,
  Z.toFam = ⟨Nat, .pure 0, fun _ t _ => .pure ((), t + a), fun _ t _ => .pure ((), t + b)⟩ ∧ HEq Z.val v ∧ HEq Z.log l

/-- No call changes the value or takes an entry from the log. -/
theorem host_sides :
    let grows (t : Nat) := (List.range t).map ((0 : Int), ·)
    let shrinks (t : Nat) := (List.range (1 - t)).map ((0 : Int), ·)
    IsHost 1 1 (fun _ => 0) grows ∧ ¬ IsHost 1 0 id (fun _ => []) ∧ ¬ IsHost 0 1 id (fun _ => []) ∧ ¬ IsHost 1 0 (fun _ => 0) shrinks ∧
      ¬ IsHost 0 1 (fun _ => 0) shrinks := by
  have s : ∀ {α : Type} (x : α), (Dist.pure x).Supp x := fun x => ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩
  have g (t : Nat) : (List.range t).map ((0 : Int), ·) ⊆ (List.range (t + 1)).map ((0 : Int), ·) := by simp [List.range_succ]
  refine ⟨⟨⟨_, _, _, fun _ t _ _ h => ?_, fun _ t _ _ h => ?_⟩, rfl, .rfl, .rfl⟩, ?_, ?_, ?_, ?_⟩
  · cases supp_pure h; exact ⟨rfl, g t⟩
  · cases supp_pure h; exact ⟨rfl, g t⟩
  all_goals rintro ⟨⟨_, _, _, a, b⟩, rfl, ⟨⟩, ⟨⟩⟩
  · exact nomatch (a [] (0 : Nat) () _ (s _)).1
  · exact nomatch (b [] (0 : Nat) () _ (s _)).1
  · exact nomatch (a [] (0 : Nat) () _ (s _)).2 (.head _)
  · exact nomatch (b [] (0 : Nat) () _ (s _)).2 (.head _)

/-- The carrier of a value is the first honest member that has not asked, else the first honest member, else the member named by z. -/
theorem carriers : Sum.last line [] [] 0 = 1 ∧ Sum.last line [1] [] 0 = 2 ∧ Sum.last line [1] [(2, 0)] 0 = 3 ∧ Sum.last line [] [(1, 1)] 0 = 1 ∧
    Sum.last line [1] [(2, 0), (3, 0)] 0 = 2 ∧ Sum.last line [2] [(1, 0), (3, 0)] 0 = 1 ∧ Sum.last line [1, 2, 3] [] 0 = 2 := by
  simp [Sum.last, Sum.hd, line]

local macro "runs" : tactic => `(tactic| steps [engine, sums, draw, label, answer, Sum.net, Sum.Done, ↓List.forall_mem_cons, Fam.dyn, Simu.on, Pad.sim,
  Mv.drawn, Mv.dStep, Pad.step, reply, St.move, Sum.peek, Sum.last, Sum.hd, Sum.one, tags, tagP, tagSim, Shown, line, desk, pads, lazy, look, E_one])

/-- The value on a label shows once all members that are not corrupted have asked. -/
theorem sums_run : Says (sums line fit desk)
    [net .log (.log []), ask (1, 1) true, net (.look 1) (.val none), ask (2, 0) true, net (.look 1) (.val none), ask (2, 1) true,
     net (.look 1) (.val (some 14)), ask (3, 0) true, net (.look 0) (.val none), low () 0, corrupt 1, ask (1, 0) false, net (.look 0) (.val (some 7)),
     net (.look 2) (.val none), low () 11, net .log (.log [(3, 0), (2, 1), (2, 0), (1, 1)]), halts (.inr 2)] := by runs

/-- With the shares 7 + 5 i and the pads 10 i + j, the messages on label 0 add up to 7. The adversary reads messages that were sent, and the share
and the pads of a corrupted party. -/
theorem engine_run : Says (engine line fit (.pure 5) [pads] desk)
    [net (.msg 1 0) (.msg none), ask (1, 0) true, net (.msg 1 0) (.msg (some 9)), net (.msg 1 1) (.msg none), net (.msg 2 0) (.msg none), ask (2, 0) true,
     ask (3, 0) true, ask (2, 1) true, net (.msg 2 0) (.msg (some (-51))), net (.msg 3 0) (.msg (some 49)), net (.msg 2 1) (.msg (some (-25))),
     net (.share 1) (.share none), net (.pad 1 2 0) (.pad none), low () 0, corrupt 1, ask (1, 1) false, net (.share 1) (.share (some 12)),
     net (.share 2) (.share none), net (.pad 1 2 0) (.pad (some (12, 21))), net (.pad 2 1 0) (.pad none), low () 11,
     net .log (.log [(2, 1), (3, 0), (2, 0), (1, 0)]), halts (.inr 2)] := by runs

/-- The pads of a label are drawn once, apart from those of other labels, and the coins of the dealer are drawn once. -/
theorem engine_draws (G) : ((script [.inl (.inr 1), .inr (.inl (.inl (.pad 1 2 0))), .inr (.inl (.inl (.share 1))), .inl (.inl (2, 0)),
      .inr (.inl (.inl (.pad 1 2 1))), .inr (.inl (.inr ())), .inr (.inl (.inl (.msg 2 0))), .inr (.inl (.inl (.share 1)))]).out
      (engine line fit (unif [5, 6]) [pads, fun i _ => i] desk).sys).E G =
    (unif [5, 6]).E fun ω => (unif [pads, fun i _ => i]).E fun p => (unif [pads, fun i _ => i]).E fun q =>
      G [.inl (.inr ()), .inr (.inl (.inl (.pad (some (p 1 2, p 2 1))))), .inr (.inl (.inl (.share (some (ω + 7))))), .inl (.inl true),
        .inr (.inl (.inl (.pad (some (q 1 2, q 2 1))))), .inr (.inl (.inr 10)),
        .inr (.inl (.inl (.msg (some (-3 * (ω * 2 + 7) + (p 2 1 - p 1 2 + (p 2 3 - p 3 2))))))), .inr (.inl (.inl (.share (some (ω + 7)))))] := by
  unfolds [engine, draw, label, answer, Sum.net, Fam.dyn, line, desk, lazy, look]

/-- The simulator shares 0 and moves the value between carriers through the pads, so that messages already read stay the same and add up to 7. -/
theorem sim_run : Says ((Pad.sim line (.pure 5) [pads] Unit Nat).on (sums line fit desk))
    [net (.msg 1 0) (.msg none), ask (1, 0) true, net (.msg 1 0) (.msg (some (-12))), ask (2, 0) true, net (.msg 2 0) (.msg (some (-30))), ask (3, 0) true,
     net (.pad 1 3 0) (.pad none), net (.msg 3 0) (.msg (some 49)), net (.msg 1 0) (.msg (some (-12))), low () 0, corrupt 1,
     net (.pad 1 2 0) (.pad (some (19, 21))), net (.pad 1 3 0) (.pad (some (13, 38))), net (.pad 1 2 1) (.pad (some (12, 21))),
     net (.msg 1 0) (.msg (some (-12))), net (.msg 2 0) (.msg (some (-30))), net (.share 1) (.share (some 5)), low () 11,
     net .log (.log [(3, 0), (2, 0), (1, 0)]), adv (.inr ()) (.inr [1])] := by runs

abbrev Lines := List ((((Int × Fin 3) ⊕ Int) ⊕ (Sum.IA (Fin 3) ⊕ GA Int (Fin 3) Nat ⊕ Unit) ⊕ Unit) ×
  Option ((Bool ⊕ Unit) ⊕ (Sum.IC Int (Fin 3) Int ⊕ (Option Nat ⊕ Bool) ⊕ Nat) ⊕ List Int))
/-- The call of the system below passes once the tag from 1 to 2 on label 0 is accepted. -/
def pass (got : List (Ix Int (Fin 3))) (_ : Unit) : Prop := (1, 2, 0) ∈ got
/-- Reads of tags, each tag being 4. -/
abbrev reads : Lines :=
  [low (.inl (.read (1, 2, 0))) (.inl (.inl none)), ask (2, 0) true, ask (1, 1) true, low (.inl (.read (1, 2, 0))) (.inl (.inl none)), ask (1, 0) true,
   low (.inl (.read (1, 2, 0))) (.inl (.inl (some 4))), low (.inl (.read (3, 4, 0))) (.inl (.inl none)), corrupt 3,
   low (.inl (.read (3, 4, 0))) (.inl (.inl (some 4))), low (.inl (.read (4, 3, 0))) (.inl (.inl (some 4))), net (.look 0) (.val (some 7)),
   net .log (.log [(1, 0), (1, 1), (2, 0)]), adv (.inr ()) (.inr [3])]
/-- Four tests are allowed. The first hands over the right tag before it is shown, with the answer b. -/
abbrev hands (b : Bool) : Lines :=
  [low (.inr ()) (.inr 99), low (.inl (.hand (2, 1, 0) 4)) (.inl (.inr b)), ask (1, 0) true, low (.inl (.hand (1, 2, 0) 5)) (.inl (.inr false)),
   low (.inr ()) (.inr 99), low (.inl (.hand (1, 2, 0) 4)) (.inl (.inr true)), low (.inr ()) (.inr 0), low (.inl (.hand (1, 3, 0) 4)) (.inl (.inr true)),
   low (.inr ()) (.inr 1), low (.inl (.hand (1, 3, 0) 4)) (.inl (.inr false)), low (.inl (.hand (1, 3, 0) 4)) (.inl (.inr false)), low (.inr ()) (.inr 2)]

/-- A tag shows once its sender has asked on the label or one of its two holders is corrupted. -/
theorem tags_read : Says (sums line fit (tags [4] 4 pass 99 False desk)) reads ∧
    Says ((tagSim [4] 4 pass 99 Int).on (sums line fit desk)) reads := by
  constructor <;> runs

/-- A receiver accepts the right tag while tests are left. The strict form and the simulator refuse a tag that was not shown. -/
theorem tags_hand : Says (sums line fit (tags [4] 4 pass 99 False desk)) (hands true) ∧ Says (sums line fit (tags [4] 4 pass 99 True desk)) (hands false) ∧
    Says ((tagSim [4] 4 pass 99 Int).on (sums line fit desk)) (hands false) := by
  refine ⟨?_, ?_, ?_⟩ <;> steps [sums, Fam.dyn, Simu.on, tags, tagP, tagSim, Shown, pass, desk, lazy, look, E_one]

/-- A tag is drawn once, so a second read gives the same tag. -/
theorem tags_drawn (G) :
    let qs := [.inl (.inr 1), .inr (.inl (.inr (.inl (.read (1, 2, 0))))), .inr (.inl (.inr (.inl (.read (1, 2, 1))))), .inr (.inl (.inr (.inl (.read (1, 2, 0)))))]
    let out := (unif [3, 4]).E fun a => (unif [3, 4]).E fun b => G [.inl (.inr ()), .inr (.inl (.inr (.inl (.inl (some a))))),
      .inr (.inl (.inr (.inl (.inl (some b))))), .inr (.inl (.inr (.inl (.inl (some a)))))]
    ((script qs).out (sums line fit (tags [3, 4] 4 pass 99 False desk)).sys).E G = out ∧
      ((script qs).out ((tagSim [3, 4] 4 pass 99 Int).on (sums line fit desk)).sys).E G = out := by
  unfolds [sums, Fam.dyn, tagP, Shown, desk, lazy, look]

end Frm.Test.AdPads

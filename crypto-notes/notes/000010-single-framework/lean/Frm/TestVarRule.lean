import Frm.TestProg
import Frm.ArrTrace
import Frm.ArrPick
import Frm.ArrMutSumOnce
/-! Tests of the sets, rules and premises that a configuration names, with six parties over the rationals. -/
namespace Frm.Test.Rule
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Arr

/-- Six parties, sets of three or more, at most four holders. -/
abbrev six (form : Form) : Arr := ⟨⟨false, false, false, false, false, false⟩, form, .tags, 6, 3, 1, 1, 1, 4, false⟩
/-- Party 0 is corrupt and party 1 can be reset. -/
def world (form : Form) : World (six form) := ⟨[0], [1], Nat.le_refl 1, Nat.le_refl 1⟩
def env (form : Form) : Env (six form) Rat Rat Rat where
  pt i := i.val + 1
  inv i := (i.val + 1 : Rat)⁻¹
  unit := show ∀ i : Fin 6, (i.val + 1 : Rat)⁻¹ * (i.val + 1) = 1 by decide +kernel
  apart i j h := ⟨(i.val - j.val : Rat)⁻¹, (show ∀ i j : Fin 6, i ≠ j → (i.val - j.val : Rat)⁻¹ * (i.val + 1 - (j.val + 1)) = 1 by
    decide +kernel) i j h⟩
  keys _ := .zero
  eps _ := 0
  coins := .zero
  pad := .zero
  mac := nofun
  flat := nofun
/-- Slot 0 has four holders, slot 1 five, slot 2 three, and the others none. -/
def held : Prg (Fin 6) Nat Nat Nat Rat Rat Nat Nat where
  once := true
  G _ := []
  W a _ := [[0, 1, 2, 3], [0, 1, 2, 3, 4], [0, 1, 2]][a]?
  next _ _ _ _ := .ret none
  o0 := 0
def ses (a : Nat) (W V : List (Fin 6)) : Call (Fin 6) Nat Nat Nat Rat := ⟨a, [], 8, W, V, 1, fun _ => 0⟩

/-- A set lies among at most m distinct holders. All of it takes part, or a quorum, and without late sets it is the set of holders. -/
theorem sets : (Among (six .late) [0, 1, 2] [1, 1] ∧ ¬ Among (six .late) [0, 1] [2] ∧ ¬ Among (six .late) [0, 0, 1] [1]) ∧
    (Sets (six .late) [0, 1, 2, 3] [0, 1, 2] [0, 1, 2] ∧ ¬ Sets (six .late) [0, 1, 2, 3] [0, 1, 2] [0, 1]) ∧
    (Sets (six (.quorum 2)) [0, 1, 2, 3] [0, 1, 2] [0, 1] ∧ ¬ Sets (six (.quorum 2)) [0, 1, 2, 3] [0, 1, 4] [0, 1] ∧
      ¬ Sets (six (.quorum 2)) [0, 1, 2, 3] [0, 1, 2] [0, 3]) ∧
    Sets (six .echo) [0, 1, 2] [0, 1, 2] [0, 1, 2] ∧ ¬ Sets (six .echo) [0, 1, 2, 3] [0, 1, 2] [0, 1, 2] := by
  simp +decide [Among, Sets, Big, Quo.atLeast]

/-- Approvals that name a set count for late sets and not for quorums, and the resettable parties are those of the setting. -/
theorem places : (late _ (world .late)).named = true ∧ (quo _ (world .late) 2).named = false ∧
    [0, 1].map (late _ (world .late)).res = [false, true] ∧ [0, 1].map (quo _ (world .late) 2).res = [false, true] := by
  simp [late, quo, world]

/-- A session with a late set needs holders, the set among them, all of it taking part, and approvals of its honest members. -/
theorem rule_late :
    let may := (rule (six .late) (world _) (env _) held nofun).may
    let l : List (Appr (Fin 6) Nat) := [(1, 8, none), (2, 8, some [0, 1, 2]), (4, 8, none)]
    may (ses 0 [0, 1, 2] [0, 1, 2]) l ∧ ¬ may (ses 3 [0, 1, 2] [0, 1, 2]) l ∧ ¬ may (ses 1 [0, 1, 2] [0, 1, 2]) l ∧
      ¬ may (ses 0 [0, 1, 4] [0, 1, 4]) l ∧ ¬ may (ses 0 [0, 1, 2] [0, 1]) l ∧ ¬ may (ses 0 [0, 1, 3] [0, 1, 3]) l := by
  simp +decide [rule, ses, held, world, cor, Among, Big, Approved]

/-- With quorums, the honest members of a quorum of the set approve with no name. -/
theorem rule_quorum :
    let may := (rule (six (.quorum 2)) (world _) (env _) held nofun).may
    let l : List (Appr (Fin 6) Nat) := [(1, 8, none), (2, 8, some [0, 1, 2]), (3, 8, none)]
    may (ses 0 [0, 1, 2] [0, 1]) l ∧ ¬ may (ses 3 [0, 1, 2] [0, 1]) l ∧ ¬ may (ses 1 [0, 1, 2] [0, 1]) l ∧ ¬ may (ses 0 [0, 1, 4] [0, 1]) l ∧
      ¬ may (ses 0 [0, 1, 2] [1]) l ∧ ¬ may (ses 0 [0, 1, 2] [1, 3]) l ∧ ¬ may (ses 0 [0, 1, 2] [0, 1, 2]) l := by
  simp +decide [rule, ses, held, world, cor, Among, Big, Quo.atLeast]

/-- With an echo the slot names the set, and all of it takes part. -/
theorem rule_echo :
    let may := (rule (six .echo) (world _) (env _) held nofun).may
    let l : List (Appr (Fin 6) Nat) := [(1, 8, none), (2, 8, some [0, 1, 2])]
    may (ses 2 [0, 1, 2] [0, 1, 2]) l ∧ ¬ may (ses 0 [0, 1, 2] [0, 1, 2]) l ∧ ¬ may (ses 2 [0, 1, 2] [0, 1]) l ∧
      ¬ may (ses 2 [0, 1, 2] [0, 1, 2]) l.tail := by
  simp +decide [rule, ses, held, world, cor, Big, Approved]

/-- The script prepares the source, has the honest members that take part approve, and calls the session. -/
theorem session_calls (said) (G) : ((session (HX := Nat) (HY := Nat) (world .late) (.ask 5 fun c : Nat => .ret [c]) 3 [0, 1, 2] [0, 2] 8 4 said).run
      (fun l q => .pure (match q with | .inr (.inr _) => .inr (.inr (.inl 6)) | _ => .inr (.inl [(1 : Rat)]), q :: l)) []).E G =
    G ([1], [.inr (.inl ⟨3, [6], 8, [0, 1, 2], [0, 2], 4, said⟩), .inl (.approve (2, 8, none)), .inr (.inr (.inl 5))]) := by
  unfolds [session, Arr.script, approveAll, honest, cor, world]

/-- Under adaptive corruption no party is corrupt at first, and a map is linear, reads records below the cap and has values in V.
A record that was not read counts as 0. -/
theorem admitted :
    let B (g : Nat) (V : Rat → Prop) := parA (X := Rat) (six .echo) Rat g V
    (B 2 fun _ => True).cor 0 = false ∧ (B 2 fun _ => True).adm [0, 1] (· 1) ∧ ¬ (B 1 fun _ => True).adm [0, 1] (· 1) ∧
      ¬ (B 2 (· = 0)).adm [0, 1] (· 1) ∧ ¬ (B 2 fun _ => True).adm [0, 1] (· 1 + 1) ∧
      (Arr.par (X := Rat) (O := Rat) _ (world .echo) Rat fun _ => True).x0 = 0 := by
  refine ⟨rfl, ⟨⟨⟨fun _ _ _ => rfl, fun _ _ h => h 1 (by simp)⟩, by decide⟩, fun _ => trivial⟩, fun h => absurd h.1.2 (by decide),
    fun h => absurd (h.2 fun _ => 1) (by decide +kernel), fun h => absurd (h.1.1.lin (fun _ => 0) (fun _ => 0) 1) (by decide +kernel), rfl⟩

/-- Coordinates must be linear, and must tell apart any two values in V. -/
theorem separates : Separates (O := Rat × Rat) Rat (·.2 = 0) [(·.1)] ∧ Separates (O := Rat × Rat) Rat (fun _ => True) [(·.1), (·.2)] ∧
    ¬ Separates (O := Rat × Rat) Rat (fun _ => True) [(·.1)] ∧ ¬ Separates (O := Rat × Rat) Rat (·.2 = 0) [(·.1), (·.1 + 1)] := by
  refine ⟨⟨?_, fun x y a b h => Prod.ext (h _ (.head _)) (a.trans b.symm)⟩,
    ⟨?_, fun x y _ _ h => Prod.ext (h _ (.head _)) (h (·.2) (.tail _ (.head _)))⟩, fun h => ?_, fun h => ?_⟩
  · simp only [List.forall_mem_singleton]; exact fun _ _ _ => rfl
  · simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, nofun⟩
  · exact absurd (h.2 (0, 0) (0, 1) trivial trivial (by simp)) (by decide +kernel)
  · exact absurd (h.1 _ (.tail _ (.head _)) (0, 0) (0, 0) 1) (by decide +kernel)

/-- With no plain sum after the first step no mask is needed. With one, a mask that is never drawn does not serve. -/
theorem steerable : Steerable (prg true) (fun n => if n = 1 then .sum else .gated) 0 .zero still ∧
    ¬ Steerable (prg true) (fun n => if n = 2 then .sum else .gated) 0 .zero still := by
  refine ⟨.inl fun n h => by simp [show n ≠ 1 by omega], ?_⟩
  rintro (h | ⟨_, _, _, _, _, _, ⟨m⟩⟩)
  · exact h 2 (Nat.le_refl 2) rfl
  · exact absurd m.mass (by decide +kernel)

/-- A system that answers no call. -/
def mute : System (six .echo) Nat Nat Nat Nat Nat Nat Unit Unit :=
  ⟨⟨Unit, Unit, ⟨Unit, .pure (), fun _ _ => .zero, fun _ _ => .zero⟩, ⟨Unit, (), fun _ _ => Prog.fail⟩⟩, fun _ => True, fun _ => 0,
    ⟨Unit, (), fun _ _ => Prog.fail⟩⟩

/-- A script that draws its values from d obtains d if d has mass 1, and obtains those values of r that it gives often enough. -/
theorem obtains : (Obtains mute (.ret [1]) (.pure [1]) ∧ ¬ Obtains mute (.ret [1]) (.pure [2]) ∧ ¬ Obtains mute Prog.fail .zero) ∧
    ObtainsIf mute (.ret [1]) (.pure [1]) (fun _ => True) ∧ ObtainsIf mute (.ret [1]) (unif [[1], [2]]) (· = [1]) ∧
      ¬ ObtainsIf mute (.ret [1]) (unif [[1], [2]]) (fun _ => True) ∧ ¬ ObtainsIf mute Prog.fail .zero fun _ => True := by
  have o : ∀ v F, ((mute.net.absorb (.ret v : Prog _ _ (List Nat))).out mute.R.sys).E F = F v := fun v F => by unfolds [mute, Simu.absorb, Res.sys]
  have t : Test fun v : List Nat => ind (v == [2]) := fun _ => ⟨ind_nonneg _, ind_le_one _⟩
  have two : ∀ f : List Nat → Rat, (unif [[1], [2]]).E f = (f [1] + f [2]) / 2 := fun f => by
    simp only [E, unif, List.map, lsum, List.length]; grind
  refine ⟨⟨⟨by decide +kernel, fun F _ => by rw [o, E_pure]⟩, fun h => ?_, fun h => absurd h.1 (by decide +kernel)⟩,
    ⟨by decide +kernel, fun F _ => by simp [o]⟩, ⟨by decide +kernel, fun F h => ?_⟩, fun h => ?_, fun h => absurd h.1 (by decide +kernel)⟩
  · have := h.2 _ t; rw [o, E_pure] at this; revert this; decide +kernel
  · have := h [1]; rw [o, two]; simp; grind
  · have := h.2 _ t; rw [o, two] at this; simp at this; revert this; decide +kernel

/-- A reusable slot behind the wrapper binds once, to an input that all honest members approved, and opens for that input only. -/
theorem spends : Says ((⟨_, fun _ => none, spendStep pol⟩ : Simu _ _ _ _).on (ideal (prg false) pol 77 [7] still))
    [hon (.approve (3, 8, none)) .unit, hon (.approve (3, 6, none)) .unit, hon (.approve (4, 6, none)) .unit,
     adv (.inl (.bind 1 6)) (.inl (.bit false)), adv (.inl (.hold 3 0)) (.inl (.pub (some 1))), adv (.inl (.hold 3 1)) (.inl (.pub (some 2))),
     adv (.inl (.bind 1 8)) (.inl (.bit false)), adv (.inl (.opn 1 6)) (.inl (.val none)), hon (.approve (4, 8, none)) .unit,
     adv (.inl (.bind 1 8)) (.inl (.bit true)), adv (.inl (.bind 1 6)) (.inl (.bit false)), adv (.inl (.opn 1 6)) (.inl (.val (some 10))),
     adv (.inl (.opn 1 6)) (.inl (.val (some 108)))] := by
  steps [Simu.on, spendStep, ideal, exec, oracle, lazy, look, E_one, still, pol, prg, read1, Cache.keep, Cache.val, pubs, ESt.Ready, Prg.name,
    HP.prog, Pol.Signed, Pol.Gate, Approved]

end Frm.Test.Rule

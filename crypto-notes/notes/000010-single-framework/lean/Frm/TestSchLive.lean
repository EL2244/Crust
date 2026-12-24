import Frm.TestLive
import Frm.RunLiveLower
import Frm.RunLiveStd
/-! Tests of the network that delivers and of the conditions under which a session completes. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ad Frm.Live

/-- A request with the label (1, 8, j) and the value v. -/
def rq (j v : Nat) : Rq := ⟨(1, 8, j), [], [], fun _ => v⟩
/-- A layer with a fixed log. It allows requests of values other than 30, shows every value and notes the parties that are woken. -/
def board : Step (List Nat) (NQ Nat Nat Nat Nat Nat Nat Unit) (NA Nat Nat Nat Nat Nat Nat Nat Unit) := fun s q => .pure <| match q with
  | .inr (.inr (.inl (.inl .log))) => (.inr (.inr (.inl (.inl (.log [(4, rq 1 40), (3, rq 0 30), (3, rq 1 31), (4, rq 2 42)])))), s)
  | .inr (.inr (.inl (.inl (.allow _ r)))) => (.inr (.inr (.inl (.inl (.bit (r.fn id != 30))))), s)
  | .inr (.inr (.inl (.inl (.look r)))) => (.inr (.inr (.inl (.inl (.val (some (r.fn id)))))), s)
  | .inr (.inl (i, _)) => (.inr (.inl ()), i :: s)
  | _ => (.inr (.inl ()), s)

/-- A delivery takes the request of the party with the label, gives its value if the layer allows it, and wakes the party. -/
theorem deliver_values (G) : ((deliver 1 8 1 3).run board []).E G = G (some 31, [3]) ∧ ((deliver 1 8 1 4).run board []).E G = G (some 40, [4]) ∧
    ((deliver 1 8 0 3).run board []).E G = G (none, [3]) ∧ ((deliver 1 8 2 3).run board []).E G = G (none, []) ∧
    ((deliver 1 6 1 3).run board []).E G = G (none, []) := by
  unfolds [deliver, layer, act, board, rq, List.find?]

/-- Over verified openings a session delivers the echo on a one-time slot and then the values of the program, one in each round. -/
theorem session_values (G) :
    let out (once : Bool) (d : Nat) := ((honestRun (.ret ()) once [3, 4] none 1 8 d fun _ l => .ret l).out
      (scheme (prg once) pol [7] ((vbox par).on still)).sys).E G
    out true 2 = G [[some 55, some 55], [some 10, some 10], [some 108, some 108]] ∧ out false 2 = G [[some 10, some 10], [some 108, some 108]] := by
  unfolds [honestRun, session, rounds, each, deliver, layer, act, viaHash, List.find?, Res.sys, Proto.on, Res.par, scheme, run, party, infos, opn,
    advance, vbox, Ad.All, box, readAll, oracle, still, pol, par, prg, read1, lazy, look, E_one, Cache.keep, Cache.val, Prg.name, Approved, HP.prog,
    BSt.Asked]

/-- Values given in the session of another slot do not count as earlier steps. -/
theorem earlier_slot : ¬ Earlier false (⟨fun _ => none, [], [(3, { r1 8 with lab := (2, 8, 1) })]⟩ : BSt Nat Nat _ Nat Nat) 3 (r2 8) := by
  simp [Earlier, r2, Nat.forall_lt_succ_right]

/-- Each clause of the condition that a slot may open refuses a case that the others admit. The echo has to be admissible on one-time slots only. -/
theorem opens_sides :
    let B (adm : List Nat → Prop) : BoxPar Nat Nat Nat := ⟨pol.cor, (3 ≤ ·.length), fun G φ => adm G ∧ Rd G φ, 0⟩
    let Γ (once : Bool) : Prg Nat Nat Nat Nat Nat Nat Nat Nat :=
      ⟨once, fun a => [0, a], fun _ p => some (p ++ [9]), fun a _ _ _ => .ret (some (· a)), 55⟩
    let r (g : Nat) := (g + 3, 0)
    (Opens (Γ true) pol (B fun _ => True) 1 8 r [3, 4, 9] [4, 3] ∧ Opens (Γ false) pol (B (· ≠ [])) 1 8 r [3, 4, 9] [4, 3]) ∧
      ¬ Opens (Γ true) pol (B (· ≠ [])) 1 8 r [3, 4, 9] [3, 4] ∧ ¬ Opens (Γ true) pol (B (· = [])) 1 8 r [3, 4, 9] [3, 4] ∧
      ¬ Opens (Γ true) pol (B fun _ => True) 1 8 r [3, 4, 9] [3] ∧ ¬ Opens (Γ true) pol (B fun _ => True) 1 8 r [3, 4, 9] [3, 4, 9] ∧
      ¬ Opens (Γ true) pol (B fun _ => True) 1 8 r [3, 4, 9] [3, 4, 3] ∧ ¬ Opens (Γ true) pol (B fun _ => True) 2 8 r [3, 4, 9] [3, 4] ∧
      ¬ Opens (Γ true) pol (B fun _ => True) 2 8 r [3, 5, 9] [3, 5] ∧
      ¬ Opens (Γ true) pol { B fun _ => True with cor := (· == 8) } 1 8 r [3, 4, 9] [3, 4] ∧
      ¬ Opens (Γ true) pol { B fun _ => True with adm := fun _ _ => True } 1 8 r [3, 4, 9] [3, 4] ∧
      ¬ Opens (Γ true) pol { B fun _ => True with Q := (4 ≤ ·.length) } 1 8 r [3, 4, 9] [3, 4] ∧
      ¬ Opens (Γ true) { pol with cor := fun _ => true } { B fun _ => True with cor := fun _ => true } 1 8 r [3, 4, 9] [] := by
  refine ⟨⟨⟨rfl, fun _ _ h => h.2, rfl, rfl, by decide, by simp [pol]; omega, by decide, nofun, fun _ => ⟨trivial, fun _ _ _ => rfl⟩, fun _ φ e => ?_⟩,
    ⟨rfl, fun _ _ h => h.2, rfl, rfl, by decide, by simp [pol]; omega, by decide, nofun, nofun, fun _ φ e => ?_⟩⟩,
    fun h => (h.echo rfl).1 rfl, fun h => (nomatch (h.adm [] _ rfl).1), fun h => absurd ((h.mem 4).2 (by decide)) (by decide),
    fun h => absurd ((h.mem 9).1 (by decide)) (by decide), fun h => absurd h.nodup (by decide), fun h => absurd h.set (by decide),
    fun h => absurd h.ok (by simp [pol]), fun h => absurd (congrFun h.cor 8) (by decide),
    fun h => absurd (h.reads [] (· 0) trivial id (· + 1) nofun) (by decide), fun h => absurd h.q (by decide), fun h => h.ne rfl⟩
  all_goals cases e; exact ⟨by simp, fun _ _ h => h 1 (by simp)⟩

end Frm.Test

import Frm.TestGuard
import Frm.GameSecTwo
import Frm.EvGuard
import Frm.EvPaillier
import Frm.SelLms
import Base.Coupling
/-! Tests of conditions on noisy evaluation and guarded programs, of games with a hidden bit, and of selections. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Std Frm.Ev

private theorem test_ind {α : Type} (f : α → Bool) : Test fun a => ind (f a) := fun _ => ⟨ind_nonneg _, ind_le_one _⟩
private theorem supp_self {α : Type} (x : α) : (Dist.pure x).Supp x := ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩

/-- The opened value is the product of key and input, and the simulated one is 10. The condition speaks of generated keys and good inputs only. -/
theorem flood_sides :
    let N (good : Nat → Prop) : Gev Nat Nat Nat Nat Nat Unit Unit :=
      ⟨.pure 5, .pure 0, id, fun _ _ => .ret true, fun _ => good, fun m k e => m * k + e, fun _ _ => 0, fun _ _ => .pure 10⟩
    (N (· = 2)).Flood 0 ∧ ¬ (N (· ≤ 2)).Flood (1 / 2) ∧ (N (· ≤ 2)).Flood 1 := by
  refine ⟨fun k m hk hm g _ => ?_, fun h => absurd (h 5 1 (supp_self _) (by decide) _ (test_ind (· == 5))) (by decide +kernel),
    fun k m _ _ g hg => ?_⟩
  · cases supp_pure hk; cases hm; simp
  · have := hg (m * k + 0); have := hg 10; simp only [E_map, E_pure]; grind

/-- A slot is simulated from the output on the inputs that V names: here the program is right for the input 0 only. -/
theorem outSimOn_sides :
    let Γ : Prg Nat Nat Nat Nat Nat Nat Nat Nat := ⟨true, fun _ => [], fun _ _ => none, fun a _ m _ => .ret (some fun v => v a + m), 0⟩
    let S (V : Nat → Prop) (idx : Nat → Option Nat) :=
      OutSimOn Γ (bit 0) (fun _ => V) .pure List.length idx 1 [7] (fun _ _ _ o => .ret [o]) 0
    (S (· = 0) some ∧ ¬ S (· ≤ 1) some) ∧ S (· = 0) (fun _ => none) ∧ ¬ S (· ≤ 1) fun _ => none := by
  refine ⟨⟨⟨nofun, fun k a g W m τ hk hm _ G _ => ?_⟩, fun h => ?_⟩, ⟨fun k a m τ hk hm _ G _ => ?_, nofun⟩, fun h => ?_⟩
  · cases hm; cases a <;> unfolds [trace, hbind, two, bit, HP.prog]
  · exact absurd (h.slot 5 0 0 [] 1 [] (supp_self _) (by decide) rfl _ (test_ind (·.1 == [6]))) (by decide +kernel)
  · cases hm; cases a <;> unfolds [trace, hbind, two, bit, HP.prog]
  · exact absurd (h.key 5 0 1 [] (supp_self _) (by decide) rfl _ (test_ind (·.1 == [6]))) (by decide +kernel)

/-- With n = 35, λ = 12 and μ = 3 the record is a key, and decryption is L(c^λ mod n²) μ mod n, with L(u) = (u − 1) / n rounded down. -/
theorem paillier_values : PaiKey (36, 35, 12, 3) ∧ ¬ PaiKey (48, 35, 12, 3) ∧ paiDec 35 12 3 (paiEnc 35 9 3) = 9 ∧ paiDec 35 1 1 70 = 1 ∧
    paiDec 35 1 1 69 = 1 := by
  refine ⟨⟨36, 35, 12, 3, rfl, by decide, fun a h => ?_, rfl, rfl, by decide⟩, fun ⟨x, n, l, μ, h, _, _, _, e, _⟩ => ?_, by decide +kernel⟩
  · rw [Nat.pow_mod]; rw [Nat.gcd_comm, Nat.gcd_rec] at h
    exact (by decide +kernel : ∀ b < 35, Nat.gcd b 35 = 1 → b ^ 12 % 35 = 1) _ (Nat.mod_lt _ (by decide)) h
  · simp only [Prod.mk.injEq] at h
    cases (by omega : x = 48); cases (by omega : n = 35); cases e

/-- The distinguisher outputs the guess of the bit if it counts and false otherwise, negated on demand. One approval of the bad input
voids the challenge on a reusable slot only. -/
theorem played_values :
    let T : Guess Nat Nat Nat Nat Nat Nat (List Nat) (FA Nat Nat Nat) (FC Nat Nat Nat (Nat × Nat × Nat) Nat) :=
      .ask (.inr (.inl (.chal 1))) fun a => .ask (.inl (.approve (3, 8, none))) fun _ =>
        .ret (match a with | .inr (.inl (.inl y)) => y == [5, 1, 1, 7] | _ => false)
    let p (once b neg : Bool) := ((Sec.played sec pol once 5 b neg T).out (alg.res pol once [7]).sys).Pr id
    [p true true false, p true false false, p true true true, p true false true, p false true false, p false true true, p false false true] =
      [1, 0, 0, 1, 0, 1, 1] := by
  unfolds [Sec.played, Proto.absorb, Guess.fair, Sec.challenger, Sec.once, Sec.Void, dec_true, dec_false, and_assoc, keep, hashH, sec, Alg.res, alg, pol,
    lazy, look, E_one, Pol.Signed, Pol.Gate, Approved]

/-- A game whose challenge fails for the bit 0 runs for the bit 1 only, on both kinds of slot. -/
theorem runs_bit (once : Bool) :
    let Z : Sec Nat Nat Nat Nat Nat Nat := ⟨fun _ b _ => if b then .ret 0 else Prog.fail, fun _ _ _ => False⟩
    let runs := Sec.Runs Z pol once alg.gen (fun k => (alg.at k).res pol once [7]) (.ask (.inr (.inl (.chal 1))) fun _ => .ret true)
    runs true ∧ ¬ runs false := by
  refine ⟨fun k _ => ?_, fun h => ?_⟩
  · unfolds [mass, Sec.challenger, Sec.once, hashH, Alg.res, Alg.at, alg]
  · have := h 5 (supp_self _); revert this; unfolds [mass, Sec.challenger, Sec.once, hashH, Alg.res, Alg.at, alg]

/-- Place 0 is hidden, H is asked at the hidden value plus input and counter, even answers are admissible, and y selects place y / 2. -/
def pick : Pre.Sel Nat Nat Nat Nat Nat Nat Nat Nat :=
  { v0 := 0, gen := .zero, pub := fun k => k 0, pre := fun _ => .zero, first := (· == 0), pt := fun _ _ a m c => a 0 + m + c,
    adm := fun y => if y % 2 = 0 then some (y / 2) else none, rev := (· == ·), bound := 2 }

/-- The program of slot 1 is for one use. It opens from record 2 the hidden value and then the selected value, as the single signer does. -/
theorem selection :
    let v (g i : Nat) := 10 * g + i
    let τ : Table Nat Nat := [(28, 4), (29, 6), (30, 1), (31, 2)]
    let row (x : Nat → Nat) := [x 0, x 1, x 2, x 3]
    let opens (m : Nat) (vs : List (Nat → Nat)) := (det τ ((pick.prg Nat).next 1 [.inl 0, .inr ([3], 0)] m vs)).join.map fun φ => row (φ v)
    (pick.prg Nat).once = true ∧ opens 8 [] = some [20, 0, 0, 0] ∧ opens 8 [v 2] = some [0, 0, 22, 0] ∧ opens 10 [v 2] = some [0, 21, 0, 0] ∧
      ((((pick.two Nat).fin (v 0) 0 (v 2) 8).run (fun _ x => .pure (x - 24, ())) ()).map fun r => (row r.1.1, r.1.2.map row)).atoms =
        [(([20, 0, 0, 0], some [0, 0, 22, 0]), 1)] := by
  refine ⟨rfl, ?_, ?_, ?_, by decide +kernel⟩ <;> simp +decide [Pre.Sel.prg, Pre.Sel.search, Pre.Sel.proj, pick, hbind, det, look]

/-- For LMS the hidden place is the randomizer. The digits select one value on each chain and the path, and never a seed. -/
theorem lms_places (L : Pre.Lms 1 2 3 Nat Nat Nat Nat) :
    let places : List (Pre.Pl 1 2 3) := [.seed 0 0, .rand, .idx, .link 0 1, .link 0 2, .link 1 1, .link 1 2, .path 0]
    places.map L.sel.first = [false, true, false, false, false, false, false, false] ∧
      places.map (L.sel.rev fun i => if i = 0 then 1 else 2) = [false, false, false, true, false, false, true, true] :=
  ⟨rfl, rfl⟩

/-- The simulator of a selection opens the hidden table and then the selected one, if there is one. The seeds are read back from the key. -/
theorem selection_sim (a b : Nat → Nat) (L : Pre.Lms 1 2 3 Nat Nat Nat Nat) (x) :
    Pre.selSim (Pt := Nat) (Pk := Nat) (Pp := Nat) (HX := Nat) (HY := Nat) 0 [Pre.mkS [3] 0] 8 (a, some b) = .ret [a, b] ∧
    Pre.selSim (Pt := Nat) (Pk := Nat) (Pp := Nat) (HX := Nat) (HY := Nat) 0 [Pre.mkS [3] 0] 8 (a, none) = .ret [a] ∧
    (pick.prg Nat).W 0 [.inl 0, Pre.mkS [3] 0] = some [3] ∧ Pre.Lms.sk (L.key x) = x :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A simulator that draws its state at the first call keeps that state for later calls. -/
theorem drawStep_values :
    answers (Simu.on ⟨_, none, Ls.drawStep (fun (t a : Nat) => .ret (t + a, 2 * t)) (unif [1, 2])⟩ shaky).sys [.inr 10, .inr 20, .inr 30] =
      [([.inr 11, .inr 22, .inr 34], 1 / 2), ([.inr 12, .inr 24, .inr 38], 1 / 2)] ∧
    Arith.lsum [1, 2, 4] (fun a : Int => 3 * a) = 21 := by
  decide +kernel

end Frm.Test

import Frm.TestStd
import Frm.EvHonest
import Frm.EvLin
import Frm.EvUnit
import Frm.LssLiveAll
import Frm.MacCap
import Frm.MacFree
import Frm.RunForReq
import Frm.RunMore
import Frm.CmaCost
import Frm.SelRun
import Frm.SelGame
import Frm.UovOil
/-! Tests of conditions on adversaries, programs, moduli and layers, and of the costs of calls. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Ev

private theorem test_ind {α : Type} (f : α → Bool) : Test fun a => ind (f a) := fun _ => ⟨ind_nonneg _, ind_le_one _⟩
private theorem supp_self {α : Type} (x : α) : (Dist.pure x).Supp x := ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩

/-- Honest parties approve inputs below 5 only. Corrupt parties, answers with another key and coins that cannot fall are free. -/
theorem within_sides :
    let ok (T : Prog (SH Nat Nat Nat ⊕ Unit) (SB Nat Nat ⊕ Unit) Unit) := Std.Within pol (· < 5) 6 T
    let appr (i m : Nat) : Prog (SH Nat Nat Nat ⊕ Unit) (SB Nat Nat ⊕ Unit) Unit := .ask (.inl (.approve (i, m, none))) fun _ => .ret ()
    let after (p : Nat) := Prog.ask (.inl (.key 3)) fun b => match b with | .inl (.key (some q)) => if q = p then appr 3 8 else .ret () | _ => .ret ()
    (ok (appr 3 4) ∧ ¬ ok (appr 3 8) ∧ ok (appr 9 8)) ∧ (ok (after 7) ∧ ¬ ok (after 6)) ∧
      (¬ ok (.ask (.inr ()) fun _ => appr 3 8) ∧ ¬ ok (.ask (.inl (.key 3)) fun b => if b matches .inl (.key none) then appr 3 8 else .ret ())) ∧
      ok (.coin null fun _ => appr 3 8) ∧ ¬ ok (.coin (.pure true) fun b => if b then appr 3 8 else .ret ()) := by
  refine ⟨by simp [Std.Within, pol], ⟨⟨nofun, fun b h => ?_⟩, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun b ⟨w, m, h⟩ => ?_, fun h => ?_⟩
  · dsimp only; split
    · cases h _ rfl; trivial
    · trivial
  · exact absurd ((h.2 (.inl (.key (some 6))) (by simp)).1 _ rfl rfl) (by decide)
  · exact absurd ((h.2 (.inr ()) nofun).1 _ rfl rfl) (by decide)
  · exact absurd ((h.2 (.inl (.key none)) nofun).1 _ rfl rfl) (by decide)
  · cases List.mem_singleton.1 m; exact absurd h (by decide +kernel)
  · exact absurd ((h true (supp_self _)).1 _ rfl rfl) (by decide)

/-- The maps have to be linear for every input and every answer of H. Inputs that the test refuses have no map. -/
theorem linear_sides :
    let L (φ : Int → Bool → Int → Int) : Lev Int Unit Int Int Int Unit Bool :=
      ⟨.zero, fun _ => (), fun _ m => .ask () fun y => .ret (if m = 0 then none else some (φ m y)), fun _ _ => id, fun _ _ => id, fun _ _ _ => rfl⟩
    (L fun m _ x => m * x).Linear Int ∧ (L fun m _ x => if m = 0 then 1 else x).Linear Int ∧ ¬ (L fun m _ x => x + (m - 1)).Linear Int ∧
      ¬ (L fun _ y x => if y then x * x else x).Linear Int ∧ ¬ (L fun _ _ x => x.natAbs).Linear Int := by
  refine ⟨fun _ m y φ e a b r => ?_, fun _ m y φ e a b r => ?_, fun h => absurd (h () 2 true _ rfl 0 0 1) (by decide),
    fun h => absurd (h () 1 true _ rfl 1 1 1) (by decide), fun h => absurd (h () 1 true _ rfl 0 1 (-1)) (by decide)⟩
  · split at e <;> cases e
    show m * (a + r * b) = m * a + r * (m * b); grind
  · split at e <;> cases e
    simp only [*, if_false]

/-- The opened value has to follow from the output for generated keys and for inputs that pass the test. -/
theorem back_sides :
    let L (pass : Nat → Bool) : Fev Nat Nat Nat Nat Nat Nat Unit Unit :=
      ⟨.pure 5, (· + 1), fun _ m => .ret (if pass m then some (m + 1) else none), (· + ·), fun p t k => p + t * k, fun p _ o => p + o + 3⟩
    (L (· == 1)).Back ∧ ¬ (L (· ≤ 1)).Back := by
  refine ⟨fun k hk m t e => ?_, fun h => absurd (h 5 (supp_self _) 0 _ rfl) (by decide)⟩
  cases supp_pure hk; split at e <;> cases e; simp_all

/-- An exponent kills the units modulo N if it is a multiple of their exponent, which is 2 for N = 8. Non-units do not count. -/
theorem kills_sides : Kills 8 2 ∧ Kills 8 0 ∧ ¬ Kills 8 1 ∧ ¬ Kills 8 3 ∧ ¬ Kills 5 2 := by
  refine ⟨fun a h => ?_, fun _ _ => rfl, fun h => absurd (h 3 rfl) (by decide), fun h => absurd (h 3 rfl) (by decide),
    fun h => absurd (h 2 rfl) (by decide)⟩
  rw [Nat.pow_mod]; rw [Nat.gcd_comm, Nat.gcd_rec] at h
  exact (by decide : ∀ b < 8, Nat.gcd b 8 = 1 → b ^ 2 % 8 = 1) _ (Nat.mod_lt _ (by decide)) h

/-- The premise on the modulus holds for 3. It fails for the prime 2, for 9, and for 561, which passes the test on all units. -/
theorem prime_sides : (PrimeMod 3 ∧ FermatPrime 3) ∧ (¬ PrimeMod 2 ∧ ¬ FermatPrime 2) ∧ (¬ PrimeMod 9 ∧ ¬ FermatPrime 9) ∧
    ¬ PrimeMod 561 ∧ ¬ FermatPrime 561 := by
  have f : ∀ x : Nat, x % 3 ≠ 0 → x ^ (3 - 1) % 3 = 1 := fun x h => by
    rw [Nat.pow_mod]; exact (by decide : ∀ b < 3, b ≠ 0 → b ^ 2 % 3 = 1) _ (Nat.mod_lt _ (by decide)) h
  exact ⟨⟨⟨by decide, f⟩, ⟨by decide, f⟩⟩, ⟨fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide)⟩,
    ⟨fun h => absurd (h.2 2 (by decide)) (by decide), fun h => absurd (h.2 2 (by decide)) (by decide)⟩,
    fun h => absurd (h.2 3 (by decide)) (by decide +kernel), fun h => absurd (h.2 3 (by decide)) (by decide +kernel)⟩

/-- A resource with a cap answers honest calls at no cost, and stops at the call of the adversary that would pass the cap. -/
theorem cap_run : Says (Comp.capped id 5 ⟨Nat, .pure 1, add, add⟩)
    [adv 2 1, hon 9 3, stops 4, adv 3 12, stops 1, adv 0 15, hon 1 15, hon 0 16] := by
  steps [Comp.capped, add]

/-- The order under a budget sees only distinguishers whose calls at the adversary's interface stay within it. -/
theorem leB_sides :
    let R (c : Nat) : Res Nat Nat Nat Nat := ⟨Unit, .pure (), fun _ _ => .pure (0, ()), fun _ _ => .pure (c, ())⟩
    LeB (fun _ => 1) 0 0 (R 1) (R 2) ∧ ¬ LeB (fun _ => 1) 1 (1 / 2) (R 1) (R 2) ∧
      ¬ LeB (fun _ => 1) 0 (1 / 2) ⟨Unit, .pure (), fun _ _ => .pure (1, ()), (R 1).adv⟩ (R 1) ∧
      ¬ LeB (fun _ => 1) 0 (1 / 2) (R 1) ⟨Unit, .zero, (R 1).hon, (R 1).adv⟩ := by
  refine ⟨fun α T h g _ => ?_,
    fun h => absurd (h _ (script [.inr 0]) (by simp [script, Budget, Prog.map, Prog.bind]) _ (test_ind (· == [.inr 1]))) (by decide +kernel),
    fun h => absurd (h _ (script [.inl 0]) (by simp [script, Budget, Prog.map, Prog.bind]) _ (test_ind (· == [.inl 1]))) (by decide +kernel),
    fun h => absurd (h _ (.ret ()) trivial _ (test_ind fun _ => true)) (by decide +kernel)⟩
  simp only [Prog.out, Res.sys, E_map, E_bind, E_pure, Rat.add_zero]
  refine le_of_eq' ?_
  induction T with
  | ret x => rfl
  | ask q k ih => cases q with
    | inl q => simpa [Prog.run] using ih _ (h.2 _)
    | inr q => exact absurd h.1 (by simp)
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_congr_supp fun b hb => ih b (h b hb)

/-- A distinguisher is within bounds if its calls are allowed on both sides, its coins have mass 1 and its costs fit. -/
theorem bounds_sides :
    let ok (n : Nat) (l : List (Nat ⊕ Nat)) := Comp.Within (B := Unit) (C := Unit) (· < 3) (· < 5) id n (script l)
    (ok 4 [.inl 2, .inr 4] ∧ ¬ ok 3 [.inl 2, .inr 4] ∧ ¬ ok 9 [.inl 2, .inl 4] ∧ ¬ ok 9 [.inr 5]) ∧
      ¬ Comp.Within (B := Unit) (C := Unit) (· < 3) (· < 5) id 9 (.coin part .ret) ∧
    Answers (⟨Nat, .pure 1, add, add⟩ : Res Nat Nat Nat Nat) ∧ ¬ Answers shaky := by
  refine ⟨by simp [Comp.Within, script, Tot, Budget, Prog.map, Prog.bind], fun h => absurd h.1.1 (by decide +kernel),
    ⟨fun _ _ => True, fun _ _ _ _ _ => trivial, mass_pure _, fun _ _ => trivial, fun _ _ _ _ _ => ⟨mass_pure _, fun _ _ => ⟨trivial, trivial⟩⟩,
      fun _ _ _ _ _ _ => ⟨mass_pure _, fun _ _ => trivial⟩⟩,
    fun ⟨_, h⟩ => absurd (h.adv 0 _ 0 (h.init _ (supp_self _)) trivial (by decide)).1 (by decide +kernel)⟩

/-- The costs of requests, activations and calls of H, and the bound on the calls of H for one step of a program. -/
theorem costs_of_calls :
    let l : List (SH Nat Nat Nat ⊕ (Nat × Act Nat Nat) ⊕ Nat ⊕ Nat) :=
      [.inl (.hash 0), .inl (.key 0), .inr (.inl (0, .next 0 0)), .inr (.inr (.inl 7)), .inr (.inr (.inr 0))]
    l.map (sCost 2 3) = [2, 0, 3, 0, 2] ∧ l.map (actCost id) = [0, 0, 1, 7, 0] ∧ l.map (advCost _ (upCost _ _ _ _ id)) = [0, 0, 0, 7, 0] ∧
    [.inl (.opn 3 (r0 8)), .inl (.get 3 (r0 8)), .inl (.info 3 0), .inr 7].map (reqCost id) = [1, 0, 0, 7] ∧
    (prg true).Calls 1 ∧ ¬ (prg true).Calls 0 := by
  refine ⟨rfl, rfl, rfl, rfl, fun a p m vs => ?_, fun h => absurd (h 0 [] 0 []).1 (by decide)⟩
  match vs with | [] | [_] | [_, _] | _ :: _ :: _ :: _ => simp [prg, HP.prog, Budget]

/-- Two digests cover a third if at each place one of them has a digit that is no larger. -/
theorem covers_sides :
    let L : Pre.Lms 0 2 3 Nat Nat Nat (Fin 4 × Fin 4) :=
      ⟨0, .zero, .zero, fun _ _ _ => id, fun _ _ => 0, fun _ _ _ _ => 0, id, fun _ _ _ => id, fun y i => if i = 0 then y.1 else y.2⟩
    L.Covers (1, 3) (3, 1) (1, 1) ∧ L.Covers (0, 0) (3, 3) (2, 2) ∧ L.Covers (3, 3) (0, 0) (2, 2) ∧ ¬ L.Covers (1, 3) (3, 2) (1, 1) ∧
      ¬ L.Covers (2, 0) (3, 0) (1, 1) := by
  simp +decide [Pre.Lms.Covers]

/-- A tree of height 3 has the leaves 0 to 7: the reduction shows the index of leaf 7 and asks the signer for it, and has no index for 8. -/
theorem lms_leaves (L : Pre.Lms 3 1 1 Nat Nat Nat Nat) : L.pp 7 = L.num 7 ∧ L.pp 8 = L.v0 ∧
    ∃ k, L.impl 0 ([7], []) (.inr (.inr (7, 5))) = .ask (.inr (7, 5)) k :=
  ⟨rfl, rfl, _, by simp [Pre.Lms.impl]; rfl⟩

/-- A map keeps a law if it permutes the outcomes of equal weight. -/
theorem pres_sides : Comp.Ad.Pres (unif [true, false]) not ∧ ¬ Comp.Ad.Pres part not := by
  refine ⟨fun G => ?_, fun h => absurd (h ind) (by decide +kernel)⟩
  simp only [E, unif, List.map, Skel.lsum, Bool.not_true, Bool.not_false]; grind

/-- For P = (x y, x z) modulo 3 the system at x multiplies by x. Wherever x ≠ 0, column i has to hold the inverse of x in place i and 0 elsewhere. -/
theorem oil_inverse :
    let S : Oil (Fin 3) Unit Unit Unit (Fin 3) (Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) (Fin 2) :=
      ⟨.zero, id, .zero, fun _ s j => s.1 * if j = 0 then s.2.1 else s.2.2, (·, 0, 0), fun _ y => (0, y)⟩
    S.Inv (fun _ v i => if i = 0 then (v.1, 0) else (0, v.1)) ∧ ¬ S.Inv (fun _ _ i => if i = 0 then (1, 0) else (0, 1)) ∧
      ¬ S.Inv (fun _ v _ => (v.1, v.1)) ∧ ¬ S.Inv fun _ v _ => (v.1, 0) := by
  intro S
  have full : ∀ a : Fin 3, a ≠ 0 → S.Full () (a, 0, 0) := fun a h t =>
    ⟨(a * t 0, a * t 1), funext fun j => by
      have : ∀ (a b c : Fin 3) (j : Fin 2), a ≠ 0 → S.A () (a, 0, 0) (a * b, a * c) j = if j = 0 then b else c := by decide
      rw [this _ _ _ _ h]; match j with | 0 | 1 => rfl⟩
  have eq : ∀ {a b : Fin 3} {p : Prop} {i : Decidable p} [j : Decidable p], a = @ite _ p i 1 b ↔ a = if p then 1 else b :=
    fun {_ _ _ i j} => by rw [Subsingleton.elim i j]
  refine ⟨fun () (a, b, c) h i j => eq.2 ?_, fun h => absurd (eq.1 (h () _ (full 2 (by decide)) 0 0)) (by decide),
    fun h => absurd (eq.1 (h () _ (full 1 (by decide)) 0 1)) (by decide), fun h => absurd (eq.1 (h () _ (full 1 (by decide)) 1 1)) (by decide)⟩
  obtain ⟨⟨y, z⟩, e⟩ := h fun _ => 1
  have := congrFun e 0
  clear e h; revert a b c y z i j; decide +kernel

end Frm.Test

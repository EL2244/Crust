import Faest.Proof.Correct
import Faest.Proof.SimCount
import Faest.Proof.EufAux
import Faest.Proof.Encode
import Faest.Proof.AvgReg
/-! The signer's failure probability and its queries. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

/-- The fraction of admissible last challenges. -/
noncomputable def padm (C : Ctx) : Rat := avg fun ch : C.Key => ind (C.admissible ch = true)

/-- No point of `H₂³` with counter at least `ctr` is defined. -/
private def Free (ch2 : C.Ch2) (a : List C.K) (ctr : Nat) (c : Cache C.P.M) : Prop :=
  ∀ j, ctr ≤ j → j < 2 ^ 32 → c.lookup ⟨.H23, C.z3 ch2 a (BitVec.ofNat 32 j)⟩ = none

private theorem grind_none (ch2 : C.Ch2) (a : List C.K) (fuel ctr : Nat) (hf : ctr + fuel ≤ 2 ^ 32)
    (c : Cache C.P.M) (hc : Free ch2 a ctr c) :
    wp (C.grind ch2 a fuel ctr) c (fun r => ind (r.1 = none)) = (1 - C.padm) ^ fuel := by
  induction fuel generalizing ctr c with
  | zero => simp [grind, ind_true]
  | succ fuel ih =>
    have hreg := Reg.setWidth (m := C.P.M) (n := C.P.lam) (by unfold Params.M; omega)
    rw [grind, hash, bind_assoc', wp_bind, wp_ask_miss (hc ctr (Nat.le_refl _) (by omega))]
    rw [avg_congr (g := fun x : C.Ans =>
      (1 - C.padm) ^ fuel * (1 + (-1) * ind (C.admissible (x.setWidth _) = true)))]
    · rw [hreg fun y => (1 - C.padm) ^ fuel * (1 + (-1) * ind (C.admissible y = true)), avg_mul_left, avg_add,
        avg_mul_left, avg_const, Rat.pow_succ]
      unfold padm; grind
    · intro x
      simp only [pure_bind']
      split
      · next h => rw [wp_pure, ind_false (by simp), ind_true h]; grind
      · next h =>
        rw [ih (ctr + 1) (by omega), ind_false h]; · grind
        intro j h1 h2
        rw [lookup_cons_ne, hc j (by omega) h2]
        intro e
        have := ofNat32_inj h2 (by omega) (z3_inj rfl (congrArg Query.inp e)).2.2
        omega

private def NoH23 (c : Cache C.P.M) : Prop := ∀ q : Query, q.tag = .H23 → c.lookup q = none

private theorem step {α β : Type} {p : Prog C.O α} {g : α → Prog C.O β} {c f x}
    (hp : AtMost (S := C.O) (hasTag .H23) p 0) (hc : NoH23 c)
    (h : ∀ a c', NoH23 c' → wp (g a) c' f = x) : wp (p.bind g) c f = x := by
  rw [wp_bind, wp_congr_on (g := fun _ => x) (run_lookup_of_atMost_zero hp c), wp_const]
  exact fun r hr => h _ _ fun q hq => (hr q (by simpa using hq)).trans (hc q hq)

/-- A first signature fails to be produced with probability exactly `(1 - p_adm)^(2^32)`. -/
theorem sign_none (k : C.Key) (pk : PK C.P) (msg : Bits) (rho : C.Key) :
    wp (C.sign k pk msg rho) [] (fun r => ind (r.1 = none)) = (1 - C.padm) ^ 2 ^ 32 := by
  unfold sign
  simp only [bind_eq, pure_eq]
  refine step (atMost_hash ..) (fun _ _ => rfl) fun _ _ h => step (atMost_hash ..) h fun _ _ h =>
    step (atMost_hash ..) h fun _ _ h => step (atMost_uhash _) h fun _ _ h =>
    step (atMost_hashComs _) h fun _ _ h => step ?_ h fun _ _ h => step (atMost_hash ..) h fun _ _ h =>
    step (atMost_hash ..) h fun ch2 c h => ?_
  · exact atMost_mapList (n := 0) fun _ _ => AtMost.bind0 (atMost_hash ..) fun _ => (atMost_hash ..).map _
  · rw [wp_bind, ← grind_none ch2 _ (2 ^ 32) 0 (Nat.le_refl _) c fun _ _ _ => h _ rfl]
    congr 1; funext r
    match r with
    | (none, _) => exact (ind_true rfl).trans (ind_true rfl).symm
    | (some (_, _), _) => exact (ind_false nofun).trans (ind_false nofun).symm

private theorem atMost_grind (t : Tag) (ch2 : C.Ch2) (a : List C.K) (fuel ctr : Nat) :
    AtMost (S := C.O) (hasTag t) (C.grind ch2 a fuel ctr) (fuel * tg .H23 t) := by
  induction fuel generalizing ctr with
  | zero => trivial
  | succ fuel ih =>
    rw [grind, Nat.succ_mul, Nat.add_comm (fuel * _)]
    refine (atMost_hash ..).bind fun _ => ?_
    split
    · trivial
    · exact ih _

/-- Queries of the signer. -/
def signCost (C : Ctx) : Tag → Nat
  | .H1 => C.P.tau + 1
  | .H5 => 2 * C.P.nmult
  | .H23 => 2 ^ 32
  | _ => 1

theorem atMost_sign (t : Tag) (k : C.Key) (pk : PK C.P) (msg : Bits) (rho : C.Key) :
    AtMost (S := C.O) (hasTag t) (C.sign k pk msg rho) (C.signCost t) := by
  unfold sign
  simp only [bind_eq, pure_eq]
  refine AtMost.mono (n := tg .H20 t + (tg .H3 t + (tg .H4 t + (tg .H0 t + ((C.P.tau + 1) * tg .H1 t +
    (C.P.nmult * (tg .H5 t + tg .H5 t) + (tg .H21 t + (tg .H22 t + (2 ^ 32 * tg .H23 t + 0))))))))) ?_ ?_
  · refine (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ =>
      (atMost_uhash _).bind fun _ => AtMost.bind ?_ fun _ => AtMost.bind ?_ fun _ =>
      (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ => (atMost_grind ..).bind fun g => ?_
    · exact (atMost_hashComs _).mono (by simp)
    · refine (atMost_mapList fun _ _ => (atMost_hash ..).bind fun _ => (atMost_hash ..).map _).mono ?_
      simp [length_labels']
    · match g with
      | none => trivial
      | some (_, _) => trivial
  · cases t <;> simp [tg, signCost] <;> omega

open Classical in
/-- Some valid key, found by exhaustive search. -/
noncomputable def findKey (C : Ctx) (pk : PK C.P) : C.Key :=
  if h : ∃ k, C.validKey pk k = true then choose h else 0

end Ctx
end Faest

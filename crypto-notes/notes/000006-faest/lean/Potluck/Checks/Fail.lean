import Potluck.Checks.Basic
import Faest.Proof.SanityWin
/-! The signer's query counts, and the probability that no counter works. -/
namespace Faest.Checks
open Prog hiding pure bind
open Ctx
variable {C : Ctx}

theorem count_pre (t : Tag) (k : C.Key) (pk : PK C.P) (r ivpre) :
    AtMost (S := C.O) (hasTag t) (C.preSign k pk r ivpre) (tg .Hlbl t + (tg .H4 t + (tg .H0 t +
      ((C.P.tau + 1) * tg .H1 t + (C.P.nmult * (tg .H5 t + tg .H5 t) + (tg .H21 t + (tg .H22 t + 0))))))) := by
  unfold preSign label
  simp only [bind_eq, pure_eq]
  refine (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ =>
    (atMost_uhash _).bind fun _ => AtMost.bind ?_ fun _ => AtMost.bind ?_ fun _ =>
    (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ => atMost_pure _ _
  · exact (atMost_hashComs _).mono (by simp)
  · refine (atMost_mapList fun _ _ => (atMost_hash ..).bind fun _ => (atMost_hash ..).map _).mono ?_
    simp [length_labels']

theorem count_search (t : Tag) (ch2 : C.Ch2) (a : List C.K) (mu) (fuel ctr : Nat) :
    AtMost (S := C.O) (hasTag t) (C.grind' ch2 a mu fuel ctr) (fuel * tg .H23 t) := by
  induction fuel generalizing ctr with
  | zero => trivial
  | succ fuel ih =>
    rw [grind', Nat.succ_mul, Nat.add_comm (fuel * _)]
    refine (atMost_hash ..).bind fun _ => ?_
    split
    · trivial
    · exact ih _

theorem count_sign (h1 : C.P.tau + 1 ≤ 2 ^ 32) (h2 : 2 * C.P.nmult ≤ 2 ^ 32) (t : Tag) (k : C.Key)
    (pk : PK C.P) (msg rho) : AtMost (S := C.O) (hasTag t) (C.sign' k pk msg rho) (2 ^ 32) := by
  unfold sign' finish challenge digest
  simp only [bind_eq, pure_eq]
  refine AtMost.mono (n := tg .H20 t + (tg .H3 t + (tg .H7 t + ((tg .Hlbl t + (tg .H4 t + (tg .H0 t +
      ((C.P.tau + 1) * tg .H1 t + (C.P.nmult * (tg .H5 t + tg .H5 t) + (tg .H21 t + (tg .H22 t + 0)))))))
      + 2 ^ 32 * tg .H23 t)))) ?_ ?_
  · exact (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ =>
      (count_pre ..).bind fun _ => (count_search ..).map _
  · cases t <;> simp [tg] <;> omega

theorem search_none (ch2 : C.Ch2) (a : List C.K) (mu) (fuel ctr : Nat) (hf : ctr + fuel ≤ 2 ^ 32)
    (c : Cache C.P.M)
    (hc : ∀ j, ctr ≤ j → j < 2 ^ 32 → c.lookup ⟨.H23, C.z3' ch2 a mu (BitVec.ofNat 32 j)⟩ = none) :
    wp (C.grind' ch2 a mu fuel ctr) c (fun r => ind (r.1 = none)) = (1 - C.padm) ^ fuel := by
  induction fuel generalizing ctr c with
  | zero => simp [grind', ind_true]
  | succ fuel ih =>
    have hreg := Reg.setWidth (m := C.P.M) (n := C.P.lam) (by unfold Params.M; omega)
    rw [grind', Ctx.hash, bind_assoc', wp_bind, wp_ask_miss (hc ctr (Nat.le_refl _) (by omega))]
    rw [avg_congr (g := fun x : C.Ans =>
      (1 - C.padm) ^ fuel * (1 + (-1) * ind (C.admissible (x.setWidth _) = true)))]
    · rw [hreg fun y => (1 - C.padm) ^ fuel * (1 + (-1) * ind (C.admissible y = true)), avg_mul_left, avg_add,
        avg_mul_left, avg_const, Rat.pow_succ]
      unfold padm; clear hc ih; grind
    · intro x
      simp only [pure_bind']
      split
      · next h => rw [wp_pure, ind_false (by simp), ind_true h]; clear hc ih; grind
      · next h =>
        rw [ih (ctr + 1) (by omega), ind_false h]; · clear hc ih; grind
        intro j h1 h2
        rw [lookup_cons_ne, hc j (by omega) h2]
        intro e
        have e' : C.z3' ch2 a mu (BitVec.ofNat 32 j) = C.z3' ch2 a mu (BitVec.ofNat 32 ctr) := congrArg Query.inp e
        unfold z3' at e'
        have := ofNat32_inj h2 (by omega) (toBits_injective (List.append_cancel_left e'))
        omega

def NoLast (c : Cache C.P.M) : Prop := ∀ q : Query, q.tag = .H23 → c.lookup q = none

theorem skip {α β : Type} {p : Prog C.O α} {g : α → Prog C.O β} {c f x}
    (hp : AtMost (S := C.O) (hasTag .H23) p 0) (hc : NoLast c)
    (h : ∀ a c', NoLast c' → wp (g a) c' f = x) : wp (p.bind g) c f = x := by
  rw [wp_bind, wp_congr_on (g := fun _ => x) (run_lookup_of_atMost_zero hp c), wp_const]
  exact fun r hr => h _ _ fun q hq => (hr q (by simpa using hq)).trans (hc q hq)

theorem finish_none (p : Presig C) (mu) {c : Cache C.P.M} (h : NoLast c) :
    wp (C.finish p mu) c (fun r => ind (r.1 = none)) = (1 - C.padm) ^ 2 ^ 32 := by
  unfold finish challenge
  simp only [bind_eq, pure_eq, wp_bind, wp_pure, Option.map_eq_none_iff]
  exact search_none _ _ _ (2 ^ 32) 0 (Nat.le_refl _) c fun _ _ _ => h _ rfl

theorem pre_noLast (k : C.Key) (pk : PK C.P) (r ivpre) :
    AtMost (S := C.O) (hasTag .H23) (C.preSign k pk r ivpre) 0 := (count_pre ..).mono (by simp [tg])

theorem sign_fails (k : C.Key) (pk : PK C.P) (msg rho) :
    wp (C.sign' k pk msg rho) [] (fun r => ind (r.1 = none)) = (1 - C.padm) ^ 2 ^ 32 := by
  unfold sign' digest
  simp only [bind_eq]
  exact skip (atMost_hash ..) (fun _ _ => rfl) fun _ _ h => skip (atMost_hash ..) h fun _ _ h =>
    skip (atMost_hash ..) h fun _ _ h => skip (pre_noLast _ _ _ _) h fun _ _ h => finish_none _ _ h

theorem late_fails (k : C.Key) (pk : PK C.P) (msg) :
    wp (lateSign C k pk msg) [] (fun r => ind (r.1 = none)) = (1 - C.padm) ^ 2 ^ 32 := by
  unfold lateSign freshPresig digest
  simp only [bind_eq, bind_assoc']
  exact skip (atMost_bits _ _) (fun _ _ => rfl) fun _ _ h => skip (atMost_bits _ _) h fun _ _ h =>
    skip (pre_noLast _ _ _ _) h fun _ _ h => skip (atMost_hash ..) h fun _ _ h => finish_none _ _ h

end Faest.Checks

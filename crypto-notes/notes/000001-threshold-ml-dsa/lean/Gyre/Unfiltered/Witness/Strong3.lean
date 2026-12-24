import Gyre.Unfiltered.Proof.Signs
import Gyre.Unfiltered.StrongStatement
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongWitness
open Classical Gyre.Unfiltered.Signs

variable {A : Mat} {t : Vec 6 Fq} {s1 : Vec 5 Fq} {r : Ready Fq} {mu : Bytes}

def eOf (r : Ready Fq) : List Fq := List.ofFn (pack 308 5 16 (r.e - 1))
def w1From (d : Vec 6 Fq) (e : List Fq) : Vec 6 (ZMod 16) :=
  fun k => ((e.getD (k / 5) 0).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) + 1 - (d k).val
def psiOf (s1 : Vec 5 Fq) (r : Ready Fq) (o : Out) : Vec 5 Fq := r.xi + 8 • scale (sampleInBall o) s1
def psiOf' (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (o : Out) : Vec 6 Fq :=
  r.x - 16 • scale (sampleInBall o) ((fun i => t i • (1 : Fq)) - A.app s1)
def third (r : Ready Fq) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) : Attempt :=
  if accepts r.d psi psi' then .ask (.reveal 320 (pack 320 4 32 (r.lam + const 16))) fun _ => .ret none else .ret none
def second (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (o : Out) (psi : Vec 5 Fq) : Attempt :=
  .ask (.reveal _ (psiOf' A t s1 r o)) (third r psi)
def first (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (mu : Bytes) (e : List Fq) : Attempt :=
  .ask (.hash (mu ++ w1Encode (w1From r.d e))) fun o => .ask (.hash (take 48 o)) fun o' =>
    .ask (.reveal _ (psiOf s1 r o')) (second A t s1 r o')
def lamOf (r : Ready Fq) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) : List Fq :=
  if accepts r.d psi psi' then List.ofFn (pack 320 4 32 (r.lam + const 16)) else []

theorem finish_eq : finish A t s1 r mu =
    .ask (.reveal 308 (pack 308 5 16 (r.e - 1))) fun e => first A t s1 r mu (List.ofFn e) := by
  have w (e : Fin 308 → Fq) : w1From r.d (List.ofFn e) =
      (fun k => ((nth e (k / 5)).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) + 1 - (r.d k).val : Vec 6 (ZMod 16)) := by
    funext k; rw [w1From, getD_ofFn]
  refine congrArg (Coin.Prog.ask (Op.reveal 308 (pack 308 5 16 (r.e - 1)))) (funext fun e : Fin 308 → Fq => ?_)
  rw [first, w]
  rfl

variable (H : Bytes → Coin.P Out)
theorem next_finish : next H (finish A t s1 r mu) = pure (eOf r, first A t s1 r mu (eOf r)) := by rw [finish_eq]; rfl
theorem next_first (e : List Fq) : next H (first A t s1 r mu e) = H (mu ++ w1Encode (w1From r.d e)) >>= fun o =>
    H (take 48 o) >>= fun o' => pure (List.ofFn (psiOf s1 r o'), second A t s1 r o' (psiOf s1 r o')) := rfl
theorem next_second (o : Out) (psi : Vec 5 Fq) : next H (second A t s1 r o psi) =
    pure (List.ofFn (psiOf' A t s1 r o), third r psi (psiOf' A t s1 r o)) := rfl
theorem next_third (psi : Vec 5 Fq) (psi' : Vec 6 Fq) :
    next H (third r psi psi') = pure (lamOf r psi psi', .ret none) := by
  unfold third lamOf
  split <;> rfl

theorem ahead_finish : ahead H (finish A t s1 r mu) = H (mu ++ w1Encode (w1From r.d (eOf r))) >>= fun o =>
    H (take 48 o) >>= fun o' =>
      pure (eOf r, List.ofFn (psiOf s1 r o'), lamOf r (psiOf s1 r o') (psiOf' A t s1 r o')) := by
  simp only [ahead, next_finish, next_first, next_second, next_third, bind_assoc, pure_bind]

theorem gives_eq (d : Vec 6 Fq) (m : Bytes) (c : Attempt) : gives H A t d m mu c = ahead H c >>= fun a =>
    if a.2.2 = [] then pure [] else H (mu ++ w1Encode (w1From d a.1)) >>= fun o => H (take 48 o) >>= fun o' =>
      pure [signature (fun x => if x.length = 48 then o' else o) A t d m mu a.1 a.2.1 a.2.2] := rfl

theorem lamOf_ne {psi : Vec 5 Fq} {psi' : Vec 6 Fq} : lamOf r psi psi' ≠ [] ↔ accepts r.d psi psi' := by
  unfold lamOf
  split_ifs with ok
  · exact iff_of_true (fun e => by have := congrArg List.length e; rw [List.length_ofFn] at this; cases this) ok
  · exact iff_of_false (fun e => e rfl) ok

theorem signature_two (H : Bytes → Out) (d : Vec 6 Fq) (m : Bytes) (e psi lam : List Fq) :
    signature (fun x => if x.length = 48 then H (take 48 (H (mu ++ w1Encode (w1From d e))))
      else H (mu ++ w1Encode (w1From d e))) A t d m mu e psi lam = signature H A t d m mu e psi lam := by
  have long : ∀ w1, (mu ++ w1Encode w1).length ≠ 48 := fun w1 => by
    rw [List.length_append, w1Encode_form, bitPack, List.length_ofFn]; omega
  have short : ∀ o, (take 48 o).length = 48 := fun o => by rw [take, List.length_take, List.length_ofFn]; rfl
  unfold signature w1From
  simp only [if_neg (long _), if_pos (short _)]

end Gyre.Unfiltered.StrongWitness

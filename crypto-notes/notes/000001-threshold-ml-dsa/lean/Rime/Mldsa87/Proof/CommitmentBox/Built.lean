import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.CommitmentBox.Spec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Function Shared.Games Common
variable {ρ : Row} {n M : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)
namespace Building
instance (z : Side ρ n) : Fintype (z.Ans Cn M) := by cases z <;> infer_instance
instance (z : Side ρ n) : Nonempty (z.Ans Cn M) := by cases z <;> infer_instance
theorem law_unif (z : Side ρ n) : Side.law (Cn := Cn) M z = unif (z.Ans Cn M) := by cases z <;> rfl
variable (z : ℕ) (A : Mat) (θ : Fin n) (mu : Dig) (r : Role ρ)
omit [Fintype Cn] [Nonempty Cn] in
theorem plain_marked : Law.Plain (fun _ => true) (r.marked (Cn := Cn) (M := M) z θ mu) 1 := by
  cases r <;> first | trivial | exact ⟨rfl, one_pos, fun _ => trivial⟩
omit [Fintype Cn] [Nonempty Cn] in
theorem plain_ct : Law.Plain (fun _ => true) (r.ct (Cn := Cn) (M := M) z θ mu) 2 :=
  (plain_marked z θ mu r).bind (a := 1) (b := 1) fun b => by cases b <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
omit [Fintype Cn] [Nonempty Cn] in
theorem plain_digits (k : Fin ρ.K) : Law.Plain (fun _ => true) (r.digits (M := M) O z A θ mu k) 2 := by
  cases r with
  | shadow D d u ans =>
    exact (plain_marked z θ mu (.shadow D d u ans)).bind (a := 1) (b := 1) fun b => by
      cases b <;> first | trivial | exact ⟨rfl, one_pos, fun _ => trivial⟩
  | _ => exact ⟨rfl, two_pos, fun _ => trivial⟩
omit [Fintype Cn] [Nonempty Cn] in
theorem calls_answer (u : Mldsa87.Mixes ρ) : Law.Calls (fun _ => true) (r.answer (M := M) O A θ mu (z := z) u) (ρ.K + 1) := by
  cases r with
  | gadget R d => exact Law.calls_map.2 (Law.calls_mono (calls_each (n := 1) fun _ => calls_one _) (by omega))
  | shadow D d v ans =>
    exact Law.calls_map.2 (Law.calls_mono ((plain_marked z θ mu (.shadow D d v ans)).calls_any _) (by omega))
  | _ => trivial
def reading (t : Mat × Cast ρ n) : (x : Call ρ n) → Prog (Empty ⊕ Side ρ n) (Two Nothing (Side.Ans Cn M)) x.Reply
  | .show θ => pure ((t.2.roles θ).shown O t.1)
  | .ct θ mu => lower ((t.2.roles θ).ct t.2.z θ mu)
  | .digits θ mu k => lower ((t.2.roles θ).digits O t.2.z t.1 θ mu k)
  | .ask .. => pure none
end Building
open Rime.Mldsa87.Tokens.Building in
theorem shape (_ : Given) : Shape := by
  intro ρ n Cn _ _ O M pre L
  refine ⟨⟨reading O, fun s x hx => ?_, fun t x k hx => ?_⟩, ⟨fun i _ _ => trivial, fun x s hx _ => ?_, fun _ _ _ => trivial⟩,
    fun z => ⟨_, _, law_unif z⟩⟩
  · cases x <;> first | rfl | cases hx
  · cases x with
    | ct θ mu => exact weigh_plain (plain_ct ..)
    | digits θ mu k => exact weigh_plain (plain_digits ..)
    | _ => cases hx
  · cases x with
    | «show» θ => trivial
    | ask θ mu =>
      refine spends_of (Law.calls_mono (calls_via (k := 1) (c := fun _ => true) (n := 3 * ρ.K + 4) ?_ fun _ => calls_one _)
        (one_mul _).le) (leaves_true _)
      refine calls_le (n := ρ.K * 2) (m := 2 + (ρ.K + 1 + 1)) (calls_each fun k => (plain_digits ..).calls_any _)
        (fun u => calls_add ((plain_ct ..).calls_any _) fun ct => calls_ite
          (calls_add (calls_answer ..) fun _ => calls_add (m := 0) ((plain_marked ..).calls_any _) fun _ => trivial) trivial) (by omega)
    | _ => exact absurd rfl hx
end Rime.Mldsa87.Tokens

import Sylvanite.Proof.Math.Passwords.RaidIdealC
import Sylvanite.Proof.Math.Passwords.RaidCost
/-! The envelope cells of the raid are private until the input is tested. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model
open Harden (Par Setting Bounded)
variable [Channel]
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par} {b : Bool}
variable {L : Loss} {a c qH q : ℕ} {A : Adv M Leak Op Op.Ans α} {u : M.E ⊕ Bytes → ℕ}

theorem ideal_close (h : Setting ef ob blank S X L a c u) (ho : π.offline → IsEmpty ef.E) (hA : Bounded A qH q u)
    (E : α × GS ef ob blank X → Prop) :
    let t := top ef ob blank hard S X ver shape rates π true b A
    let ε := 2 * L.keys (rtotal a c qH q) (4 * q) (1 / 2 ^ num(digestBits))
    Pr (runIdeal ef blank t) (fun o => E o ∧ o.2.aux.Good) ≤
      Pr (runReal ef ob blank hard t) (fun o => E o ∧ o.2.aux.Good) + ε ∧
    Pr (runReal ef ob blank hard t) E ≤ Pr (runIdeal ef blank t) (fun o => E o ∨ ¬ o.2.aux.Good) + ε := by
  refine (ideal_close_of h ho ?_ ?_ E).2
  · refine ((top_cost hard S ver shape rates π h.cost hA true b 1 1).mono_weight ?_).mono (fun _ => id) ?_
    · rintro (x | x | x); exacts [by simp [wt], le_rfl, Nat.zero_le _]
    · unfold rtotal; nlinarith [Nat.zero_le (c * q), Nat.zero_le c]
  · refine ((top_cost hard S ver shape rates π h.cost hA true b 0 1).mono_weight ?_).mono (fun _ => id) (by omega)
    rintro (x | x | x); exacts [Nat.zero_le _, le_rfl, Nat.zero_le _]

end Sylvanite.Pw.Raid

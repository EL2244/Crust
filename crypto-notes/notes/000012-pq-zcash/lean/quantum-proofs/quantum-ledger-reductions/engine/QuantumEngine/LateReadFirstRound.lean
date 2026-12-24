import QuantumEngine.LateReadMainBound
import QuantumEngine.IndexErasure
/-! The condition with no late read is SY at the first round; an instance of the late read. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {σ : Sig}
abbrev Data.bare (M : Data σ) : Data σ := { M with valid := fun _ => ∅ }
def Late.zero (M : Data σ) : Late M.bare :=
  ⟨fun _ => 0, fun u b => M.sym u.2.2 (M.msg u.1 b 1), fun Z f _ _ => M.Oms Z f, fun Z f _ _ => M.y0 Z f, M.valid⟩
theorem Late.zero_ok {M : Data σ} {S : Std M} {φ e cm Φ r n t lb η} (c : S.o) (s : S.Hyp e cm)
    (o : Inst.Ok ⟨M, S.ops, φ⟩ cm Φ r n t lb η) : (Late.zero M).Ok ⟨S.T, S.f, S.ψ, S.τ, False⟩ φ e cm Φ r n t lb η := by
  have k : ∀ Z i, ((Late.zero M).std ⟨S.T, S.f, S.ψ, S.τ, False⟩).ops.c Z i = S.ops.c Z i := fun Z i => by
    show 1 + (M.eps Z i + if i = 0 then S.τ Z i else 0) / S.τ Z i
      + (if i = 0 then ((Late.zero M).std ⟨S.T, S.f, S.ψ, S.τ, False⟩).ops.x else 0) = 1 + _ / _ + if i = 0 then S.ops.x else 0
    rw [show ((Late.zero M).std ⟨S.T, S.f, S.ψ, S.τ, False⟩).ops.x = 0 from if_neg not_false, show S.ops.x = 1 from if_pos c,
      ite_self, add_div]
    split_ifs
    exacts [by rw [div_self (s.τ0 Z i).ne']; ring, by ring]
  exact ⟨{ o.hyp with }, not_false, s.ε0, ⟨s.diag, s.τ0, fun Z i => add_nonneg (s.ε0 Z i) (by
      split_ifs; exacts [(s.τ0 Z i).le, le_rfl]), s.e0, fun Z i => k Z i ▸ s.e Z i, s.cm0, fun Z i => k Z i ▸ s.cm Z i, False.elim,
      fun _ _ => rfl⟩, ⟨o.hyp.rd_pos, (s.read c).2.2.1, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun u f b _ g => (s.read c).2.2.2 _ _ _ _ g⟩,
    (s.read c).1, (s.read c).2.1, ⟨o.fit.par, (add_le_add (if_pos c).ge le_rfl).trans o.fit.ν, o.fit.N, o.fit.N'⟩, o.unit,
    (if_pos c).ge.trans o.η⟩

end QueryEngine

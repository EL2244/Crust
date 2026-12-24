import Rime.Estimates.Proof.Bound.Wit
import Rime.Estimates.Repair.Proof.Bound.Fit
import Rime.Estimates.Repair.Proof.Statement.Wit
import Rime.Estimates.Repair.Witness.Live.KeyTop
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Classical Finset Shared.Games Shared.GamesRime Common Quantum
open Rime.Estimates.Repair.Live
section
export Rime.Estimates.Bound (after_shadow map_map script_calls after_caps)
end
abbrev one : Regs := { X := Unit, V := Unit, W := Unit, K := 1 }
theorem mass_one : mass (S := one) (fun _ => 1) = 1 := by
  simp only [mass, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast (by decide)
def layered {I Q α : Type} {R : Q → Type} (x : Q) (p : Prog Q R α) : Quantum.Attacker I Q R α :=
  ⟨one, fun _ => 1, fun _ => .layer {0} (fun _ => .ask x fun _ => .ret ()) (after p .ret)⟩
theorem layered_shadow {I Q α : Type} {R : Q → Type} (x : Q) (p : Prog Q R α) (i : I) : (layered x p).shadow i = .ask x fun _ => p :=
  congrArg (Prog.ask x) (funext fun _ => after_shadow p _)
theorem met_at (lucky : Live.Lucky) : (∃ x : Choice, x.Ok) ∧ ∀ z ∈ Live.sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧
    ∃ W : World ρ.n, #W.C = z.2.2 ∧ MetBy (Masked.signer ρ W) := by
  refine ⟨⟨⟨2, 2, 1⟩, le_rfl, le_rfl, by norm_num, le_rfl⟩, fun z hz => ?_⟩
  obtain ⟨ρ, hl, t, n, W, c, h, r, s, i, sound, win⟩ := lucky z hz
  obtain ⟨t0, tn, -⟩ := row_sizes ρ hl
  have few : z.2.2 ≤ z.1 - 1 := (by decide : ∀ z ∈ sizes, z.2.2 ≤ z.1 - 1) z hz
  obtain ⟨D, sub, -, d⟩ := exists_subsuperset_card_eq (n := ρ.t - 1) (subset_univ W.C) (by omega) (by simp; omega)
  obtain ⟨ld, e⟩ := Rime.Live.lead_some (G := Masked.setting ρ W) t0 tn.le ⟨D, d⟩
  refine ⟨ρ, hl, t, n, W, c, r, s, ⟨D, d⟩, ld, ⟨h, sub, e, i, sound⟩, fun cl => ?_⟩
  obtain ⟨l, f, z₀, r₀, w⟩ := win cl
  let p : Prog (Call (Masked.signer ρ W)) Call.Reply (Forgery (Masked.setting ρ W)) := (fun _ => f) <$> script l
  have e (i) : (layered (.ora z₀) p : Foe (Masked.signer ρ W)).shadow i = (fun _ => f) <$> script (⟨.ora z₀, r₀⟩ :: l) :=
    (layered_shadow _ p i).trans (congrArg _ (funext fun r => (map_map _ (fun _ => f) _).symm))
  refine ⟨layered (.ora z₀) p, l.length, l.length + 1,
    ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (script_calls _ f _)⟩⟩,
    fun i => e i ▸ script_calls _ f _, fun i => e i ▸ script_calls _ f _, ?_⟩
  rwa [show (layered (.ora z₀) p : Foe (Masked.signer ρ W)).shadow = _ from funext e]
theorem met : Met := fun M _ _ _ _ _ => @met_at M (@Live.lucky M)
end Rime.Estimates.Repair.Bound

import Sylvanite.Spec.Code.Final.Claims
import Sylvanite.Proof.Impl.Final.Suites
import Sylvanite.Spec.Final.Data
import Sylvanite.Proof.Math.Final.SecureLeak
import Sylvanite.Proof.Math.Final.TransferFamily
import Sylvanite.Proof.Math.Live.EndFinal
/-! The claims of Spec/Final/Data.lean for the functions of code/core/src/api.rs. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Impl.Code
open Final Bridge Hash
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8)

variable [Nonempty (Fin (C.suite N).P.m)] (k : Numbers)

def Secure : Prop := Plays D id ∧ ∀ twice h, D.Secure noAttempt (apiPlay D id twice h) k
def Verifiable : Prop := ∀ twice h, D.Verifiable noAttempt (apiPlay D id twice h) k

section
variable {Q Leak : Type} {R : Q → Type} {S S' : Scheme Q R Leak} {H} (ρ : S.Refines S' H)
include ρ

theorem key_of {s l sk pk} (hs : s ∈ S.seed.support)
    (m : (l, some (sk, pk)) ∈ ((S.keyGen s).eval H).support) :
    ∃ l' b, ρ.sk sk b ∧ (l', some (b, pk)) ∈ ((S'.keyGen s).eval H).support := by
  obtain ⟨c, e, e', r⟩ := ρ.keyGen s hs
  rw [← e] at m
  obtain ⟨⟨a, l', b⟩, mc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  obtain ⟨-, _ | h⟩ := r _ mc
  rename_i b h
  exact ⟨l', b.1, h.1, e' ▸ (PMF.mem_support_map_iff _ _ _).2
    ⟨_, mc, by cases b; cases h.2; rfl⟩⟩

theorem sound_of (h : S'.Consistent H) (v : S'.Verifies H) : Sound S H := fun s hs l sk pk m t x => by
  obtain ⟨l', b, r, m'⟩ := key_of ρ hs m
  rw [ρ.fn, ρ.evaluate _ _ _ _ r, (ρ.names _ _ r).2]
  exact ⟨h s (ρ.consts.2.2.1 ▸ hs) l' b pk m' t x, fun y => by rw [ρ.verify _ _ _ _ _ r, v]⟩
end

variable {D id k} (r : ∀ O (h : Hashing O), @ApiRefines O h id D.spec)
include r

omit [Nonempty (Fin (C.suite N).P.m)] in
theorem apiPlay_eq (twice h) :
    apiPlay D id twice h = (D.spec.mapLeak noAttempt).play D.good Rom :=
  playMean_eq (fun O => r O (h O) twice) D.good

theorem secure (s : D.Secure noAttempt ((D.spec.mapLeak noAttempt).play D.good Rom) k) :
    Secure D id k :=
  ⟨fun twice O h => ⟨play_fixed_eq (r O h twice) _,
      (r O h twice).elim fun ρ => ⟨sound_of ρ (s.laws O).1 (s.laws O).2.1,
        fun ok A => (ρ.honest ok A).trans (congrArg _ (D.spec.mapLeak_honest ..)),
        fun ok A => (ρ.blinds ok A).trans (congrArg _ (D.spec.mapLeak_blinds ..))⟩⟩,
    fun twice h => apiPlay_eq r twice h ▸ s⟩

omit [Nonempty (Fin (C.suite N).P.m)] in
theorem verifiable (s : D.Verifiable noAttempt ((D.spec.mapLeak noAttempt).play D.good Rom) k) :
    Verifiable D id k := fun twice h => apiPlay_eq r twice h ▸ s

end Sylvanite.Impl.Code

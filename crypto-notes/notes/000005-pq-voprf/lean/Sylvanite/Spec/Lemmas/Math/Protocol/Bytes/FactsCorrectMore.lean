import Sylvanite.Spec.Math.Protocol.Bytes.FactsCorrect
/-!
A secret key produced by `keyGen` under a `Supported` seeding satisfies `KeyFacts`; `C.seeding N` is `Supported` when
both provers draw uniform coins, then run with them.
-/
namespace Sylvanite
open Params _root_.Sylvanite.Comp Suite

namespace Seeding
variable {S : Suite} (Z : Seeding S)

variable {Z} (hZ : Z.Supported) {H : ∀ q, Z.R q}
include hZ

theorem keyFacts {seed a sk} (h : (Z.keyGen seed).val H = some (some (a, sk))) :
    KeyFacts (induced H) sk := by
  rw [val_keyGen] at h
  replace h := mem_of_val_firstSome h
  obtain ⟨a', -, h⟩ := h
  generalize keyTapeOf H seed a' = t at h
  simp only [val_map, Option.map_eq_some_iff] at h
  obtain ⟨_, h, sk', rfl, e⟩ := h
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  simp only [keyAttempt, val_bind, val_hash, Option.bind_some] at h
  split at h
  · rename_i A hA
    split_ifs at h with hc
    · split at h
      · rename_i r _
        simp only [val_bind, val_liftPk, Option.bind_eq_some_iff] at h
        obtain ⟨_ | π, hπ, h⟩ := h
        · simp at h
        · simp at h
          subst h
          exact ⟨hA, hc.1, hc.2, rfl, ⟨_, hZ.pk _ _ _ _ _ _ _ hπ⟩, rfl⟩
      · simp at h
    · simp at h
  · simp at h

end Seeding

namespace Consts
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes)

/-- If the provers draw their coins uniformly and then run with these coins, a tape yields only what the suite's
samplers and provers can yield. -/
theorem supported [Fintype N.CCl] [Nonempty N.CCl] [Fintype N.CPk] [Nonempty N.CPk]
    (hcl : ∀ st K w m, N.cl.prove st K w m =
      Comp.coin (PMF.uniformOfFintype _) >>= N.proveCl st K w m)
    (hpk : ∀ st A w m, N.pk.prove st A w m =
      Comp.coin (PMF.uniformOfFintype _) >>= N.provePk st A w m) :
    (C.seeding N).Supported where
  enc _ _ _ _ := C.enc_mem N
  cl _ st K w m _ _ h := mem_eval_coin (hcl st K w m) h
  pk _ st A w m _ _ h := mem_eval_coin (hpk st A w m) h

end Consts
end Sylvanite

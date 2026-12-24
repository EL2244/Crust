import Proof.X86.Routines.FrodoAesSaVnniLaid
import Proof.X86.Routines.FrodoAesSaZmm

/-!
# `frodo_aes_sa_vnni`: `S A` with `A` from AES-128, and a sponge between the steps

The lists of this variant are evaluated, and `sa_form` of `FrodoAesSaZmm.lean` gives the rest.
-/

namespace FrodoAsm.X86

open Frodo

/-- The round keys 3 to 10 are in the registers 31 down to 24. -/
def sa_vnni_keys (c : aes_call) (m0 : Memory) (z : BitVec 5 → BitVec 512) (_ : Memory) : Prop :=
  z 31#5 = sa_key c m0 3 ∧ z 30#5 = sa_key c m0 4 ∧ z 29#5 = sa_key c m0 5 ∧
    z 28#5 = sa_key c m0 6 ∧ z 27#5 = sa_key c m0 7 ∧ z 26#5 = sa_key c m0 8 ∧
    z 25#5 = sa_key c m0 9 ∧ z 24#5 = sa_key c m0 10

set_option maxRecDepth 8000 in
/-- What the lists compute: the first stage has five rounds and the second three. -/
theorem sa_vnni_stage {c : aes_call} (hc : c.ok) (m0 : Memory) :
    sa_stage c m0 frodo_sa_vnni_keys frodo_sa_vnni_head frodo_sa_vnni_step (sa_vnni_keys c m0)
      (fun s => aesenc (aesenc (aesenc (aesenc (aesenc s (c.key m0 3)) (c.key m0 4)) (c.key m0 5))
        (c.key m0 6)) (c.key m0 7))
      (fun s => aesenclast (aesenc (aesenc s (c.key m0 8)) (c.key m0 9)) (c.key m0 10)) where
  tail s := (aes_tail_aesenc _ s).symm
  kept hz _ h := by
    simp (disch := decide) only [sa_vnni_keys, hz]
    exact h
  keys v hm h2 h14 := by
    refine frodo_reaches (fun r hr => List.mem_singleton.1 hr ▸ aes_part_apart hc (by omega)) ?_
    rw [frodo_state_eta v]
    wide_eval frodo_sa_vnni_keys [h2, sa_vnni_keys]
    simp (disch := decide) only [sa_key_load hc hm, Nat.reduceDiv, and_self, and_true]
    repeat refine frodo_added_load (inside_offset (.tail _ (.head _)) (by omega)) ?_
    exact frodo_added_nil
  head v p hp hk h8 h14 := by
    have hn := hc.size
    refine frodo_reaches (aes_own_apart hc) ?_
    simp only [sa_vnni_keys, sa_staged, sa_eight, Nat.reduceAdd] at hk ⊢
    rw [frodo_state_eta v]
    wide_eval frodo_sa_vnni_head [hk, h8, h14, ← BitVec.ofNat_add, and_self, true_and]
    refine ⟨?_, fun l hl => ?_⟩
    · repeat refine frodo_added_load (sa_inside c (by omega)) ?_
      exact frodo_added_nil
    · simp only [zlane_wmap2 (sz := V512) hl, zlane_wdup (sz := V512) hl, zlane_sa_key hl,
        zlane_read512 hl, zlane_zx128, id, pxor, BitVec.add_assoc, ← BitVec.ofNat_add, and_self]
  step v x hx hk h7 h14 := by
    refine frodo_reaches (aes_own_apart hc) ?_
    simp only [sa_vnni_keys, sa_staged, sa_eight, Nat.reduceAdd, Nat.reduceMul] at hk ⊢
    rw [frodo_state_eta v]
    wide_eval frodo_sa_vnni_step [hk, h7, h14, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, and_self,
      true_and]
    refine ⟨?_, fun l hl => ?_⟩
    · repeat refine frodo_added_load (sa_inside c (by omega)) ?_
      exact frodo_added_nil
    · simp only [zlane_wmap2 (sz := V512) hl, zlane_wmap3 (sz := V512) hl,
        zlane_wdup (sz := V512) hl, zlane_sa_key hl, zlane_zx128, id, pxor, sa_secret,
        Nat.one_mul, and_self]

theorem frodo_aes_sa_vnni_statements :
    aes_correct frodo_aes_sa_vnni_mc aes_sa_product high_zero ∧ aes_safe frodo_aes_sa_vnni_mc :=
  aes_statements frodo_aes_sa_vnni_mc_bridge
    ((rfl : frodo_aes_sa_vnni_prog = aes_prog (sa_parts frodo_sa_vnni_keys frodo_sa_vnni_head
      frodo_sa_vnni_step _ _) _ _ _ _ _ _ _ _ _ _ _ _ _ _) ▸ frodo_aes_sa_vnni_ok)
    fun _ m0 hc => sa_form hc (sa_vnni_stage hc m0)

theorem FRODO_AES_SA_VNNI_SUBROUTINE_CORRECT :
    aes_correct frodo_aes_sa_vnni_mc aes_sa_product high_zero :=
  frodo_aes_sa_vnni_statements.1

theorem FRODO_AES_SA_VNNI_SUBROUTINE_SAFE : aes_safe frodo_aes_sa_vnni_mc :=
  frodo_aes_sa_vnni_statements.2

end FrodoAsm.X86

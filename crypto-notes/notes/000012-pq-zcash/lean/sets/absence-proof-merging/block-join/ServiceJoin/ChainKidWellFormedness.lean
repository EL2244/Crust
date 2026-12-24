import ListChild.JoinWitnessOwnDecode
import LedgerRules.QuadCallCollisions
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum LedgerRules.ChainCircuits.CachedHistory LedgerRules.RecursiveRows List
theorem svJ_wf {c : Cfg} (h : c.ts = 1) (T) : ∀ a ∈ (c.tabJ T).calls (oj h), a.1 = 1045 ∨ WfQuad a.1 a.2 := fun a u => by
  obtain ⟨i, -, u⟩ := mem_flatMap.1 u
  have z : ∀ x m : UInt64, (x &&& m).toNat ≤ m.toNat := fun x m => UInt64.toNat_and .. ▸ Nat.and_le_right
  split at u
  · refine (mem_cons.1 u).imp (fun e => congrArg Prod.fst e) fun u => ?_
    replace u : a ∈ rowsC (oj h) 13 [_] := mem_append_left _ u
    exact calls_wf' c.nt c.chid c.chid QuadByteHash.p12 (two := false) (files := fun _ => []) (n := 0) (Nat.zero_le _)
      (forall_mem_singleton.2 ⟨Nat.lt_succ_of_le (z _ 0xffffff), Nat.lt_succ_of_le (z _ 0xffffff), Nat.lt_succ_of_le (z _ 0xff)⟩) a (mem_append_right _ u)
  · cases u
theorem ChainsJ.kid {o : LedgerRules.Ops W4} {u t D} (a : ChainsJ o ((hR true).port (val o) u) t) (r : t.calls o ⊆ D) : ∀ j < 4, u.b j = true → Jn.Srv o 13 D (u.n j) (u.w (1 + j)) (u.w 0) (u.w (1 + (j + 4))) := fun j l =>
  a _ _ rfl rfl _ r j l (frow _ j) (frow _ (j + 4)) (by rw [getElem?_map, getElem?_range (by omega)]; rfl) (by rw [getElem?_map, getElem?_range (by omega)]; rfl)
end CompiledCircuits.Cfg

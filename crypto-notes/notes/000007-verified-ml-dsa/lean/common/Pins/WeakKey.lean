import Pins.Weak
import Sponge.WeakKey
/-! The game against the signer whose keys have t₁ = 0. -/
namespace MlDsa.Pins
open Skel Signer Classical Lang Weak

attribute [local irreducible] Fips.verify forged key stream PPf.verifyO in
theorem forge_passes (O : Oracle) {M : Octets} (hM : M ≠ []) :
    ∃ σ v, Gives O (forge M) σ ∧ Gives O (Fips.verify key M.nat σ.nat) v ∧ v ≠ some false := by
  have v := passes O (M := M.nat) fun e => hM (List.map_eq_nil_iff.1 e)
  have b := forged_bytes (x := stream O .shake256 (stream O .shake256 (stream O .shake256 key 64 ++ M.nat) 64 ++
    Sig.Encode.w1Encode fun _ _ => 0) 64) fun b hb => by
      unfold stream at hb
      obtain ⟨_, -, hb⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hb)
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
      exact Fin.isLt _
  refine ⟨_, _, (hash_gives ..).bind ((hash_gives ..).bind ((hash_gives ..).bind rfl)), PPf.gives_verify O _ _ _, ?_⟩
  generalize forged _ = σ at v b
  rwa [show Octets.nat (σ.map (.ofNat 256)) = σ by
    rw [Octets.nat, List.map_map]
    exact (List.map_congr_left fun v hv => Nat.mod_eq_of_lt (b v hv)).trans (List.map_id _)]
theorem weakKey (strong g n) (M : Octets) (l : List Cmd) (hM : M ≠ []) (hl : ∀ c ∈ l, c ≠ .make ∧ ∀ g q m r, c ≠ .sign g q true m r) :
    succ (broken key) strong (sends (forge M) g M (.replicate n .make ++ l)) =
      if g < n ∧ .expose g ∉ l ∧ (strong ∨ ∀ q r, .sign g q false M r ∉ l) then 1 else 0 :=
  weak strong g n (fun O M σ => ⟨key_ne, by rw [Orc.verify_eq, if_pos (.inl (by decide))]; rfl,
    by rw [Orc.verify_eq, if_pos (by simp)]; rfl⟩) (fun O => forge_passes O hM) l hl
end MlDsa.Pins

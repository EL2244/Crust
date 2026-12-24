import MoulinUnaided.Proof.Shared.RareWorld
import MoulinUnaided.Proof.Whole.Crs.ChainBase
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical Finset
open MoulinUnaided.Whole.LatticeCommit (Reply piece)
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.KeyStore (Source Store)
open MoulinUnaided.Whole.CrsLayer.Chain (seenOf Tame Level Inv Keyed Plain head_seen)
variable {G : Setup} {F : Face G} {α : Type} {D : Finset (Fin 256)} {K : Taking F α} {ρ : Rules G} {k : Supply D G}
  {π : Trapdoor (naming D G).N} {name : Digest G → Piece}

abbrev Spot (K : Taking F α) := Base K × Coins G
variable {h' : (x : Land.Call F D) → Spot K → PMF (x.Reply × Spot K)} {z : Spot K}
theorem wr_eq {x r} (hr : r ∈ (plainH name K ρ k π x z).support) (hm : Plain x := by nofun) : r.2.1.2.1.1 = z.1.2.1.1 := by
  rcases x with y | ⟨j, t, s⟩ | p | ⟨e, d, v⟩ | _ | s | s | m
  · rw [(host_move hr).2.1]
  · rw [(host_start hr).2.1]
  · rw [plainH, host] at hr
    cases q : z.1.2.2 p <;> rw [q] at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl
    · cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  · cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  · cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rw [Land.block] at ha
    cases q : z.1.2.1.1.1 s <;> rw [q] at ha
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha; rfl
    · cases (PMF.mem_support_pure_iff _ _).1 ha; rfl
  · cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  · obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rw [Land.write, if_neg (hm m rfl), PMF.mem_support_pure_iff] at ha
    rw [ha]
theorem lead_grows {m r} (hr : r ∈ (plainH name K ρ k π (.lead m) z).support) : r.2.1.2.1.1.1 none = z.1.2.1.1.1 none ∧
    (r.2.1.2.1.1.2 = false → z.1.2.1.1.2 = false ∧ ∀ s b, z.1.2.1.1.1 s = some b → r.2.1.2.1.1.1 s = some b) := by
  obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rw [Land.write] at ha
  split_ifs at ha
  swap
  · rw [(PMF.mem_support_pure_iff _ _).1 ha]
    exact ⟨rfl, fun h => ⟨h, fun _ _ h => h⟩⟩
  obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  dsimp only
  refine ⟨Function.update_of_ne (Option.some_ne_none _).symm _ _, fun hf => ?_⟩
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 hf
  refine ⟨h1, fun s b' hs => (Function.update_of_ne ?_ _ _).trans hs⟩
  rintro rfl
  rw [hs] at h2; cases h2
theorem calm {x r} (hr : r ∈ (plainH name K ρ k π x z).support) (t : Tame ρ z.1.1.1) (hx : ∀ y, x ≠ .move y := by nofun)
    (hs : ∀ j a s, x ≠ .start j a s := by nofun) : Tame ρ r.2.1.1.1 ∧ Level z.1.1.1 r.2.1.1.1 := by
  rw [host_still (fun y e => hx y (Sum.inl.inj e)) (fun j a s e => hs j a s (Sum.inl.inj e)) hr]
  exact ⟨t, .refl _⟩
end MoulinUnaided.Whole.CrsLayer.Fourth

import Moulin.Proof.Majority.End.AimFlow
import Moulin.Proof.Majority.Flow.Base
import MoulinUnaided.Proof.Shared.QuMore
import MoulinUnaided.Proof.Shared.QuRosterLow
import MoulinUnaided.Proof.Whole.Committees.PathTake
import MoulinUnaided.Whole.Register
open MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.DigestLayer
noncomputable section
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws MoulinUnaided.Whole.Draws.Quit
open Moulin.Engine
open MoulinUnaided.Whole.KeyStore (Store)
open Shared.Gauss.Core (leaves_any)
open Common.Hop (leaves_bind leaves_map)
open Moulin.Proof.Joint (via_leaves learning_zero)
open Moulin.Proof.Chain (toKey toSis mlwe)
set_option exponentiation.threshold 600
namespace MoulinUnaided.Whole.Committees.Register.Quit
open MoulinUnaided.Whole.Committees.Quit (any_false atop_last silent)
variable {G : Box.Setup} {α σ₀ Q : Type} {R : Q → Type} {n : ℕ} {k : Kit G} {Φ : Family G n R α σ₀} {a : α}
def Fresh (s : (digests k Φ).σ) : Prop := s.2 = ⟨[], ∅, fun x => ((.empty, fun _ => []), Φ.Λ.init x)⟩
variable (h0 : ∀ x, Leaves (· = false) (Φ.Λ.last x a (Φ.Λ.init x)))
include h0
theorem digests_last (s) (e : Fresh s) : Leaves (· = false) ((digests k Φ).last a s) := by
  obtain ⟨p, s⟩ := s
  obtain rfl : s = _ := e
  refine leaves_bind (any_false h0 _) fun _ e' => ?_
  subst e'
  show (false || decide _) = false
  simp [Lines.Cross, Lines.Holds, Book.Lost, DigestLayer.Book.empty]
end MoulinUnaided.Whole.Committees.Register.Quit

namespace MoulinUnaided.Whole.Committees
variable {G : Box.Setup} {k : Kit G}
attribute [local irreducible] crs Engine.Shared.trapdoors LatticeCommit.comKeys layoutOf placing

theorem missed (m : ℕ) (T : Finset Bytes) (h : #T ≤ 2 ^ 30) : ∃ x : Bytes, x.length = 4 + m ∧ x ∉ T := by
  let f (i : Fin 4 → Fin 256) : Bytes := List.ofFn i ++ List.replicate m 0
  have inj : Function.Injective f := fun _ _ e => List.ofFn_injective (List.append_cancel_right e)
  by_contra c
  have u : Fintype.card (Fin 4 → Fin 256) ≤ Fintype.card T := Fintype.card_le_of_injective (fun i => ⟨f i, not_not.1 fun n =>
    c ⟨f i, by simp only [f, List.length_append, List.length_ofFn, List.length_replicate], n⟩⟩) fun _ _ e => inj (congrArg Subtype.val e)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at u
  omega
theorem opens (h : Filled k) : Opens k := fun p l => by
  obtain ⟨-, -, -, -, -, -, c, -, w⟩ := h
  have n : #(univ.image p) ≤ 2 ^ 24 := card_image_le.trans (by rw [card_univ, Fintype.card_fin, c])
  obtain ⟨x, lx, hx⟩ := missed 1564 (univ.image p) (by omega)
  obtain ⟨y, ly, hy⟩ := missed 1564 (insert x (univ.image p)) ((card_insert_le ..).trans (by omega))
  have a : Pairwise.OnHosts.Host k.N := ⟨0, by rw [c]; norm_num⟩
  have u : x ∉ Set.range p := fun ⟨i, e⟩ => hx (mem_image.2 ⟨i, mem_univ _, e⟩)
  have v : y ∉ Set.range p := fun ⟨i, e⟩ => hy (mem_insert_of_mem (mem_image.2 ⟨i, mem_univ _, e⟩))
  have xy : x ≠ y := fun e => hy (e ▸ mem_insert_self ..)
  have xa : x ≠ p a := fun e => u ⟨a, e.symm⟩
  have ay : p a ≠ y := fun e => v ⟨a, e⟩
  exact ⟨_, _, Wit.read_trio (lx.trans w.symm) (l a) (ly.trans w.symm) (by simp [xy, xa, ay]), (Wit.shape_trio u v).symm ▸ Wit.middle_fit⟩
theorem filled (K : Pairwise.Kem) : ∃ (G : Box.Setup) (k : Kit G), G.Ok ∧ k.Ok ∧ Lined k ∧ Filled k ∧ k.K = K := by
  obtain ⟨G, k, ok, ⟨a, b, c, d, e⟩, hk, -, f, g, h, i, j, -⟩ := Wit.fits ⟨2 ^ 23, 2 ^ 64, 2 ^ 22, 2 ^ 64, 2 ^ 30⟩ (2 ^ 64) (2 ^ 24)
    (2 ^ 32) 1568 K (fun _ _ => Classical.arbitrary _) (fun _ _ => []) fun _ => 0
  exact ⟨G, k, ok, hk, ⟨a.le, c.le, b.le, d.le, e.le, f.le⟩, ⟨a, c, b, d, e, f, g, h, i⟩, j⟩
end MoulinUnaided.Whole.Committees

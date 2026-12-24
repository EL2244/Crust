import Refine.Ogive.Proof.Making.Swap
import Refine.Ogive.Proof.Making.Show
import Refine.Ogive.Proof.Making.Keep
import Refine.Ogive.Proof.Making.Relay
/-! # The calls that make a pool compute the specification -/
noncomputable section
namespace Refine.Ogive.Pooling
set_option linter.unusedSectionVars false
attribute [local irreducible] Row.program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
variable [X : ogive.Ext] {φ : Fns}

theorem step_spec (hX : Computes φ) {u m x s} (b : Slice U8) (h : IsMaking u m) (hs : IsSigner x s)
    (hτ : s.g.gid = m.order.gid → s.g.τ = m.τ) (hE : m.Ends φ (bytes b.val)) :
    making.Making.step u x b ⦃ r => Gave (IsMade IsMaking m.τ) r (m.step φ s (bytes b.val)) ⦄ := by
  obtain ⟨h, k⟩ := h
  have := usize_big; have er := h.round.1
  unfold making.Making.step Making.step
  simp only [name_ne, bind_tc_ok, hs.group.names.2.1, h.order.1.gid, form_ne, h.order.1.form, form_three]
  by_cases c1 : s.g.gid = m.order.gid
  swap
  · rw [if_pos (by simpa using c1), need_neg (by tauto)]; exact (spec_ok _).2 rfl
  rw [if_neg (by simpa using c1)]
  have e1 := hs.party.1; have e2 := h.i
  split
  · rw [need_neg fun g => by have := g.2; scalar_tac]; exact (spec_ok _).2 rfl
  have c2 : s.i = m.i := by scalar_tac
  rw [need_pos ⟨c1, c2⟩, step_ok, h.order.2.1]
  replace hτ := hτ c1
  by_cases f : m.τ.form = .three
  swap
  · rw [if_pos (by simpa using f), if_pos f]; exact making_join_spec hX h hs hτ f b
  rw [if_neg (by simpa using f), if_neg (not_not.2 f)]
  have h' : IsHead { u with run := none } m := { h with }
  simp only [core.option.Option.take]
  cases eu : u.run <;> cases em : m.run <;> rw [eu, em] at k
  · dsimp only
    split
    · rw [if_pos (by scalar_tac)]; exact making_open_spec hX h' f (by scalar_tac) b
    · have : m.round ≠ 1 := by scalar_tac
      rw [if_neg this]; exact derive_spec hX h' hs hτ f (k.resolve_left this).1 b
  · exact k.elim
  · exact k.elim
  rename_i v r
  obtain ⟨-, r3, r5, k, kp⟩ := k
  obtain ⟨l1, l2, l3⟩ := k.layers
  have hd := h.digests.2 (by omega)
  replace hE := hE r em
  rw [l1] at hE
  dsimp only
  rw [l1]
  unfold making.Making.later
  step as ⟨i, ei⟩
  split
  · have c : m.round ≤ m.τ.row.program.layers + 2 := by scalar_tac
    rw [if_pos c]
    exact layer_spec hX h' f hd (by rwa [min_eq_left (by omega)] at k) ⟨r3, c⟩ b hE.1
  have c : ¬ m.round ≤ m.τ.row.program.layers + 2 := by scalar_tac
  rw [if_neg c]
  rw [min_eq_right (by omega)] at k
  step as ⟨j, ej⟩
  split
  · rw [if_pos (by scalar_tac)]; exact swap_spec hX h' f hd k (by scalar_tac) b (hE.2 (by scalar_tac))
  rw [if_neg (by scalar_tac)]
  step as ⟨l, el⟩
  split
  · rw [if_pos (by scalar_tac)]; exact show_spec hX h' f hd k (by scalar_tac) (kp (by scalar_tac)) b
  · rw [if_neg (by scalar_tac)]; exact making_keep_spec hX h' f hd hs hτ c2 k b
end Refine.Ogive.Pooling

namespace Refine.Ogive
open Aeneas.Std.WP Pooling
theorem making_claims [ogive.Ext] {φ : Fns} (hX : Computes φ) : MakingClaims φ IsMaking IsRelay where
  toss _ _ b fresh h := toss_spec hX h b fresh
  step _ _ _ _ b h hs hτ hE := step_spec hX b h hs hτ hE
  «begin» _ _ S J kits h := begin_spec h S J kits
  shows _ _ h := ⟨(spec_ok _).2 (by rw [Rust.deref_val]; exact h.places.1), finished_spec h⟩
  round _ _ v h := relay_round_spec hX h v
  seen _ _ h := relay_seen_spec h
  names := ⟨fun _ x _ h => spec_mono (pool_name_spec x) fun _ e => by rw [e, h.names.2.1]; rfl,
    fun _ x _ h => spec_mono (seen_name_spec x) fun _ e => by rw [e, h.names.2]⟩
/-- If Coin ends on all streams of coins, it ends on those of each step. -/
theorem CoinsEnd.ends {φ : Fns} (h : CoinsEnd φ) (m : Making) (b : Common.Bytes) : m.Ends φ b :=
  fun _ _ => ⟨fun _ _ _ _ => h _, fun _ => ⟨fun _ _ _ => h _, fun _ _ _ => h _⟩⟩
theorem pools [ogive.Ext] {φ : Fns} (hX : Computes φ) : Pools φ := ⟨_, _, making_claims hX⟩
end Refine.Ogive

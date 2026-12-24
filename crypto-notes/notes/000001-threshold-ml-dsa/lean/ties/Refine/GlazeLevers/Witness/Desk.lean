import Refine.GlazeLevers.Proof.Desk
import Refine.GlazeLasting.Witness.Desk
/-! # The coordinator opens a pool and a block -/
noncomputable section
namespace Refine.GlazeLevers.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open Glaze (Words64 Vec)
open GlazeJoined hiding Kept
open GlazeLasting.Desk (no_number)

/-- Each request has a coordinator, and on each built group some replies open a block. -/
theorem met [glaze_lasting_levers.Ext] (w64 : Words64) : (∀ [Pools] q a, Pool.RequestIs q a → ∃ p h, HubIs p a h) ∧
    ∀ g A Φ, Built g A Φ → ∀ p : glaze_joined.pool.Public, p.set.length = (setting g A Φ).signers → ∃ b, Kept g (setting g A Φ) b := by
  have big := w64.max
  refine ⟨fun q a h => let ⟨⟨p, _⟩, _, k⟩ := spec_imp_exists (Pools.new h); ⟨p, _, k.1⟩, fun g A Φ h p ls => ?_⟩
  have nb := GlazeLasting.Inner.numbers h; have sh := h.shape.1
  have cb : (setting g A Φ).cb ≤ 2816 := by rw [Setting.cb]; omega
  generalize hn : 64 + (setting g A Φ).per * (setting g A Φ).cb = n
  have small : n < 2 ^ 32 := by have : (setting g A Φ).per * (setting g A Φ).cb ≤ 306 * 2816 := Nat.mul_le_mul (by omega) cb; omega
  let y : Vec U8 := .from (.replicate n 0#u8) (by simp; omega)
  let x : Vec (Vec U8) := .from (.replicate p.set.length y) (by simp)
  obtain ⟨o, e, ho, -⟩ := spec_imp_exists (new_spec' w64 h p 0#usize x.deref)
  rw [if_pos ls] at ho
  have un : Glaze.unpack 11 ((setting g A Φ).per * (setting g A Φ).cells) ((bytes y.val).drop 64) ≠ none := by
    rw [Glaze.unpack]
    refine (if_pos ⟨?_, ?_⟩).trans_ne nofun
    · simp only [y, alloc.vec.Vec.from_val, List.length_drop, bytes_length, List.length_replicate, ← hn, Setting.cb, Setting.cells, ← Nat.mul_assoc]
      omega
    · rw [← bytes_drop, alloc.vec.Vec.from_val, List.drop_replicate, no_number]; positivity
  obtain ⟨v, ev⟩ := Option.ne_none_iff_exists'.1 un
  have all (k : ℕ) : ((List.replicate k (bytes y.val)).mapM fun x => Glaze.unpack 11 ((setting g A Φ).per * (setting g A Φ).cells) (x.drop 64)) =
      some (.replicate k v) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.mapM_cons, ev, ih]; rfl
  rw [Desk.start, deref_val, alloc.vec.Vec.from_val, owned, List.map_replicate, show guard _ = some () from if_pos ⟨by simp [nats], fun z hz => by
    rw [List.eq_of_mem_replicate hz, hn]; simp [y]⟩, all] at ho
  cases o with
  | none => cases ho
  | some b => exact ⟨b, .new e⟩

end Refine.GlazeLevers.Desk

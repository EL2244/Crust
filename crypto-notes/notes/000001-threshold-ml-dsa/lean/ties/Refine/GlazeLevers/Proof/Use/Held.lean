import Refine.GlazeLevers.Statement.Held
import Refine.GlazeLasting.Proof.Use.Held
/-! # What a held pool meets -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open glaze_lasting.error (Abort)
open GlazeLasting.Sign
open Common (Bytes)
open Glaze (Runs Vec text)
open GlazeJoined (Setting Key)
open GlazeJoined.Sign (rb vec_at)
attribute [local irreducible] Glaze.Runs

variable {Γ : Setting} {κ : Key} {p : sign.Pool} {P : Pool}
theorem block_lt {m b} (h : P.block m = .ok b) : b < P.state.length ∧ 12 ≤ m.length := by
  simp only [Pool.block, need] at h
  split_ifs at h with a c <;> simp only [ok_bind, error_bind, pure, Except.pure, Except.ok.injEq, reduceCtorEq] at h
  exact ⟨h ▸ c.2, a⟩
variable (G : PoolIs Γ κ p P)
include G
theorem refused (e : Abort) : Runs (ok (.Err e, p)) (some (.error e, P)) (Gave Γ κ) := Glaze.Runs.ok ⟨rfl, G⟩
theorem PoolIs.waits : p.waiting.isSome = P.waiting.isSome := by
  have := G.waiting
  generalize p.waiting = a at this; generalize P.waiting = b at this
  cases this <;> rfl
theorem PoolIs.len : p.state.val.length = P.state.length := G.blocks.1.trans G.blocks.2.symm
/-- The block at place b, with its reading. -/
theorem PoolIs.at {b : Usize} (h : b.val < P.state.length) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Block) p.state b ⦃ x =>
    x = p.state.val[b.val]'(G.len ▸ h) ∧ BlockIs Γ P.run.ask b.val x P.state[b.val]! ⦄ :=
  spec_mono (vec_at _ b (G.len ▸ h)) fun _ e => ⟨e, e ▸ G.state _ _⟩
theorem PoolIs.tossed {b : ℕ} (h : b < P.state.length) (n : P.state[b]! ≠ .fresh) : P.run.toss ≠ none :=
  fun e => n (G.seeded e _ (by rw [getElem!_pos P.state b h]; exact List.getElem_mem h))
theorem PoolIs.put (v : Vec sign.Block) (b : ℕ) (x X) (h : v.val = p.state.val.set b x) (hx : BlockIs Γ P.run.ask b x X) (ht : P.run.toss ≠ none)
    (hl : X.Late → P.run.ready[b]! ≠ none) : PoolIs Γ κ { p with state := v } (P.put b X) := by
  have l := G.len
  refine ⟨G.run, G.key, ⟨by simpa [h, Pool.put] using G.blocks.1, by simpa [Pool.put] using G.blocks.2⟩, fun c hc => ?_, G.called, G.waiting,
    fun e => absurd e ht, fun c y => ?_, G.turn⟩
  · have hc' : c < p.state.val.length := by simpa [h] using hc
    simp only [h, Pool.put, List.getElem_set, getElem!_pos (P.state.set b X) c (by simpa [← l] using hc')]
    split
    · rename_i e; exact e ▸ hx
    · simpa only [getElem!_pos P.state c (l ▸ hc')] using G.state c hc'
  · simp only [Pool.put, List.getElem!_eq_getElem?_getD, List.getElem?_set] at y
    split at y
    · rename_i e; subst e
      split at y
      exacts [hl y, y.elim]
    · exact G.ready c (by simpa only [List.getElem!_eq_getElem?_getD] using y)

end Refine.GlazeLevers.Sign

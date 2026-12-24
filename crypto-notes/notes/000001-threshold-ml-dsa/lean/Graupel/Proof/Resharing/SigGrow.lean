import Graupel.Proof.Resharing.SigRel
import Graupel.Proof.TwoWholeWideWaitSafe
open Graupel.Proof
/-! # Graupel across resharing: the relation over a grown base

A handover writes new records, reads streams and gives a new sharing its place. The ties of signing stay. -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open Graupel.Mirror hiding Ground seat Frame Takes Low Floor
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
open Graupel.Proof.Two.Whole.Wide.Wait (Grows)
variable {l : Seen E} {w : Under E T N C} {store : Wide.Store (setup E T N C)} {reads} {site : Digest → ℕ × Digest × ℕ}
theorem dither_congr {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} {G G' : Low C S} {a U d}
    (h : G'.store.share U a.party = G.store.share U a.party) : G'.dither a U d = G.dither a U d := by
  unfold Low.dither Two.Up.Setup.ofX Two.Up.Setup.phaseShare; rw [h]
namespace Base
variable {G : Base F T N C}
theorem grow_low (e : store.1.e = G.store.1.e) : (G.grow store reads site).low.T = G.low.T := congrArg (Up.Held.added G.keys.table) e
theorem grow_taskOf {h} (a : site h = G.site h) (t) : (G.grow store reads site).taskOf h t = G.taskOf h t := by
  simp only [taskOf, routed, a]
theorem grow_batchOf (e : store.1.e = G.store.1.e) {h} (a : site h = G.site h) (t L coin) :
    (G.grow store reads site).batchOf h t L coin = G.batchOf h t L coin := by
  unfold batchOf Low.blocks; rw [grow_taskOf a, grow_low e]; rfl
/-- The state below as a whole, if no listed task names a handle whose place changes. -/
theorem Global.grow (h : G.Global l w) (e : store.1.e = G.store.1.e) (a : ∀ k t, .task k t ∈ l → site k = G.site k) :
    (G.grow store reads site).Global l w :=
  ⟨h.e.trans (congrArg some e.symm), h.cap, h.fresh, h.lots, h.spaced, fun n U u =>
    let ⟨k, t, x, y⟩ := h.tasks n U u; ⟨k, t, x.trans (grow_taskOf (a k t y) t).symm, y⟩, fun x m => by
    obtain ⟨⟨k, t, L, coin, b⟩, c⟩ := h.inputs x m
    have := c _ List.mem_cons_self
    rw [b] at this
    exact ⟨⟨k, t, L, coin, b.trans (grow_batchOf e (a k t this) ..).symm⟩, c⟩⟩
end Base
namespace Ground
variable {G : Ground F T N C} {i : Party} {s : State E} {g : Numbers}
/-- All that a member reads of the places is the place of its own sharing. -/
theorem Member.resite (h : G.Member l w i s g) (a : site G.name = G.site G.name) : (G.grow G.store G.reads site).Member l w i s g := by
  have one (σ : Digest → ℕ × Digest × ℕ) : (G.grow G.store G.reads σ).Member l w i s g ↔
      (G.grow G.store G.reads fun _ => σ G.name).Member l w i s g :=
    ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩
  rw [one, a, ← one]; exact h
theorem Member.restore (h : G.Member l w i s g) (e : store.1.e = G.store.1.e) (same : store.2.disk G.target G.number i =
    G.store.2.disk G.target G.number i) : (G.grow store reads G.site).Member l w i s g := by
  obtain ⟨⟨e', fixed, lists, tries⟩, d⟩ := store
  obtain rfl : e' = G.store.1.e := e
  have share : (d.disk G.target G.number i).getD 0 = (G.store.2.disk G.target G.number i).getD 0 := congrArg (·.getD 0) same
  have dith (t n a k b) : (G.grow (⟨G.store.1.e, fixed, lists, tries⟩, d) reads G.site).Dithered w i t n a k b ↔
      G.Dithered w i t n a k b := by
    have this (x) : (G.grow (⟨G.store.1.e, fixed, lists, tries⟩, d) reads G.site).low.dither (G.attempt i t n a k.block) (G.task t) x =
        G.low.dither (G.attempt i t n a k.block) (G.task t) x := dither_congr share
    exact and_congr_left' (exists_congr fun x => and_congr_right' (by rw [← this]; rfl))
  have waits {t n a k c} (u : G.Waits w i t n a k c) :
      (G.grow (⟨G.store.1.e, fixed, lists, tries⟩, d) reads G.site).Waits w i t n a k c := ⟨u.1, (dith ..).2 u.2.1, u.2.2⟩
  refine ⟨h.secrets.trans (congrArg (fun y => (⟨i, _, _, _, _, y, 0⟩ : Secrets)) share.symm), fun r => ?_, fun rid b m => ?_,
    h.early, h.apart⟩
  · have := h.runs r
    revert this
    cases s.run r with
    | opened => exact Or.imp_right fun ⟨al, W, h1, h2, h3, h4, h5⟩ => ⟨al, W, h1, h2, h3, h4, fun a k m =>
        ⟨(h5 a k m).1, (h5 a k m).2.1, (dith ..).2 (h5 a k m).2.2⟩⟩
    | told => exact Or.imp_right fun ⟨al, W, o, h1, h2, h3, h5⟩ => ⟨al, W, o, h1, h2, h3, fun a k m =>
        ⟨(h5 a k m).1, (dith ..).2 (h5 a k m).2⟩⟩
    | _ => exact id
  · have := h.batches rid b m
    revert this
    cases b with
    | committed => exact fun ⟨a, B, b, c, d, e⟩ => ⟨a, B, b, c, d, fun k v m => waits (e k v m)⟩
    | ready => exact fun ⟨a, B, b, c, d, e, f, u⟩ => ⟨a, B, b, c, d, e, f, fun k v m => let ⟨z, q⟩ := u k v m; ⟨z, waits q⟩⟩
    | dropped => exact id
/-- A member's ties, if its record stands and the place of its sharing stays. -/
theorem Member.grow (h : G.Member l w i s g) (sound : G.Sound i) (e : store.1.e = G.store.1.e) (up : Grows G.store store)
    (a : site G.name = G.site G.name) : (G.grow store reads site).Member l w i s g :=
  Member.resite (G := G.grow store reads G.site) (h.restore e (up _ _ _ sound)) a
theorem Sound.grow (sound : G.Sound i) (up : Grows G.store store) (a : site G.name = G.site G.name) :
    (G.grow store reads site).Sound i := by
  have := up _ _ _ sound
  unfold Sound target number at *
  simp only [a]; rwa [this]
theorem Batched.grow {t rid B} (h : G.Batched l t rid B) (e : store.1.e = G.store.1.e) (a : site G.name = G.site G.name) :
    (G.grow store reads site).Batched l t rid B :=
  ⟨let ⟨L, coin, u⟩ := h.1; ⟨L, coin, u.trans (Base.grow_batchOf e a ..).symm⟩, h.2⟩
/-- A member that has just stored its share. -/
theorem Member.start : G.Member l w i ⟨G.secrets i, fun _ => .idle, fun _ => none⟩ g :=
  ⟨rfl, fun _ => trivial, nofun, fun _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩
end Ground
end Graupel.Reshare.Mirror

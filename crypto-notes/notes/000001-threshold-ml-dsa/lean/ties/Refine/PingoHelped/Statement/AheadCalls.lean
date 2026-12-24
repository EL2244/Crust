import Refine.PingoHelped.Statement.AheadParts
/-! # Helpers ahead: the calls of a holder compute these steps -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open Glaze (Runs)
open Holder (pooling blocking)

/-- A call gave the reply or the refusal of its step, and left a pool that stands for the next state. -/
def Gave (Stands : ahead.pool.Pool → Stage → Prop) (r : core.result.Result (alloc.vec.Vec U8) Abort × ahead.pool.Pool)
    (y : Except Abort Bytes × Stage) : Prop := Res (fun a b => bytes a.val = b) r.1 y.1 ∧ Stands r.2 y.2

/-- The messages of the engine for coins are shorter than 2^32 bytes, on layouts of 1 to 2^16 attempts. -/
def Brief (O : Outside) (live : pingo.engine.Engine → ℕ → Prop) : Prop :=
  (∀ pid b s, 0 < b * s → b * s ≤ 2 ^ 16 → ∀ y ∈ O.start pid b s, y.2.length < 2 ^ 32) ∧
  ∀ e n x y, live e n → O.step e x = some (.ok (.inl y)) → y.2.length < 2 ^ 32

/-- Each public call of a holder but stored, in the build with no feature, on any bytes and in any order, never panics, and gives the reply or the refusal of its step. It fails to end
only where a call outside or the draw of a score does. Stands says which form and state a pool of the code holds: name makes it true and
each call keeps it. The key is on one of the twenty rows of the online form, of which twelve serve this form. -/
def Refines : Prop := ∀ [Ext], Words64 → ∀ (Γ : Family) (key : alloc.sync.Arc key.Key) (K : Signer Γ) τ π counts O live,
  IsKey key.val K → Meets key.val O live → Brief O live → ∃ Stands : Form → ahead.pool.Pool → Stage → Prop,
    (∀ request (most : Std.Array Usize 3#usize) fresh, Runs (ahead.pool.Pool.name key request most fresh)
      (Holder.opens K key.val.group.val.plan.forms.val ((most.val[0]!).val, (most.val[1]!).val, (most.val[2]!).val) (bytes fresh.val)
        (bytes request.val)).run (Res fun r y => bytes r.2.val = y.1.1 ∧ Stands y.1.2.1 r.1 y.1.2.2)) ∧
    ∀ Z p s, Stands Z p s → let H : Holder Γ := ⟨K, τ, π, counts, Z⟩; let same (r : Ready) (_ : ℕ) := r
      (∀ x : Slice U8, let m := bytes x.val
        Runs (ahead.pool.Pool.start p x) (pooling (H.start O) m s) (Gave (Stands Z)) ∧
        Runs (ahead.pool.Pool.engines p x) (pooling (H.engines O) m s) (Gave (Stands Z)) ∧
        Runs (ahead.pool.Pool.toss p x) (pooling H.toss m s) (Gave (Stands Z)) ∧
        Runs (ahead.pool.Pool.echo p x) (pooling H.echo m s) (Gave (Stands Z)) ∧
        Runs (ahead.pool.Pool.ready p x) (pooling H.ready m s) (fun r y => Res (fun _ b => b = []) r.1 y.1 ∧ Stands Z r.2 y.2) ∧
        (∀ fresh, Runs (ahead.pool.Pool.roots p x fresh) (pooling (H.roots O (bytes fresh.val)) m s) (Gave (Stands Z)) ∧
          Runs (ahead.blocks.Pool.commit p x fresh) (blocking same (H.commit O · · (bytes fresh.val)) m s) (Gave (Stands Z)) ∧
          Runs (ahead.blocks.Pool.score p x fresh) (blocking same (H.score O · · (bytes fresh.val)) m s) (Gave (Stands Z))) ∧
        (∀ a : ahead.blocks.Approval, Runs (ahead.blocks.Pool.approve p x a) (Refine.Pingo.described (bytes key.val.group.val.did.val) (bytes a.did.val)
          (H.approve (bytes a.kid.val) (nats a.set.val) (nats a.signers.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) m) s) (Gave (Stands Z))) ∧
        Runs (ahead.blocks.Pool.prove p x) (H.proving O m s) (Gave (Stands Z)) ∧
        Runs (ahead.blocks.Pool.coin p x) (blocking same (H.coin O) m s) (Gave (Stands Z)) ∧
        Runs (ahead.blocks.Pool.second p x) (blocking same (fun _ _ => H.second) m s) (Gave (Stands Z)) ∧
        Runs (ahead.blocks.Pool.open p x) (blocking same (H.opening O) m s) (Gave (Stands Z)) ∧
        Runs (ahead.blocks.Pool.answer p x) (blocking same H.answer m s) (Gave (Stands Z))) ∧
      (∀ b, ahead.blocks.Pool.ahead p b ⦃ r p' => Res (fun _ _ => True) r (Holder.ahead b.val s).1 ∧ Stands Z p' (Holder.ahead b.val s).2 ⦄ ∧
        ahead.blocks.Pool.close p b ⦃ p' => Stands Z p' (H.close b.val s) ⦄) ∧
      ahead.pool.Pool.signs p ⦃ r => (r = true ↔ Signs H.rig) ⦄ ∧
      ahead.pool.Pool.roots_due p ⦃ r => (r = true ↔ ∃ pid c w, s = .engines pid (Z.rounds Γ) c w) ⦄

end Refine.PingoHelped.Ahead

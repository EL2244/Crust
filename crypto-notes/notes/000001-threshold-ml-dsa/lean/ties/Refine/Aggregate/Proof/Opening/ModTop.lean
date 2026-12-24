import Refine.Aggregate.Proof.Opening.ModPins
import Refine.Aggregate.Proof.Opening.Top
import Refine.Aggregate.Proof.Rounds.ModWalk
open Aggregate.Iop.Mod.Scheme Aggregate.Reader aggregate_verify.outer.steps

namespace Refine.Aggregate.Opening.Mod
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.WordReading aggregate_verify Refine.Aggregate.Opening
open Refine.Aggregate.Math.Opening Refine.Aggregate.Math.Rows Refine.Aggregate.Math.Steps
open Aggregate.Iop.Fields (K E2 E4)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)

variable [X : aggregate_verify.Ext] {g : Compile.Cell Srt → Val}

theorem outerCheck_spec (I : Implements X g) (F : Fixed Nw) (k : outer.params.Params) (stack : layout.Stack)
    (c : Claimed) (proof : Slice U64) (o : table.own.Own) {payload : ℕ} {kd : Kind}
    (hk : ParamsOk (byte c.class) payload k) (hkd : kindOf own (byte c.class) = some kd)
    (hs : StackOk (sysOf F (byte c.class) []) stack)
    (ho : OwnOk (sysOf F (byte c.class) []) o)
    (hty : c.ty.val = 0) (hg : Guarded k.lay.sl.val stack.lty.val c) (hp : proof.val.length ≤ 2 ^ 15)
    (hn : I.named (byte c.class) (wds c.id.val ++ 0 :: (wds c.stmt.val).tail)) :
    check_outer k stack c proof o ⦃ r => r = .Ok () ↔
      ((Aggregate.Reader.outerCheck (byte c.class) (sysOf F (byte c.class) (wds c.stmt.val)) kd
        (pinOf own (byte c.class)).cols (wds c.id.val) (wds c.stmt.val) (wds proof.val)).on g).isSome ⦄ := by
  obtain ⟨kd', hkd', hix, hly, hgm, hlen, hlv, -, -, hbits⟩ := hk
  obtain rfl : kd' = kd := Option.some.inj (hkd'.symm.trans hkd)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ := pins_range _ _ hkd
  have hsl : k.lay.sl.val = (pinOf own (byte c.class)).ly.sl := congrArg Layout.sl hly
  obtain ⟨hS, hmu, hg'⟩ := sysOf_ok F hkd (wds c.stmt.val) (by rw [wds_length, ← r4, ← hsl]; exact hg.2.1)
  rw [top_outerCheck _ _ _ _ _ _ _ g hS hmu hg' (top_k r1).1]
  refine top_general I k stack c proof o hS ⟨rfl, fun _ _ => rfl⟩ rfl rfl ?_ rfl hty hix hly
    ⟨congrArg Layout.mu hly, congrArg Layout.lu hly, congrArg Layout.nn hly, congrArg Layout.nb hly,
      congrArg Layout.na hly, r13⟩ (hgm.trans hg'.symm) hmu hbits (hbits ▸ r12)
    (top_levels hlv hlen _ 0 (Nat.zero_add _) r1) r2 (top_k r1).2 ⟨r5, r6, r7⟩
    ⟨r8, r9.trans (by norm_num), hg' ▸ r10, hg' ▸ r11⟩ (hsl ▸ r9) hs ho hg hp hn
  simp only [sysOf, Pin.sys, wds, List.map_map]
  rfl

end Refine.Aggregate.Opening.Mod

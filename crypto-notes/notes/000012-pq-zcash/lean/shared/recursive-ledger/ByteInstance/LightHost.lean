import ByteInstance.StandardDials
import LedgerRules.StaticWalletStream
/-! Light host. The host reads a header, 32 B of block root and the memo tags;
    it fetches only bundles that carry its tags. All else is advice that R tests. -/
variable [WalletNet.Prims]
namespace WalletNet
open LedgerRules LedgerRules.ChainCircuits
abbrev Pth := Path W Bool
structure Adv where
  roots : Array (W × W × W) := #[]            -- block root, hr, sp by height
  low : List (W × Nat × Pth) := []            -- leaf, height, path inside the block
  files : List W := []
  rows : List ((Nat × W) × Option Rw) := []
variable (d : Dial)
def Adv.rts (a : Adv) (n : Nat) : List W := (a.roots.extract 0 n).toList.map (·.1)
def Adv.find (a : Adv) (n : Nat) (x : W) : Option Pth := (a.low.lookup x).bind fun (h, p) =>
  if h < n then some (p ++ pathOf d.o DomainTagNumber.nd d.P.dH (a.rts n) h) else none
def Adv.anc (a : Adv) (n : Nat) : Option (Anc W) := if n = 0 then none else
  a.roots[n - 1]?.map fun r => ⟨n, root d.o DomainTagNumber.nd d.P.dH (a.rts n), r.2.1, r.2.2⟩
/-- leaves and pairs of the bodies: all of them are here -/
def archL (ch : List (Blk W)) : A d := ⟨genesis d.o d.P d.hs, ch.map Blk.leaves, ch.map fun b => ⟨b.flatten.flatMap fun y => y.1.pairs.map fun g => (y.1.x.toNat, g), .z⟩, []⟩
/-- the model's proveWith on the fetched bundles and on advice -/
def netL : Net := { netK d with
  c := { coreK d with
    Disk := Adv, disk0 := {}, docDisk := fun _ => .nil, absorb := fun _ k _ _ => k, ask := fun _ _ _ _ _ _ _ => none
    accept := fun ks k ch _ x => (ChainCircuits.accept d.o d.P d.hs (archL d ch) (ks x.1) x.2, k)
    part := fun ks k ch q co => ((coreA d (archL d)).part ks () ch q co).map fun x => (x.1, x.2.1, k)
    prove := fun ks k ch (p : Plan W) _ _ fee dp _ => let d := d.sel (d.nb p.q.hd.branch); (k.anc d (ch.length - dp)).bind fun an => (proveWith d.o d.P d.hs an (k.find d an.n)
      (d.H.asm (d.P.x an.n) k.files fun w g => (k.rows.lookup (w, g)).join) ((archL d ch).live d.o d.P d.hs) (fun j => (ks (0, j)).nk) p [] fee).map fun x => (x.1, x.2, k) }
  share := fun _ _ _ _ _ => none, reader := 1 :: (netK d).reader }
abbrev Cmp := Hdr × (W × W × W) × List (List W)
/-- the block as a light host keeps it: bodies, then mints in their one form -/
def keptL (ys : List (Body W)) : Blk W := [(ys.filter (·.n != 0) ++ (ys.filter (·.n == 0)).map fun y => mintBody d.o (mintRow y).1 (mintRow y).2).map (·, 0, W4.z)]
/-- the whole-block test at chain length l: bodies and R words give the header's word, mints the lane's G word, leaves the block root -/
def lightOk (c : Cmp) (g : Nat) (ys : List (Body W)) (l : Nat) : Bool :=
  let t := c.2.2.getLastD []; let ms := (ys.filter (·.n == 0)).map mintRow
  (PS.Str.mk (ys.filter (·.n != 0)) (t.drop (if d.builtLane.isSome then 3 else 0)) (ms.map (·.2))).ok (d.sel (d.hi l)).P d.o c.1.wtx &&
  (d.builtLane.isNone || TransparentLane.lightG FixedLane.prim FixedLane.cz c.1.laneH (t.getD 0 .z) (t.getD 1 .z, t.getD 2 .z) g l (ms.map fun m => (m.2.1, ⟨m.1 / 2 ^ 96, m.2.2.2.toNat, m.1 % 2 ^ 96, m.2.2.1.toNat⟩))) &&
  ys.all (fun y => y.n != 0 || y.leaves == [mintCm d.o (mintRow y).2]) && root d.o DomainTagNumber.nd d.P.dI (ys.flatMap (·.leaves)) == c.2.1.1
def lightRd (c : Cmp) (g : Nat) (ys : List (Body W)) (ch : List (Blk W)) : Option (Blk W) := if lightOk d c g ys ch.length then some (keptL d ys) else none
end WalletNet

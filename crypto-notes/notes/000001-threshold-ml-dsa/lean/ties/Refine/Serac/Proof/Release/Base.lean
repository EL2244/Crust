import Refine.Serac.Statement.Release
import Refine.Serac.Proof.Deposits.Both
import Refine.SeedEngine.Proof.Plan.Codes
import Refine.NunatakCores.Proof.Coordinator.Sums.Add
import Refine.Serac.Proof.Engine
import Refine.Serac.Proof.View.Limits
import Refine.Serac.Proof.Sign.Base
import Refine.SeedEngine.Proof.K
/-! # Wraps, locks and values for four wires -/
noncomputable section
namespace Refine.Serac.Proof.Release
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (block deg slotE inSlot bar keyBytes Cores)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

/-- The words hold the residues x. -/
abbrev HoldQ (v : List U32) (x : List Fq) : Prop := nats v = x.map ZMod.val
/-- The words hold the values x. -/
def IsThree (a : seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six) (x : K × F × Six) : Prop :=
  elK a.1 = x.1 ∧ IsF a.2.1 x.2.1 ∧ IsSix a.2.2 x.2.2
def IsFour (a : seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six × seed_engine.k.K) (x : Four) : Prop :=
  elK a.1 = x.1 ∧ IsF a.2.1 x.2.1 ∧ IsSix a.2.2.1 x.2.2.1 ∧ elK a.2.2.2 = x.2.2.2

alias vec_at := NunatakCores.Proof.Sign.vec_at
theorem decode6 (W : Words64) (b : Slice U8) : seed_engine.prime.Six.decode b
    ⦃ r => Matches (fun a l => nats a.val = l) r (orElse .Malformed (unpackP 6 (bytes b.val))) ⦄ := decodeSix_spec W b
theorem encode6 (W : Words64) {y} (a : seed_engine.prime.Six) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 60) (ha : IsSix a y) :
    seed_engine.prime.Six.encode a out ⦃ r => bytes r.val = bytes out.val ++ sixBytes y ⦄ := by
  rw [← ha.2]; exact encodeSix_spec W a out ho ha.1

theorem kBytes_length (y : K) : (kBytes y).length = 32 := by simp [kBytes]
theorem fBytes_length (y : F) : (fBytes y).length = 32 := Batch.fBytes_length y
theorem three_length (x : K × F × Six) : (three x).length = 101 := by
  simp [three, kBytes_length, fBytes_length, sixBytes_length]
theorem underWrap_length (vw l keys b) : (underWrap vw l keys b).length = b.length := by simp [underWrap, xorBytes, Mldsa.read]
theorem underLock_length {vw l keys σ z y} (e : underLock vw l keys σ z = some y) : y.length = z.length := by
  obtain ⟨⟨y', j⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact Sign.padQ_length e'

theorem xor_bytes {r a : List U8} {b : Bytes} (ha : r.length = a.length) (hb : b.length = a.length)
    (h : ∀ j < a.length, (r[j]!).val = (a[j]!).val ^^^ (b[j]!).val) : bytes r = xorBytes (bytes a) b := by
  refine List.ext_getElem (by simp [xorBytes, ha, hb]) fun k k1 k2 => Fin.ext ?_
  have k1 : k < a.length := by simpa [ha] using k1
  have := h k k1
  rw [getElem!_pos r _ (by omega), getElem!_pos a _ k1, getElem!_pos b _ (by omega)] at this
  have lt : (r[k]'(by omega)).val < 256 := by scalar_tac
  simp only [xorBytes, bytes, List.getElem_zipWith, List.getElem_map, byte_val, Fin.val_ofNat, ← this]
  exact (Nat.mod_eq_of_lt lt).symm
theorem oracle_three (s : String) (hs : Label s) (vw : Array U8 64#usize) (l : Usize) (keys : Slice U8) (hl : l.val < 256) :
    seed_engine.hash.oracle (toStr s) (Array.make 3#usize [vw.to_slice, (Array.make 1#usize [UScalar.cast .U8 l]).to_slice, keys]).to_slice
      ⦃ r => Gives r (oracle s (bytes vw.val ++ le 1 l.val ++ bytes keys.val)) 0 ⦄ := by
  refine spec_mono (oracle_spec s _ hs) fun r hr => ?_
  rw [NunatakCores.Proof.Sign.joined_three, ← Deal.low_byte l hl] at *
  simpa [bytes] using hr
theorem lock_spec (vw : Array U8 64#usize) (l : Usize) (keys : Slice U8) (hl : l.val < 256) :
    release.lock vw l keys ⦃ r => Gives r (oracle "serac/lock" (bytes vw.val ++ le 1 l.val ++ bytes keys.val)) 0 ⦄ := by
  unfold release.lock
  simp only [lift, bind_tc_ok]
  exact oracle_three _ (by constructor <;> decide +kernel) vw l keys hl
theorem wrap_spec (L : view.Limits) (vw : Array U8 64#usize) (l : Usize) (keys b : Slice U8) (hl : l.val < 256) :
    release.wrap L vw l keys b ⦃ r => bytes r.val = underWrap (bytes vw.val) l.val (bytes keys.val) (bytes b.val) ⦄ := by
  unfold release.wrap rule.WRAP
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 b.len rfl as ⟨v, hv, lv⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (oracle_three _ (by constructor <;> decide +kernel) vw l keys hl) fun s hs => ?_
  refine spec_bind (Mldsa.squeeze_spec s _ hs) ?_
  rintro ⟨s', p⟩ ⟨h1, h2, -⟩
  refine spec_bind (NunatakCores.Proof.Sign.shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [Sign.holds_eq, bind_tc_ok, if_true, uncurry_apply_pair]
  have lv : v.val.length = b.val.length := by simpa using lv
  have h1 : p.val.length = b.val.length := h1.trans lv
  unfold release.wrap_loop
  refine spec_mono (Gaps.slice_loop _ (fun j x => x.val = (b.val[j]!).val ^^^ (p.val[j]!).val) b ?_ ?_) fun r ⟨r1, r2⟩ => ?_
  · intro i it it' y hi e hy hs
    simp only [release.wrap_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind (vec_at _ i (show i.val < p.val.length by omega)) fun x ex => spec_bind (Residue.slice_at_spec y i (by omega)) fun a ea => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨z, hz⟩
    exact ⟨a ^^^ x, by rw [UScalar.val_xor, ea, hs, ex, getElem!_pos p.val _ (by omega)]; rfl, by rw [hz]⟩
  · intro it it' y e
    simp [release.wrap_loop.body, e]
  · have h2 : bytes p.val = read _ 0 b.val.length := lv ▸ h2
    rw [underWrap, bytes_length, ← h2]
    refine xor_bytes r1 (by simpa using h1) fun j hj => ?_
    rw [r2 j hj, getElem!_pos p.val _ (by omega), getElem!_pos (bytes p.val) _ (by simp; omega)]
    simp [bytes]
/-- The lock of keeper l, added or taken off. -/
theorem locked_spec (vw : Array U8 64#usize) (l : Usize) (keys : Slice U8) (z : Slice U32) (add : Bool) {x y} {β : Type} {post : β → Prop}
    (next : Slice U32 × mldsa.keccak.Stream → Result β) (hl : l.val < 256) (hz : HoldQ z.val x)
    (e : underLock (bytes vw.val) l.val (bytes keys.val) (if add then 1 else -1) x = some y)
    (h : ∀ r s, HoldQ r.val y → next (r, s) ⦃ post ⦄) : (release.lock vw l keys >>= fun s => sign.pad z s add >>= next) ⦃ post ⦄ := by
  obtain ⟨⟨y', j⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact spec_bind (lock_spec vw l keys hl) fun s hs => spec_bind (Sign.pad_spec z s add hs hz e') fun ⟨r, s⟩ ⟨a, _⟩ => h r s a

end Refine.Serac.Proof.Release

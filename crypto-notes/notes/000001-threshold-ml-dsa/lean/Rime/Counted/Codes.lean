import Cost.Statement.Machine
import Rime.Counted.Proof.Library.Field.Base
import Rime.Proof.Shake.StockSpec
/-! # Rime with counted reductions: worlds on bytes, and codes of values

Keys, signatures and ciphertexts are strings of bytes. Each value that the adversary or a hard problem sends is coded
as a tuple of numbers and strings, with a number in front that names its kind. The codes are one to one
(Witness.Apart) and compute nothing. -/
open Cost Rime.Encoding Rime.Model
noncomputable section
set_option synthInstance.maxSize 1000
namespace Rime.Counted
open Rime
open Common (Bytes)
open Rime.Shake (marked Sent Move Output)
open Cost.Data (code)
/-- ML-KEM-1024 on strings of its lengths. -/
structure Kit where
  (gen : Dig → B 1568 × B 3168) (valid : B 1568 → Bool) (enc : B 1568 → Key → B 1568 × Key) (dec : B 3168 → B 1568 → Key)
abbrev Kit.kem (k : Kit) : Kem := ⟨B 1568, B 3168, B 1568, k.gen, k.valid, k.enc, k.dec⟩
/-- The world W₀ with identity keys of 2,592 bytes, signatures as strings, and the kit k for ML-KEM. -/
abbrev world {n : ℕ} (W₀ : World n) (k : Kit) : World n := marked { W₀ with kem := k.kem } Shake.Stock.pad Bytes
variable {ρ : Row} {W₀ : World ρ.n} {k : Kit} {W : World ρ.n}
/-- The suite's byte, the prefix of the masked form, and each public value as its own bytes. -/
def wire (suite : Fin 256) : Wire (setting ρ (world W₀ k)) := ⟨suite, "rime/masked-65/", B.bytes, B.bytes, B.bytes, none⟩
instance {n m : ℕ} : Data {S : Finset (Fin n) // S.card = m} := ⟨fun S => Data.code (setNo S.1)⟩
instance : Data FirstEntry := ⟨fun e => Data.code (e.nonce, e.coin, e.deals)⟩
instance : Data (Description (setting ρ (world W₀ k))) := ⟨fun p => Data.code (p.name, p.keys)⟩
instance : Data (SecondEntry (setting ρ (world W₀ k))) := ⟨fun e => Data.code (e.ek, e.coin)⟩
instance : Data (ThirdEntry (setting ρ (world W₀ k))) := ⟨fun e => Data.code (e.tags, e.rootId, e.pairIds, e.sessionKey, e.images)⟩
instance : Data (Public (setting ρ (world W₀ k))) := ⟨fun p => Data.code (p.rho, p.sid, p.ids, (pieceSets _).map p.img)⟩
instance : Data (Shake.Rec ρ (world W₀ k) Bytes) := ⟨fun r => Data.code (r.V, r.pub, r.seals)⟩
instance : Data (Sent ρ (world W₀ k) Bytes) := ⟨fun
  | .one e => Data.code (1, e) | .two e => Data.code (2, e) | .three e l => Data.code (3, e, l) | .four e => Data.code (4, e)
  | .sealed v p s => Data.code (5, v, p, s)⟩
instance : Data (Shake.Reply ρ (world W₀ k) Bytes) := ⟨fun
  | .one e => Data.code (1, e) | .two e => Data.code (2, e) | .three e l => Data.code (3, e, l) | .four e => Data.code (4, e)⟩
instance : Data (Masked.Req ρ W) := ⟨fun
  | .offer => Data.code (0, ()) | .commit u s => Data.code (1, u, s) | .reveal u S c s x m => Data.code (2, u, S, c, s, x, m) | .sign u s => Data.code (3, u, s)⟩
instance : ∀ y : Masked.Req ρ W, Data y.Rep := fun y => by cases y <;> infer_instance
instance : Data (Shake.Move ρ (world W₀ k) Bytes) := ⟨fun
  | .name p => Data.code (0, p) | .start i => Data.code (1, i) | .deliver m r => Data.code (2, m, r) | .recover i r => Data.code (3, i, r)
  | .ack i d => Data.code (4, i, d) | .request m y => Data.code (5, m, y)⟩
instance : ∀ y : Shake.Move ρ (world W₀ k) Bytes, Data y.Reply := fun y => by cases y <;> infer_instance
instance : ∀ y : Shake.Move ρ (world W₀ k) Bytes, Nonempty y.Reply := fun y => by cases y <;> infer_instance
instance : Data (Shake.Output ρ (world W₀ k) Bytes) := ⟨fun f => Data.code (f.record, f.ctx, f.msg, f.sig)⟩
instance : Data Use := ⟨fun
  | .id c l => Data.code (0, c, l) | .mask c l => Data.code (1, c, l) | .nonce l => Data.code (2, l) | .sd l => Data.code (3, l) | .rnd l => Data.code (4, l)
  | .coins l => Data.code (5, l) | .piece l => Data.code (6, l) | .seeds l => Data.code (7, l) | .dither l => Data.code (8, l)
  | .tag c l => Data.code (9, c, l)⟩
instance : ∀ u : Use, Data u.Ans := fun u => by cases u <;> infer_instance
end Rime.Counted

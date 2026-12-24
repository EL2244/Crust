import Refine.Stateless.Statement.Calls
import Rust.NunatakStatelessOracle.Funs
/-!
# What the crate's oracles compute

The other claims of the tie hold for all answers of the calls into src/oracle.rs that meet Runs and Draws. Bodies says what the crate's own bodies
answer, on the samplers of the three-party crate: KMACXOF256 and cSHAKE256 under their labels, on the version of the rules, a
purpose and an input, and rejection sampling on these streams, by the rules of Refine.Nunatak.Statement.Bodies. A rejection
loop has no bound. Joins says that the bodies meet Runs and Draws if their streams hold the values that the loops keep
(Plenty). No proof shows this of KMAC or cSHAKE.
-/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions Classical
open Fips204.Keccak (kmacXof256 cshake256 encodeString)
open Refine.Nunatak (Flow Rule mask'Rule nonceOfFlow IsTag)
open Mldsa (read)

/-- What each call reads: the version, the purpose and the input. -/
def framed (rules : ℕ) (purpose input : Bytes) : Bytes := le 4 rules ++ encodeString purpose ++ encodeString input
/-- F, G' and the stream of a coin. -/
def prfAt (rules : ℕ) (key purpose input : Bytes) : Flow :=
  kmacXof256 key (framed rules purpose input) (ascii "nunatak-stateless/prf")
def viewAt (rules : ℕ) (purpose input : Bytes) : Flow := cshake256 (ascii "nunatak-stateless/view") (framed rules purpose input)
def coinFlow (chain : Bytes) : Flow := cshake256 (ascii "nunatak-stateless/coin") chain
/-- The streams of a nonce piece, an attempt piece, a lasting key and the mask of a tag. -/
def nonceFlow (k d mu : Bytes) (ν : ℕ) : Flow := prfAt 1 k (ascii "nonce") (d ++ mu ++ le 4 ν)
def attemptFlow (k d mu : Bytes) (ν a : ℕ) : Flow := prfAt 1 k (ascii "attempt") (d ++ mu ++ le 4 ν ++ le 4 a)
def lastingFlow (k d : Bytes) (v w : ℕ) : Flow := prfAt v k (ascii "tag-key") (d ++ le 4 w)
def maskFlow (k d mu item : Bytes) (p w : ℕ) : Flow := prfAt 1 k (ascii "tag-mask") (d ++ mu ++ str8 item ++ le 4 p ++ le 4 w)
/-- Place a holds the first draw of 32 bytes that is no node of a proof, that is, whose number is at least 2^16. -/
def PointAt (f : Flow) (a : ℕ) : Prop := ∃ m, a = 32 * m ∧ 2 ^ 16 ≤ number (read f a 32) ∧
  ∀ j < m, number (read f (32 * j) 32) < 2 ^ 16
/-- The rule of the mask m, before its shift. -/
abbrev maskRule := Rule.masked 252 255
/-- An attempt piece: m, then m', and then a byte for each dither. -/
def attemptOfFlow (f : Flow) : AttemptPiece :=
  let i := maskRule.place f 0 1280
  (fun j => .ofNat _ (maskRule.kept f 0 j), fun k => .ofNat _ (mask'Rule.kept f i k),
    fun k => .ofNat _ (f (mask'Rule.place f i 1536 + k)))
/-- The MAC and the four values, and the view and the streams, under version 1 of the rules. -/
def realOracles : Oracles where
  mac k p x i := kmacXof256 k (framed 1 p x) (ascii "nunatak-stateless/mac") i
  nonce k d mu ν := nonceOfFlow (nonceFlow k d mu ν)
  attempt k d mu ν a := attemptOfFlow (attemptFlow k d mu ν a)
  lasting k d v w := (fun p r j => Rule.modq.kept (lastingFlow k d v w) 0 (2816 * r + 256 * place p + j),
    fun p j r => Rule.modq.kept (lastingFlow k d v w) 0 (25344 + 9 * (256 * place p + j) + r))
  mask k d mu item p w r := Rule.modq.kept (maskFlow k d mu item p w) 0 r
def realStreams : Streams := ⟨fun p x i => viewAt 1 p x i, prfAt 1⟩
/-- **The premise on KMAC and cSHAKE.** -/
structure Plenty : Prop where
  nonce : ∀ k d mu ν, Rule.modq.Serves (nonceFlow k d mu ν) 0 1280
  attempt : ∀ k d mu ν a, maskRule.Serves (attemptFlow k d mu ν a) 0 1280 ∧
    mask'Rule.Serves (attemptFlow k d mu ν a) (maskRule.place (attemptFlow k d mu ν a) 0 1280) 1536
  lasting : ∀ k d v w, Rule.modq.Serves (lastingFlow k d v w) 0 50688
  mask : ∀ k d mu item p w, Rule.modq.Serves (maskFlow k d mu item p w) 0 9
  dealing : ∀ k x, Rule.modq.Serves (prfAt 1 k (ascii "dealing") x) 0 8448
  coin : ∀ h, ∃ a, PointAt (coinFlow h) a

/-! ## The claims -/

/-- The samplers of the three-party crate, as its own bodies give them, beside any calls of ML-KEM. -/
@[reducible] def samplers (kem : nunatak.Ext) : nunatak_stateless_oracle.Ext := { toExt := Nunatak.made kem }
open nunatak_stateless_oracle.oracle in
/-- **The bodies of src/oracle.rs.** -/
structure Bodies (kem : nunatak.Ext) : Prop where
  rules : RULES.val = 1
  prf : ∀ v k p x, Brief p → Brief x → prf_at v k p x ⦃ s =>
    Mldsa.Gives s (prfAt v.val (bytes k.val) (bytes p.val) (bytes x.val)) 0 ⦄
  now : ∀ k p x, nunatak_stateless_oracle.oracle.prf k p x = prf_at RULES k p x ∧ view p x = view_at RULES p x
  derive : ∀ k p x, Brief p → Brief x → derive k p x ⦃ r =>
    bytes r.val = read (prfAt 1 (bytes k.val) (bytes p.val) (bytes x.val)) 0 32 ⦄
  view : ∀ v p x, Brief p → Brief x → view_at v p x ⦃ r => bytes r.val = read (viewAt v.val (bytes p.val) (bytes x.val)) 0 64 ⦄
  mac : ∀ k p x, Brief p → Brief x → mac k p x ⦃ r =>
    bytes r.val = .ofFn (realOracles.mac (bytes k.val) (bytes p.val) (bytes x.val)) ⦄
  coin : ∀ h a, PointAt (coinFlow (bytes h.val)) a → @coin_point (samplers kem) h ⦃ r =>
    bytes r.val = read (coinFlow (bytes h.val)) a 32 ⦄
  nonce : ∀ k d m ν, Rule.modq.Serves (nonceFlow (bytes k.val) (bytes d.val) (bytes m.val) ν.val) 0 1280 →
    @nonce_piece (samplers kem) k d m ν ⦃ r =>
      Nunatak.IsNonce ⟨r.1, r.2⟩ (realOracles.nonce (bytes k.val) (bytes d.val) (bytes m.val) ν.val) ⦄
  attempt : ∀ k d m ν a, let f := attemptFlow (bytes k.val) (bytes d.val) (bytes m.val) ν.val a.val
    maskRule.Serves f 0 1280 → mask'Rule.Serves f (maskRule.place f 0 1280) 1536 →
    @attempt_piece (samplers kem) k d m ν a ⦃ r =>
      IsMasks r.1.val r.2.1.val r.2.2.val (realOracles.attempt (bytes k.val) (bytes d.val) (bytes m.val) ν.val a.val) ⦄
  lasting : ∀ k d v w, Rule.modq.Serves (lastingFlow (bytes k.val) (bytes d.val) v.val w.val) 0 50688 →
    @lasting (samplers kem) k d v w ⦃ r => let y := realOracles.lasting (bytes k.val) (bytes d.val) v.val w.val
      IsRows r.1.val y.1 ∧ IsLasting r.2.val y.2 ⦄
  mask : ∀ k d m i p w, Words64 → Brief i →
    Rule.modq.Serves (maskFlow (bytes k.val) (bytes d.val) (bytes m.val) (bytes i.val) p.val w.val) 0 9 →
    @item_mask (samplers kem) k d m i p w ⦃ r =>
      IsTag r (realOracles.mask (bytes k.val) (bytes d.val) (bytes m.val) (bytes i.val) p.val w.val) ⦄

open nunatak_stateless_oracle.oracle in
/-- The crate's own bodies as its calls into src/oracle.rs and into the three-party crate's src/hash.rs. -/
@[reducible] def made (kem : nunatak.Ext) : nunatak_stateless.Ext where
  toExt := Nunatak.made kem
  oracle_prf := prf
  oracle_view := view
  oracle_coin_point := @coin_point (samplers kem)
  oracle_view_at := view_at
  oracle_lasting := @lasting (samplers kem)
  oracle_RULES := ok RULES
  oracle_derive := derive
  oracle_mac := mac
  oracle_nonce_piece := @nonce_piece (samplers kem)
  oracle_attempt_piece := @attempt_piece (samplers kem)
  oracle_item_mask := @item_mask (samplers kem)
/-- **The bodies meet Runs and Draws**, so Evaluates and Calls hold for the crate with its own hashes. -/
def Joins : Prop := ∀ kem, Bodies kem ∧ (Words64 → Plenty → @Runs (made kem) realOracles ∧ @Draws (made kem) realStreams)

end Refine.Stateless

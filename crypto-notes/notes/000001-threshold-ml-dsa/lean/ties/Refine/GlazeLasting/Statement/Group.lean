import Refine.GlazeJoined.Statement.Calls
/-! # The group of a key, and the strings of the tossed form that glaze-joined makes -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_joined Classical
open Common (Bytes)
open Glaze (Hash cshake digest stream two text)
open Glaze.Steering (File)
open Glaze.Dealer (Matrix KeyIs)
open GlazeJoined

/-- The plain or the tossed form at 192 bits. -/
def Bare (f : form.Form) : Prop := (f.kind.val = 1 ∨ f.kind.val = 4) ∧ f.level.val = 192
/-- The group stands on a row in such a form, with its numbers, its samplers, the name of its key and a table for the file Φ. -/
structure Built [Ext] (g : keys.Group) (A : Matrix g.public.format) (Φ : File) : Prop where
  (row : IsRow g.row ∧ Bare g.row.form) (follows : Follows g.row g.follows) (key : KeyIs g.public.format g.public A ∧ KeyFits g.row g.public)
  (named : bytes g.digest.val = digest cshake "glaze/pool-group" [text g.public.pk])
  (steers : SteersAs g.steering (steerKey g.row g.public A) Φ g.row.core.signers.val)
  (samplers : glaze.nonce.Samplers.new g.follows.score = .ok g.samplers) (centre : CentreFits g.row (g.centre.map (·.val)))

/-! ## The tossed form (specs/glaze-tossed.md) -/
namespace Tossed
variable (H : Hash)
def earlyCommit (sid : Bytes) (party : ℕ) (secret : Bytes) : Bytes := digest H "glaze-tossed/early-commit" [sid, two party, secret]
def early (group sn dg secrets : Bytes) : Bytes := digest H "glaze-tossed/early" [group, sn, dg, secrets]
def callSecret (ctx seed : Bytes) : Bytes := (digest H "glaze-tossed/call-secret" [ctx, seed]).take 32
/-- 48 bytes on a context, as a string, and further bytes. -/
def on (l : String) (ctx x : Bytes) : Bytes := short H 48 l (Fips204.Keccak.encodeString ctx ++ x)
def half (ctx block leaves : Bytes) : Bytes := on H "glaze-tossed/half" ctx (block ++ leaves)
def node (ctx half secret : Bytes) : Bytes := on H "glaze-tossed/node" ctx (half ++ on H "glaze-tossed/call-commit" ctx secret)

/-- The translation of glaze-joined leaves these five calls outside. The law says that they are these hashes on strings of under 2^32 bytes.
Digests of 48 bytes lie in arrays of 64, with zeros after them. -/
class Laws [Ext] : Prop where
  earlyCommit : ∀ sid i (x : Slice U8), x.length < 2 ^ 32 → tossed.early_commit sid i x ⦃ r => bytes r.val = earlyCommit cshake (bytes sid.val) i.val (bytes x.val) ⦄
  early : ∀ g (n : Slice U8) d (x : Slice U8), n.length < 2 ^ 32 → x.length < 2 ^ 32 →
    tossed.early g n d x ⦃ r => bytes r.val = early cshake (bytes g.val) (bytes n.val) (bytes d.val) (bytes x.val) ⦄
  callSecret : ∀ (c : Slice U8) s, c.length < 2 ^ 32 → tossed.call_secret c s ⦃ r => bytes r.val.val = callSecret cshake (bytes c.val) (bytes s.val) ⦄
  half : ∀ (c : Slice U8) b l, c.length < 2 ^ 32 →
    tossed.half c b l ⦃ r => bytes r.val = half cshake (bytes c.val) ((bytes b.val).take 48) ((bytes l.val).take 48) ++ zeros 16 ⦄
  node : ∀ c h s : Slice U8, c.length < 2 ^ 32 → h.length < 2 ^ 32 → s.length < 2 ^ 32 →
    tossed.node c h s ⦃ r => bytes r.val = node cshake (bytes c.val) (bytes h.val) (bytes s.val) ++ zeros 16 ⦄
end Tossed

end Refine.GlazeLasting

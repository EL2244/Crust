import NilasRoot.Statement.X509
/-! # A root that also signs X.509 strings for other kinds of keys

For Flurry and for range keys the subject names an organizational unit first. In `X509.join` such a string is neither formed nor
free, so a root signature on it counts as a win. Here such strings are free, for a verifier that expects Nilas's keys and
refuses them. `Units` reads the first value of the subject, and neither its identifier nor the extensions. So the freed class is
wider than these strings, and the verifier must refuse all of it at each place of a path: each subject whose first value is
no name of 64 bytes. A stock validator does not, so it must be told to, or must trust all kinds alike. `Beside` has no counts, so
only `AtRows` goes on from it. No claim bounds forgeries under the X.509 strings of the other kinds. -/
namespace NilasRoot.X509
open Common
open Nilas (Params Terms)

def text (s : String) : Bytes := s.toList.map fun ch => .ofNat 256 ch.toNat
/-- The string for another kind of key. -/
def stringIn (unit : Bytes) (root : Anchor) (serial list pk : Bytes) (τ : Terms) : Option Bytes :=
  (string root serial list pk τ).map fun _ => toBeSigned root serial (time τ.notBefore ++ time τ.notAfter)
    (tlv 0x30 (tlv 0x31 (tlv 0x30 ([0x06, 0x03, 0x55, 0x04, 11] ++ tlv 0x13 unit)) ++
      tlv 0x31 (tlv 0x30 ([0x06, 0x03, 0x55, 0x04, 46] ++ tlv 0x13 (hex list))))) (algorithm 18 ++ bits pk)
    (extension 19 true [0x30, 0] ++ extension 15 true [0x03, 2, 7, 0x80] ++
      extension 37 false (tlv 0x30 (if τ.free = [] then purpose 36 else purpose 1 ++ purpose 2)) ++
      extension 35 false (tlv 0x30 (tlv 0x80 (root.digest.take 20))) ++
      if τ.free = [] then [] else extension 17 false (tlv 0x30 (tlv 0x82 τ.free)))
/-- The first value of the subject reads as one of the two units does. -/
def Units (m : Bytes) : Prop := ∃ M v, m = formatted [] M ∧ read M = some v ∧ ∃ u ∈ [text "flurry", text "range-keys"], v.h = unhex u
open Classical in
/-- The join of `X509`, with these strings free and unread. -/
noncomputable abbrev beside (P : Params) (I : SigScheme Bytes fun _ => Out) (n : ℕ) (Z₀ : Oracles) (root : Root (sharedH.sum Z₀))
    (holds : root.I × (nilasLeaf P I n).I → root.Q → Vouched I → Prop) (anchors : root.Q → Anchor → Prop)
    (serial : Bytes → Bytes) : Join := { join P I n Z₀ root holds anchors serial with
  read := fun m => if Units m then none else (join P I n Z₀ root holds anchors serial).read m
  free := fun m => Free m ∨ Units m }
/-- The strings of both kinds are free, the format meets the conditions, so that `AtRows` applies, and the bound holds. -/
def Beside : Prop :=
  (∀ u ∈ [text "flurry", text "range-keys"], ∀ root serial list pk τ, list.length ≤ 64 →
    ∀ M ∈ stringIn u root serial list pk τ, Units (formatted [] M)) ∧
  ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) n Z₀ root holds anchors serial, (∀ pk m s, NoDraw (I.verify pk m s)) →
    let Y := beside P I n Z₀ root holds anchors serial
    Y.Ok ∧ ∀ A, Y.broken A ≤ Y.rootTerm A + Nilas.chance P I n (asNilas P I ((toLeaf Y Prod.fst fun o _ => o.2).run A))
end NilasRoot.X509

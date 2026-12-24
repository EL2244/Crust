import Rime.Witness.IdentityStatement
/-! # Rime: what the toy scheme leaky shows

In the toy scheme leaky the signing key is the public key. Its signature is that key at rnd = 0, and at other values a
blank that does not verify. Among forgers that do not read the public key, one wins the game with named rnd and none
wins EUF-CMA of the hedged signer with few requests. In each game a forger that reads it wins. Among all forgers whose forgeries have
contexts under 256 bytes, no scheme falls with named rnd and stands when hedged, since the model counts no work. -/
open Rime.Identity
noncomputable section
namespace Rime.Witness.Identity
open Classical Shared.Games Shared.GamesRime Common
/-- With named rnd, one forger that does not read the public key wins surely with one request. Against the hedged
signer, each such forger with at most q requests wins with a chance of at most (q + 1)/2^256. -/
def Blind : Prop :=
  ((∀ vk vk', namer vk = namer vk') ∧ (∀ vk, Law.Calls (fun _ => true) (namer vk) 1) ∧ euf leaky namer = 1) ∧
  ∀ (B : (scheme leaky).Forger (Bytes × leaky.Sig)) (q : ℕ), (∀ vk vk', B vk = B vk') →
    (∀ vk, Law.Calls (fun _ => true) (B vk) q) → hedged leaky B ≤ (q + 1) / 2 ^ 256
/-- It returns the public key as the signature. -/
def reader : (scheme leaky).Forger (Bytes × leaky.Sig) := fun vk => pure (format [] [1], some vk)
/-- The same forgery, in the game with named rnd. -/
def namedReader : Forger leaky := fun vk => pure (some (([], [1]), some vk))
/-- In each game a forger that reads the public key wins surely, with no request. -/
def Read : Prop := ((∀ vk, Law.Calls (fun _ => true) (reader vk) 0) ∧ hedged leaky reader = 1) ∧
  (∀ vk, Law.Calls (fun _ => true) (namedReader vk) 0) ∧ euf leaky namedReader = 1
/-- For each scheme with at least one signature value and each forger with named rnd whose forgeries have contexts under 256 bytes, some forger with no
request does as well against the hedged signer. It picks a triple that verifies, at no counted cost. -/
def Free : Prop := ∀ (L : Scheme) (A : Forger L), L.Sig → (∀ vk, Leaves (∀ y ∈ ·, y.1.1.length < 256) (A vk)) →
  ∃ B : (scheme L).Forger (Bytes × L.Sig), (∀ vk, Law.Calls (fun _ => true) (B vk) 0) ∧ euf L A ≤ hedged L B
def BlindOnly : Prop := Blind ∧ Read ∧ Free
end Rime.Witness.Identity

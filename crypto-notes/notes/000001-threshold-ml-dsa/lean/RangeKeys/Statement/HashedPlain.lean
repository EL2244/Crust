import RangeKeys.Statement.HashedLazy
import RangeKeys.Statement.Sampler
/-! # Names that are digests, at plain encodings

`RangeKeys.Statement.Hashed` leaves free the numbering of names, the cut of a digest, the code of records, the string of a vouch and
the sampler, and its reductions compute them in both directions. This file names each of them. A name is its digest, read as a
number in base 256. The cut splits that number at its `N` lowest bits. The code and the string put bytes side by side. Each has an
inverse by a formula or by one pass over the bytes, and each test of the form "this string is no vouch" is a parse. The sampler is
the specification's, whose draw back reads small tables (`RangeKeys.Statement.DrawBack`). The four bounds with numbers then hold with
no premise on names, strings or the sampler, at the forger that reads its two random functions on demand
(`RangeKeys.Statement.HashedLazy`). All other limits of `RangeKeys.Statement.Hashed` stay. -/
noncomputable section
namespace RangeKeys.Hashed.Plain
open Common ShortLived RangeKeys.Lists Classical Finset Function
open scoped BigOperators

/-- One name for each digest. The game with digests reads neither the set `C` nor the string of the first game. The forgers take the
first `f` places for `C`. -/
abbrev setting (G : Setting) : Setting := { G with U := 256 ^ 64, C := {i | i.val < G.f}, str := fun pk _ => pk.encode }
/-- The first `f` places, in their order. -/
def first (G : Setting) : Fin (setting G).f ↪ Party (setting G) :=
  Fin.castLEEmb ((Nat.div_le_self _ 3).trans (Nat.sub_le _ 1))
variable {G : Setting}

/-! ## The encodings -/
/-- A digest as a number: its bytes are the digits in base 256, lowest first. -/
def number (d : Dig) : ℕ := ∑ i, (d i).val * 256 ^ i.val
/-- The numbering of names, by this number. -/
def index : Dig ≃ Fin (256 ^ 64) := finFunctionFinEquiv
/-- The cut of a digest into the quotient of its number by `2^N` and the `N` lowest bits. -/
def cut (G : Setting) (h : G.N ≤ 512) : Cut G := ⟨2 ^ (512 - G.N), index.trans <|
  (finCongr (by rw [← pow_add, Nat.sub_add_cancel h]; exact (pow_mul 2 8 64).symm)).trans <|
    finProdFinEquiv.symm.trans (.prodCongr (.refl _) finFunctionFinEquiv.symm)⟩
/-- A record of the steps: an optional place for each place, and two strings. -/
abbrev Record (G : Setting) := (Party G → Option (Fin G.N)) × Bytes × Bytes
/-- One byte for each place, then each byte of the first string after a 1, then a 0 and the second string. -/
def code (L : Record G) : Bytes :=
  List.ofFn (fun i => (L.1 i).elim 0 fun j => .ofNat 256 (j + 1)) ++ L.2.1.flatMap ([1, ·]) ++ 0 :: L.2.2
/-- Reads the two strings back in one pass. -/
def strings : Bytes → Bytes × Bytes
  | x :: b :: l => if x = 1 then (b :: (strings l).1, (strings l).2) else ([], b :: l)
  | _ => ([], [])
/-- Reads a record back. -/
def decode (G : Setting) (m : Bytes) : Record G :=
  (fun i => let b := (m.getD i 0).val; if h : 0 < b ∧ b - 1 < G.N then some ⟨b - 1, h.2⟩ else none, strings (m.drop G.N))
/-- The string of a vouch: a fixed prefix, the digest of the list, the key and the terms. In the specification the prefix is
the one that FIPS 204 puts before a message under the context of vouches. -/
def vouch (pre : Bytes) (d : Dig) (pk : PK) (terms : Bytes) : Bytes := pre ++ List.ofFn d ++ pk.encode ++ terms
/-- A pool of `n` identities, a cap on opened sessions, and these encodings. -/
def book (G : Setting) (n most : ℕ) (pre : Bytes) : Book (setting G) := ⟨n, most, index, vouch pre, code⟩

/-! ## The claims -/
/-- **Both directions are cheap.** The numbering and the cut are divisions and remainders by powers of 2, and the code has
linear length and a decoder. -/
def Formulas : Prop :=
  (∀ d, (index d).val = number d) ∧ (∀ κ i, (index.symm κ i).val = κ.val / 256 ^ i.val % 256) ∧
  (∀ (G : Setting) h, let c := cut G h; c.M = 2 ^ (512 - G.N) ∧
    (∀ d, (c.parts d).1.val = number d / 2 ^ G.N ∧ ∀ i, ((c.parts d).2 i).val = number d / 2 ^ i.val % 2) ∧
    ∀ r b, number (c.parts.symm (r, b)) = r.val * 2 ^ G.N + ∑ i, (b i).val * 2 ^ i.val) ∧
  ∀ (G : Setting) (L : Record G), (code L).length = G.N + 2 * L.2.1.length + 1 + L.2.2.length ∧
    (G.N ≤ 255 → decode G (code L) = L)
/-- **The tests on strings are parses.** A string is a vouch exactly if it starts with the prefix and has room for a digest and a key
of 1,952 bytes, and its parts are then read by position. The same holds for the test that the forger for lists makes on the strings of
its own pool, which are a key and the code of a sound record. -/
def Parses : Prop := ∀ (G : Setting) (n most : ℕ) (pre m : Bytes), let B := book G n most pre
  (Free B m ↔ ¬ (pre <+: m ∧ pre.length + 64 + 1952 ≤ m.length)) ∧
  (∀ d pk terms, m = B.str d pk terms → let rest := m.drop pre.length
    List.ofFn d = rest.take 64 ∧ pk.encode = (rest.drop 64).take 1952 ∧ terms = rest.drop (64 + 1952)) ∧
  (G.N ≤ 255 → ∀ D, let L : Listing (pool B D) := decode (setting G) (m.drop 1952)
    (∀ (L' : Listing (pool B D)) pk, L'.Sound → m ≠ (pool B D).str L' pk) ↔
      ¬ (1952 ≤ m.length ∧ code (G := setting G) L = m.drop 1952 ∧ L.Sound))
/-- What is left of the premises: the size of a committee, and identity keys whose programs call `H` at most `w` times. -/
structure Sized (G : Setting) (w : ℕ) : Prop where
  size : 1 ≤ G.N ∧ G.N ≤ 128
  calls : G.Γ.keygen.Calls (fun _ => true) w ∧ (∀ k m, (G.Γ.sign k m).Calls (fun _ => true) w) ∧
    ∀ k m σ, (G.Γ.verify k m σ).Calls (fun _ => true) w
/-- The cut at such a size. -/
abbrev Sized.cut {w : ℕ} (h : Sized G w) : Cut (setting G) := Plain.cut (setting G) (h.size.2.trans (by norm_num))
/-- **The premises hold at these encodings** and at the specification's sampler. ML-DSA-65 with up to 1,000 passes of its
signer meets the premise on identity keys. The calls that the reductions add stay under `2^97` for `2^20` such identities, `2^13` lots
a dealer, `2^64` moves and `2^10` signatures. -/
def Met : Prop := (∀ (G : Setting) w, Sized G w → (∀ n most pre, (book G n most pre).Fit (first G) w) ∧
    ∀ row, G.OnRow row → (setting G).OnRow row ∧ ∀ repeats, (Sampler.dealing (setting G) row repeats).Fit) ∧
  (∀ G : Setting, 1 ≤ G.N → G.N ≤ 128 → G.Γ = World.rom.mldsa false Stock.key 1000 55 → Sized G 2002) ∧
  ∀ (G : Setting) size most pre n m, G.N ≤ 128 → G.Λ ≤ 2 ^ 13 → size ≤ 2 ^ 20 → n ≤ 2 ^ 64 → m ≤ 2 ^ 10 →
    (book G size most pre).more 2002 n m ≤ 2 ^ 97
section Terms
variable {w : ℕ} {B : Book (setting G)} {X : Full.Dealing (setting G)} (s : Sized G w) (𝒜 : Adversary B X)
/-- The forger in the first game, which reads the two functions on demand. -/
abbrev Sized.start := Lazy.start s.cut (first G) 𝒜
/-- MSIS, if two signatures may be output. -/
def Sized.msis (m : ℕ) : ℝ := if m ≤ 1 then 0 else World.rom.msis65 (toMsis (s.start 𝒜))
/-- ML-DSA-65's own MLWE and SelfTargetMSIS (two calls of `H`) for each opened session. -/
def Sized.each (W : Widths) : ℝ := stockFew (G := bare (bare (setting G))) (first G) (s.start 𝒜) B.most W
/-- MLWE-G for each opened session, and SelfTargetMSIS-65 once. -/
def Sized.once (W : Widths) : ℝ := Tight.oneTarget (G := bare (bare (setting G))) (first G) (s.start 𝒜) B.most W
end Terms
/-- **The two bounds for classical adversaries**, with the sizes of `Hashed.AtRows` and `Hashed.TightAtRows`. -/
def AtRows : Prop := ∀ (G : Setting) w (s : Sized G w) row, G.OnRow row → ∀ (size most repeats : ℕ) (pre : Bytes), most ≤ 2 ^ 40 →
  let B := book G size most pre; let X := Sampler.dealing (setting G) row repeats
  ∀ (𝒜 : Adversary B X) (k n m t : ℕ), Asks 𝒜 n m → (∀ i, Law.Calls Move.isHash (𝒜 i) k) → 2 * k + B.more w n m ≤ t → t ≤ 2 ^ 130 →
  chance 𝒜 ≤ forged 𝒜 + s.msis 𝒜 m + 1.004 * s.each 𝒜 row.widths + (1 / 2 ^ 249 + t ^ 2 * 2 ^ G.N / 2 ^ 511) ∧
  chance 𝒜 ≤ forged 𝒜 + s.msis 𝒜 m + (1 + 1 / 2 ^ 23) * s.once 𝒜 row.widths + (1 / 2 ^ 149 + t ^ 2 * 2 ^ G.N / 2 ^ 511)
/-- **The two bounds for quantum adversaries**, at the classical shadow, with the sizes of `Hashed.AtRowsQuantum` and
`Hashed.TightAtRowsQuantum`. `RangeKeys.Statement.Number` reads them as numbers beside the search among challenges. -/
def AtRowsQuantum : Prop := ∀ (G : Setting) w (s : Sized G w) row, G.OnRow row → ∀ (size most repeats : ℕ) (pre : Bytes),
  most ≤ 2 ^ 40 → let B := book G size most pre; let X := Sampler.dealing (setting G) row repeats
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Move B X) Move.Reply (Forgery B)) (k d h n m t : ℕ),
  𝒜.Caps Move.isHash 1 k d h → Asks 𝒜.shadow n m → d ≤ k → t ≤ 2 ^ 256 → let ℬ : Adversary B X := 𝒜.shadow
  (k + h + B.more w n m ≤ t → chance ℬ ≤ forged ℬ + 1.001 * s.msis ℬ m + 1.007 * s.each ℬ row.widths +
    (t ^ 3 / 2 ^ 503 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 269 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508)) ∧
  (k + h + B.more w n m + 30000 * (most + 1) ≤ t → chance ℬ ≤ forged ℬ + 1.001 * s.msis ℬ m + 1.003 * s.once ℬ row.widths +
    (t ^ 3 / 2 ^ 502 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 149 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508))
end RangeKeys.Hashed.Plain

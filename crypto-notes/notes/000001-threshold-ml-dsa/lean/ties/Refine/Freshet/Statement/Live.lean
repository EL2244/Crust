import Refine.Freshet.Statement.Game
import Refine.RangeKeys.Statement.Bodies
import Refine.Nilas.Statement.Stock
import Rust.FreshetScore.Funs
/-!
# The premises can be met

The lock's field exists, outside calls that meet Runs exist, and the crate's own hashes are such calls. FIPS 204 meets the laws
of the game on identity keys. An honest view reaches a finalization. An honest coordinator leads three parties through the host of the game to both votes, and the game
is won if identity keys bind nothing.
-/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Result Common Rust freshet Spec Classical
open Refine.RangeKeys (A32 A64 Wide candidate)
open Refine.RangeKeys.Spec (cut zeros lagrange points Expands)

/-- **The field.** -/
def FieldExists : Prop := Nonempty Lock ∧ ∀ [Lock], Fintype.card F = q ^ 9
/-- **Calls exist** for all oracles whose answers have their lengths. -/
def CallsExist : Prop := ∀ O : Oracles, Refine.RangeKeys.Code.Lengths O.toRange → (∀ w t, O.score w t < 2 ^ 32) → ∃ X, Runs X O

/-- ML-KEM-1024, as any four calls. -/
structure Outer where
  (key : A64 → Result (alloc.vec.Vec U8)) (valid : Slice U8 → Result Bool)
  (encaps : Slice U8 → A32 → Result (Option (alloc.vec.Vec U8 × A32))) (decaps : A64 → Slice U8 → Result A32)
abbrev Outer.kem (K : Outer) : Refine.RangeKeys.Kem := ⟨K.key, K.valid, K.encaps, fun s c => K.decaps s c.to_slice⟩
def Outer.Returns (K : Outer) : Prop := K.kem.Returns ∧ ∀ s c, K.decaps s c ⦃ _ => True ⦄
/-- The score of a row: the squares of how far each place lies within 5,900 of the edge of its cell, in units of 8. -/
def rowScore (w t : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range 256, let x := (w[j]! + t[j]!) % 2 ^ 16; ((min x (2 ^ 16 - x) - 26868) / 8) ^ 2
/-- The bodies of the hashes, of ML-DSA and of the score as the crate's outside calls. The hashes Q of the quorum lock's crate are not called. -/
@[reducible] def made (K : Outer) (Q : quorum_lock.Ext) : Ext where
  toQuorumLock := Q
  toRangeKeys := Refine.RangeKeys.made K.kem
  ext_public_key := K.key
  ext_seal := K.encaps
  ext_unseal := K.decaps
  ext_key_fits := K.valid
  steer_row_score := freshet_score.steer.row_score
/-- **The bodies meet Runs** on the functions of the standards, with loops cut at the bounds of the code, if cSHAKE256 never runs out of values below q. -/
def Joins : Prop := (∀ l x head, {j | candidate (Fips204.Keccak.cshake256 l x) head j < q}.Infinite) → ∀ (K : Outer) Q, K.Returns →
  ∃ O : Oracles, Refine.Nilas.IsReal O.toRange.toOracles ∧ O.score = rowScore ∧ Runs (made K Q) O

namespace Code
open Refine.Nilas.Code (Layout Stream SetAt Coins)
open _root_.Freshet
/-- Identity keys from programs that take their coins as arguments, with the programs P' for keys on the seed of the matrix.
Nothing verifies under a key that fails the test on listed keys. -/
def Keys.drawing (P : Refine.Nilas.Code.Keys) (P' : Rho × Mat → Refine.Nilas.Code.Keys) : Keys where
  SK := Bytes
  keygen := do (·.getD ([], [])) <$> P.keygen (← sample (unif Coins))
  sign sk m := do P.sign sk m (← sample (unif Coins))
  verify pk m σ := (Refine.Mldsa.Filled Fips204.ml65 pk ∧ ·) <$> P.verify pk m σ
  shared a pk m σ := (Refine.Mldsa.Filled Fips204.ml65 pk ∧ ·) <$> (P' a).verify pk m σ
/-- **FIPS 204 meets the laws of the game.** Its H is laid out on the table as for Nilas's game, and its G is any function, set
at the seed of the session so that ExpandA gives the game's matrix. There are programs that compute ML-DSA-65 in at most 36,008
calls, and outside calls whose H, ExpandA, KeyGen, Sign and Verify are the standard's. -/
def StockLive : Prop := ∀ [Lock] (Λ : Layout) (G : Stream), ∃ (G' : Rho × Mat → Stream) (P : Refine.Nilas.Code.Keys)
  (P' : Rho × Mat → Refine.Nilas.Code.Keys), P.Standard G Λ Fips204.ml65 ∧
    (∀ a, SetAt G (G' a) a ∧ (P' a).Standard (G' a) Λ Fips204.ml65) ∧ (Keys.drawing P P').Calls 36008 ∧
    ∀ Y : Setting, Y.K = .drawing P P' → Y.s.Ok → ∃ C : Calls Y, ∀ g a,
      Refine.Nilas.IsStandard (Fips204.xofOf (Λ.long fun x => g (.h x)) (G' a)) (C.O g a).toRange.toOracles

/-- A forger of these keys as a forger of the standard: a call at the point of block j of x reads block j of one call at x. -/
def toStandard (Λ : Layout) (B : Bytes → Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option Bytes) (Bytes × Bytes)) :
    Refine.Nilas.Code.Forger := fun pk => (B pk).via fun
  | .inl y => (fun (o : Fips204.Long) i => o (finProdFinEquiv ((Λ.e.symm y).2, i))) <$> call (R := Fips204.RealReplies) (.inl (Λ.e.symm y).1)
  | .inr m => call (R := Fips204.RealReplies) (.inr m)
/-- **The term of an identity key is then at most a forgery against FIPS 204**, in the standard's own game with H as a random function. -/
def StockForgers : Prop := ∀ (Λ : Layout) (G : Stream) P P' (B : (Keys.drawing P P').scheme.Forger (Bytes × Bytes)),
  P.Standard G Λ Fips204.ml65 → (Keys.drawing P P').scheme.euf World.rom.env B ≤ Refine.Nilas.Code.againstStandard G Fips204.ml65 (toStandard Λ B)
/-- **The judge takes true signatures.** Under the standard's calls, with all loops cut at the bounds of the crate mldsa, a response that FIPS 204's assembly turns into a signature on the
commitment hash of salt and message passes under the key of its view. -/
def JudgeTakes : Prop := ∀ (X : Fips204.Xof) (O : Oracles) (c : Carded) (M salt σ : Bytes) (p : ℕ) z w1,
  Refine.Nilas.IsStandard X O.toRange.toOracles → c.terms.viewOf M >>= c.terms.place = .ok p → salt.length = 48 →
  let pk := c.terms.keyFor p; let mu := X.h (X.h pk 64 ++ Nilas.formatted [] (salt ++ M)) 64
  pk.length = 1952 → Fips204.assemble Fips204.ml65 X Refine.Mldsa.used pk (X.h (mu ++ Fips204.w1Encode Fips204.ml65 w1) 48) z w1 = some σ →
  c.Takes (fun pk M σ => O.verify 0 pk (Nilas.formatted [] M) σ = true) M (salt ++ σ)

/-- Identity keys that bind nothing. A public key is uniform, and each string of 3,309 bytes verifies. Under a key on the seed of the
matrix, nothing verifies. -/
def lax : Keys := ⟨Unit, (fun k : Fin 1952 → Fin 256 => (.ofFn k, ())) <$> sample (unif _), fun _ _ => pure (some (zeros 3309)),
  fun _ _ σ => pure (σ.length = 3309), fun _ _ _ _ => pure False⟩
variable [Lock]
/-- **An honest view reaches a finalization.** Let key, nonce and lock of a view be dealt, and let T parties vote from their holdings. Their
notarize votes open a head on whose bodies they sign. Their finalize votes then give the response X^g y + c X^r s of the model, and the call
returns the salt and the signature on it, if the hints fit and FIPS 204's verifier takes it on the standard's hashes, with loops cut at the bounds of the crate mldsa. -/
def HonestView : Prop := ∀ (Y : Setting) (O : Oracles) a (m : Views.State Y.St) (x M coins : Bytes) (T : Table) (who : List (Party Y)) p k n w y,
  Y.Ok → readTable O Y.s x = .ok T → T.terms = Y.terms (keyBytes Y a fun κ => (m.keys κ).map (·.t)) → T.placeOf M = .ok p →
  (∃ ψ : Fin 4 → _, m.locks p = some fun j => Views.poly2 (St := Y.St) (ψ j)) → m.keys (p / Y.S.cap) = some k →
  Views.entAt (St := Y.St) (Y.entries x (p / Y.S.cap)) p = some (n, w) → m.nonces (p / Y.S.cap) n = some y →
  who.Nodup → who.length = Y.s.t → let order := who.map (·.val + 1)
  ∃ (h h' h'' : Party Y → Holding) (u v : Party Y → Bytes) (r : Rows) (head : Bytes) (c : Claim) (z : Shares) (ch : Challenge),
    (∀ i, load T (dealt m i ⟨0, 0, 0⟩ T) = .ok (h i) ∧ (h i).notarize O T M = .ok (u i, h' i) ∧
      (h' i).finalize O T M c.accept = .ok (v i, h'' i)) ∧
    who.foldlM (fun r i => r.add Y.s (i + 1) (u i)) (Rows.new O Y.s T.tab M) = .ok r ∧ ((r.open O Y.s order).1.map (·.1)) = some head ∧
    readClaim O Y.s M head = .ok c ∧ (∀ i ∈ who, c.body O (i + 1) = statement T.tab ((u i).take 32) M) ∧
    who.foldlM (fun z i => z.add Y.s (i + 1) (v i)) (Shares.new O Y.s T.tab M) = .ok z ∧ c.accept.challenge O T = .ok ch ∧
    ∀ σ ∈ signed (T.terms.keyFor p) ch (modq (rot y.g y.y.1 + scale ch.c (rot k.r k.s.1)) + shiftOf ch.entry.shift),
      (z.assemble O T c.accept coins order).1 = some (c.salt ++ σ, [])
/-- Four parties, the last corrupt, and one view. -/
def small (S : ShortLived.Signer) (K : Keys) : Setting := ⟨⟨4⟩, {3}, S, [1], 0, 1, 0, 0, K⟩
def move {Y : Setting} (x : Move Y) : Prog (Move Y) Move.Reply x.Reply := call x
/-- Bytes as a slice, if they fit. -/
def slice (b : Bytes) : Slice U8 := if h : b.length ≤ Usize.max then .from (unbytes b) (by simpa using h) else .from [] (by simp)
def got : Said → Bytes × Bytes | some (.ok (b, σ)) => (b, σ.getD []) | _ => ([], [])
/-- An honest coordinator. It has key, nonces and lock dealt, enrols the keys, gives the three honest parties one table, gathers their
notarize votes into a notarization, and asks for their finalize votes. It returns the ten replies. -/
def honest (S : ShortLived.Signer) (K : Keys) (a : Rho × Mat) (keys : Bytes) : Prog (Move (small S K)) Move.Reply (List Said) := do
  let Y := small S K; let M : Bytes := zeros 8 ++ [1, 1]
  let t ← move (.key 0 0 0); let _ ← move (.nonces 0 0); let _ ← move (.deal 0 0)
  let e ← move (.enrol (slice keys))
  let x := zeros 64 ++ (Y.terms (keyBytes Y a fun _ => t.map (·.1))).bytes ++ [1, 2, 3] ++ zeros 774
  let three (f : Party Y → Prog (Move Y) Move.Reply Said) := [0, 1, 2].mapM fun i : Fin 4 => f i
  let held ← three fun i => move (.hold i (slice x) ⟨0, 0, 0⟩)
  let first ← three fun i => move (.notarize i (slice M))
  let tab ← move (.point (.g (.table x (Y.entries x))))
  let rows := first.map fun v => (readElems (got v).1 48 2).toOption.getD []
  let φ := [0, 1].map fun e => carry (rows.map (·[e]!)) (lagrange (points [1, 2, 3]) 0)
  let b := .ofFn tab ++ encs φ ++ listHead Y.s [1, 2, 3] ++ first.flatMap fun v => (got v).2
  let second ← three fun i => move (.finalize i (slice M) (slice b))
  pure (e :: held ++ first ++ second)
/-- **A run through the host.** Calls that meet the laws exist. For all of them, all tables and draws, each matrix seed on which
ExpandA ends within the bound of the crate mldsa, and four distinct keys on other seeds, each of the ten moves gets a reply, no call fails, and the three honest
parties have sent both votes. -/
def HostRuns : Prop := ∀ S : ShortLived.Signer, let Y := small S lax
  Wide → 1 ≤ S.cap → S.cap ≤ 1024 → Y.Ok ∧ Nonempty (Calls Y) ∧ ∀ (C : Calls Y) g (a : Rho × Mat) x (key : Fin 4 → Bytes), SettingIs x Y.s →
    Expands (.ofFn a.1 ++ zeros 1920) → Function.Injective key → (∀ i, (key i).length = 1952 ∧ fix 32 (key i) ≠ a.1) →
    ∀ r ∈ (Common.fixed g ((honest S lax a (List.ofFn key).flatten).serve (@host _ Y (C.X (C.O g a)) x a fun i => (key i, ()))
      ⟨.empty, none, fun _ => none, [], [], False, false⟩)).support,
      r.1.length = 10 ∧ (∀ y ∈ r.1, ∃ v, y = some (.ok v)) ∧ r.2.broke = false ∧ r.2.votes.length = 6
/-- **A known key wins by a finalization.** Let the honest lot of the key be zero, and let identity keys bind nothing, but for keys on the seed of the
matrix, under which the model's verifier judges. Calls that meet the laws exist. One forger has a party vouch and asks for no vote. For all tables
and draws, under the premises of HostRuns, its card names the table and the terms of this party, and its finalization passes under the key of the game. -/
def KnownKeyWins : Prop := ∀ S : ShortLived.Signer, S.share = .pure 0 → Wide → 1 ≤ S.cap → S.cap ≤ 1024 → ∃ shared,
  let Y := small S { lax with shared }
  Nonempty (Calls Y) ∧ ∃ A : Adversary Y, Counted A 3 1 1 ∧ ∀ (C : Calls Y) g (a : Rho × Mat) x (key : Fin 4 → Bytes), SettingIs x Y.s →
    Expands (.ofFn a.1 ++ zeros 1920) → Function.Injective key → (∀ i, (key i).length = 1952 ∧ fix 32 (key i) ≠ a.1) →
    ∀ r ∈ (Common.fixed g ((A (a, key)).serve (@host _ Y (C.X (C.O g a)) x a fun i => (key i, ()))
      ⟨.empty, none, fun _ => none, [], [], False, false⟩)).support,
      r.2.votes = [] ∧ r.2.broke = false ∧ ∃ m ∈ r.2.members, ∃ c, ∃ y ∈ r.2.held (0 : Fin 4),
        @card.Carded.check (C.X (C.O g a)) x m r.1.count r.1.card = ok (.Ok c) ∧ c.tab = y.1.tab ∧ termsOf c.terms = termsOf y.1.terms ∧
        (cardedOf c).Takes (fun pk M σ => (C.O g a).verify 0 pk (Nilas.formatted [] M) σ = true) (bytes r.1.M.val) (bytes r.1.fin.val)
/-- **The vouches are needed.** Under identity keys that bind nothing, one output meets the condition of a win once members are enrolled,
with no vote and no failed call, if no key lies on the seed of the matrix. A forger that calls no oracle and asks no party wins
almost surely. So the term for the identity keys cannot be left out. -/
def VouchesAreNeeded : Prop := ∀ (S : ShortLived.Signer) (final : Bool), let Y := small S lax
  Wide → (∃ A : Adversary Y, Counted A 0 0 0 ∧ ∀ C : Calls Y, 1 ≤ chance C final A + 21 / 2 ^ 256) ∧
  ∃ o : Output, ∀ (C : Calls Y) g (a : Rho × Mat) x (m : members.Members) (s : State Y), SettingIs x Y.s →
    m.keys.val.length = 4 * 1952 → (∀ i < 4, fix 32 (keyAt (bytes m.keys.val) i) ≠ a.1) →
    (∀ c ∈ (readCard Y.s (bytes o.card.val)).toOption, fix 32 c.1.terms.keys ≠ a.1) → s.members = some m →
    @wins _ Y (C.X (C.O g a)) (C.O g a) x final o { s with votes := [], fooled := False, broke := false }
end Code

end Refine.Freshet

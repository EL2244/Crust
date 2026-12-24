import Refine.Pingo.Statement.LateSteps
/-! # The tests that guard each reply in the bound forms

The model has no bound form, so no game stands behind these texts. These claims name the tests (C6), (C7), (C8), (C11), (C13) and (B2) of specs/pingo.md, and the
gates, covers, passes and seals of its section 13, as facts on each reply of the texts of Statement.Bound and LateSteps, from any state of a block. They run one way: no clause
says that a step replies when its tests pass, and no claim says what the tests give against an adversary. -/
noncomputable section
namespace Refine.Pingo.Bound
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
variable {Γ : Family} (K : Signer Γ) (O : Outside) (x : Pool) (tr : Bytes) (m : List Roots) (b : ℕ)

/-- The parser p reads the value v from the head of s. -/
def Reads {β : Type} (p : P β) (s : Bytes) (v : β) : Prop := ∃ t, (p s).run = some (.ok (v, t))
/-- The gates and the passes from this signer toward the other active signers. -/
def gates (ct : Bytes) : Bytes := (actives K b).flatMap fun p => K.gate p ct K.j p
def passes (ct : Bytes) (k : ℕ) : Bytes := (actives K b).flatMap fun p => pass K p ct k K.j p

/-- (C8): the request s names an attempt with a pick, the own score stands at the own slot, and the sum lies in the window. -/
def Called (picks : List (Option (Pick × ℤ))) (sent : List ℕ) (s : Bytes) : Prop := let k := number (s.take 2)
  k < K.size ∧ picks[k]!.isSome ∧ ∃ o, Reads (many Γ.row.active score') (s.drop 2) o ∧ K.Window x b k o ∧ ∃ a ∈ K.slot b, o[a.val]! = sent[k]!
/-- The proof of form 2: the reply of the plain step on the same state and request, if it replies. -/
def made (l : List Dig) (a : List Attempt) (ct : Bytes) (picks : List (Option (Pick × ℤ))) (sent : List ℕ) (s : Bytes) : Option Bytes :=
  match (K.prove O x tr b (.scored l a ct picks sent) s).run with
  | some (.ok z) => some z.1.1
  | _ => none
/-- The proof of form 3 on the attempt that s names: salt, path, masked entries and folding, if Entries gives values and the masked ones fit. -/
def lateMade (l : List Dig) (a : List Attempt) (ct : Bytes) (picks : List (Option (Pick × ℤ))) (sent : List ℕ) (s : Bytes) : Option Bytes := do
  let k := number (s.take 2)
  let part ← K.part (b % Γ.turns)
  let i ← K.slot b
  let c ← picks[k]!
  let w ← O.twist tr b k (K.party K.j)
  let z ← a[k]?
  let F ← Late.fixes K O x.pid b
  let ρ ← F[k]?.map (·.2.1)
  let P := Signer.publicOf O (fun i => (c.1.c.val[i.val]!).val) w sent[k]!
  let r := Relation.masks K.j (K.masks x.pid b ct k i)
  let nm := input x.pid [b, K.party K.j]
  let val ← Late.entriesOf ⟨part.2, fun t => Signer.leafOf z.fixed (.dir t), Signer.leafOf z.fixed .u, z.latent.rho.val, c.2, r.sums⟩ Γ.row P (Late.rounded ρ)
  let masked := Late.leaf K x.pid b z.fixed ρ ++ (order (Sum.elim (val.masked r).leaf (val.masked r).later)).drop 258
  if ∀ i < 327, Relation.Fits (Late.widths Γ)[i]! masked[i]! then some (z.salt ++ (K.pathOf nm l k).flatMap List.ofFn ++ putSigned (Late.widths Γ) masked ++
    (Late.foldingOf Γ.row P (statement nm ct k ((bytes c.1.c_tilde.val).take 48)) (val.map Int.cast) (Late.rounded ρ ·) masked
      ((List.range 19).map fun i => value (without K.j (K.foldPieces ct k K.j i)))).flatMap putF) else none
/-- The reply r of Prove on attempt k is the passes, and then the proof π, or n zeros in its place, under the seal on content, attempt, party, score,
verdict and the passes of all other signers. The block keeps this string after its first 32 bytes. The string has n bytes if the kept salt has 32. -/
def Sealed (π : Option Bytes) (n : ℕ) (a : List Attempt) (ct : Bytes) (k o : ℕ) (r : Bytes × Held) : Prop := let y := π.getD (.replicate n 0)
  r.1 = passes K b ct k ++ xor y (read (stream cshake "pingo/seal"
    [ct, two k, two (K.party K.j), two o, [if π.isSome then 255 else 0], (others K).flatMap fun p => pass K p ct k p K.j]) 0 y.length) ∧
  (∃ p v leaf, r.2 = .sealed p v leaf ∧ p.proof = y.drop 32 ∧ v.isSome = π.isSome) ∧ ∃ z ∈ a[k]?, (z.salt.length = 32 → y.length = n)

/-- What Answer reads its tests from: on a sealed block the kept proof under the last 32 bytes of s as its salt and the bytes before these, and else s. -/
def handed : Held → Bytes → Option Proved × Bytes
  | .sealed p .., s => (some { p with proof := s.drop (s.length - 32) ++ p.proof }, s.take (s.length - 32))
  | _, s => (none, s)
/-- The kept proof serves the own slot alone. -/
def ownAt (own : Option Proved) (a : Slot Γ) : Option Proved := if Γ.seat K.j b a = K.j then own else none
/-- The place in the request of the first proof of a slot from i on: after attempt, hash and scores, n bytes for each earlier slot with no kept proof. -/
def offset (own : Option Proved) (n i : ℕ) : ℕ := 50 + 2 * Γ.row.active + n * ((List.finRange _).take i).countP fun a => (ownAt K b own a).isNone
/-- The proof of slot a: the kept one, or the n bytes of q at its place. -/
def proofAt (own : Option Proved) (n : ℕ) (q : Bytes) (a : Slot Γ) : Bytes :=
  (ownAt K b own a).elim ((q.drop (offset K b own n a)).take n) (·.proof)
/-- (C13) for slot a: the proof reads to its end as salt, path, masked entries of the widths w and folding, and the leaf on the first n entries climbs to the root of Toss. -/
def Rooted (w : List ℕ) (n k : ℕ) (a : Slot Γ) (proof : Bytes) : Prop := let p := Γ.seat K.j b a; let nm := input x.pid [b, K.party p]
  ∃ salt path masked v, Reads (within proof do pure (← take 32, ← many K.depth (take 64), ← signed w, ← many 19 element')) [] (salt, path, masked, v) ∧
    climb (nodeOf nm) (2 ^ K.depth + k) (fix 64 (leafName nm k salt (masked.take n))) (path.map (fix 64)) = pure (fix 64 (m[p.val]!).2[b]!)
/-- (C11) and (C13), for proofs of len bytes: q names an attempt whose scores lie in the window and ends with the last proof, and the proof of each slot meets its root. At the slot of
the kept proof q names its attempt, hash and score, and the rotation is not tested again. At each other slot the rotation ends and is not void. -/
def Checked (w : List ℕ) (n len : ℕ) (y : Option Proved × Bytes) : Prop := let q := y.2; let k := number (q.take 2)
  k < K.size ∧ q.length = offset K b y.1 len Γ.row.active ∧ ∃ o, Reads (many Γ.row.active score') (q.drop 50) o ∧ K.Window x b k o ∧ ∀ a,
    Rooted K x m b w n k a (proofAt K b y.1 len q a) ∧ match ownAt K b y.1 a with
      | some p => k = p.k ∧ (q.drop 2).take 48 = p.hash ∧ o[a.val]! = p.sent
      | none => ∃ t ∈ O.twist tr b k (K.party (Γ.seat K.j b a)), O.void t = false

/-- Reveal replies only on a short context string. On an idle block it sends the gates on the content of its request. On a committed block it replies only on the own cm at the own slot, and
sends the gates and then sd under the covers of all other signers. Score replies only if each sd opens its cm under a name with tr. In both forms, Prove sends the passes
alone on an approved block and replies on a scored block only after (C8) and under the seal, and Answer replies only after (C11) and (C13). -/
def Guards : Prop := ∀ (Γ : Family) (K : Signer Γ) O x tr m b s r,
  (∀ u v, let mu := Fips204.real.h (K.tr ++ format (u, v)) 64; let cms := s.take (64 * Γ.row.active); let rest := s.drop (64 * Γ.row.active)
    ((reveal K x tr b u v .idle s).run = some (.ok r) → let ct := content tr b mu cms rest
      u.length ≤ 255 ∧ s.length = 64 * Γ.row.active + 64 ∧ r.1 = (gates K b ct, .approved ct)) ∧
    ∀ l a sd cm, (reveal K x tr b u v (.committed l a sd cm) s).run = some (.ok r) → let ct := content tr b mu cms (sumName x.pid b rest)
      u.length ≤ 255 ∧ s.length = 64 * Γ.row.active + K.size * 1920 ∧ (∃ i ∈ K.slot b, (cms.drop (64 * i)).take 64 = cm) ∧
      r.1 = (gates K b ct ++ (others K).foldl (fun sd p => covered ct (K.party p) (K.party K.j) (K.gate p ct p K.j) sd) sd, .bound l a ct mu cms rest)) ∧
  (∀ l a ct mu cms padded, (score K O x tr b (.bound l a ct mu cms padded) s).run = some (.ok r) → ∃ sds, Reads (many Γ.row.active (take 48)) s sds ∧
    ∀ i : Slot Γ, commitment (input x.pid [b, K.party (Γ.seat K.j b i)] ++ tr) sds[i.val]! = (cms.drop (64 * i)).take 64) ∧
  (∀ f ∈ [prove K O x tr b, Late.prove K O x tr b], ∀ ct, (f (.approved ct) s).run = some (.ok r) → let k := number (s.take 2)
    k < K.size ∧ s.length = 2 ∧ r.1 = (passes K b ct k, .passed ct k)) ∧
  (∀ l a ct picks sent, let k := number (s.take 2)
    ((prove K O x tr b (.scored l a ct picks sent) s).run = some (.ok r) →
      Called K x b picks sent s ∧ Sealed K b (made K O x tr b l a ct picks sent s) K.proofLength a ct k sent[k]! r.1) ∧
    ((Late.prove K O x tr b (.scored l a ct picks sent) s).run = some (.ok r) →
      Called K x b picks sent s ∧ Sealed K b (lateMade K O x tr b l a ct picks sent s) (Late.proofLength K) a ct k sent[k]! r.1)) ∧
  ∀ y, b < 2 ^ 16 → ((answer K O x tr m b y s).run = some (.ok r) → Checked K O x tr m b (Signer.entryWidths Γ) 258 K.proofLength (handed y s)) ∧
    ((Late.answer K O x tr m b y s).run = some (.ok r) → Checked K O x tr m b (Late.widths Γ) 274 (Late.proofLength K) (handed y s))

/-- In form 3 Commit draws one nonce for each attempt, in turn on its stream after sd, under the veil of the attempt, which ends. It keeps these nonces with salts of 32 bytes, and
sends the commitment to sd and the cells of these draws under their pads. -/
def Veiled : Prop := ∀ (Γ : Family) (K : Signer Γ) O (D : Late.Draws) x tr b u l s r, (Late.commit K O D x tr b u (.rooted l) s).run = some (.ok r) →
  let f := K.draws x.pid b 5 (tr ++ u); let sd := read f 0 48; let nm := input x.pid [b, K.party K.j] ++ tr
  ∃ (y : List (Attempt × List ℕ)) (pos : ℕ → ℕ), let cells := (y.flatMap (·.2)).mapIdx fun i c => (cellPad nm sd i + c) % 1024
    r.1 = (commitment nm sd ++ putBits (.replicate cells.length 10) cells, .committed l (y.map (·.1)) sd (commitment nm sd)) ∧ y.length = K.size ∧ pos 0 = 48 ∧
    ∀ k, ∀ z ∈ y[k]?, z.1.salt.length = 32 ∧ ∃ v ∈ Late.veilOf K ((List.finRange _).map (Γ.seat K.j b)) (input x.pid [b, k]),
      D.nonce (b % Γ.turns) z.1.latent v f (pos k) = some ((z.1.nonce, z.2), pos (k + 1))
/-- In form 2 too, Commit keeps one salt of 32 bytes for each attempt. -/
def Salted : Prop := ∀ (Γ : Family) (K : Signer Γ) O x tr b u l s r, (commit K O x tr b u (.rooted l) s).run = some (.ok r) →
  ∃ a sd cm, r.1.2 = .committed l a sd cm ∧ a.length = K.size ∧ ∀ z ∈ a, z.salt.length = 32

end Refine.Pingo.Bound

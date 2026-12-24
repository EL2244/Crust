import Refine.Pingo.Statement.Calls
import Rust.PingoBound.Funs
/-! # The steps of a signer in the bound form

The changes that section 13 of specs/pingo.md makes to the steps of Statement.Steps, as a text of the tie. The model has no such form. Masks,
entries, foldings, scores, parts and responses are its functions. Of the departures that Statement.Steps lists, those on fresh bytes change: Name hashes
them with the own seed and the digest of the build, Roots and Score take none, pid reads 32 bytes of the coordinator, and Answer takes the own salt from
the request. ct::secret is read as the identity. No claim says what copies of a pool show, that a test has no early exit, or that a proof and zeros take
one time. Statement.BoundWhole gives the premises for a key that load gives. Statement.LateSteps has the steps of form 3, and the coordinator is outside. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes leafOf entryWidths publicOf scoreOf)
namespace Bound
variable {Γ : Family}

/-- A sealed block keeps the proof after its salt, the masked entries of the leaf if a proof was sealed, and the leaf. -/
inductive Held
  | idle | approved (ct : Bytes) | passed (ct : Bytes) (k : ℕ) | rooted (leaves : List Dig)
  | committed (leaves : List Dig) (a : List Attempt) (sd cm : Bytes)
  | bound (leaves : List Dig) (a : List Attempt) (ct mu cms padded : Bytes)
  | scored (leaves : List Dig) (a : List Attempt) (ct : Bytes) (picks : List (Option (Pick × ℤ))) (sent : List ℕ)
  | sealed (p : Proved) (masked : Option (List ℤ)) (leaf : Dig) | used
instance : Inhabited Held := ⟨.used⟩
/-- The plain stage, whose blocks are idle until they are used, and the blocks of this form. -/
abbrev State := Stage × List Held
def xor (a b : Bytes) : Bytes := List.zipWith (· ^^^ ·) a b

variable (K : Signer Γ) (O : Outside)
/-- Name: the request ends in 32 bytes of the coordinator, and the reply hashes the own seed and the digest bd of the build. -/
def opens (most : ℕ × ℕ) (bd fresh : Bytes) : P (Bytes × (ℕ × ℕ) × State) := do
  let request ← get
  need (32 ≤ request.length) .Malformed
  let y ← fun s => (fun r => (r.1, s)) <$> Pingo.opens K most [] (request.take (request.length - 32))
  let x := read (stream cshake "pingo/fresh" [K.pair K.j, two (K.party K.j), bd, fresh]) 0 32
  pure (x, y.2.1, .named request x, [])
/-- A step of the plain pool. The blocks go when it ends. -/
def plain (f : Stage → P (Bytes × Stage)) (request : Bytes) (s : State) : Option (Except Abort Bytes × State) :=
  (Signer.pooling f request s.1).map fun r => (r.1, r.2, if r.1.isOk then s.2 else [])
/-- Roots sends what the plain step sends on directions and salts from Draw(4, the empty string). -/
def roots (request : Bytes) (s : State) : Option (Except Abort Bytes × State) :=
  let f : Stage → P (Bytes × State)
    | .coins pid e => do
      need (O.verdict e = true) .Refused
      match ← ends (O.step e (← get)) with
      | .ok (.inr c) => do
        let κ ← (List.range (min K.blocks Γ.turns)).mapM fun n => if Γ.Active n K.j then do
            let part ← orElse .Refused (K.part n)
            let v (t : Fin 128) := part.2 t + value (without K.j (K.kappaPieces pid n K.j t))
            need (∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (v t)) .Own
            pure (putSigned (Signer.kappaWidths Γ) (List.ofFn v))
          else pure []
        let y ← (List.range K.blocks).mapM fun b => if Γ.Active b K.j then do
            let nm := input pid [b, K.party K.j]
            let leaves := (← ends (K.fixes O pid b [])).mapIdx fun k x => fix 64 (leafName nm k x.2
              ((order (Sum.elim (fun e => leafOf x.1 e - e.centre + value (without K.j (K.leafPieces pid b K.j e))) 0)).take 258))
            pure (List.ofFn (K.root nm leaves), Held.rooted leaves)
          else pure ([], .idle)
        let out := κ.flatten ++ (y.map (·.1)).flatten
        pure (out, .rooted ⟨pid, c.2, c.1, .replicate K.blocks .idle, .replicate K.blocks false⟩ out, y.map (·.2))
      | .ok (.inl _) => throw .Refused
      | .error a => throw a
    | _ => throw .Refused
  (f s.1 request).run.map fun | .ok r => (.ok r.1.1, r.1.2) | .error e => (.error e, .ended, [])

variable (x : Pool) (tr : Bytes) (m : List Roots) (b : ℕ)
def named (p : Place Γ) : Bytes := input x.pid [b, K.party p] ++ tr
/-- The other active signers of the block, by slot, and all other signers, by place. -/
def actives : List (Place Γ) := ((List.finRange _).map (Γ.seat K.j b)).filter (· ≠ K.j)
def others : List (Place Γ) := (List.finRange _).filter (· ≠ K.j)
def pass (other : Place Γ) (ct : Bytes) (k : ℕ) (a c : Place Γ) : Bytes :=
  read (K.ofPair "pingo/pass" (input ct [k, K.party a, K.party c]) other) 0 32

def commit (fresh : Bytes) : Held → P (Bytes × Held)
  | .rooted leaves => do
    done
    let _ ← orElse .Refused (K.part (b % Γ.turns))
    let _ ← orElse .Refused (K.slot b)
    let fixed ← ends (K.fixes O x.pid b [])
    let f := K.draws x.pid b 5 (tr ++ fresh)
    let sd := read f 0 48
    let nm := named K x tr b K.j
    let y ← ends (fixed.zipIdx.foldlM (fun (y : List (Attempt × List ℕ) × ℕ) z => do
      let w ← O.twist tr b z.2 (K.party K.j)
      let l ← O.latent z.1.1 w f y.2
      let n ← O.nonce (b % Γ.turns) l.1 f l.2
      pure (y.1 ++ [(⟨z.1.1, z.1.2, O.void w, l.1, n.1.1⟩, n.1.2)], n.2)) ([], 48))
    let cells := (y.1.flatMap (·.2)).mapIdx fun i c => (cellPad nm sd i + c) % 1024
    pure (commitment nm sd ++ putBits (.replicate cells.length 10) cells, .committed leaves (y.1.map (·.1)) sd (commitment nm sd))
  | _ => throw .Refused
def reveal (ctx msg : Bytes) (y : Held) : P (Bytes × Held) := do
  need (ctx.length ≤ 255) .Refused
  let mu := Fips204.real.h (K.tr ++ format (ctx, msg)) 64
  let cms ← take (64 * Γ.row.active)
  let gates (ct : Bytes) := (actives K b).flatMap fun p => K.gate p ct K.j p
  match y with
  | .idle => do
    let sum ← take 64
    done
    pure (gates (content tr b mu cms sum), .approved (content tr b mu cms sum))
  | .committed leaves a sd cm => do
    let padded ← take (K.size * 1920)
    done
    let s ← orElse .Refused (K.slot b)
    need ((cms.drop (64 * s)).take 64 = cm) .Refused
    let ct := content tr b mu cms (sumName x.pid b padded)
    pure (gates ct ++ (others K).foldl (fun sd p => covered ct (K.party p) (K.party K.j) (K.gate p ct p K.j) sd) sd,
      .bound leaves a ct mu cms padded)
  | _ => throw .Refused
/-- The sums of cells, under commitments that name tr. -/
def opened (cms padded : Bytes) (sds : List Bytes) : P (List ℕ) := do
  let n := padded.length / 1920 * 1536
  let cells ← orElse .Malformed (getBits (.replicate n 10) padded)
  let nm (a : Slot Γ) := named K x tr b (Γ.seat K.j b a)
  need (∀ a, commitment (nm a) sds[a.val]! = (cms.drop (64 * a)).take 64) .Test
  pure ((List.range n).map fun i => (((cells[i]! : ℕ) - ∑ a, (cellPad (nm a) sds[a.val]! i : ℕ) : ZMod 1024)).val)
def score : Held → P (Bytes × Held)
  | .bound leaves a ct mu cms padded => do
    let part ← orElse .Refused (K.part (b % Γ.turns))
    let sds ← many Γ.row.active (take 48)
    let sum ← take 32
    done
    need (sum = (others K).foldl (fun s p => xor s (K.gate p ct p K.j)) (.replicate 32 0)) .Test
    let cells ← opened K x tr b cms padded sds
    let s ← orElse .Refused (K.slot b)
    let f := K.draws x.pid b 7 ct
    let y ← a.zipIdx.foldlM (fun (y : List (Option (Pick × ℤ) × ℕ) × ℕ) z =>
      match if z.1.void then none else O.steer mu ((cells.drop (1536 * z.2)).take 1536) with
      | none => pure (y.1 ++ [(none, 0)], y.2)
      | some c => do
        let n ← ends (scoreOf Γ part.2 c z.1.latent f y.2)
        let v ← orElse .Own n.1
        pure (y.1 ++ [(some (c, v), (Coin.shown v (Coin.mask K.j (K.bit x.pid b z.2 s) : ℕ)).val)], n.2)) ([], 0)
    pure (y.1.flatMap (two ·.2), .scored leaves a ct (y.1.map (·.1)) (y.1.map (·.2)))
  | _ => throw .Refused
/-- Prove seals the proof of the plain step, or zeros where that step refuses on its entries. -/
def prove : Held → P (Bytes × Held)
  | .approved ct => do
    let k ← K.attempt
    done
    pure ((actives K b).flatMap fun p => pass K p ct k K.j p, .passed ct k)
  | .scored leaves a ct picks sent => do
    let request ← get
    let (proof, good) ← tryCatch ((fun y => (y.1, true)) <$> K.prove O x tr b (.scored leaves a ct picks sent))
      fun e => if e = .Own then pure (.replicate K.proofLength 0, false) else throw e
    let k := number (request.take 2)
    let w ← ends (O.twist tr b k (K.party K.j))
    let z ← orElse .Refused a[k]?
    let c ← orElse .Refused picks[k]!
    let lid := stream cshake "pingo/seal" [ct, two k, two (K.party K.j), two sent[k]!, [if good then 255 else 0],
      (others K).flatMap fun p => pass K p ct k p K.j]
    let masked := (order (Sum.elim (fun e => leafOf z.fixed e - e.centre + value (without K.j (K.leafPieces x.pid b K.j e))) 0)).take 258
    pure (((actives K b).flatMap fun p => pass K p ct k K.j p) ++ xor proof (read lid 0 proof.length),
      .sealed ⟨ct, k, (bytes c.1.c_tilde.val).take 48, sent[k]!, proof.drop 32, w, z.nonce⟩ (if good then some masked else none) leaves[k]!)
  | _ => throw .Refused
/-- Answer: (B3) or (B4), and then the plain step on the request without the salt. The block's number has been read. -/
def answer (y : Held) : P (Bytes × Held) := do
  let rest ← get
  let k ← num
  let (kept, request) ← match y with
    | .passed ct k' => do need (k = k') .Refused; pure (Block.approved ct, two b ++ rest)
    | .sealed p masked leaf => do
      need (30 ≤ rest.length) .Malformed
      let salt := (two b ++ rest).drop (rest.length - 30)
      need (∃ v ∈ masked, leafName (input x.pid [b, K.party K.j]) p.k salt v = List.ofFn leaf) .Test
      pure (.proved { p with proof := salt ++ p.proof }, (two b ++ rest).take (rest.length - 30))
    | _ => throw .Refused
  match ← ends (blocking (fun y tr r b => K.answer O y tr r b) request (.ready { x with blocks := x.blocks.set b kept } tr m)) with
  | (.ok out, _) => pure (out, .used)
  | (.error e, _) => throw e

/-- A request names a block of a ready pool, or it changes nothing. The step takes the block's state, and a refusal or Answer uses the block up. -/
def blocking (f : Pool → Bytes → List Roots → ℕ → Held → P (Bytes × Held)) (request : Bytes) : State → Option (Except Abort Bytes × State)
  | (.ready x tr m, h) => let b := number (request.take 2)
    if request.length < 2 then some (.error .Malformed, .ready x tr m, h) else if x.blocks.length ≤ b then some (.error .Refused, .ready x tr m, h)
    else (f x tr m b h[b]! (request.drop 2)).run.map fun
      | .ok (r, _) => (.ok r.1, .ready { x with blocks := x.blocks.set b (if r.2 matches .used then .used else .idle) } tr m, h.set b r.2)
      | .error e => (.error e, .ready { x with blocks := x.blocks.set b .used } tr m, h.set b .used)
  | s => some (.error .Refused, s)
def revealFor (kid : Bytes) (set : List ℕ) (party : ℕ) (ctx msg request : Bytes) (s : State) : Option (Except Abort Bytes × State) :=
  if K.For kid set party then blocking (fun y tr _ b => reveal K y tr b ctx msg) request s else some (.error .Refused, s)
def close (b : ℕ) (s : State) : State := (Pingo.close b s.1, if s.1 matches .ready .. then s.2.set b .used else s.2)

def Gave (Stands : session.bound.Pool → State → Prop) (r : core.result.Result (alloc.vec.Vec U8) Abort × session.bound.Pool)
    (y : Except Abort Bytes × State) : Prop := Res (fun a b => bytes a.val = b) r.1 y.1 ∧ Stands r.2 y.2

/-- Under a key of the bound form, each public call of a signer but stored, in the build with no feature, on any bytes and in any order, never panics and gives the reply or the refusal of its
step. It fails to end only where a call outside or the draw of a score does. Echo, which belongs to late binding, is refused and ends the pool. -/
def Refines : Prop := ∀ [Keys], Words64 → ∀ (Γ : Family) (key : key.bound.Key) (K : Signer Γ) O live, key.form = .Bound →
  IsKey key.inner.val K → Meets key.inner.val K O live → ∃ Stands : ℕ × ℕ → session.bound.Pool → State → Prop,
    (∀ request (most : engine.Layout) fresh, Runs (session.bound.Pool.name key request most fresh)
      (opens K (most.blocks.val, most.attempts.val) (bytes key.build.val) (bytes fresh.val) (bytes request.val)).run (Res fun r y =>
        bytes r.2.val = y.1.1 ∧ Stands y.1.2.1 r.1 y.1.2.2)) ∧
    ∀ ℓ p s, Stands ℓ p s → let K := { K with blocks := ℓ.1, size := ℓ.2 }; (∀ x : Slice U8, let m := bytes x.val
      Runs (session.bound.Pool.start p x) (plain (K.start O) m s) (Gave (Stands ℓ)) ∧
      Runs (session.bound.Pool.coins p x) (plain (Signer.coins O) m s) (Gave (Stands ℓ)) ∧
      Runs (session.bound.Pool.roots p x) (roots K O m s) (Gave (Stands ℓ)) ∧
      Runs (session.bound.Pool.toss p x) (plain K.toss m s) (Gave (Stands ℓ)) ∧
      Runs (session.bound.Pool.ready p x) (plain K.ready m s) (Gave (Stands ℓ)) ∧
      (∀ u, Runs (session.bound.Pool.commit p x u) (blocking (fun y tr _ b => commit K O y tr b (bytes u.val)) m s) (Gave (Stands ℓ))) ∧
      (∀ a : session.Approval, Runs (session.bound.Pool.reveal_for p x a) (described (bytes key.inner.val.group.val.did.val) (bytes a.did.val)
        (revealFor K (bytes a.kid.val) (nats a.set.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) m) s) (Gave (Stands ℓ))) ∧
      Runs (session.bound.Pool.score p x) (blocking (fun y tr _ b => score K O y tr b) m s) (Gave (Stands ℓ)) ∧
      Runs (session.bound.Pool.prove p x) (blocking (fun y tr _ b => prove K O y tr b) m s) (Gave (Stands ℓ)) ∧
      Runs (session.bound.Pool.answer p x) (blocking (answer K O) m s) (Gave (Stands ℓ)) ∧
      session.bound.late.Pool.echo p x ⦃ r p' => r = .Err .Refused ∧ Stands ℓ p' (.ended, []) ⦄) ∧
    (∀ b, session.bound.Pool.ahead p b ⦃ r p' => Res (fun _ _ => True) r (ahead b.val s.1).1 ∧ Stands ℓ p' ((ahead b.val s.1).2, s.2) ⦄ ∧
      session.bound.Pool.close p b ⦃ p' => Stands ℓ p' (close b.val s) ⦄) ∧
    session.bound.Pool.roots_due p ⦃ r => r = match s.1 with | .coins _ e => O.verdict e | _ => false ⦄

/-! ## Rules of the text -/

def Held.rank : Held → ℕ
  | .idle | .rooted _ => 0 | .committed .. => 1 | .approved _ | .bound .. => 2 | .scored .. => 3 | .passed .. | .sealed .. => 4 | .used => 5
def steps (u v : Bytes) : List (Pool → Bytes → List Roots → ℕ → Held → P (Bytes × Held)) :=
  [fun y tr _ b => commit K O y tr b u, fun y tr _ b => reveal K y tr b u v, fun y tr _ b => score K O y tr b, fun y tr _ b => prove K O y tr b, answer K O]
/-- On a ready pool a step (Reveal past the test of its approval) changes the named block alone, a refusal uses it up, and step number i replies only on a block of rank at most i and leaves
it above i. Score replies only on the sum of the gates that the own pair keys give. Prove passes an approved block on, or seals a scored one, with its
entries just where the plain step replies. Answer replies only on the attempt that was passed, or on a salt that opens the leaf of a sealed proof. -/
def Rules : Prop := ∀ (Γ : Family) (K : Signer Γ) O u v x tr m,
  (∀ i : ℕ, ∀ f ∈ (steps K O u v)[i]?, ∀ request h r s, let b := number (request.take 2)
    blocking f request (.ready x tr m, h) = some (r, s) → s = (.ready x tr m, h) ∧ (request.length < 2 ∨ x.blocks.length ≤ b) ∧ ¬ r.isOk ∨
      ∃ y z, s = (.ready { x with blocks := x.blocks.set b z } tr m, h.set b y) ∧ if r.isOk then (h[b]!).rank ≤ i ∧ i < y.rank else y = .used) ∧
  ∀ b y s r, ((score K O x tr b y s).run = some (.ok r) → ∃ l a ct mu cms padded, y = .bound l a ct mu cms padded ∧
      s.drop (48 * Γ.row.active) = (others K).foldl (fun s p => xor s (K.gate p ct p K.j)) (.replicate 32 0)) ∧
    ((prove K O x tr b y s).run = some (.ok r) → (∃ ct k, y = .approved ct ∧ k < K.size ∧ r.1.2 = .passed ct k) ∨
      ∃ l a ct picks sent p masked, y = .scored l a ct picks sent ∧ r.1.2 = .sealed p masked l[p.k]! ∧
        (masked.isSome ↔ ∃ z, (K.prove O x tr b (.scored l a ct picks sent) s).run = some (.ok z))) ∧
    ((answer K O x tr m b y s).run = some (.ok r) → (∃ ct, y = .passed ct (number (s.take 2))) ∨ ∃ p v leaf, y = .sealed p (some v) leaf ∧
      leafName (input x.pid [b, K.party K.j]) p.k ((two b ++ s).drop (s.length - 30)) v = List.ofFn leaf)

end Bound
end Refine.Pingo

import Refine.Pingo.Statement.Bound
import Refine.Pingo.Statement.Late
import Refine.Pingo.Statement.Joined
/-! # The steps of a signer under late binding

The changes that form 3 of section 13 of specs/pingo.md makes to the steps of Statement.Bound, on the parts of Statement.Late. The limits in both heads stand. The sizes,
centres and masks of radii, the tags and the echo are this text's reading of the specification, and Prove draws Fix and Radii again where the code keeps
the rounded radii from Commit. No claim says what the echo binds. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (leafOf publicOf)
open Refine.Pingo.Bound (State actives others pass named)
open _root_.Pingo.Relation (Entry Sent)
open glaze.latent (Latent)
open List (ofFn)
namespace Late
variable {Γ : Family}

/-- The two draws that read the rotation or the key: the latent at given radii, and the nonce under a veil. -/
structure Draws where
  latent : latent.Fixed → List ℤ → latent.Twist → Latent
  nonce : ℕ → Latent → Common.Vec 6 Fq → Flow → ℕ → Option ((Common.Vec 5 Fq × List ℕ) × ℕ)
/-- The calls compute these functions with no panic, in these ranges. -/
structure Meets [Keys] (key : key.Key) (O : Outside) (D : Draws) : Prop where
  latent : ∀ x (ρ : Std.Array I128 16#usize) w, O.Drew x w → InShells (ints ρ.val) → latent.late.draw x ρ w ⦃ r => r = D.latent x (ints ρ.val) w ∧
    r.g.length = 257 ∧ r.shell.val = Scores.shell (Scores.rank x.u.val w.shift.val) ∧ r.rho.val = (ints ρ.val)[r.shell.val]! ∧ ∀ v ∈ r.g.val, |v.val| < 2 ^ 96 ⦄
  nonce : ∀ d f i n t (l : Latent) (g : Slice I128) (v : Slice Mldsa.Poly), Gives d f i → key.turns.val[n]? = some (some t) → g.val = l.g.val.take 256 →
    (∃ x ρ w, O.Drew x w ∧ InShells ρ ∧ ρ.length = 16 ∧ l = D.latent x ρ w) → v.length = 6 → Mldsa.AllRed v.val 6 →
    Runs (nonce.late.build d key.group.val t g v) (D.nonce n l (six v.val) f i) fun r y => Gives r.2 f y.2 ∧ 5 ≤ r.1.y.length ∧ r.1.cells.length = 6 ∧
      (∀ p ∈ r.1.y.val, ∀ v ∈ p.val, |v.val| < 2 ^ 49) ∧ (∀ p ∈ r.1.cells.val, ∀ v ∈ p.val, v.val < 1024) ∧ r.1.cells.val.flatMap (nats ·.val) = y.1.2 ∧
      y.1.1 = fun x => (((r.1.y.val[x.val / 256]!).val[x.val % 256]!).val : Fq)

variable (K : Signer Γ) (O : Outside) (D : Draws)
def widths (Γ : Family) : List ℕ := (listOf Entry.size (size ·)).map (· + Γ.row.extra)
def proofLength : ℕ := 32 + 64 * K.depth + ((widths Γ).sum + 7) / 8 + 32 * 19
def rounded (ρ : List ℤ) (l : Fin 16) : ℤ := (ρ[l.val]! + 2 ^ 99) / 2 ^ 100
def radiusPieces (pid : Bytes) (b : ℕ) (p : Place Γ) (l : Fin 16) (U : Sets Γ.row.T Γ.row.f) : ℤ :=
  piece (K.ofSet "pingo/early" (input pid [b, K.party p]) U) ((listOf Entry.size (size ·)).take 274) (258 + l)
/-- Fix, Radii and the salt of each attempt. -/
def fixes (pid : Bytes) (b : ℕ) : Option (List (latent.Fixed × List ℤ × Bytes)) := let f := K.draws pid b 4 []
  (Glaze.draws (fun i => do let x ← O.fix f i; let ρ ← radiiAt f x.2; pure ((x.1, ρ.1, read f ρ.2 32), ρ.2 + 32)) K.size 0).map (·.1)
/-- The 274 masked entries of a leaf. -/
def leaf (pid : Bytes) (b : ℕ) (x : latent.Fixed) (ρ : List ℤ) : List ℤ :=
  (order (Sum.elim (fun e => leafOf x e - e.centre + value (without K.j (K.leafPieces pid b K.j e))) 0)).take 258 ++
    ofFn fun l => rounded ρ l - centre l + value (without K.j (radiusPieces K pid b K.j l))

/-- A pool that waits keeps its ready stage aside. It refuses the steps of a block, ahead and close with no change, and any other step but echo ends it. -/
abbrev Waits := State × Option Stage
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
            pure (putSigned (Signer.kappaWidths Γ) (ofFn v))
          else pure []
        let y ← (List.range K.blocks).mapM fun b => if Γ.Active b K.j then do
            let nm := input pid [b, K.party K.j]
            let leaves := (← ends (fixes K O pid b)).mapIdx fun k x => fix 64 (leafName nm k x.2.2 (leaf K pid b x.1 x.2.1))
            pure (ofFn (K.root nm leaves), Bound.Held.rooted leaves)
          else pure ([], .idle)
        let out := κ.flatten ++ (y.map (·.1)).flatten
        pure (out, .rooted ⟨pid, c.2, c.1, .replicate K.blocks .idle, .replicate K.blocks false⟩ out, y.map (·.2))
      | .ok (.inl _) => throw .Refused
      | .error a => throw a
    | _ => throw .Refused
  (f s.1 request).run.map fun | .ok r => (.ok r.1.1, r.1.2) | .error e => (.error e, .ended, [])
def tag (other : Place Γ) (tr : Bytes) (a c : Place Γ) : Bytes := read (K.ofPair "pingo/echo" (input tr [K.party a, K.party c]) other) 0 32
def ready (request : Bytes) (s : State) : Option (Except Abort Bytes × Waits) := (Bound.plain K.ready request s).map fun
  | (.ok _, .ready x tr m, h) => (.ok ((others K).flatMap fun p => tag K p tr K.j p), (.ended, h), some (.ready x tr m))
  | (r, s) => (r, s, none)
/-- Echo: (E1) and (E2). A failure ends the pool. -/
def echo (sum : Bytes) : Waits → Except Abort Unit × Waits
  | ((_, h), some (.ready x tr m)) => if sum.length ≠ 32 then (.error .Malformed, (.ended, []), none)
    else if sum = (others K).foldl (fun s p => Bound.xor s (tag K p tr p K.j)) (.replicate 32 0) then (.ok (), (.ready x tr m, h), none)
    else (.error .Test, (.ended, []), none)
  | _ => (.error .Refused, (.ended, []), none)

variable (x : Pool) (tr : Bytes) (m : List Roots) (b : ℕ)
def commit (fresh : Bytes) : Bound.Held → P (Bytes × Bound.Held)
  | .rooted leaves => do
    done
    let _ ← orElse .Refused (K.part (b % Γ.turns))
    let _ ← orElse .Refused (K.slot b)
    let fixed ← ends (fixes K O x.pid b)
    let f := K.draws x.pid b 5 (tr ++ fresh)
    let sd := read f 0 48
    let nm := named K x tr b K.j
    let y ← ends (fixed.zipIdx.foldlM (fun (y : List (Attempt × List ℕ) × ℕ) z => do
      let w ← O.twist tr b z.2 (K.party K.j)
      let l := D.latent z.1.1 z.1.2.1 w
      let v ← veilOf K ((List.finRange _).map (Γ.seat K.j b)) (input x.pid [b, z.2])
      let n ← D.nonce (b % Γ.turns) l v f y.2
      pure (y.1 ++ [(⟨z.1.1, z.1.2.2, O.void w, l, n.1.1⟩, n.1.2)], n.2)) ([], 48))
    let cells := (y.1.flatMap (·.2)).mapIdx fun i c => (cellPad nm sd i + c) % 1024
    pure (commitment nm sd ++ putBits (.replicate cells.length 10) cells, .committed leaves (y.1.map (·.1)) sd (commitment nm sd))
  | _ => throw .Refused
def prove : Bound.Held → P (Bytes × Bound.Held)
  | .approved ct => Bound.prove K O x tr b (.approved ct)
  | .scored leaves a ct picks sent => do
    let part ← orElse .Refused (K.part (b % Γ.turns))
    let k ← K.attempt
    let o ← many Γ.row.active score'
    done
    let s ← orElse .Refused (K.slot b)
    let (c, n) ← orElse .Refused picks[k]!
    need (o[s.val]! = sent[k]! ∧ K.Window x b k o) .Refused
    let w ← ends (O.twist tr b k (K.party K.j))
    let z ← orElse .Refused a[k]?
    let ρ ← orElse .Refused ((← ends (fixes K O x.pid b))[k]?.map (·.2.1))
    let hash := (bytes c.c_tilde.val).take 48
    let P := publicOf O (fun i => (c.c.val[i.val]!).val) w sent[k]!
    let r := Relation.masks K.j (K.masks x.pid b ct k s)
    let nm := input x.pid [b, K.party K.j]
    let made := (entriesOf ⟨part.2, fun t => leafOf z.fixed (.dir t), leafOf z.fixed .u, z.latent.rho.val, n, r.sums⟩ Γ.row P (rounded ρ)).bind fun val =>
      let masked := leaf K x.pid b z.fixed ρ ++ (order (Sum.elim (val.masked r).leaf (val.masked r).later)).drop 258
      if ∀ i < 327, Relation.Fits (widths Γ)[i]! masked[i]! then some (z.salt ++ (K.pathOf nm leaves k).flatMap ofFn ++ putSigned (widths Γ) masked ++
        (foldingOf Γ.row P (statement nm ct k hash) (val.map Int.cast) (rounded ρ ·) masked
          ((List.range 19).map fun i => value (without K.j (K.foldPieces ct k K.j i)))).flatMap putF) else none
    let proof := made.getD (.replicate (proofLength K) 0)
    let lid := stream cshake "pingo/seal" [ct, two k, two (K.party K.j), two sent[k]!, [if made.isSome then 255 else 0],
      (others K).flatMap fun p => pass K p ct k p K.j]
    pure (((actives K b).flatMap fun p => pass K p ct k K.j p) ++ Bound.xor proof (read lid 0 proof.length),
      .sealed ⟨ct, k, hash, sent[k]!, proof.drop 32, w, z.nonce⟩ (made.map fun _ => leaf K x.pid b z.fixed ρ) leaves[k]!)
  | _ => throw .Refused
def check (own : Option Proved) (ct : Bytes) (k : ℕ) (hash : Bytes) (o : ℕ) (a : Slot Γ) (proof : Bytes) : P F := do
  let p := Γ.seat K.j b a
  let (salt, path, masked, v) ← within proof do
    pure (← take 32, ← many K.depth (take 64), ← signed (widths Γ), ← many 19 element')
  let nm := input x.pid [b, K.party p]
  need (climb (nodeOf nm) (2 ^ K.depth + k) (fix 64 (leafName nm k salt (masked.take 274))) (path.map (fix 64)) =
    pure (fix 64 (m[p.val]!).2[b]!)) .Test
  let w ← match if p = K.j then own else none with
    | some y => pure y.twist
    | none => do let w ← ends (O.twist tr b k (K.party p)); need (O.void w = false) .Test; pure w
  let sent : Sent := ⟨fun t => ((m[p.val]!).1[b % Γ.turns]!)[t.val]!, fun e => masked[e.index]!, fun e => masked[e.index + 16]!⟩
  pure (pointOf Γ.row (publicOf O (Common.sampleInBall fun i => Fips204.real.H hash i.val) w o) (statement nm ct k hash)
    (Relation.points Γ.places p (K.masks x.pid b ct k a) sent K.j)
    (fun l => (masked[258 + l.val]! + centre l : ℤ) - Γ.places.point (without p fun U => (radiusPieces K x.pid b p l U : F)) K.j) masked v
    ((List.range 19).map fun i => Γ.places.point (without p (K.foldPieces ct k p i)) K.j))
/-- Answer after (B3) or (B4), as in the plain form but for the proofs. -/
def answered (y : Block) : P (Bytes × Block) := do
  let (ct, own) ← match y with
    | .approved ct => pure (ct, none)
    | .proved p => pure (p.ct, some p)
    | _ => throw .Refused
  let request ← get
  let k ← K.attempt
  let hash ← take 48
  let o ← many Γ.row.active score'
  let proofs ← (List.finRange _).mapM fun a => match if Γ.seat K.j b a = K.j then own else none with
    | some p => do need (k = p.k ∧ hash = p.hash ∧ o[a.val]! = p.sent) .Refused; pure p.proof
    | none => take (proofLength K)
  done
  need (K.Window x b k o) .Refused
  let view := folds Γ.row.active (.view (ct :: request.take (50 + 2 * Γ.row.active) :: proofs))
  let vw := ofFn view.1
  let Δ ← (List.finRange _).mapM fun a => check K O x tr m b own ct k hash o[a.val]! a proofs[a.val]!
  let key (a : Slot Γ) (U : Sets Γ.row.T Γ.row.f) := drawF (K.ofSet "pingo/key" vw U) (32 * a)
  let parts := ((List.finRange _).filter fun a => Keeps a).flatMap fun a => putF (Seeds.part Γ.places (Γ.seat K.j b a) (key a)
    (fun U => drawF (K.ofSet "pingo/blind" vw U) (32 * a)) (across K.j fun p => drawF (K.ofPair "pingo/pad" vw p) (32 * a)) K.j
    (Folding.total view.2 fun a => Δ[a.val]!))
  match own with
  | none => pure (parts, .used)
  | some p => do
    let part ← orElse .Refused (K.part (b % Γ.turns))
    let lock := (K.slot b).elim 0 fun s => vector (lockOf vw (K.party K.j) (value (without K.j (key s)))) 0
    let z := Seeds.response (Γ.actives b) (Γ.keepers b) (across K.j fun l => vector (K.ofPair "pingo/mask" vw l) 0) lock
      (p.nonce + Common.scale (Common.sampleInBall fun i => Fips204.real.H hash i.val) part.1) K.j
    pure (parts ++ putBits (.replicate 1280 23) (ofFn fun i => (z i).val), .used)
def answer (y : Bound.Held) : P (Bytes × Bound.Held) := do
  let rest ← get
  let k ← num
  let (kept, request) ← match y with
    | .passed ct k' => do need (k = k') .Refused; pure (Block.approved ct, two b ++ rest)
    | .sealed p masked leaf => do
      need (30 ≤ rest.length) .Malformed
      let salt := (two b ++ rest).drop (rest.length - 30)
      need (∃ v ∈ masked, leafName (input x.pid [b, K.party K.j]) p.k salt v = ofFn leaf) .Test
      pure (.proved { p with proof := salt ++ p.proof }, (two b ++ rest).take (rest.length - 30))
    | _ => throw .Refused
  match ← ends (blocking (answered K O) request (.ready { x with blocks := x.blocks.set b kept } tr m)) with
  | (.ok out, _) => pure (out, .used)
  | (.error e, _) => throw e

/-- A step of the pool drops the stage that waits, and a step of a block leaves it. -/
def drops (y : Option (Except Abort Bytes × State)) : Option (Except Abort Bytes × Waits) := y.map fun r => (r.1, r.2, none)
def keeps (w : Option Stage) (y : Option (Except Abort Bytes × State)) : Option (Except Abort Bytes × Waits) := y.map fun r => (r.1, r.2, w)
def Gave (Stands : session.bound.Pool → Waits → Prop) (r : core.result.Result (alloc.vec.Vec U8) Abort × session.bound.Pool)
    (y : Except Abort Bytes × Waits) : Prop := Res (fun a b => bytes a.val = b) r.1 y.1 ∧ Stands r.2 y.2

/-- Under a key of form 3 that meets IsKey and both premises Meets, each public call of a signer but stored, in the build with no feature, on any bytes and in any order, never panics and gives
the reply or the refusal of its step. It fails to end only where a call outside, Radii, a veil or the draw of a score does. -/
def Refines : Prop := ∀ [Keys], Words64 → ∀ (Γ : Family) (key : key.bound.Key) (K : Signer Γ) O D live, key.form = .Late →
  IsKey key.inner.val K → Pingo.Meets key.inner.val K O live → Meets key.inner.val O D → ∃ Stands : ℕ × ℕ → session.bound.Pool → Waits → Prop,
    (∀ request (most : engine.Layout) fresh, Runs (session.bound.Pool.name key request most fresh)
      (Bound.opens K (most.blocks.val, most.attempts.val) (bytes key.build.val) (bytes fresh.val) (bytes request.val)).run (Res fun r y =>
        bytes r.2.val = y.1.1 ∧ Stands y.1.2.1 r.1 (y.1.2.2, none))) ∧
    ∀ ℓ p s w, Stands ℓ p (s, w) → let K := { K with blocks := ℓ.1, size := ℓ.2 }; (∀ x : Slice U8, let m := bytes x.val
      Runs (session.bound.Pool.start p x) (drops (Bound.plain (K.start O) m s)) (Gave (Stands ℓ)) ∧
      Runs (session.bound.Pool.coins p x) (drops (Bound.plain (Signer.coins O) m s)) (Gave (Stands ℓ)) ∧
      Runs (session.bound.Pool.roots p x) (drops (roots K O m s)) (Gave (Stands ℓ)) ∧
      Runs (session.bound.Pool.toss p x) (drops (Bound.plain K.toss m s)) (Gave (Stands ℓ)) ∧
      Runs (session.bound.Pool.ready p x) (ready K m s) (Gave (Stands ℓ)) ∧
      session.bound.late.Pool.echo p x ⦃ r p' => Res (fun _ _ => True) r (echo K m (s, w)).1 ∧ Stands ℓ p' (echo K m (s, w)).2 ⦄ ∧
      (∀ u, Runs (session.bound.Pool.commit p x u) (keeps w (Bound.blocking (fun y tr _ b => commit K O D y tr b (bytes u.val)) m s)) (Gave (Stands ℓ))) ∧
      (∀ a : session.Approval, Runs (session.bound.Pool.reveal_for p x a) (keeps w (described (bytes key.inner.val.group.val.did.val) (bytes a.did.val)
        (Bound.revealFor K (bytes a.kid.val) (nats a.set.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) m) s)) (Gave (Stands ℓ))) ∧
      Runs (session.bound.Pool.score p x) (keeps w (Bound.blocking (fun y tr _ b => Bound.score K O y tr b) m s)) (Gave (Stands ℓ)) ∧
      Runs (session.bound.Pool.prove p x) (keeps w (Bound.blocking (fun y tr _ b => prove K O y tr b) m s)) (Gave (Stands ℓ)) ∧
      Runs (session.bound.Pool.answer p x) (keeps w (Bound.blocking (answer K O) m s)) (Gave (Stands ℓ))) ∧
    (∀ b, session.bound.Pool.ahead p b ⦃ r p' => Res (fun _ _ => True) r (ahead b.val s.1).1 ∧ Stands ℓ p' (((ahead b.val s.1).2, s.2), w) ⦄ ∧
      session.bound.Pool.close p b ⦃ p' => Stands ℓ p' (Bound.close b.val s, w) ⦄) ∧
    session.bound.Pool.roots_due p ⦃ r => r = match s.1 with | .coins _ e => O.verdict e | _ => false ⦄

/-- Ready leaves a pool that waits, echo passes only on the sum of the tags toward this signer, and Commit, Prove and Answer reply only at these ranks. -/
def Rules : Prop := ∀ (Γ : Family) (K : Signer Γ) O D,
  (∀ request s out y, ready K request s = some (.ok out, y) → ∃ x tr m, y = ((.ended, s.2), some (.ready x tr m))) ∧
  (∀ sum s y, echo K sum s = (.ok (), y) → ∃ x tr m, s.2 = some (.ready x tr m) ∧ y = ((.ready x tr m, s.1.2), none) ∧
    sum = (others K).foldl (fun s p => Bound.xor s (tag K p tr p K.j)) (.replicate 32 0)) ∧
  (∀ f request h, Bound.blocking f request (.ended, h) = some (.error .Refused, .ended, h)) ∧
  ∀ x tr m b u y s r, ((commit K O D x tr b u y s).run = some (.ok r) → y.rank = 0 ∧ r.1.2.rank = 1) ∧
    ((prove K O x tr b y s).run = some (.ok r) → 2 ≤ y.rank ∧ y.rank ≤ 3 ∧ r.1.2.rank = 4) ∧
    ((answer K O x tr m b y s).run = some (.ok r) → r.1.2 = .used ∧ ((∃ ct, y = .passed ct (number (s.take 2))) ∨ ∃ p v leaf, y = .sealed p (some v) leaf ∧
      leafName (input x.pid [b, K.party K.j]) p.k ((two b ++ s).drop (s.length - 30)) v = ofFn leaf))

/-- The programs of Statement.Late as draws. T gives the vectors of a rotation, and S the shape of a turn. -/
def ownDraws (r : Coin.Row) (T : latent.Twist → Squares.Vectors) (S : ℕ → Shaped) (A : Common.Mat) : Draws where
  latent x ρ w := let l := Scores.shell (Scores.rank x.u.val w.shift.val)
    epsilon (IsLatent · (l, ρ[l]!, fun t => ρ[l]! * (T w).turned (fun t => (x.direction.val[t.val]!).val) t / 2 ^ 112))
  nonce n l v f i := (nonceAt r (S n) A (fun t => (l.g.val[t.val]!).val) v f i).map fun y => ((Common.modq (JointTest.parts y.1).1,
    ofFn fun k => (JointTest.cells (Common.image A (JointTest.parts y.1) + v) k).val), y.2)
/-- Under the premises of Pingo.Joined, the crate's draw and build meet these premises, beside its own fix. -/
def Joined : Prop := ∀ [Keys], Words64 → ∀ (key : key.Key) r (O : Outside) T S A, OnRow key.group.val.d r →
  (∀ tr b k p, ∀ w ∈ O.twist tr b k p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (T w)) →
  (∀ (n : ℕ) t, key.turns.val[n]? = some (some t) → Prompt ∧ IsGroup key.group.val A ∧ IsShape t.shape r (S n)) →
  Meets key (own O r T S (Fips204.toMat A)) (ownDraws r T S (Fips204.toMat A))

end Late
end Refine.Pingo

import MoulinHelped.Sealed.Keys.Statement
import MoulinHelped.Sealed.Proof.Plan
/-! # The games of the proof for key runs, and its steps

As in `Sealed/Proof/Plan`, with keys under names and one more game (`flowing`), in which the streams of key runs, wide integers and the
run keys of batches lie in their last tables. There the pad of an honest pair on a context is one table under the first name that read
it, and this table plus a uniform difference under each other name. -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-! ## Processes over a service -/
inductive Svc (G : Setup)
  | ora (z : Ora) | ask (x : Point G) | more (x : More G) | side (z : Ora) | key (p : Party G × Party G) | hedge (i : Party G)
  | kem (c : Option (Party G)) (x : Kem G) | wish (i : Party G) (x : Wish G)
abbrev Svc.Ans : Svc G → Type
  | ora z => z.Ans | ask x => x.Ans | more x => x.Ans | side z => z.Ans | key _ => Dig | hedge _ => Dig | kem _ x => x.Ans | wish _ x => x.Ans
def Svc.marked : Svc G → Bool | ora _ | ask _ | more _ => true | _ => false
abbrev Served (G : Setup) := Prog (Svc G) Svc.Ans
structure Seats (W : Wire G) where (log : Log (layered W)) (desk : Party G → Desk G)
variable {W : Wire G}
def opening' (W : Wire G) : Served G (Start W × Seats W) := do
  let shown ← (corruptPairs G).mapM fun p => .ask (.key p) fun k => .ret (p, k)
  let hedge ← each G.n fun i => .ask (.hedge i) .ret
  pure ((([], ()), fun i => if i ∈ G.corrupt then some ((fun j => (shown.lookup (pairOf i j)).getD 0, hedge i), {}) else none),
    ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}⟩)
def moving' : (x : Threshold.Move (layered W)) → Seats W → Served G (x.Reply × Seats W)
  | .oracle (.inl (.inl z)), s => .ask (.ora z) fun y => .ret (y, s)
  | .oracle (.inl (.inr x)), s => .ask (.ask x) fun y => .ret (y, s)
  | .oracle (.inr x), s => .ask (.more x) fun y => .ret (y, s)
  | .step i run x, s => if ¬ s.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ s.log.Started i run t) then
      (fun y => (some (y.1, []), ⟨s.log.add (.step i run x y.1 []), update s.desk i y.2⟩)) <$>
        ((s.desk i).step i W x).via fun w => .ask (.wish i w) .ret
    else pure (none, s)
  | .corrupt _, s => pure (none, s)
  | .ideal c x, s => if ∀ i ∈ c, s.log.Corrupt i then .ask (.kem c x) fun y => .ret (some y, s) else pure (none, s)
def judged' (w : Log (layered W)) (f : Claim) : X Bool := do
  let ok ← KeyOnly.accepts hash 55 ⟨f.1.rho, ← call (Ora.a f.1.rho), high f.1.t⟩ f.2.1 f.2.2
  pure (decide (ok ∧ Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Budget w ∧ Capped w))
/-- The machines around the adversary, where fin judges its output. -/
def worldBy (W : Wire G) (fin : α → Seats W → X Bool) : Common.Layer (Start W) (Threshold.Move.Reply (S := layered W)) α Unit (Svc.Ans (G := G)) Bool where
  σ := Seats W
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := alone (opening' W)
  host x s := alone (moving' x s)
  last f s := alone ((fin f s).via fun z => .ask (.side z) .ret)
def world (W : Wire G) := worldBy W fun f s => judged' s.log f

/-! ## The hosts of the service -/
def withKeys : (x : Svc G) → Keys G × Vault G → Prog (Oracle G) (Oracle.Ans G) (x.Ans × Keys G × Vault G)
  | .ora z, K | .side z, K => .ask (.inl (.inl z)) fun y => .ret (y, K)
  | .ask x, K => .ask (.inl (.inr x)) fun y => .ret (y, K)
  | .more x, K => .ask (.inr x) fun y => .ret (y, K)
  | .key p, K => pure (if Shut p then 0 else K.1.1 p, K)
  | .hedge i, K => pure (if i ∈ G.corrupt then K.1.2 i else 0, K)
  | .kem c x, K => (fun y => (y.1, K.1, y.2)) <$> x.serve c K.2
  | .wish i x, K => (fun y => (y.1, K.1, y.2)) <$> (x.real i (fun j => K.1.1 (pairOf i j)) (K.1.2 i)).serve (fun
      | .inl z, u => .ask z fun y => .ret (y, u) | .inr x, u => x.serve (some i) u) K.2
def keyed (G : Setup) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (Oracle.law G) ((fun K => ((), K, {})) <$> sample (unif (Keys G))) withKeys fun b _ => pure b
abbrev Below (G : Setup) : (Cell G ⊕ Extra G) ⊕ Ora → Type := Two (Two Cell.Ans Extra.Ans) Ora.Ans
def belowLaw (G : Setup) : (z : (Cell G ⊕ Extra G) ⊕ Ora) → PMF (Below G z) := laws (laws Cell.law Extra.law) Ora.law
abbrev Low (G : Setup) := Prog ((Cell G ⊕ Extra G) ⊕ Ora) (Below G)
def look (c : Cell G) : Low G c.Ans := .ask (.inl (.inl c)) .ret
def peek (c : Extra G) : Low G c.Ans := .ask (.inl (.inr c)) .ret
abbrev Seen (G : Setup) := List ((Hashed G ⊕ (Party G × Source) ⊕ (Party G → Ct)) × Dig)
/-- Beside the fields of Sealed.Mid: who made which ciphertext for the adversary, and the secrets that it got; the ciphertexts that honest parties sent and took, and
whether one was taken before it was made; the identifiers and hashes that served batches (false) or key runs (true); the first name under
which a run key of a batch was read; the true and the changed names of keys in key runs; and the names under which pads were read. -/
structure Mid (G : Setup) where
  (keys : Keys G) (made : List (Option (Handle G) × Party G × Party G × Dig × Vals) := []) (seen : Seen G := [])
  (formed : List ((Label × Dig × Party G) × Finset (Party G) × Ring G) := []) (fresh : List (Dig × Party G × Party G) := [])
  (held : List ((Label × Dig × Party G) × Mark × Stream) := []) (knows : List (Option (Party G) × Party G × Ct) := [])
  (learnt : List ((Party G × Ct) × Short) := [])
  (sends : List ((Party G × Source × Task G × Party G) × Ct) := []) (took : List Ct := []) (early : Bool := false) (kinds : List (Dig × Bool) := [])
  (names : List ((Dig × Party G × Party G) × Option (Handle G)) := []) (truth : List ((Dig × Party G × Party G) × Option (Handle G)) := [])
  (offs : List (Dig × (Party G × Party G) × Option (Handle G)) := [])
  (uses : List (Dig × (Dig ⊕ Finset (Party G) × (ℕ × ℕ) × Bool)) := []) (named : List (Dig × Dig) := []) (spoke : List ((Dig × Party G) × Vals × Vals) := [])
  (lanes : List ((Dig × Party G × Party G) × Option (Handle G)) := [])
variable (s : Mid G)
def Mid.key (i j : Party G) : Option (Handle G) → Low G Dig
  | none => pure (s.keys.1 (pairOf i j))
  | some h => do
    let u ← peek (.half i j h); let v ← peek (.half j i h)
    pure fun k => u k ^^^ v k
def Mid.Gave (l : Label) (v : Dig) (j : Party G) : Prop := (s.formed.lookup (l, v, j)).isSome
def Mid.Met (l : Label) (v : Dig) (j i : Party G) (h : Option (Handle G)) : Prop := ∃ x ∈ s.formed.lookup (l, v, j), x.2 i = h
def Mid.Out (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : Prop := ∀ j ∈ S.erase i \ G.corrupt, s.Met l v j i (κ j)
def Mid.mark (i : Party G) (κ : Ring G) (l : Label) (j : Party G) (out : Bool) (v : Dig) : Low G Mark :=
  let x := if out then (i, j) else (j, i)
  if j ∈ G.corrupt then do look (.base (.keyed (← s.key i j (κ j)) (.mark l x.1 x.2 v))) else peek (.mark (κ j) l x.1 x.2 v)
def Mid.echo (i : Party G) (κ : Ring G) (j : Party G) (out : Bool) (v : Dig) (e : Vals) : Low G Mac :=
  let x := if out then (i, j) else (j, i)
  if j ∈ G.corrupt then do look (.base (.keyed (← s.key i j (κ j)) (.echo x.1 x.2 v e))) else peek (.echo (κ j) x.1 x.2 v e)
/-- All who sealed on the hash v did so under the label l among the parties S, and party i with the names κ. -/
def Mid.Agrees (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : Prop :=
  ∀ y ∈ s.formed, y.1.2.1 = v → y.1.1 = l ∧ y.2.1 = S ∧ (y.1.2.2 = i → y.2.2 = κ)
def Mid.ask (ideal : Bool) : (x : Point G) → Low G x.Ans
  | .cover l y v i => match s.held.lookup (l, v, i), s.formed.lookup (l, v, i) with
    | some z, some S => if ideal ∧ z.1 = y ∧ s.Out l v S.1 i S.2 then pure z.2 else look (.base (.cover l y v i))
    | _, _ => look (.base (.cover l y v i))
  | .markHash v j i y => match s.formed.find? fun z => z.1.2 = (v, i) with
    | some z => if ideal ∧ (v, j, i) ∈ s.fresh ∧ s.Met z.1.1 v j i (z.2.2 j) then do
        if y = (← s.mark i z.2.2 z.1.1 j false v) then look (.markHash v j i) else look (.base (.markHash v j i y))
      else look (.base (.markHash v j i y))
    | none => look (.base (.markHash v j i y))
  | x => look (.base x)
def Mid.close (ideal : Bool) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) : Low G (Closed × Mid G) := do
  let give ← (others S i).mapM fun j => s.mark i κ l j true v
  let due ← (others S i).mapM fun j => s.mark i κ l j false v
  let m := List.replicate 48 0 ++ m
  let s ← if s.Gave l v i then pure s else do
    let new := ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Met l v j i (κ j)).map (v, ·, i)
    let held ← if ideal ∧ new ≠ [] then (fun c => [((l, v, i), total due, shifted c m)]) <$> look (.cover l v i) else pure []
    pure { s with formed := ((l, v, i), S, κ) :: s.formed, fresh := new ++ s.fresh, held := held ++ s.held }
  let hashes ← if last then ((others S i).zip due).mapM fun y =>
      if ideal ∧ (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else look (.base (.markHash v y.1 i y.2)) else pure []
  let pad ← (s.held.lookup (l, v, i)).elim (look (.base (.cover l (total due) v i))) (pure ·.2)
  pure ((give, hashes, under pad m), s)
/-- The value x has served the other kind of run. -/
def Mid.Crossed (x : Dig) (keyRun : Bool) : Prop := (x, !keyRun) ∈ s.kinds
def Mid.note (x : Dig) (keyRun : Bool) : Mid G := { s with kinds := (x, keyRun) :: s.kinds }
/-- The run key of i and j under the name h. -/
def Mid.runKey (i j : Party G) (h : Option (Handle G)) (rid : Dig) : Low G Dig :=
  if j ∈ G.corrupt then do look (.base (.keyed (← s.key i j h) (.run rid (pairOf i j)))) else peek (.run h rid (pairOf i j))
/-- The name h is that of a stored or spare key, or holds the ciphertext of the draw behind the nonce that rid lists for j. -/
def Mid.Hint (i j : Party G) (h : Option (Handle G)) (rid : Dig) : Prop := ∃ t nonces, (.inl (.rid t nonces), rid) ∈ s.seen ∧
  (j ∉ mates i t ∨ ∃ h' ∈ h, ∃ u, (.inr (.inl (j, u)), nonces j) ∈ s.seen ∧ ((j, u, t, i), h'.from j i) ∈ s.sends)
/-- Party i reads the pads of the context v toward the parties of S under the names κ. -/
def Mid.lay (i : Party G) (κ : Ring G) (v : Dig) (S : Finset (Party G)) : Mid G :=
  { s with lanes := s.lanes ++ (others S i).map fun j => ((v, pairOf i j), κ j) }
def Mid.lane (hid loose : Bool) (rid : Option Dig) (i : Party G) (κ : Ring G) (v : Dig) (j : Party G) : Low G Lane := let p := pairOf i j
  if j ∈ G.corrupt then do look (.base (.keyed (← s.key i j (κ j)) (.pad v p))) else if ¬ hid then peek (.pad (κ j) v p) else do
  let y ← match rid with
    | some rid => if loose ∧ s.named.lookup rid = some v then look (.lane rid p) else look (.pad v p)
    | none => if loose then pure 0 else look (.pad v p)
  if s.lanes.lookup (v, p) = some (κ j) then pure y else (y + ·) <$> peek (.slip (κ j) v p)
def Mid.Serves (v : Dig) (x : Dig ⊕ Finset (Party G) × (ℕ × ℕ) × Bool) : Prop := ∀ y ∈ s.uses, y.1 = v → y.2 = x
def Mid.Closed (v : Dig) (S : Finset (Party G)) : Prop := ∀ j ∈ S \ G.corrupt, (s.spoke.lookup (v, j)).isSome
def Mid.owed (v : Dig) (S : Finset (Party G)) (i : Party G) : Vals := ∑ j ∈ (S \ G.corrupt).erase i, (s.spoke.lookup (v, j)).elim 0 fun z => z.1 - z.2
def Mid.padded (hid loose : Bool) (i : Party G) (κ : Ring G) (v : Dig) (S : Finset (Party G)) (n : ℕ × ℕ) (own : Bool) (m : Vals) : Low G (Vals × Mid G) := do
  let y := m + (← padOf i S (s.lane hid loose none i κ v))
  let s' := { s with uses := (v, .inr (S, n, own)) :: s.uses }
  match s.spoke.lookup (v, i) with
  | some z => pure (leaves S n own i (if loose then z.2 + (y - z.1) else y), s')
  | none => do
    let x := y + s.owed v S i
    let string (u : Lane) : Vals := fun c => if s.Closed v (S.erase i) then
      ((x c).1, if own ∧ ∃ j ∈ (S \ G.corrupt).erase i, Owns S n j c then (nth u c).2 else (x c).2) else nth u c
    let w ← (if loose then string <$> look (.string v i) else pure y : Low G Vals)
    pure (leaves S n own i w, { s' with spoke := ((v, i), y, w) :: s.spoke })
def Mid.want (guard hid ideal loose : Bool) (i : Party G) (κ : Ring G) : (x : Want G) → Low G (x.Ans × Mid G)
  | .ora z => .ask (.inr z) fun y => .ret (y, s)
  | .hash x => (fun y => (y, { s with seen := (.inl x, y) :: s.seen })) <$> look (.base (.hash x))
  | .pub x => (·, s) <$> s.ask ideal x
  | .nonce u => (fun y => (y, { s with seen := (.inr (.inl (i, u)), y) :: s.seen })) <$> look (.nonce i u)
  | .seeds u th => if guard ∧ s.Crossed th false then pure (0, s) else (·, s.note th false) <$> look (.seeds i u th)
  | .runKey j rid => if guard ∧ s.Crossed rid false then pure (0, s) else
      let p := pairOf i j; let s' := { s.note rid false with names := s.names ++ [((rid, p), κ j)] }
      (·, s') <$> if hid ∧ j ∉ G.corrupt ∧ s'.names.lookup (rid, p) = some (κ j) then look (.key rid p) else s.runKey i j (κ j) rid
  | .tag j v e => (·, { s with made := (κ j, i, j, v, e) :: s.made }) <$> s.echo i κ j true v e
  | .check j v e y => if j ∈ G.corrupt ∨ (κ j, j, i, v, e) ∈ s.made then (fun w => (decide (y = w), s)) <$> s.echo i κ j false v e else pure (false, s)
  | .close l v S last m => if guard ∧ ¬ s.Agrees l v S i κ then pure (([], [], []), s) else s.close ideal i κ l v S last m
  | .due v S y => if guard ∧ s.formed.lookup (.view, v, i) ≠ some (S, κ) ∨ ideal ∧ ¬ s.Out .view v S i κ then pure (false, s) else
      (fun l => (decide (y = total l), s)) <$> (others S i).mapM fun j => s.mark i κ .view j false v
  | .expects v j y => if guard ∧ ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.1.erase i ∧ S.2 = κ) ∨ ideal ∧ j ∉ G.corrupt ∧ ¬ s.Met .view v j i (κ j)
      then pure (false, s) else (fun w => (decide (y = w), s)) <$> s.mark i κ .view j false v
  | .deposit rid v S => if guard ∧ ¬ s.Serves v (.inl rid) then pure (0, s) else
      let s := { s.lay i κ v S with uses := (v, .inl rid) :: s.uses, named := if (s.named.lookup rid).isSome then s.named else (rid, v) :: s.named }
      (·, s) <$> padOf i S (s.lane hid loose (some rid) i κ v)
  | .padded v S n own m => if guard ∧ ¬ s.Serves v (.inr (S, n, own)) then pure (0, s) else (s.lay i κ v S).padded hid loose i κ v S n own m
  | .verdict v S n m y => if guard ∧ ¬ (s.Serves v (.inr (S, n, true)) ∧ (s.spoke.lookup (v, i)).isSome) then pure (false, s) else
      let s := s.lay i κ v S
      if loose ∧ ¬ s.Closed v S then pure (false, s) else
      (fun w => (decide (∀ k, Owns S n i k → (y k).2 + ((m + w + if loose then s.owed v S i else 0 : Vals) k).2 = 0), s)) <$>
        padOf i S (s.lane hid loose none i κ v)
def Mid.wish (guard hid ideal loose : Bool) (i : Party G) : (x : Wish G) → Low G (x.Ans × Mid G)
  | .old κ x => s.want guard hid ideal loose i κ x
  | .cts c => (fun y => (y, { s with seen := (.inr (.inr c), y) :: s.seen, took := List.ofFn c ++ s.took })) <$> peek (.base (.cts c))
  | .send u t j => (fun c => let e := s.early || decide ((s.sends.lookup (i, u, t, j)).isNone ∧ c ∈ s.took)
      (c, { s with sends := ((i, u, t, j), c) :: s.sends, early := e })) <$> peek (.sent i u t j)
  | .flow j h rid out => if guard ∧ s.Crossed rid true then pure (0, s) else
      let p := pairOf i j; let x := if out then (i, j) else (j, i); let s := s.note rid true
      if hid ∧ j ∉ G.corrupt then
        if s.truth.lookup (rid, p) = some h ∨ s.truth.lookup (rid, p) = none ∧ (rid, p, h) ∉ s.offs ∧ s.Hint i j h rid then
          (·, { s with truth := s.truth ++ [((rid, p), h)] }) <$> peek (.flow rid x.1 x.2)
        else do pure ((← peek (.flow rid x.1 x.2)) + (← peek (.off h rid x.1 x.2)), { s with offs := (rid, p, h) :: s.offs })
      else do pure (← look (.base (.streams (← s.runKey i j h rid) x.1 x.2)), s)
  | .wide u th => if guard ∧ s.Crossed th true then pure (0, s) else (fun y => (wideOf y, s.note th true)) <$>
      if hid then peek (.wide i u th) else do peek (.base (.wide ((← look (.seeds i u th)) 0)))
def Mid.kem (c : Option (Party G)) : (x : Kem G) → Low G (x.Ans × Mid G)
  | .encaps j m => (fun y => (y, { s with knows := (c, j, y) :: s.knows })) <$> peek (.made j m)
  | .secret j y => if c = some j ∨ (c, j, y) ∈ s.knows then (fun k => (k, { s with learnt := ((j, y), k) :: s.learnt })) <$> peek (.secret j y)
    else pure (0, s)
def Mid.more : (x : More G) → Low G x.Ans
  | .half k i j h => if ((j, h.from i j), k) ∈ s.learnt then peek (.half i j h) else peek (.base (.half k i j h))
  | x => peek (.base x)
def mid (guard hid ideal loose : Bool) : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)
  | .ora z, s | .side z, s => .ask (.inr z) fun y => .ret (y, s)
  | .ask x, s => (·, s) <$> s.ask ideal x
  | .more x, s => (·, s) <$> s.more x
  | .key p, s => pure (if Shut p then 0 else s.keys.1 p, s)
  | .hedge i, s => pure (if i ∈ G.corrupt then s.keys.2 i else 0, s)
  | .kem c x, s => s.kem c x
  | .wish i x, s => s.wish guard hid ideal loose i x
/-- No two inputs of honest calls gave one value, and no ciphertext was taken before it was made. -/
def Mid.Apart : Prop := (∀ a ∈ s.seen, ∀ b ∈ s.seen, a.2 = b.2 → a.1 = b.1) ∧ s.early = false
def staged (G : Setup) (guard hid ideal loose apart : Bool) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (belowLaw G) ((fun K => ((), { keys := K })) <$> sample (unif (Keys G))) (mid guard hid ideal loose) fun b s => pure (b && decide (apart → s.Apart))
abbrev tables (G : Setup) := staged G false false false false false
abbrev logged (G : Setup) := staged G false false false false true
abbrev guarded (G : Setup) := staged G true false false false true
abbrev flowing (G : Setup) := staged G true true false false true
abbrev shut (G : Setup) := staged G true true true false true
abbrev veiled (G : Setup) := staged G true true true true true

/-! ## The books over the game -/
/-- The output in the game, from the adversary's output, the dictionary and the public list of stored shares. -/
abbrev Pick (G : Setup) (α : Type) := Bool → α → Dict G → List (Party G × KeyInfo) → Win
def lastBy (pick : Pick G α) (f : α) (d : Dict G) (same : Bool := false) : Calls G Win := pick same f d <$> stores
def passedOn (G : Setup) : Pick G Claim := fun same f d l =>
  .forged (if f.1 ∈ d.stored then l.findIdx fun x => decide (x.2 = d.key same f.1) else l.length) f.2.1 f.2.2
def unlayerBy (W : Wire G) (pick : Pick G α) : Common.Layer (Start W) (Threshold.Move.Reply (S := layered W)) α Unit (Move.Reply (G := G)) Win :=
  { unlayer W with last := fun f s => Prod.fst <$> (lastBy pick f s.1.2).serve route s.2 }
def booksBy (W : Wire G) (pick : Pick G α) : Common.Layer (Start W) (Threshold.Move.Reply (S := layered W)) α Unit (Call.Ans (G := G)) Win where
  σ := Books W × Dict G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := alone (first W)
  host x s := alone (front x s)
  last f s := alone (lastBy pick f s.2)
def books (W : Wire G) := booksBy W (passedOn G)
def up (p : Cells G α) : Low G α := p.via look
def down (p : X α) : Low G α := p.via fun z => .ask (.inr z) .ret
/-- The draws and hashes under which a move of a key run was made. -/
abbrev Used (G : Setup) := List (Party G × Source × Dig)
/-- The game reads streams, dithers and wide integers as the move names them. In a batch the last part of a stream holds the pad of the deposit. -/
def fed (late : Bool) (u : Shelf G × Used G) (o : Context G) : Mode G (StateT (State G) (Low G)) :=
  let wide : Low G Vals := (o.filter fun o => o.2.2 ∧ (o.1.i, o.1.s, o.2.1) ∉ u.2).elim (down drawWideMask) fun o => wideOf <$> peek (.wide o.1.i o.1.s o.2.1)
  let μ := modeProbed ⟨down, fun _ => wide, fun _ _ => pure, fun a f x s => down (State.padded a f x s)⟩ fun _ _ _ => pure 0
  { μ with
    table := fun w z => o.elim (μ.table w z) fun o => (·, z) <$> each G.n fun a => each G.n fun b => if o.2.2 then peek (.flow o.1.rid a b) else up do
      let y ← if late ∨ ¬ Shut (pairOf a b) then read (.streams o.1.rid a b) else do read (.base (.streams (← read (.key o.1.rid (pairOf a b))) a b))
      if a < b then update y .online <$> read (.lane o.1.rid (a, b)) else pure y
    dither := fun w a z => (o.filter fun o => ¬ o.2.2 ∧ (u.1.sown.lookup o.1).isSome).elim (μ.dither w a z) fun o =>
      (fun v => (nth v, z)) <$> up (each 64 fun c => (ditherAt o.1.i ·.1) <$> (Aid.dither o.1 o.2.1 c).under late u.1) }
def lazyHost (late : Bool) : (x : Call G) → GameState G × Shelf G × Used G → Low G (x.Ans × GameState G × Shelf G × Used G)
  | .inl x, s => (fun r => (r.1, r.2, s.2.1, if x.1.isOra then s.2.2 else ((x.2.filter (·.2.2)).map fun o => (o.1.i, o.1.s, o.2.1)).toList ++ s.2.2)) <$>
      hostLate (fed late s.2 x.2) x.1 s.1
  | .inr (.inl x), s => (fun r => (r.1, s.1, r.2, s.2.2)) <$> up (x.under late s.2.1)
  | .inr (.inr c), s => (·, s) <$> peek c
def lazilyBy (G : Setup) (ver : α → State G → X Bool) (late : Bool) : Game Unit (Call.Ans (G := G)) α :=
  .on (belowLaw G) (pure ((), GameState.init, {}, [])) (lazyHost late) fun o s => down (ver o s.1.2)
def lazily (G : Setup) (late : Bool) := lazilyBy G (KeyOnly.stock false false) late
def Call.marked : Call G → Bool | .inl (x, _) => x.isOra | .inr (.inl (.ask _)) | .inr (.inl (.cell _)) | .inr (.inr _) => true | _ => false

/-! ## Premises on callers -/
/-- The counts of a caller of the service that takes M steps. The premise on names is `Owned`, below. -/
structure Tame (B : Caller (Svc.Ans (G := G))) (M : ℕ) : Prop where
  wishes : Law.Calls (fun | .wish _ (.old _ (.ora _)) => false | .wish .. => true | _ => false) (B ()) ((6 * G.n + 2 ^ 10) * M)
  checks : Law.Calls (· matches .wish _ (.old _ (.check ..))) (B ()) (M * G.n)
  closes : Law.Calls (· matches .wish _ (.old _ (.close ..))) (B ()) M
  dues : Law.Calls (· matches .wish _ (.old _ (.due ..))) (B ()) M
  expects : Law.Calls (· matches .wish _ (.old _ (.expects ..))) (B ()) (128 * M)
  pads : Law.Calls (fun | .wish _ (.old _ (.deposit ..)) | .wish _ (.old _ (.padded ..)) => true | _ => false) (B ()) M
  verdicts : Law.Calls (· matches .wish _ (.old _ (.verdict ..))) (B ()) M
  sized : Law.Calls (fun
    | .wish _ (.old _ (.deposit _ _ S)) => 128 < #S | .wish i (.old _ (.padded _ S n ..)) => 128 < #S ∨ i ∉ S ∨ 2 ^ 21 < n.1 ∨ 2 ^ 21 < n.2
    | .wish i (.old _ (.verdict _ S n ..)) => 128 < #S ∨ i ∉ S ∨ 2 ^ 21 < n.2 ∨ n.2 < 8 * #S | _ => false) (B ()) 0
  draws : Law.Calls (fun | .wish _ (.old _ (.nonce _)) | .wish _ (.old _ (.seeds ..)) | .wish _ (.wide ..) => true | _ => false) (B ()) (2 * M)
  sends : Law.Calls (· matches .wish _ (.send ..)) (B ()) (256 * M)
  cts : Law.Calls (· matches .wish _ (.cts _)) (B ()) M
  kems : Law.Calls (· matches .kem ..) (B ()) M
  narrow : Law.Calls (fun
    | .wish i (.old _ (.close _ _ S ..)) | .wish i (.old _ (.due _ S _)) => i ∈ G.corrupt ∨ 256 < #S | .wish i _ => i ∈ G.corrupt
    | .kem c _ => ∃ i ∈ c, i ∉ G.corrupt | _ => false) (B ()) 0
  short : Law.Calls (fun | .wish _ (.old _ (.close _ _ _ _ m)) => 2 ^ 25 < 48 + m.length | _ => false) (B ()) 0
/-- On each path, a name that party i uses toward another party j holds a ciphertext that i was given by a call of send. -/
def Owned : Served G α → List (Party G × Party G × Ct) → Prop
  | .ret _, _ => True
  | .draw p k, l => ∀ b ∈ p.support, Owned (k b) l
  | .ask (.wish i (.send u t j)) k, l => ∀ c, Owned (k c) ((i, j, c) :: l)
  | .ask (.wish i (.old κ x)) k, l => (∀ j ∈ peers i x, ∀ h ∈ κ j, j ≠ i ∧ (i, j, h.from i j) ∈ l) ∧ ∀ r, Owned (k r) l
  | .ask (.wish i (.flow j h rid out)) k, l => (∀ h' ∈ h, j ≠ i ∧ (i, j, h'.from i j) ∈ l) ∧ ∀ r, Owned (k r) l
  | .ask _ k, l => ∀ r, Owned (k r) l
def Named (B : Caller (Svc.Ans (G := G))) : Prop := Owned (B ()) []
structure Blind (B : Unit → Calls G Win) (M : ℕ) : Prop where
  cells : Law.Calls (fun
    | .inr (.inl (.cell (.key ..))) | .inr (.inl (.cell (.bindKey ..))) | .inr (.inl (.cell (.streams ..))) | .inr (.inl (.cell (.seeds ..)))
    | .inr (.inl (.cell (.bindSeed ..))) | .inr (.inl (.cell (.dither ..))) | .inr (.inl (.cell (.base (.bindSeed ..))))
    | .inr (.inl (.cell (.base (.dither ..)))) | .inr (.inl (.cell (.lane ..))) | .inr (.inl (.cell (.spare ..))) => true
    | .inr (.inl (.cell (.base (.streams _ a b)))) => Shut (pairOf a b) | .inr (.inl (.cell (.base (.bindKey _ _ p)))) => Shut p | _ => false) (B ()) 0
  rids : Few (fun | .inl (_, some (x, _, false)) => some x.rid | .inr (.inl (.bindKey rid _)) | .inr (.inl (.showKey rid _)) => some rid | _ => none) (B ()) ∅ M
  sown : Few (fun | .inr (.inl (.bindSeed x _)) => some x | _ => none) (B ()) ∅ M

/-! ## The steps of the proof -/
def Opens : Prop := ∀ (G : Setup) (W : Wire G) A, forgery W A ≤ (keyed G).chance ((world W).run A)
/-- Spare keys and hedges, draws, secrets, the secrets of honest ciphertexts and pair keys are hidden, and a tag passes only if it was made. -/
def ToTables : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) (v : Gains) M, Mono v → v.Bounds Svc.marked B → Tame B M → Named B →
  Near ((keyed G).chance B) ((tables G).chance B) (4 * v.hideX 1 (own G M) (secrets G M / 2 ^ 512) + v.hideX 1 (own G M) (1 / 2 ^ 256))
    (4 * v.hideE 1 (own G M) (secrets G M / 2 ^ 512) + v.hideE 1 (own G M) (1 / 2 ^ 256) + 4 * secrets G M ^ 2 / 2 ^ 513 +
      2 ^ 17 * M ^ 2 / 2 ^ 256 + M * G.n / 2 ^ 256)
def ToLogged : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) (v : Gains) M, Mono v → v.Bounds Svc.marked B → Tame B M →
  (tables G).chance B ≤ (logged G).chance B + v.collide 1 (own G M) (1 / 2 ^ 512) + 2 ^ 8 * M ^ 2 * G.n / 2 ^ 512
def ToGuarded : Prop := ∀ (G : Setup) (W : Wire G) A, (logged G).chance ((world W).run A) ≤ (guarded G).chance ((world W).run A)
/-- Run keys of key runs and seeds of wide integers are hidden, and tables are named anew. -/
def ToFlowing : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) (v : Gains) M, Mono v → v.Bounds Svc.marked B → Tame B M → Named B →
  Near ((guarded G).chance B) ((flowing G).chance B) (2 * v.hideX 1 (own G M) (secrets G M / 2 ^ 512))
    (2 * v.hideE 1 (own G M) (secrets G M / 2 ^ 512) + 2 * secrets G M ^ 2 / 2 ^ 513)
def ToShut : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) (v : Gains) M, Mono v → v.Bounds Svc.marked B → Tame B M →
  Near ((flowing G).chance B) ((shut G).chance B) (v.freshX 1 (own G M) M (1 / 2 ^ 384) + v.hideX 1 (own G M) (1 / 2 ^ 384))
    (v.freshE 1 (own G M) M (1 / 2 ^ 384) + v.hideE 1 (own G M) (1 / 2 ^ 384))
/-- Pads of honest pairs give way to strings, a verdict fails before its context is closed, and the first context of a deposit reads
pads by identifier. -/
def ToVeiled : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) M, M ≤ 2 ^ 64 → Tame B M → (shut G).chance B ≤ (veiled G).chance B + M / 2 ^ 183
def ToBooks : Prop := ∀ (G : Setup) (W : Wire G) A M, Room G M → Sends Threshold.Move.isOracle A M →
  (veiled G).chance ((world W).run A) ≤ (lazily G false).chance ((books W).run A)
def ToNames : Prop := ∀ (G : Setup) (B : Unit → Calls G Win) (v : Gains) M, Mono v → v.Bounds Call.marked B → Blind B M →
  Near ((lazily G false).chance B) ((lazily G true).chance B) (2 * v.hideX 1 0 (secrets G M / 2 ^ 512))
    (2 * v.hideE 1 0 (secrets G M / 2 ^ 512) + 2 * secrets G M ^ 2 / 2 ^ 513)
def ToGame : Prop := ∀ (G : Setup) (W : Wire G) A, G.Ok → (lazily G true).chance ((books W).run A) ≤ late W A
end MoulinHelped.Sealed.Keys

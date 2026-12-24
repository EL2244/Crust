import KeyMoves.Bytes.Statement.Loads

/-! # Moves of a key on bytes: both worlds

The environment gets the public keys of the honest places. It makes acts of the table game, each with signatures and tags, and it calls the hashes and `F`.
It may have any signature of a line tested, as a judge does.
In the *real* world encapsulations and signatures are those of the suite. In the *ideal* world the simulator runs the same code on keys of zeros. It draws
uniform secrets for encapsulations toward lines outside `C`, and it lets a signature under the key of an honest place count only if this place has made one
on this digest. It names points, seeds and pieces once, and the functionality answers the reads of the signer as in the table game.

**Not covered:** keys and tags of 32 bytes beside digests of 64. Here all have one size, which the term for collisions reads, so the term `2 Q 2^-256` of
Lemma 2 of proofs/key-moves-by-rows.md is not reached, and a stream of keys has a key of its own. Slots are counted by nonces and not by kept ciphertexts. Places get their settings before
the game. The chain and the publication of genesis are trusted acts with no bytes. Hash trees and paths of round 0, the hedge, caches, tests of form on keys,
encodings of inputs, quantum calls, names, progress, and all that `Statement.Claims` lists as ideal are left out. Bits of disputes and claims in answers follow from what the environment has seen. -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open GyreHelped.Links (eachOf Nil)
open GyreHelped.Links.Kem (Ask Client opener)
variable {T : Sorts} (F : Frame T)

/-- A move: an act with its proofs, or a call of an oracle. -/
inductive Move | act (x : Act (On T)) (ev : Proofs) | str (o : Ora T) | val (key d : ℕ) | weights (d : ℕ)
  | check (K : Com (On T)) (j : ℕ) (w : Word (On T)) (σ : ℕ)
abbrev Answer := Option (List (Val (On T)) × List ℕ)
abbrev Network (α : Type) := Public → Prog (@Move T) (fun _ => @Answer T) α
/-- A message holds strings only. -/
def Wire : Act (On T) → Prop :=
  let key (x : Key (On T)) := x = .own (bits x); let ct (c : Ct (On T)) := c.target = 0 ∧ key c.secret
  let hash (h : Seal (On T)) := ∃ d, h = .honest (.own d); let wrap (w : Wrap (On T)) := w.stream = .own 0 ∧ ∀ x ∈ w.keys, key x
  fun
  | .hear _ _ _ leaf => ∀ l, ct (leaf l).ct ∧ key (leaf l).half ∧ key (leaf l).tagKey
  | .roots _ _ part => ∀ g, wrap (part g)
  | .bind _ _ seeds _ => ∀ i, key (seeds i)
  | .openCoin _ _ h => ∀ j u, hash (h j u)
  | .answer _ q => ct q.ct
  | .file _ _ a => (∀ c ∈ a.ct, ct c) ∧ ∀ y ∈ a.cells, wrap y.2.2
  | .testCell _ s .. | .mend _ s .. => ∀ y ∈ s.seals, ∀ z ∈ y.2, hash z.2
  | _ => True

variable {F} (P : Public) (C : Picks (On T)) (k : ℕ → T.V)
def seedAt (st : State (On T)) (p su : ℕ) (U : Finset ℕ) : Code F (Setup (On T) × Layout) := do
  let (s, j, y) ← admitted st p su; guard (U ∈ y.family ∧ j ∉ U); pure (s, y)
/-- A step of the table game that calls no oracle. -/
def same (c : KeyMoves.Step (On T)) : Step F := (fun r => (r.1, [], r.2)) <$> need (val 0 c)
/-- One step of the honest places. -/
def step (x : Act (On T)) (ev : Proofs) (st : State (On T)) : Step F := match x with
  | .enter p K j => enter P st p K j | .keepFirst p g => keepFirst C k st p g | .badPoint p g j => badPoint P C k st p g j | .publish σ G => publish P st σ G
  | .invite p v new => invite P st p v new | .hear p n l x => hear P st ev p n l x | .openCoins p n l => openCoins P st ev p n l
  | .takeTask p n t => takeTask st p n t | .disclose p n => disclose st p n | .complain p n l => complain st p n l
  | .send p n => send st p n | .roots p n x => roots st ev p n x | .accept p n l => accept st p n l | .admit p kind L h l => admit st ev p kind L h l
  | .deal p n => deal st p n | .bind p n s x => bind st p n s x | .openCoin p n h => openCoin st ev p n h | .combine p n c => combine st p n c
  | .commit p n c x => commit st p n c x | .openShare p n => openShare st ev p n | .echoShare p n c => echoShare st ev p n c
  | .passOffset p n c => passOffset st ev p n c | .confirm p n => confirm st p n | .store p n o Q => store st ev p n o Q
  | .ask p K j l => askLine P st p K j l | .answer p q => answer P st p q | .file p n a => file P st ev p n a
  | .testCell p s X j => testCell st p s X j | .mend p s X Q => mend st p s X Q
  | .bare p R su => bare st p R su | .vouch p R su c => vouch st p R su c | .holdBare p R su s r Q => holdBare st ev p R su s r Q
  | .drawSalt p R su => drawSalt st p R su | .sendTerm p o => sendTerm st p o | .sendVerdict p n e => sendVerdict st p n e
  | .testVerdict p n s => testVerdict st p n s | .holdPadded p o e Q => holdPadded st ev p o e Q
  | .look .. | .unwrap .. | .openSeal .. | .weights .. => failure
  | .sign p n body => do let (K, j) ← seat st p; pure ([], [← sign p (.claim K j (.other n) body)], st)
  | .piece p kid U => do
    let w ← need ((st.place p).works kid); let (s, _) ← seedAt st p w.su U
    pure ([ofVec w.shift, ofVec (← value (s.node U) (.seed w.su U w.use)).1.1], [], st)
  | .stream p su U use => do let (s, _) ← seedAt st p su U; guard (Readable F.design C s U use); pure ([← value (s.node U) (.seed su U use)], [], st)
  | .link p su l n => do
    let (s, j, _) ← admitted st p su; guard (l ∈ s.L.erase j); pure ([← value (s.pair l) (.link su (min j l) (max j l) (.other n))], [], st)
  | .showSeed p su U => do let (s, _) ← seedAt st p su U; guard (¬ bad P F s.K ∩ s.L ⊆ U); pure ([], [bits (s.node U)], st)
  | x => same (KeyMoves.step F.design C k x st)

/-! ## The simulator's names and the functionality -/
def namedPoints (st : State (On T)) (K : Com (On T)) (G : Genesis (On T)) (row : Stored (On T)) : Code F (ℕ → T.V) := let R := F.rings K.setting.profile
  match row.row with
  | none => pure fun u => if u ∈ C.plus K then poly (((st.births G.key).map (·.zero)).getD []) (R.pt u) else 0
  | some (_, s) => do
    let J := least (K.f + 1) (s.set \ C.plus K)
    let cells ← ((rising (C.plus K)).flatMap fun u => (rising J).map (u, ·)).mapM fun z => do
      pure (z, (st.bound.lookup (← saltOf (((owner P F K z.2).map (·.val)).getD 0) s.rid K z.1)).getD 0)
    pure fun u => if u ∈ C.plus K then s.offset + (R.through J (fun j => (cells.lookup (u, j)).getD 0) 0).1 else 0
def namedSeeds (F : Frame T) (st : State (On T)) (su : ℕ) (s : Setup (On T)) (U : Finset ℕ) : Key (On T) :=
  (((rising (s.L \ (bad P F s.K ∪ U))).head?.bind (st.past.accepted su)).map (·.node U)).getD (.own 0)
def ownValue (w : Word (On T)) : Code F (Val (On T)) := do ask (.val (none, ← hash w))
def idealStep (x : Act (On T)) (ev : Proofs) (z : State (On T) × Named (On T)) : Code F (List (Val (On T)) × List ℕ × State (On T) × Named (On T)) :=
  let st := z.1; let nm := z.2
  match x with
  | .point p name => do
    let (K, j, G) ← member st p; let row ← need ((st.place p).rows.lookup name); let R := F.at p
    let y := (nm.points name).getD (← namedPoints P C st K G row)
    pure ([ofVec (R.through (insert 0 (C.plus K)) (fun u => if u = 0 then k G.key else y u) (R.pt j))], [],
      st, { nm with points := update nm.points name (some y) })
  | .piece p kid U => do
    let (_, _, G) ← member st p; let w ← need ((st.place p).works kid); let (s, y) ← seedAt st p w.su U
    let star := C.star F.design s.K s.kind s.L; let seeds := (nm.seeds w.su).getD (namedSeeds P F st w.su s); let known := y.members.filter (· ≠ star)
    let now ← known.mapM fun X => (X, ·.1.1) <$> value (seeds X) (.seed w.su X w.use)
    let (shift, piece) := (nm.pieces kid).getD (w.shift, fun X => (now.lookup X).getD 0)
    pure ([ofVec shift, ofVec (if U = star then k G.key - shift - (known.map piece).sum else piece U)], [],
      st, { nm with seeds := update nm.seeds w.su (some seeds), pieces := update nm.pieces kid (some (shift, piece)) })
  | .stream p su U use => do
    let (s, _) ← seedAt st p su U; guard (Readable F.design C s U use); let seeds := (nm.seeds su).getD (namedSeeds P F st su s)
    let v ← match use with
      | .other _ => if bad P F s.K ∩ s.L ⊆ U then ownValue (.seed su U use) else value (seeds U) (.seed su U use)
      | _ => value (seeds U) (.seed su U use)
    pure ([v], [], st, { nm with seeds := update nm.seeds su (some seeds) })
  | .link p su l n => do
    let (s, j, _) ← admitted st p su; guard (l ∈ s.L.erase j); let w := Word.link su (min j l) (max j l) (.other n)
    pure ([← if l ∈ bad P F s.K then value (s.pair l) w else ownValue w], [], z)
  | x => (fun r => (r.1, r.2.1, r.2.2, nm)) <$> step P C 0 x ev st

/-- A world: moves over the steps `f`, under the keys that were handed in. -/
def world {σ : Type} (f : (ℕ → T.V) → Act (On T) → Proofs → σ → Code F (List (Val (On T)) × List ℕ × σ)) (m : @Move T) (z : σ × (ℕ → T.V)) :
    Prog (Call F) Call.Ans (@Answer T × σ × (ℕ → T.V)) := match m with
  | .act x ev => let k := match x with | .bear g _ key => update z.2 g key | _ => z.2
    if Wire x then (fun r => r.elim (none, z) fun r => (some (r.1, r.2.1), r.2.2, k)) <$> (f k x ev z.1).run else pure (none, z)
  | .str (.own ..) => pure (none, z)
  | .str o => (fun s : Fin (2 ^ F.bits) => (some ([], [s.val]), z)) <$> call (R := Call.Ans) (.str o)
  | .val key d => (fun v => (some ([v], []), z)) <$> call (R := Call.Ans) (Call.val (F := F) (some (.own key), d))
  | .weights d => (fun v => (some ([v], []), z)) <$> call (R := Call.Ans) (Call.val (F := F) (some .common, d))
  | .check K j w σ => (fun r => (if r = some true then some ([], []) else none, z)) <$> (signed (fun _ => σ) K j w).run
variable (C : Public → Picks (On T))
def realCode {α : Type} (A : @Network T α) (P : Public) : Prog (Call F) Call.Ans α := Prod.fst <$> (A P).serve (world (step P (C P))) ({}, 0)
/-- The premises of `NotLost` hold at the end of the real world, and its claim fails. -/
def lostCode (A : @Network T Unit) (P : Public) : Prog (Call F) Call.Ans Prop := (fun r => let st := r.2.1
  ∃ σ G, st.gens σ = some G ∧ G.first.setting = σ ∧ G.first.Ok F.design ∧ (∀ K ∈ voters G.first (st.chain σ), K.setting = σ) ∧
    (∀ K, K = G.first ∨ (σ, K) ∈ st.past.triggers → #(K.all.filter fun j => ¬ Sound P st F K j) ≤ K.f) ∧
    ¬ ∃ K, (K = G.first ∨ (σ, K) ∈ st.past.triggers ∧ K ∈ voters G.first (st.chain σ)) ∧
      (∀ j, ∀ p ∈ owner P F K j, Sound P st F K j → (st.place p).gone = false) ∧ ∃ R Q, Q ⊆ K.all ∧ K.f + 1 ≤ #Q ∧ ∀ j ∈ Q, Sound P st F K j ∧
        ∃ p ∈ owner P F K j, ∃ v, (st.place p).seat = some (K, j) ∧ (st.place p).Holds R G.key v) <$> (A P).serve (world (step P (C P))) ({}, 0)
def idealCode {α : Type} (A : @Network T α) (P : Public) : Prog (Call F) Call.Ans α := Prod.fst <$> (A P).serve (world (idealStep P (C P))) (({}, {}), 0)

end KeyMoves.Bytes

import KeyMoves.Statement.Loads

/-! # Moves of a key on rows: the real and the ideal world

The *environment* plays the network, all coordinators and the named places, in any order of acts. It also stands for the honest code of the signer, so it
reads points, pieces of working keys and streams at honest places. It hands in each key at its birth, so it can run a key
generation on the streams of a set-up. Corruption is static, no process is copied, and nothing is read at a place after it has erased.

Two duties fall on the signer. No label of the signer (`other n`) equals a label of a load. And it reads a stream of a load under the seed of `C⁺` as a piece only.

In the ideal world the simulator runs the same code on keys of zeros. At the first read it names points, pieces and seeds, once, and the functionality answers
the reads of the signer from these, from the keys `k g` and from a table of its own. In the sources below, text is proofs/key-moves-by-rows.md and specification
is specs/moulin-majority-ahead.md.

| Acts | Steps | Source |
|-|-|-|
| `enter`, `bear`, `keepFirst`, `badPoint`, `publish`, `takeGenesis` | lists, the first key and genesis | text, section 1 |
| `invite`, `hear`, `openCoins`, `takeTask`, `disclose`, `complain` | rounds 0 and 1, disputes, the task, disclosure and complaints | specification, sections 2, 3 and 10 |
| `send`, `roots`, `accept`, `admit`, `dropSetup` | (U1) to (U4), and a drop | text, section 3 |
| `deal` to `store` | rounds 2 to 10 of a resharing | specification, section 5 |
| `ask`, `answer`, `file`, `testCell`, `mend` | requests, claims and repairs | specification, section 6 |
| `bare`, `vouch`, `holdBare` | (L1), (L2) and the certificate | text, section 4 |
| `drawSalt` to `holdPadded` | the padded load | text, section 4 |
| `grow`, `see`, `erase`, `restart`, `lose` | the chain, rule (R5) and faults | text, section 5 |
| `look`, `unwrap`, `openSeal`, `weights` | reads of the adversary | the table game |
| `sign` to `showSeed` | reads and signatures of the signer | none | -/
namespace KeyMoves
open Finset Function Common
variable (T : Sorts)

inductive Act
  | enter (p : Place) (K : Com T) (j : ℕ) | bear (g : ℕ) (b : Birth T) (key : T.V) | keepFirst (p g : ℕ) | badPoint (p g j : ℕ)
  | publish (σ : Setting T) (G : Genesis T) | takeGenesis (p : Place)
  | invite (p : Place) (v : Invite T) (new : Bool) | hear (p n : ℕ) (list : List (Role × Nonce)) (leaf : Role → Leaf T)
  | openCoins (p n : ℕ) (l : Role) | takeTask (p n : ℕ) (t : Task T) | disclose (p n : ℕ) | complain (p n : ℕ) (l : Role)
  | send (p n : ℕ) | roots (p n : ℕ) (part : ℕ → Wrap T) | accept (p n : ℕ) (list : List ((ℕ × ℕ) × T.Name))
  | admit (p : Place) (kind : Kind) (L : Finset ℕ) (heard : T.Name) (list : List ((ℕ × ℕ) × T.Name)) | dropSetup (p : Place) (su : T.Name)
  | deal (p n : ℕ) | bind (p n : ℕ) (seeds : ℕ → Key T) (got : ℕ → List (Cell T) × T.B) | openCoin (p n : ℕ) (hash : ℕ → ℕ → Seal T)
  | combine (p n : ℕ) (c : List T.B) | commit (p n : ℕ) (c : List T.B) (row : ℕ → List T.B) | openShare (p n : ℕ)
  | echoShare (p n : ℕ) (c : List T.V) | passOffset (p n : ℕ) (c : List T.V) | confirm (p n : ℕ) | store (p n : ℕ) (offset : T.V) (Q : Finset ℕ)
  | ask (p : Place) (K : Com T) (j : ℕ) (names : List T.Name) | answer (p : Place) (q : Request T) | file (p n : ℕ) (a : Answer T)
  | testCell (p : Place) (s : Sheet T) (C : Finset ℕ) (j : ℕ) | mend (p : Place) (s : Sheet T) (C Q : Finset ℕ)
  | bare (p : Place) (R su : T.Name) | vouch (p : Place) (R su : T.Name) (c : List T.V)
  | holdBare (p : Place) (R su : T.Name) (shift : T.V) (rest : T.Name) (Q : Finset ℕ)
  | drawSalt (p : Place) (R su : T.Name) | sendTerm (p : Place) (o : Order T) | sendVerdict (p : Place) (name : T.Name) (e : T.V)
  | testVerdict (p : Place) (name : T.Name) (sum : T.B) | holdPadded (p : Place) (o : Order T) (e : T.V) (Q : Finset ℕ)
  | grow (σ : Setting T) (b : Block T) | see (p n : ℕ) | erase (p : Place) (K : Com T) (R : T.Name) (Q : Finset ℕ)
  | restart (p : Place) | lose (p : Place) (R : T.Name)
  /-- The adversary reads the table under a key that it knows, and opens keys under a stream and cells under a salt that it knows. It reads the weights
  for a request and a reply only after the honest salts in it were drawn. -/
  | look (key : Key T) (w : Word T) | unwrap (w : Wrap T) | openSeal (salt : Key T) | weights (o : Order T) (e : T.V)
  /-- The signer signs under tags of its own. It reads a point, a piece of a working key with the shift, and streams under its own labels. It may also
  read each stream of a load under each seed but that of `C⁺`, and show each seed that a line of `C` holds. -/
  | sign (p n : ℕ) (body : T.Name) | point (p : Place) (R : T.Name) | piece (p : Place) (kid : T.Name) (U : Finset ℕ)
  | stream (p : Place) (su : T.Name) (U : Finset ℕ) (use : Use T) | link (p : Place) (su : T.Name) (l n : ℕ)
  | showSeed (p : Place) (su : T.Name) (U : Finset ℕ)
/-- A refusal, or the values that the step shows with all logs. -/
abbrev Reply := Option (List (Val T) × Logs T)
abbrev Environment (α : Type) := Prog (Act T) (fun _ => Reply T) α

variable {T} (D : Design T) (C : Picks T) (k : ℕ → T.V)
/-- A member of the family of an admitted set-up whose seed this place holds. -/
def State.seed (st : State T) (p : Place) (su : T.Name) (U : Finset ℕ) : Code T (Setup T × Layout) := do
  let (s, j, y) ← st.admitted D p su; guard (U ∈ y.family ∧ j ∉ U); pure (s, y)
/-- The environment reads a stream of a load under no seed of `C⁺`. -/
abbrev Readable (s : Setup T) (U : Finset ℕ) : Use T → Prop | .other _ => True | _ => U ≠ C.star D s.K s.kind s.L
instance (s : Setup T) (U : Finset ℕ) (use : Use T) : Decidable (Readable D C s U use) := by cases use <;> infer_instance

/-- One step of the honest places under the keys `k`. -/
def step (x : Act T) (st : State T) : Step T := match x with
  | .enter p K j => enter D st p K j | .bear g b _ => bear D st g b | .keepFirst p g => keepFirst D C k st p g
  | .badPoint p g j => badPoint D C k st p g j | .publish σ G => publish D st σ G | .takeGenesis p => takeGenesis D st p
  | .invite p v new => invite D st p v new | .hear p n l x => hear D st p n l x | .openCoins p n l => openCoins D st p n l
  | .takeTask p n t => takeTask D st p n t | .disclose p n => disclose D st p n | .complain p n l => complain D st p n l
  | .send p n => send D st p n | .roots p n x => roots D st p n x | .accept p n l => accept D st p n l
  | .admit p kind L h l => admit D st p kind L h l | .dropSetup p su => dropSetup D st p su
  | .deal p n => deal D st p n | .bind p n s x => bind D st p n s x | .openCoin p n h => openCoin D st p n h
  | .combine p n c => combine D st p n c | .commit p n c x => commit D st p n c x | .openShare p n => openShare D st p n
  | .echoShare p n c => echoShare D st p n c | .passOffset p n c => passOffset D st p n c | .confirm p n => confirm D st p n
  | .store p n o Q => store D st p n o Q
  | .ask p K j l => ask D st p K j l | .answer p q => answer D st p q | .file p n a => file D st p n a | .mend p s X Q => mend D st p s X Q
  | .testCell p s X j => testCell D st p s X j
  | .bare p R su => bare D st p R su | .vouch p R su c => vouch D st p R su c | .holdBare p R su s r Q => holdBare D st p R su s r Q
  | .drawSalt p R su => drawSalt D st p R su | .sendTerm p o => sendTerm D st p o | .sendVerdict p n e => sendVerdict D st p n e
  | .testVerdict p n s => testVerdict D st p n s | .holdPadded p o e Q => holdPadded D st p o e Q
  | .grow σ b => grow st σ b | .see p n => see D st p n | .erase p K R Q => erase D st p K R Q | .restart p => restart st p | .lose p R => lose st p R
  | .look key w => do guard (st.Knows D key ∧ (w matches .weights _) = false); pure ([← read D key w], st)
  | .openSeal salt => do guard (st.Knows D salt); pure ((st.bound.filter (·.1 = salt)).map (ofCell ·.2), st)
  | .weights o e => do
    guard (∀ nc ∈ o.salts, D.named nc.1 = true ∨ nc.2 < (st.place nc.1).count); pure ([← read D .common (.weights (D.H (.chain (D.H (.order o)) e)))], st)
  | .showSeed p su U => do let (s, _) ← st.seed D p su U; guard (¬ s.K.bad D ∩ s.L ⊆ U); pure ([], st.show [s.node U])
  | .unwrap w => do guard (w ∈ st.logs.wraps ∧ st.Knows D w.stream); pure ([], st.show w.keys)
  | .sign p n body => do let (K, j) ← st.seat D p; pure ([], st.sign D p [.claim K j (.other n) body])
  | .point p R => do let _ ← st.member D p; let row ← some? ((st.place p).rows.lookup R); pure ([ofVec row.point], st)
  | .piece p kid U => do
    let w ← some? ((st.place p).works kid); let (s, _) ← st.seed D p w.su U
    pure ([ofVec w.shift, ofVec (← read D (s.node U) (.seed w.su U w.use)).1.1], st)
  | .stream p su U use => do let (s, _) ← st.seed D p su U; guard (Readable D C s U use); pure ([← read D (s.node U) (.seed su U use)], st)
  | .link p su l n => do
    let (s, j, _) ← st.admitted D p su; guard (l ∈ s.L.erase j); pure ([← read D (s.pair l) (.link su (min j l) (max j l) (.other n))], st)

/-! ## What the simulator names. It reads its own state and no key `k g`. -/
/-- The points of `C⁺` on a sharing: those that were named at birth, or the offset plus `M(u, 0)`, from the cells that `f + 1` lines outside `C⁺` bound for `u`. -/
def namedPoints (st : State T) (K : Com T) (G : Genesis T) (row : Stored T) (u : ℕ) : T.V := let R := D.rings K.setting.profile
  if u ∉ C.plus K then 0 else match row.row with
  | none => poly (((st.births G.key).map (·.zero)).getD []) (R.pt u)
  | some (_, s) => s.offset + (R.through (least (K.f + 1) (s.set \ C.plus K))
      (fun j => (st.bound.lookup (saltOf D ((K.line j).getD (0, 0)).1 s.rid K u)).getD 0) 0).1
/-- The seed of a member, as the least member outside `C_K` that holds it wrote it at Accept. -/
def namedSeeds (st : State T) (su : T.Name) (s : Setup T) (U : Finset ℕ) : Key T :=
  (((rising (s.L \ (s.K.bad D ∪ U))).head?.bind (st.past.accepted su)).map (·.node U)).getD (.own 0)

/-! ## The functionality -/
variable (T) in
/-- What was named, once for each name. -/
structure Named where
  points : T.Name → Option (ℕ → T.V) := fun _ => none
  seeds : T.Name → Option (Finset ℕ → Key T) := fun _ => none
  pieces : T.Name → Option (T.V × (Finset ℕ → T.V)) := fun _ => none
/-- The private table. -/
def readOwn (w : Word T) : Code T (Val T) := OptionT.lift (call (R := fun _ => Val T) (none, D.H w))
/-- One step of the ideal world. A point is the one that the key and the named points of `C⁺` fix at degree `f`. The piece of `C⁺` is the key less the shift
and all other pieces. Streams of the signer come from the private table for each member over `C ∩ L` and each pair outside `C`. -/
def idealStep (x : Act T) (z : State T × Named T) : Code T (List (Val T) × State T × Named T) := let st := z.1; let nm := z.2
  match x with
  | .point p name => do
    let (K, j, G) ← st.member D p; let row ← some? ((st.place p).rows.lookup name); let R := D.at p
    let y := (nm.points name).getD (namedPoints D C st K G row)
    pure ([ofVec (R.through (insert 0 (C.plus K)) (fun u => if u = 0 then k G.key else y u) (R.pt j))],
      st, { nm with points := update nm.points name (some y) })
  | .piece p kid U => do
    let (_, _, G) ← st.member D p; let w ← some? ((st.place p).works kid); let (s, y) ← st.seed D p w.su U
    let star := C.star D s.K s.kind s.L; let seeds := (nm.seeds w.su).getD (namedSeeds D st w.su s); let known := y.members.filter (· ≠ star)
    let now ← known.mapM fun X => (X, ·.1.1) <$> read D (seeds X) (.seed w.su X w.use)
    let (shift, piece) := (nm.pieces kid).getD (w.shift, fun X => (now.lookup X).getD 0)
    pure ([ofVec shift, ofVec (if U = star then k G.key - shift - (known.map piece).sum else piece U)],
      st, { nm with seeds := update nm.seeds w.su (some seeds), pieces := update nm.pieces kid (some (shift, piece)) })
  | .stream p su U use => do
    let (s, _) ← st.seed D p su U; guard (Readable D C s U use); let seeds := (nm.seeds su).getD (namedSeeds D st su s)
    let v ← match use with
      | .other _ => if s.K.bad D ∩ s.L ⊆ U then readOwn D (.seed su U use) else read D (seeds U) (.seed su U use)
      | _ => read D (seeds U) (.seed su U use)
    pure ([v], st, { nm with seeds := update nm.seeds su (some seeds) })
  | .link p su l n => do
    let (s, j, _) ← st.admitted D p su; guard (l ∈ s.L.erase j); let w := Word.link su (min j l) (max j l) (.other n)
    pure ([← if l ∈ s.K.bad D then read D (s.pair l) w else readOwn D w], z)
  | x => (fun r => (r.1, r.2, nm)) <$> step D C 0 x st

/-- A step as a host: a refusal keeps the state. -/
def host {σ : Type} (logs : σ → Logs T) (f : Act T → σ → Code T (List (Val T) × σ)) (x : Act T) (s : σ) : Tab T (Reply T × σ) :=
  (fun r => r.elim (none, s) fun r => (some (r.1, logs r.2), r.2)) <$> (f x s).run
/-- Both worlds under the keys `k`. -/
def real := host State.logs (step D C k)
def ideal := host (fun z : State T × Named T => z.1.logs) (idealStep D C k)
/-- The world under the keys that the environment has handed in so far. -/
def keyed {σ : Type} (h : (ℕ → T.V) → Act T → σ → Tab T (Reply T × σ)) (x : Act T) (z : σ × (ℕ → T.V)) : Tab T (Reply T × σ × (ℕ → T.V)) :=
  let k := match x with | .bear g _ key => update z.2 g key | _ => z.2
  (fun r => (r.1, r.2, if r.1.isSome then k else z.2)) <$> h k x z.1
/-- The result and the last state, with a uniform entry at each position of the table. -/
noncomputable def play {σ α : Type} (h : Act T → σ → Tab T (Reply T × σ)) (s : σ) (A : Environment T α) : PMF (α × σ) :=
  lazy (fun _ => unif (Val T)) (A.serve h s) fun _ => none
/-- A host that also records each act with the state before it. -/
def noting {σ : Type} (h : Act T → σ → Tab T (Reply T × σ)) (x : Act T) (z : σ × List (Act T × σ)) : Tab T (Reply T × σ × List (Act T × σ)) :=
  (fun r => (r.1, r.2, (x, z.1) :: z.2)) <$> h x z.1
/-- A course of the real world gives the result, the last state with the keys, and the record. -/
abbrev course {α : Type} (A : Environment T α) := A.serve (noting (keyed (real D C))) (({}, 0), [])
/-- All states of a course, the last one first. -/
def statesOf {α : Type} (b : α × (State T × (ℕ → T.V)) × List (Act T × State T × (ℕ → T.V))) : List (State T) := b.2.1.1 :: b.2.2.map (·.2.1)

end KeyMoves

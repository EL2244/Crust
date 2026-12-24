import Graupel.Statement.Problems
import Graupel.Statement.Resharing.Game
/-! # Graupel across resharing: the problems on keys, and the reductions to them

The parties' code calls its key stores, so the game is a layer of players over the key stores. The reductions to
ML-KEM and to the PRF change the stores alone. One definition, vault, gives the stores at each level: a key is a value or
the name of a hidden key. A capsule is an ML-KEM ciphertext. Through the layer players, each reduction of this file runs
the dealer and the honest parties' steps, with one run of the evaluator for each machine and block. -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Nothing Closed odds)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z α β : Type} {V : Z → Type}

/-! ## The problems -/
/-- The calls of the problem on ML-KEM: make a capsule for the machine `s`, or open the capsule `c` under its key. -/
inductive KemCall (L : Line) (CT : Type) | enc (s : Seat L) | dec (s : Seat L) (c : CT)
/-- A capsule with its key, or the key of a capsule. -/
abbrev KemCall.Ans : KemCall L CT → Type | enc _ => CT × Key | dec .. => Key
variable (L kem) in
/-- ML-KEM with a key for each machine and many capsules. In the ideal game a capsule comes with a uniform key, which
decapsulation of this capsule returns, and the caller loses if two capsules are equal. This is IND-CCA security for many
keys, together with the chances that an honest capsule fails or repeats. -/
def kems (real : Bool) : Game (Seat L → kem.EK) (KemCall.Ans (L := L) (CT := kem.CT)) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim)
    ((fun k => (fun s => (k s.1 s.2).1, k, [])) <$> each (L.last + 1) fun _ => each 128 fun _ => sample kem.keygen)
    (fun x (k, l) => match x with
      | .enc s => do
        let y := kem.encaps (k s.1 s.2).1 (← sample (unif Key)); let u ← if real then pure y.2 else sample (unif Key)
        pure ((y.1, u), k, ((s, y.1), u) :: l)
      | .dec s c => pure (((l.lookup (s, c)).filter fun _ => !real).getD (kem.decaps (k s.1 s.2).2 c), k, l))
    fun b (_, (l : List ((Seat L × kem.CT) × Key))) => pure (b && (real || decide (l.map (·.1.2)).Nodup))
/-- The uniform distribution on the outputs. -/
def PrfIn.dist : (x : PrfIn CT) → PMF x.Ans
  | base x => x.dist
  | pair .. | tag _ | point .. | capsule .. | coinKey .. | stored .. | draw _ _ .nonce _ | draw _ _ .blinds _ | draw _ _ .bytes _ => unif _
/-- The names of hidden keys: a dealt key, the secret hk, the coin key of a new share, the secret of a capsule, the pair
key of a run, and a stored pair key. For the pair key of a run, side is none if an honest machine made the capsule that
came in for this party, and else it tells the two ends apart. -/
inductive Name (L : Line) (CT : Type)
  | dealt (i j : Party) | hk (s : Seat L) | coin (s : Seat L) (handle : Digest) | capsule (c : CT)
  | made (a b : Number) (tid : Digest) (low high : CT) (side : Option Bool)
  | stored (n : Name L CT) (rid : Digest) (i j : Party)
/-- The level from which a key is hidden. -/
def Name.level : Name L CT → ℕ | dealt .. | hk _ => 1 | coin .. => 2 | capsule _ => 4 | made .. => 5 | stored .. => 6
/-- A call names a key and an input. -/
abbrev PrfAsk (L : Line) (CT : Type) := Name L CT × PrfIn CT
/-- The output for that input. -/
abbrev PrfAsk.Ans (c : PrfAsk L CT) : Type := c.2.Ans
variable (F : Prims E L kem.CT)
/-- The PRF under an independent uniform key for each name, or independent random functions. -/
def prfs : Bool → Game Unit (PrfAsk.Ans (L := L) (CT := kem.CT)) Bool
  | true => .on (V := fun _ : Name L kem.CT => Key) (fun _ => unif Key) (pure ((), ()))
      (fun c u => (fun k => (F.prf k c.2, u)) <$> call c.1) fun b _ => pure b
  | false => .on (V := PrfAsk.Ans) (fun c => c.2.dist) (pure ((), ())) (fun c u => (·, u) <$> call c) fun b _ => pure b
/-- The inputs of the hash, for signing and for resharing. -/
abbrev Hashed (E : Evaluator) (L : Line) := HashInput E ⊕ RunInput L
/-- The chance that B finds two inputs with one hash. -/
def collision (B : Closed (Option (Hashed E L × Hashed E L))) : ℝ :=
  odds ((fun o => decide (∃ x ∈ o, x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) <$> B)

/-! ## The key stores, with hidden keys -/
/-- A key as a value, or the name of a hidden key. -/
abbrev Hidden (L : Line) (CT : Type) := Key ⊕ Name L CT
/-- A store as in Ring, where a capsule is kept with its receiver, and rid names the run that made the stored keys. -/
structure Named (L : Line) (CT : Type) where
  (hk : Hidden L CT) (held : Party → Hidden L CT) (rid : Digest)
  (sent : ℕ → Number → Option (CT × Hidden L CT × Seat L)) (made : ℕ → Number → Hidden L CT)
/-- The pair key that a reference names. -/
def Named.key (g : Named L CT) : Ref → Hidden L CT | .held j => g.held j | .made r k => g.made r k
/-- All stores, the capsules between honest machines, the inputs that gave coins of capsules, the machines at both ends
of each new key with their numbers, the tags that were sent under hidden keys, and the machines that stored keys. -/
structure Vault (L : Line) (CT : Type) where
  (ring : Seat L → Named L CT) (caps : List (Seat L × CT)) (coins : List (PrfIn CT))
  (ends : List ((Digest × Number) × Seat L)) (sent : List (Name L CT × TagIn)) (kept : List (Seat L))
/-- Coins serve one capsule, a number names one machine in all runs on one request, and a machine stores keys once. -/
def Vault.Fits (v : Vault L CT) : Prop :=
  v.coins.Nodup ∧ (∀ a ∈ v.ends, ∀ b ∈ v.ends, a.1 = b.1 → a.2 = b.2) ∧ v.kept.Nodup
/-- The hash of the record that the honest machine s stores from the run r, while the keys of this run are values. -/
def Named.record (C : Finset (Seat L)) (g : Named L kem.CT) (s : Seat L) (r : ℕ) (rid : Digest) (share : RQ) (N : ℕ) : Digest :=
  if s ∈ C then 0 else F.hash (.inr (.record share fun j => if j.val < N then some (if j = s.2 then 0 else
    F.prf ((g.made r (newNo j)).getLeft?.getD 0) (.stored rid (min s.2 j) (max s.2 j))) else none))
/-- The place of a stored pair key: the committee, the run that made it, and both parties. -/
abbrev Site (L : Line) := L.Place × Digest × Party × Party
/-- The encapsulation keys, how a capsule is made on fresh coins and opened, and how a hidden key is used. -/
structure Means (L : Line) (kem : Kem) (V : Z → Type) where
  (ek : Seat L → kem.EK) (enc : Seat L → Prog Z V (kem.CT × Key)) (dec : Seat L → kem.CT → Prog Z V Key)
  (use : Name L kem.CT → Option (Site L) → (x : PrfIn kem.CT) → Prog Z V x.Ans)
/-- A call to the store of a machine. -/
abbrev StoreCall (L : Line) (CT : Type) := Seat L × KeyCall L CT
/-- The answer of that store. -/
abbrev StoreCall.Ans (x : StoreCall L CT) : Type := x.2.Ans
variable (C : Finset (Seat L))
/-- At level 0 all keys are values. Where no end is corrupt, the keys of the set-up are hidden from level 1 on, the coin
keys of new shares from level 2, the secrets of capsules from level 4, the pair keys of runs from level 5, and stored pair
keys at level 6. From level 3 on, capsules between honest machines have fresh coins. If strict holds,
a tag under a hidden key passes only if it was sent. A call may scan the lists of capsules and of sent tags. -/
def vault (level : ℕ) (strict : Bool) (m : Means L kem V) :
    (x : StoreCall L kem.CT) → Vault L kem.CT → Prog Z V (x.Ans × Vault L kem.CT) := fun (s, x) v =>
  let g := v.ring s
  let set (g' : Named L kem.CT) := { v with ring := update v.ring s g' }
  let eval (k : Hidden L kem.CT) (o : Option (Site L)) (x : PrfIn kem.CT) := k.elim (fun k => pure (F.prf k x)) (m.use · o x)
  let coin (me : Number) := if me.val < 128 then g.held s.2 else g.hk
  match x with
  | .sign j x => (·, v) <$> eval (g.held j) (some (s.1, g.rid, min s.2 j, max s.2 j)) (.base x)
  | .draw me fresh d view => (·, v) <$> eval (coin me) none (.draw me fresh d view)
  | .send r me fresh k tid dest => let shut := s ∉ C ∧ dest ∉ C
      (fun y => (y.1, { set { g with
        sent := put g.sent r k (some (y.1, if 4 ≤ level ∧ shut then .inr (.capsule y.1) else .inl y.2, dest)) } with
        caps := if shut then (dest, y.1) :: v.caps else v.caps, coins := .capsule me fresh k tid :: v.coins })) <$>
      if 3 ≤ level ∧ shut then m.enc dest else kem.encaps (m.ek dest) <$> eval (coin me) none (.capsule me fresh k tid)
  | .link r me k tid got => ((g.sent r k).filter fun _ => s ∉ C).elim (pure ((), v)) fun (c, mine, dest) =>
      let lo := if me < k then c else got; let hi := if me < k then got else c; let both := (s, got) ∈ v.caps
      (fun key => ((), { set { g with sent := put g.sent r k none, made := put g.made r k key } with
        ends := ((tid, me), s) :: ((tid, k), dest) :: v.ends })) <$>
      if 5 ≤ level ∧ mine.isRight ∧ me ≠ k then
        pure (.inr (.made (min me k) (max me k) tid lo hi (if both then none else some (me < k))))
      else do
        let theirs ← if 4 ≤ level ∧ both then pure (.inr (.capsule got)) else .inl <$> m.dec s got
        pure (.inl (xor (← eval mine none (.pair me k tid lo hi)) (← eval theirs none (.pair k me tid lo hi))))
  | .point r me k rid pad => (·, v) <$> eval (g.made r k) none (.point rid (min me k) (max me k) pad)
  | .tag ref x => (·, { v with sent := ((g.key ref).getRight?.map (·, x)).toList ++ v.sent }) <$> eval (g.key ref) none (.tag x)
  | .test ref x t => if strict ∧ ∃ n ∈ (g.key ref).getRight?, (n, x) ∉ v.sent then pure (false, v)
      else (fun y => (decide (y = t), v)) <$> eval (g.key ref) none (.tag x)
  | .keep r rid handle share N => (fun held => ((), { set { g with rid := rid, held := held } with kept := s :: v.kept })) <$>
    each 128 fun j =>
      if j = s.2 then
        if 2 ≤ level ∧ s ∉ C then pure (.inr (.coin s handle))
        else .inl <$> eval g.hk none (.coinKey handle (g.record F C s r rid share N))
      else match g.made r (newNo j), decide (level = 6) with
        | .inr n, true => pure (.inr (.stored n rid (min s.2 j) (max s.2 j)))
        | k, _ => .inl <$> eval k none (.stored rid (min s.2 j) (max s.2 j))
variable (L kem) in
/-- The encapsulation keys, and the stores of corrupt machines. -/
abbrev Issued := (Seat L → kem.EK) × (Seat L → Option (Ring kem))
/-- All encapsulation keys, with the stores of the machines in `C`. -/
def issued (k : (Seat L → kem.EK) × (Seat L → Ring kem)) : Issued L kem := (k.1, fun s => if s ∈ C then some (k.2 s) else none)
/-- The stores at the start. From level 1 on, the secret hk of an honest machine, the dealt key of an honest pair and the
dealt coin key of an honest party are names. -/
def Vault.start (level : ℕ) (g : Seat L → Ring kem) : Vault L kem.CT := ⟨fun s =>
  ⟨if level = 0 ∨ s ∈ C then .inl (g s).hk else .inr (.hk s),
    fun j => if level = 0 ∨ s ∈ C ∨ s.1 = 0 ∧ (0, j) ∈ C then .inl ((g s).held j)
      else .inr (if s.1 = 0 then .dealt (min s.2 j) (max s.2 j) else .hk s),
    0, fun _ _ => none, fun _ _ => .inl 0⟩, [], [], [], [], []⟩
/-- A program with no calls, run inside another. -/
def closed (p : Closed α) : Prog Z V α := p.via (·.elim)
/-- Capsules from the stores' own keys. -/
def means (k : (Seat L → kem.EK) × (Seat L → Ring kem))
    (use : Name L kem.CT → Option (Site L) → (x : PrfIn kem.CT) → Prog Z V x.Ans) : Means L kem V :=
  ⟨k.1, fun d => kem.encaps (k.1 d) <$> sample (unif Key), fun d c => pure (kem.decaps (k.2 d).dk c), use⟩
/-- The stores as a layer that holds all ML-KEM keys, over a game with the calls Q and with private oracles of its
own. use answers under hidden keys, and fin reads the caller's output and the last state of the stores. -/
def stores {Q : Type} {R : Q → Type} (ν : (z : Z) → PMF (V z)) (level : ℕ) (strict : Bool)
    (use : Name L kem.CT → Option (Site L) → (x : PrfIn kem.CT) → Prog (Q ⊕ Z) (Two R V) x.Ans) (fin : α → Vault L kem.CT → β) :
    Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) α Unit R β where
  σ := ((Seat L → kem.EK) × (Seat L → Ring kem)) × Vault L kem.CT
  Z := Z
  V := V
  ν := ν
  first _ := (fun k => (issued C k, k, .start C level k.2)) <$> closed (rings L kem)
  host x s := (fun y => (y.1, s.1, y.2)) <$> vault F C level strict (means s.1 use) x s.2
  last a s := pure (fin a s.2)
/-- The real stores. -/
def real (fin : α → Vault L kem.CT → β) : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) α Unit Nothing β :=
  stores F C (V := Nothing) (fun e => e.elim) 0 false (fun _ _ x => sample x.dist) fin
/-- The caller's verdict, lost unless the stores fit. sound also asks that capsules between honest machines differ. -/
def fitting (b : Bool) (v : Vault L CT) : Bool := b && decide v.Fits
/-- The caller's verdict, lost unless the stores fit and the capsules between honest machines differ. -/
def sound (b : Bool) (v : Vault L CT) : Bool := b && decide (v.Fits ∧ (v.caps.map (·.2)).Nodup)

/-- The reduction to ML-KEM runs the stores at level 3. It takes the encapsulation keys of honest machines from the
problem, and asks it for each capsule between honest machines and for each decapsulation. It makes the keys of corrupt
machines itself, keeps random functions for hidden keys, and returns the verdict fitting. -/
def toKem : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) Bool (Seat L → kem.EK)
    (KemCall.Ans (L := L) (CT := kem.CT)) Bool where
  σ := ((Seat L → kem.EK) × (Seat L → Ring kem)) × Vault L kem.CT
  Z := PrfAsk L kem.CT
  V := PrfAsk.Ans
  ν c := c.2.dist
  first ek := (fun k => let k' := (fun s => if s ∈ C then k.1 s else ek s, k.2); (issued C k', k', .start C 3 k.2)) <$>
    closed (rings L kem)
  host x s := (fun y => (y.1, s.1, y.2)) <$> vault F C 3 false ⟨s.1.1, fun d => call (Sum.inl (KemCall.enc d)),
    fun d c => call (Sum.inl (KemCall.dec d c)), fun n _ x => call (Sum.inr (n, x))⟩ x s.2
  last b s := pure (fitting b s.2)
/-- The reduction to the PRF at the level 1, 2, 4, 5 or 6 asks the problem for each value under a key of this level, and
keeps random functions for the keys of lower levels. It returns the verdict fitting below level 3, and else sound. -/
def toPrf (level : ℕ) : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) Bool Unit
    (PrfAsk.Ans (L := L) (CT := kem.CT)) Bool :=
  stores F C (V := PrfAsk.Ans) (fun c => c.2.dist) level false
    (fun n _ x => if n.level = level then call (Sum.inl (n, x)) else call (Sum.inr (n, x))) (if level < 3 then fitting else sound)
/-- A cell of a random function, under the name of a key or at a place. -/
abbrev Spot (L : Line) (CT : Type) := (Name L CT ⊕ Option (Site L)) × PrfIn CT
/-- The output for the cell's input. -/
abbrev Spot.Ans (c : Spot L CT) : Type := c.2.Ans
/-- Hidden keys as random functions. From stage 2 on, the coins of signing and the draws of resharing are fresh, while
the coins of a capsule are still read from the function. At stage 3, which the claims use, the other values for signing
are read at the key's place, and the streams of points at their inputs alone. -/
def hidden (stage : ℕ) (read : (c : Spot L CT) → Prog Z V c.Ans) (n : Name L CT) (o : Option (Site L)) (x : PrfIn CT) :
    Prog Z V x.Ans :=
  if 2 ≤ stage ∧ (x matches .base (.coins ..) | .draw ..) then sample x.dist
  else read (if stage = 3 ∧ (x matches .base _ | .point ..) then .inr o else .inl n, x)
/-- The stores with all keys hidden. From stage 1 on, a tag passes only if it was sent. Used in the proof alone. -/
def named (stage : ℕ) (fin : α → Vault L kem.CT → β) :
    Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) α Unit Nothing β :=
  stores F C (V := Spot.Ans) (fun c => c.2.dist) 6 (1 ≤ stage) (hidden stage fun c => call (Sum.inr c)) fin

/-! ## The players -/
variable (moment : Moment)
/-- What the adversary gets at the start: the table, all encapsulation keys and the states of corrupt machines. -/
abbrev Given := (Table × (Seat L → kem.EK)) × (Seat L → Option (scheme F).State)
/-- The replies to the adversary's moves. -/
abbrev Moves := Move.Reply (S := scheme F)
/-- The inputs of the hash, and the nonces that honest parties drew, newest first. -/
structure Trace (E : Evaluator) (L : Line) where (base : List (HashInput E)) (runs : List (RunInput L ⊕ Digest))
/-- All inputs of the hash in the trace. -/
def Trace.hashed (l : Trace E L) : List (Hashed E L) := l.base.map .inl ++ (l.runs.filterMap Sum.getLeft?).map .inr
variable {F} in
/-- The inputs that name the dealt key and the committees. -/
def Trace.first (ek : Seat L → kem.EK) (table : Table) : Trace E L :=
  ⟨[.sharing table.toPublished (L.t 0) (L.n 0)], (List.finRange _).map fun r => .inl (roster ek r)⟩
/-- The log of the game, the machines apart from their keys, and the trace. -/
structure Players where (log : Log (scheme F)) (core : Seat L → Core E L) (trace : Trace E L)
/-- Programs that call the stores and the random oracles. -/
abbrev Over (L : Line) (CT : Type) := Prog (StoreCall L CT ⊕ Oracles) (Two StoreCall.Ans Oracles.Ans)
/-- The answers to the calls of machine s, which add each input of the hash and each nonce to the trace. -/
def serving (s : Seat L) : (x : Ask E L kem.CT) → Trace E L → Over L kem.CT (x.Ans × Trace E L)
  | .oracle z, l => (·, l) <$> call (Sum.inr z)
  | .hash (.inl x), l => pure (F.hash (.inl x), { l with base := x :: l.base })
  | .hash (.inr x), l => pure (F.hash (.inr x), { l with runs := .inl x :: l.runs })
  | .key (.draw me fresh .nonce v), l =>
      (fun u => (u, { l with runs := .inr u :: l.runs })) <$> call (Sum.inl (s, KeyCall.draw me fresh .nonce v))
  | .key x, l => (·, l) <$> call (Sum.inl (s, x))
/-- The game lets machine `i` take the step: it is honest, the model allows the step, and a command goes to a run that no
command has started. -/
def Allowed (w : Log (scheme F)) (i : Seat L) (run : ℕ) (x : Command (types L kem.EK) ⊕ (scheme F).In) : Prop :=
  ¬ w.Corrupt i ∧ (model F).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
/-- The game's code apart from the key stores, with the last step fin. The layer keeps the random oracles as its own,
runs the dealer of the table and the shares, and runs each step of an honest machine, the evaluator included. -/
def players (fin : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans β) :
    Layer (Given F) (Moves F) (Forgery (types L kem.EK)) (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) β where
  σ := Players F
  Z := Oracles
  V := Oracles.Ans
  ν := Oracles.dist
  first k := (fun d => (((d.1, k.1), fun s => (k.2 s).map (cores F k.1 d.1 d.2 s, ·, k.1)), ⟨⟨(d.1, k.1), C.toList.map .corrupt⟩,
    cores F k.1 d.1 d.2, .first k.1 d.1⟩)) <$> (dealt L).via fun z => call (Sum.inr (Sum.inl z))
  host
    | .oracle z, g => (·, g) <$> call (Sum.inr z)
    | .step i run x, g => if Allowed F g.log i run x then
        (fun y => let n := notes g.log.pub.1.pk y.1.1
          (some (y.1.1, n), ⟨g.log.add (.step i run x y.1.1 n), update g.core i y.1.2, y.2⟩)) <$>
          ((g.core i).step run x).serve (serving F i) g.trace
      else pure (none, g)
    | .corrupt _, g => pure (none, g)
    | .ideal _ x, _ => x.elim
  last f g := (fin f g).via fun z => call (Sum.inr z)
/-- No two inputs in the trace have one hash. -/
def Apart (l : Trace E L) : Prop := ∀ x ∈ l.hashed, ∀ y ∈ l.hashed, F.hash x = F.hash y → x = y
/-- The signature is valid under a protected key, the message does not count as signed at the moment, and P holds. -/
def verdict (P : Trace E L → Prop) (f : Forgery (types L kem.EK)) (g : Players F) : Prog Oracles Oracles.Ans Bool :=
  (fun ok => decide (ok ∧ Unsigned F moment g.log f ∧ P g.trace)) <$> (model F).valid g.log 4 f
/-- The caller of the stores that stands for A, which loses at a collision of the hash. -/
def caller (A : Adversary F) := (players F C (verdict F moment (Apart F))).run A
/-- The reduction to the hash runs the players over the real stores. At the end it searches all pairs of inputs in the
trace for a collision. Sorting them by their hashes finds such a pair as well. -/
def toCollision := (players F C fun _ g => pure ((g.trace.hashed ×ˢ g.trace.hashed).find? fun x =>
  x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)).comp (real F C fun o _ => o)
end Graupel.Reshare

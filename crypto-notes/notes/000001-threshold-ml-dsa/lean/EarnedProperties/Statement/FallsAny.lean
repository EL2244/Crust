import RimeEarned.Statement.NoCheck
/-! # Adaptive corruption for any signer set: the game, the guess and Theorem A1 (a)

All N parties start honest, and each runs the code of RimeEarned/Statement/Any with tags and masks for all other signers. The field C of the sharing is not read. -/
noncomputable section
namespace EarnedProperties.Sets
open Classical Finset Function Common RimeCapped Row RimeEarned
open RimeCapped.Any (Party PieceSet Signers Masked Tag Key Checks Keyed nearest)
open RimeEarned.AnySet (Request Purses turned after)
variable {G : Sharing} (pr : Price) (D : Any.Draws G) {α : Type}

/-! ## The steps of a party -/
section
variable (i : Party G)
def reveal (k : PK) (s : Any.Refined G) (msg : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine) : Any.Step D ((Party G → Tag) × Any.Revealed G) := do
  test (∀ j, (live j).isSome → (s.kept j).isSome)
  let mu ← (digest (Any.Code.hash D) k msg : Any.Code D _); let vw ← Any.Code.ask D (.view3 s.vw mu live)
  pure (← (each _ fun l => if l ∈ s.S.1.erase i then Any.Code.tag D vw i l else pure 0 : Any.Code D _), ⟨{ s with vw := vw }, mu, live⟩)
def sign (A : Mat) (gid : Dig) (key : Key G) (s : Any.Revealed G) (sds : Fin G.ρ.T → Seed) (tags : Party G → Tag) :
    Any.Step D (Fin G.ρ.K → Option (Ready G.ρ × Bytes)) := do
  let pads ← each _ fun n => do let x ← Any.Code.ask D (.high gid (s.S.at n) (sds n)); test (x.1 = (s.list n).2); need x.2
  discard (each _ fun l => if l ∈ s.S.1.erase i then do test (tags l = (← Any.Code.tag D s.vw l i)) else pure ())
  (each _ fun j => OptionT.run do
    let S' ← need (s.live j); let a ← need (s.kept j)
    let w := highs A a.e a.I (s.sums j - ∑ n, pad (s.lows n j) (pads n j).1) (S' - ∑ n, (pads n j).2)
    let (ct, c) ← (challengeOf (Any.Code.hash D) s.mu w : Any.Code D _)
    test (G.ρ.admits a.I c ∧ D.accept (theta a.I c (key.rest i s.S) a.y) (← Any.Code.ask D (.draw s.tk 2 j)))
    pure ((⟨a.I, a.y, s.mu ++ w1Encode w, c⟩ : Ready G.ρ), ct) : Any.Code D _)
/-- The sum of the masks that i shares with the parties of M, on a view, an attempt and a challenge. -/
def masks (M : Finset (Party G)) (vw : Dig) (j : Fin G.ρ.K) (ct : Bytes) (c : Challenge) : Any.Code D Masked := do
  let label ← Any.Code.ask D (.mask vw j ct c)
  let m ← each _ fun l => if l ∈ M then Any.Code.keyed D (.mask (min i l) (max i l) label) else pure 0
  pure (∑ l, if i < l then m l else -m l)
end
variable (late : Bool) (a : Rho × Mat) (key : Key G) (checks : Checks G)
/-- Open, Refine, Expire and the hashes are those of the static game. Deal and name are moves of the game below. -/
def step : (m : Any.Move G) → Any.State G → Any.Code D (m.Reply D × Any.State G)
  | .deal _, s => pure (none, s)
  | .name _, s => pure ((), s)
  | .commit i, s => s.gid.elim (pure (none, s)) fun gid =>
    (fun r => (r.map (·.1), { s with sessions := s.sessions ++ (r.map fun r => (i, .committed r.2)).toList })) <$> (Any.commit D i a.2 gid).run
  | .reveal h msg live, s => s.take D h fun i => fun
    | .refined u => do
      let r ← reveal D i (.of a (← need s.key)) u msg live
      pure ((u.sd', r.1), { s.put h i (.revealed r.2) (s.books i) with approved := msg :: s.approved })
    | _ => failure
  | .sign h sds tags, s => s.take D h fun i => fun
    | .revealed u => do
      let r ← sign D i a.2 (← need s.gid) key u sds tags
      pure (fun j => (r j).isSome, s.put h i (.flagged u.toOpened r) (s.books i))
    | _ => failure
  | m, s => AnySet.step D late a key checks m s
def give (h : ℕ) (i : Party G) (v : Any.Opened G) (ready : Fin G.ρ.K → Option (Ready G.ρ × Bytes)) (j : Fin G.ρ.K) :
    StateT (Any.State G) (Any.Step D) Masked := fun s => do
  let r ← need (ready j)
  pure ((fun p => Int.cast ((r.1.y.1 + scale r.1.c (key.answering i v.S)) p)) + (← masks D i (v.S.1.erase i) v.vw j r.2 r.1.c),
    s.put h i (.flagged v ready) ((s.books i).answered (v.first + j) r.1.I r.1.c))
def party : (m : Request G Bytes) → Any.State G × Purses G Bytes → Any.Code D (m.Reply D × Any.State G × Purses G Bytes)
  | .base u m, (s, p) =>
    (turned D p u m).elim ((fun r => (r.1, r.2, after pr D p u m r.1)) <$> step D late a key checks m s) fun no => pure (no, s, p)
  | .respond u h js, (s, p) => if ¬ p.Owns h u then pure (.refused, s, p) else if p.Short pr u js then pure (.wait, s, p) else
    (fun r => r.1.elim (.refused, r.2, p) fun z => (.sent z, r.2, p.pay pr h u js)) <$> s.take D h fun i => fun
      | .flagged v ready => do test (p.Room pr h js ∧ ∀ j ∈ js, (ready j).isSome); (js.mapM (give D key h i v ready)).run s
      | _ => failure
  | .copy u v, (s, p) => pure ((), s, p.copy pr u v)

/-! ## The game -/
abbrev Call (G : Sharing) := Bytes ⊕ Any.Cell G ⊕ Keyed G
/-- All that one party holds: its states, counts and approvals, its credits, and each call of a hash or of F that it ever made. The calls hold its fresh bytes. -/
structure Seat (G : Sharing) where (state : Any.State G) (purse : Purses G Bytes) (calls : List (Call G))
structure State (G : Sharing) where (key : Option (Vec 6 Fq)) (gid : Option Dig) (seats : Party G → Seat G) (fallen : Finset (Party G))
/-- A request to a party, in which a state has its number at this party, the deal and the name of the group, a fall, and a use of F under a key of a fallen party. -/
inductive Move (G : Sharing)
  | ask (m : Request G Bytes) | deal (extra : Vec 6 Fq) | name (gid : Dig) | corrupt (i : Party G) | keyed (c : Keyed G)
abbrev Move.Reply : Move G → Type
  | ask m => m.Reply D | deal _ => Option (PieceSet G → Vec 6 Fq) | name _ => Unit | corrupt _ => Key G × Seat G | keyed c => Option c.Ans
def Move.isOracle : Move G → Bool | ask m => m.isOracle | keyed _ => true | _ => false
abbrev Attacker := (Rho × Mat) × Checks G → Prog (Move G) (Move.Reply D) Forgery
def target : Request G Bytes → Party G | .base u _ | .respond u .. | .copy u _ => u.1
/-- The store of a party: the pieces and estimates that it holds. -/
def store (i : Party G) : Key G := ⟨fun U => if i ∉ U.1 then key.piece U else 0, fun X => if i ∈ X.1 then key.estimate X else 0⟩
/-- A party of C holds the key of this use of F. -/
def Touches (C : Finset (Party G)) : Keyed G → Prop | .own i _ => i ∈ C | .tag i l _ | .mask i l _ => i ∈ C ∨ l ∈ C
def images (U : PieceSet G) : Vec 6 Fq := image a.2 (nearest (key.piece U))
/-- A request runs at its party alone, which writes down its calls. -/
def atSeat (m : Request G Bytes) (s : State G) : Any.Code D (m.Reply D × State G) := let v := s.seats (target m)
  (fun r => (r.1.1, { s with seats := update s.seats (target m) ⟨r.1.2.1, r.1.2.2, r.2⟩ })) <$>
    (party pr D late a key checks m ({ v.state with key := s.key, gid := s.gid }, v.purse)).serve (fun c l => (·, c :: l) <$> call c) v.calls
/-- The vector t is the sum of all images and of a vector that the adversary names before the deal shows them. A fall may come first, so this vector may read fallen pieces. -/
def answer : (m : Move G) → State G → Any.Code D (m.Reply D × State G)
  | .ask m, s => atSeat pr D late a key checks m s
  | .deal extra, s => pure (if s.key.isSome then (none, s) else (some (images a key), { s with key := some (∑ U, images a key U + extra) }))
  | .name gid, s => pure ((), if s.key.isSome ∧ s.gid = none then { s with gid := gid } else s)
  | .corrupt i, s => pure ((store key i, s.seats i), { s with fallen := insert i s.fallen })
  | .keyed c, s => if Touches s.fallen c then (fun v => (some v, s)) <$> Any.Code.keyed D c else pure (none, s)
/-- The parties of C₀ are named corrupt at the start. -/
def start (C₀ : Finset (Party G)) : State G := ⟨none, none, fun _ => ⟨(AnySet.start (U := Bytes)).1, .empty, []⟩, C₀⟩
/-- The set C at the end. A party also counts as fallen once more than Q_a attempts passed Open there, or a credit of it was copied. -/
def State.down (s : State G) : Finset (Party G) :=
  {i | i ∈ s.fallen ∨ G.ρ.Qa < ((s.seats i).state.books i).att ∨ 0 < (s.seats i).purse.copies}
/-- **The approval win of size e.** C and the parties that passed Reveal on the forged message number at most e together. If checks run at key generation, those of all
parties outside C pass. -/
def play (C₀ : Finset (Party G)) (e : ℕ) (𝒜 : Attacker D) : Any.Code D Prop := do
  let a ← sample (unif (Rho × Mat)); let key ← sample D.key; let checks ← sample D.checks
  let (o, s) ← (𝒜 (a, checks)).serve (answer pr D late a key checks) (start C₀)
  s.key.elim (pure False) fun t => forged (Any.Code.hash D) (.of a t) o fun _ _ => #{i | i ∈ s.down ∨ o.1 ∈ (s.seats i).state.approved} ≤ e ∧
    (¬ late → ∀ i ∉ s.down, ∀ S : Signers G, i ∈ S.1 → G.check (key.rest i S) (checks i))
def chance (C₀ : Finset (Party G)) (e : ℕ) (𝒜 : Attacker D) : ℝ :=
  Pr (aside (V' := Two (Any.Cell.Ans D) Keyed.Ans) (fun | .inl c => c.law D | .inr c => c.law) (play pr D late C₀ e 𝒜))
/-- The adversary makes at most q calls of the hashes and of F, and at most n other moves. -/
def Counted (𝒜 : Attacker D) (q n : ℕ) : Prop := ∀ y, Law.Calls Move.isOracle (𝒜 y) q ∧ Law.Calls (!·.isOracle) (𝒜 y) n

/-- A request for Open to the party i, and a copy of one of its credits. -/
def Move.opens (i : Party G) : Move G → Bool | ask m => m.isOpen i | _ => false
def Move.copies (i : Party G) : Move G → Bool | ask m => m.isCopy && target m = i | _ => false

/-! ## The reduction for one set V of T - 1 parties -/
variable (V : PieceSet G) (o : Party G)
/-- The sharing and the samplers of the static game at V. The three maps after them only change the type. -/
abbrev moved (G : Sharing) (V : PieceSet G) : Sharing := { G with C := V }
abbrev drawsAt : Any.Draws (moved G V) := ⟨D.toDraws, D.noise⟩
def keyOf (k : Key (moved G V)) : Key G := ⟨k.piece, k.estimate⟩
def cellAt : Any.Cell G → Any.Cell (moved G V)
  | .token x y z => .token x y z | .seeds x => .seeds x | .low x y z => .low x y z | .high x y z => .high x y z | .view x y z u => .view x y z u
  | .order x y z => .order x y z | .draw x y z => .draw x y z | .view2 x y z => .view2 x y z | .view3 x y z => .view3 x y z | .tag x y z => .tag x y z
  | .mask x y z u => .mask x y z u
def valueOf : (c : Any.Cell G) → (cellAt V c).Ans (drawsAt D V) → c.Ans D
  | .token .. | .seeds _ | .low .. | .high .. | .view .. | .order .. | .draw .. | .view2 .. | .view3 .. | .tag .. | .mask .. => id
/-- Code on the requests of the static game and on a table of its own for F. -/
abbrev Above := Prog (Request (moved G V) Bytes ⊕ Keyed G) (Two (Request.Reply (drawsAt D V)) Keyed.Ans)
def down (m : Request (moved G V) Bytes) : Above D V (m.Reply (drawsAt D V)) := call (Sum.inl m)
/-- The hashes are those of the static game, called in the name of any party o. -/
def route : (c : Call G) → Above D V (Two (fun _ => Out) (Two (Any.Cell.Ans D) Keyed.Ans) c)
  | .inl y => down D V (.base (o, []) (.hash y))
  | .inr (.inl c) => valueOf D V c <$> down D V (.base (o, []) (.ask (cellAt V c)))
  | .inr (.inr c) => call (Sum.inr c)
/-- The public values of a holder's state, which follow from requests and hashes: set, list, sums, newest view, pads, offsets with places, μ, live sums and challenges. -/
structure Trace (G : Sharing) where
  (S : Finset (Party G)) (seat : Fin G.ρ.T → Option (Party G)) (sums : Fin G.ρ.K → G.ρ.Index) (vw : Dig) (lows : Fin G.ρ.T → LowPads G.ρ)
  (sets : Fin G.ρ.K → Option (Fin G.ρ.J × Places G.ρ.m)) (mu : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine) (hits : Fin G.ρ.K → Bytes × Challenge)
/-- The game's state, which is true at the parties of V, the numbers below of each holder's states, their count, and their public values. -/
structure Desk (G : Sharing) where (game : State G) (place : Party G → List ℕ) (next : ℕ) (trace : ℕ → Trace G)
def Desk.number (d : Desk G) (i : Party G) (h : ℕ) : ℕ := (d.place i).getD h d.next
def Desk.note (d : Desk G) (h : ℕ) (x : Trace G) : Desk G := { d with trace := update d.trace h x }
/-- A request to a holder goes down under the number that its state has there. After Open, Refine, Reveal and Sign the layer forms the public values again. It adds the tags to V at
Reveal and the masks with V at Respond. Before Sign it tests the tags from V, and sends Expire in place of Sign if one is false. -/
def toHolder : (m : Request G Bytes) → Desk G → Above D V (m.Reply D × Desk G)
  | .base _ (.hash y), d => (·, d) <$> route D V o (.inl y)
  | .base _ (.ask c), d => (·, d) <$> route D V o (.inr (.inl c))
  | .base _ (.deal _), d => pure (none, d)
  | .base _ (.name _), d => pure ((), d)
  | .base _ (.respond ..), d => pure (none, d)
  | .base u (.commit i), d => (fun r => (r, if r.isSome then { d with place := update d.place u.1 (d.place u.1 ++ [d.next]), next := d.next + 1 } else d)) <$>
    down D V (.base u (.commit i))
  | .base u (.open h S list sums), d => do
    let h := d.number u.1 h; let r ← down D V (.base u (.open h S list sums))
    if r.isNone then pure (r, d) else (fun vw => (r, d.note h { d.trace h with S := S.1, seat := fun n => S.at n, sums := sums, vw := vw })) <$>
      (Any.Code.ask D (.view (d.game.gid.getD 0) S list sums)).via (route D V o)
  | .base u (.refine h sds es), d => do
    let h := d.number u.1 h; let x := d.trace h; let r ← down D V (.base u (.refine h sds es))
    if r.isNone then pure (r, d) else Prog.via (route D V o) do
      let lows ← each _ fun n => (·.2.getD 0) <$> Any.Code.ask D (.low (d.game.gid.getD 0) ((x.seat n).getD o) (sds n))
      let sets ← each _ fun j => (es j).elim (pure none) fun e =>
        (fun keys => (places a.2 (low (x.sums j) - ∑ n, lows n j) keys e).map (e, ·)) <$> Any.Code.ask D (.order x.vw sds j)
      pure (r, d.note h { x with lows := lows, sets := sets, vw := ← Any.Code.ask D (.view2 x.vw sds es) })
  | .base u (.reveal h msg live), d => do
    let h := d.number u.1 h; let x := d.trace h
    (← down D V (.base u (.reveal h msg live))).elim (pure (none, d)) fun r => Prog.via (route D V o) do
      let mu ← digest (Any.Code.hash D) (.of a (d.game.key.getD 0)) msg; let vw ← Any.Code.ask D (.view3 x.vw mu live)
      let tags ← each _ fun l => if l ∈ x.S ∩ V.1 then Any.Code.tag D vw u.1 l else pure (r.2 l)
      pure (some (r.1, tags), d.note h { x with mu := mu, live := live, vw := vw })
  | .base u (.sign h sds tags), d => do
    let h := d.number u.1 h; let x := d.trace h
    let due ← (each _ fun l => if l ∈ x.S ∩ V.1 then Any.Code.tag D x.vw l u.1 else pure (tags l)).via (route D V o)
    if due ≠ tags then (fun _ => (none, d)) <$> down D V (.base u (.expire h)) else do
      let r ← down D V (.base u (.sign h sds tags))
      if r.isNone then pure (r, d) else Prog.via (route D V o) do
        let pads ← each _ fun n => (·.2.getD 0) <$> Any.Code.ask D (.high (d.game.gid.getD 0) ((x.seat n).getD o) (sds n))
        let hits ← each _ fun j => (do pure (← x.live j, ← x.sets j) : Option _).elim (pure ([], 0)) fun (S', e, I) =>
          challengeOf (Any.Code.hash D) x.mu (highs a.2 e I (x.sums j - ∑ n, pad (x.lows n j) (pads n j).1) (S' - ∑ n, (pads n j).2))
        pure (r, d.note h { x with hits := hits })
  | .base u (.expire h), d => (·, d) <$> down D V (.base u (.expire (d.number u.1 h)))
  | .respond u h js, d => do
    let h := d.number u.1 h; let x := d.trace h
    match ← down D V (.respond u h js) with
    | .sent z => Prog.via (route D V o) do
      pure (.sent (← ((js.zip z).take G.ρ.K).mapM fun (j, z) => (z + ·) <$> masks D u.1 (x.S ∩ V.1) x.vw j (x.hits j).1 (x.hits j).2), d)
    | r => pure (r, d)
  | .copy u v, d => (·, d) <$> down D V (.copy u v)
/-- The parties of V run inside the layer, on the shown key. A fall outside V gets a false answer, and then V does not serve. -/
def layer : (m : Move G) → Desk G → Above D V (m.Reply D × Desk G)
  | .ask m, d => if target m ∈ V.1 then (fun r => (r.1, { d with game := r.2 })) <$> (atSeat pr D late a key checks m d.game).via (route D V o)
    else toHolder D a V o m d
  | .deal extra, d => let rest := ∑ U with U ≠ V, images a key U + extra
    (fun t => (t.map (update (images a key) V), { d with game.key := d.game.key <|> t.map (· + rest) })) <$> down D V (.base (o, []) (.deal rest))
  | .name gid, d => do
    down D V (.base (o, []) (.name gid))
    (fun r => (r.1, { d with game := r.2 })) <$> (answer pr D late a key checks (.name gid) d.game).via (route D V o)
  | m, d => (fun r => (r.1, { d with game := r.2 })) <$> (answer pr D late a key checks m d.game).via (route D V o)
/-- **The adversary of the static game at V.** -/
def toStatic (C₀ : Finset (Party G)) (𝒜 : Attacker D) : AnySet.Attacker (drawsAt D V) Bytes := fun (a, shown, checks) =>
  aside Keyed.law (Prod.fst <$> (𝒜 (a, checks)).serve (layer pr D late a (keyOf V shown) checks V o)
    ⟨start C₀, fun _ => [], 0, fun _ => ⟨∅, fun _ => none, 0, 0, 0, fun _ => none, [], fun _ => none, fun _ => ([], 0)⟩⟩)

/-! ## The claims -/
/-- The number of sets of T - 1 among N parties that hold e given parties. -/
def holding (N T e : ℕ) : ℕ := (N - e).choose (T - 1 - e)
/-- The calls of the hashes that the layer makes: those of the adversary, and in each move those of a party. -/
def calls (G : Sharing) (q n : ℕ) : ℕ := q + (2 * G.N + 3 * G.ρ.K + 7) * n
/-- **A party is in C only by a fall** if it gets no copy and at most Q_a/K requests for Open. Open needs no approval, so any caller can put a party into C by more requests. -/
def Rationed : Prop := ∀ (G : Sharing) pr (D : Any.Draws G) late a key checks C₀ (B : Prog (Move G) (Move.Reply D) Forgery) i n, G.ρ.K * n ≤ G.ρ.Qa →
  Law.Calls (Move.opens i) B n → Law.Calls (Move.copies i) B 0 → ∀ (σ : Type) oracles (t : σ),
    ∀ r ∈ (lawWith oracles (B.serve (answer pr D late a key checks) (start C₀)) t).support, i ∈ r.1.2.down → i ∈ r.1.2.fallen
/-- **The union over sets.** Each win is served by all sets that hold C and the approvers. The sum runs over the sets that hold C₀. It reads no premise on the row. -/
def ToStatic : Prop := ∀ (G : Sharing) pr (D : Any.Draws G) late C₀ e o (𝒜 : Attacker D), e < G.ρ.T → G.ρ.T ≤ G.N →
  holding G.N G.ρ.T e * chance pr D late C₀ e 𝒜 ≤
      ∑ V : PieceSet G with C₀ ⊆ V.1, AnySet.chance pr (drawsAt D V) late 0 .approval (toStatic pr D late V o C₀ 𝒜) ∧
    ∀ q n, Counted D 𝒜 q n → ∀ V, AnySet.Counted (drawsAt D V) (toStatic pr D late V o C₀ 𝒜) (calls G q n) n
/-- **Theorem A1 (a), and (c) for this win.** If B bounds the static win of each reduction, the win of size e has the factor of proofs/rime-earned-properties.md. -/
def Guess : Prop := ∀ (G : Sharing) pr (D : Any.Draws G) late C₀ e o (𝒜 : Attacker D) (B : ℝ), e < G.ρ.T → G.ρ.T ≤ G.N → #C₀ < G.ρ.T →
  (∀ V : PieceSet G, C₀ ⊆ V.1 → AnySet.chance pr (drawsAt D V) late 0 .approval (toStatic pr D late V o C₀ 𝒜) ≤ B) →
  chance pr D late C₀ e 𝒜 ≤ holding G.N G.ρ.T #C₀ / holding G.N G.ρ.T e * B ∧
    (C₀ = ∅ → chance pr D late C₀ e 𝒜 ≤ G.N.choose e / (G.ρ.T - 1).choose e * B)
/-- **The same on the bound of Theorem 1,** with the terms of MLWE and SelfTargetMSIS at each set, and on grid pieces also from continuous errors. -/
def Unforgeable : Prop := ∀ G κ ℓ, Any.Fit G κ ℓ → ∀ pr, Earned G.ρ pr 0 → ∀ D : Any.Draws G, D.Near κ → ∀ C₀ e o (𝒜 : Attacker D) q n, e < G.ρ.T →
  Counted D 𝒜 q n → let B (V) := Any.front (drawsAt D V) (AnySet.toCounts pr _ (toStatic pr D false V o C₀ 𝒜))
  let right (key : ∀ V, Any.Core.Caller (moved G V) → ℝ) := ∑ V : PieceSet G with C₀ ⊆ V.1,
    Any.bound (G := G) κ ℓ .approval (calls G q n) (pr.cap * n) (key V (B V)) (World.rom.stmsis65 (Any.toTarget (drawsAt D V) (B V)))
  holding G.N G.ρ.T e * chance pr D false C₀ e 𝒜 ≤ right (fun V => Any.keyTerm (drawsAt D V) .approval) ∧ (¬ G.stock →
    holding G.N G.ρ.T e * chance pr D false C₀ e 𝒜 ≤ right fun V B => (1 + 1 / 2 ^ 14) * Any.continuousTerm (drawsAt D V) .approval B)
/-- **The same on Lemma 2,** for rows with no key check, in the form of RimeEarned.AnySet.NoCheck. -/
def NoCheck : Prop := ∀ (G : Sharing) κ ℓ, Unchecked G.ρ → Any.Fit (AnySet.above G G.ρ.Z) κ ℓ → (∀ z, κ.p z = rate G.ρ (130 + ℓ) z) →
  (∀ x s, InRange G.ρ x → G.check x s) → ∀ pr, Earned G.ρ pr 0 → ∀ D : Any.Draws (AnySet.above G (cut G.ρ (130 + ℓ))), D.Near κ →
  ∀ C₀ e o (𝒜 : Attacker D) q n, e < G.ρ.T → Counted D 𝒜 q n →
  let B (V) := Any.front (drawsAt D V) (AnySet.toCounts pr _ (toStatic pr D true V o C₀ 𝒜))
  let right (key : ∀ V, Any.Core.Caller (moved (AnySet.above G (cut G.ρ (130 + ℓ))) V) → ℝ) := ∑ V : PieceSet G with C₀ ⊆ V.1, (drawn G κ.piece (2 ^ ℓ / 2 ^ 275) +
    Any.bound (G := G) κ ℓ .approval (calls G q n) (pr.cap * n) (key V (B V)) (World.rom.stmsis65 (Any.toTarget (drawsAt D V) (B V))))
  holding G.N G.ρ.T e * chance pr D true C₀ e 𝒜 ≤ right (fun V => Any.keyTerm (drawsAt D V) .approval) ∧ (¬ G.stock →
    holding G.N G.ρ.T e * chance pr D true C₀ e 𝒜 ≤ right fun V B => (1 + 1 / 2 ^ 14) * Any.continuousTerm (drawsAt D V) .approval B)
/-- **The bound in numbers,** at the rows of RimeEarned.AnySet.Figures, which are not those of Tables A1 and A2. If x and y bound the advantages of all reductions, each term
pays the factor, which is 3, 10 and 126 at 2 of 3, 3 of 5 and 5 of 9 for e = T - 1 (1.6, 3.3 and 7.0 bits). -/
def Figures : Prop := ∀ r ∈ Any.rows, ∀ t : Any.Tests r, t.Sound → ∀ C pr, Earned (r.row t) pr 0 → ∀ nonce finer : ℝ, nonce + finer ≤ 1 / 2 ^ 59 →
  ∀ D : Any.Draws (r.sharing t C), D.Near (r.choice nonce finer) → ∀ e o (𝒜 : Attacker D) q n (x y : ℝ), e < r.T → Counted D 𝒜 q n →
    Any.hashes (r.sharing t C) (calls (r.sharing t C) q n) (pr.cap * n) ≤ 2 ^ 128 → pr.cap * n ≤ 2 ^ 64 →
    (∀ V, let B := Any.front (drawsAt D V) (AnySet.toCounts pr _ (toStatic pr D false V o ∅ 𝒜))
      Any.keyTerm (drawsAt D V) .approval B ≤ x ∧ World.rom.stmsis65 (Any.toTarget (drawsAt D V) B) ≤ y) →
    chance pr D false ∅ e 𝒜 ≤ r.shape.N.choose e / (r.T - 1).choose e * (1 / 2 ^ 124 + 2 ^ (r.shown.factor : ℝ) * (x ^ r.power + y ^ r.power))
end EarnedProperties.Sets

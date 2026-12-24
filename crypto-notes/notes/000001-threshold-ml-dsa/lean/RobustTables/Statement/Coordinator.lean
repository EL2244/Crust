import RobustTables.Statement.Parties
import RobustTables.Statement.Counts
import MoulinTables.Statement.Wire.Honest

/-! # Robust Frazil: the honest coordinator

The coordinator of sections 2 and 3 of proofs/frazil-robust.md, as code that knows no secret and does not know the corrupt set. It gives *orders*:
calls of public oracles, rounds in which a set of parties answers, notices with no answer, and the ideal tools. An *event* names parties or counts them as late,
and ends the batch or list.

**Departures.** Answers are typed, so the rule on forms in bytes is not modelled. A digit out of range is taken, and its attempt is not clean. Where its own Pick gives
*none* the coordinator starts the dispute at once. It starts no list beside (Z1), and never keeps a batch and a list open together, so an event ends one of them. After
an event in (Z1) it drops all items of the list, also those that the showing has freed, and does not test the signature that it forms. The request of a batch holds no
bytes. A name fixes the preparers of a batch, which may be any `2f + 1` or more that are neither named nor late. A list has up to 16 positions. Holders that answer on
accounts and in (D3) are ideal, so none of them is named or late. The coordinator dismisses nothing and has items spent only at the signers of a list, so idle
items and the held items of a batch that ends with an event are never spent.
It starts with no names. Outside accounts, (Z1) and (Z2) it ends a round at a silence with no other test, so it reads single keys only from all preparers. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal)
open Moulin (Digits)
namespace Firm
variable {p : Profile} (X : Firm p)

/-! ## Orders -/
/-- Requests that parties answer. `opens` is the pass of the run for `u`, with Commit and (A1). `sign` tells an end the dispute and the sketches. -/
inductive Round
  | lock (b : Name) | opens (b : Name) (K : Finset Name) | sums (K : Finset Name) (s : Salt) | single (a : Name)
  | list (l : Listing p) | step (n : Name) (toss : Toss) (reply : List Fp) (more : ℕ)
  | dispute (n h : ℕ) (dl : p.Party → X.Opens) (ch : p.Party → Chain X.R)
  | sign (d : X.Dispute) (ψ : p.Party → p.Party → X.Both) (other : p.Party → p.Party)
  | lanes (n : Name) (i : Fin 16) (k : p.Party → X.R.K) (s : Salt) | places (n : Name) (i : Fin 16) (k : p.Party → X.R.K)
variable {X} in
abbrev Round.Answer : X.Round → Type
  | lock _ => Dig | opens .. => (Name → Salt × Sent) × (Name → Salt × X.Claimed) | sums .. => Name → X.Sums | single _ => X.Keys
  | list _ => X.R.K × X.R.K | step .. => (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags | dispute .. => p.Party → X.Both | sign .. => Unit
  | lanes .. => Fin (p.T - p.f) → X.F | places .. => Vec 5 Fq
instance : Inhabited X.Claimed := ⟨⟨0, 0, 0, 0⟩⟩
instance (r : X.Round) : Inhabited r.Answer := match r with
  | .lock _ | .sums .. | .single _ | .list _ | .dispute .. | .lanes .. | .places .. => ⟨0⟩ | .step .. => ⟨(0, 0), 0⟩
  | .opens .. => ⟨0, fun _ => (0, default)⟩ | .sign .. => ⟨()⟩
/-- Requests with no answer. -/
inductive Notice | ready (b : Name) | take (a : Name) (w : Digits) | show (n i : ℕ) (k : p.Party → X.R.K) | close (n : Name)
/-- `make` makes the items of a batch and shows their slots. `settle` tells whether a cheater has ended the batch, or the run for `u` on the set `K`, and whether it is
named (`true`) or late. `account` gives the verdict on each prover, and nothing for a silent one. `pair` and `pads` are the second half of (D3). -/
inductive Order
  | key | plus (κ : Toss) (l : Listing p) (i : ℕ) | early (z : X.Early) | late (z : X.Late) | hash (z : Wire.Hash X.R)
  | make (b : Name) | settle (b : Name) (K : Option (Finset Name))
  | round (S : Finset p.Party) (r : X.Round) | notice (S : Finset p.Party) (x : X.Notice)
  | account (S : Finset p.Party) (c : p.Party → X.Fore ⊕ X.Aft)
  | pair (j l : p.Party) (d : X.Dispute) (ψ ψ' : X.Both) | pads (l : Label p) (e : Sym2 p.Party)
variable {X} in
abbrev Order.Reply : X.Order → Type
  | key => Option Public | plus .. => Plus | early z => z.Val | late z => z.Val | hash z => z.Val | make _ => Name → X.R.Slot
  | settle .. => Option (p.Party × Bool) | round _ r => p.Party → Option r.Answer | notice .. => Unit | account .. => p.Party → Option Prop
  | pair .. => Option X.Both | pads l _ => Option (l.Msg X.R)
/-- The code of the coordinator. -/
abbrev Office := Prog (Bytes ⊕ X.Order) (Two (fun _ => Out) Order.Reply)
/-- The parties that an event names, and those that it counts as late. -/
structure Event (p : Profile) where (named late : Finset p.Party := ∅)
def Event.all (e : Event p) : Finset p.Party := e.named ∪ e.late
def Event.join (e e' : Event p) : Event p := ⟨e.named ∪ e'.named, e.late ∪ e'.late⟩
/-- Code that may end with an event. -/
abbrev Work := ExceptT (Event p) X.Office
variable {X}
def order (x : X.Order) : X.Office x.Reply := call (R := Two (fun _ => Out) Order.Reply) (.inr x)
def hashed (z : Bytes) : X.Office Out := call (R := Two (fun _ => Out) (Order.Reply (X := X))) (.inl z)
def does {α : Type} (x : X.Office α) : X.Work α := ExceptT.lift x
def orders (x : X.Order) : X.Work x.Reply := does (order x)
/-- Ends with the event, if it holds a party. -/
def raise (e : Event p) : X.Work Unit := if e.all.Nonempty then throw e else pure ()
/-- A round. Parties that do not answer are late. -/
def round (S : Finset p.Party) (r : X.Round) : X.Work (p.Party → r.Answer) := do
  let a : p.Party → Option r.Answer ← orders (.round S r)
  raise { late := {j ∈ S | a j = none} }
  pure fun j => (a j).getD default
/-- The event that the verdicts of accounts give. -/
def verdicts (S : Finset p.Party) (c : p.Party → X.Fore ⊕ X.Aft) : X.Office (Event p) :=
  (fun r : p.Party → Option Prop => ⟨{j ∈ S | ∃ t ∈ r j, ¬ t}, {j ∈ S | r j = none}⟩) <$> order (.account S c)
def accounts (S : Finset p.Party) (c : p.Party → X.Fore ⊕ X.Aft) : X.Work Unit := do raise (← does (verdicts S c))
/-- The points of `S` fit degree `f`. -/
def Fits {R : Type} [CommRing R] (π : Points p.Party R) (S : Finset p.Party) (y : p.Party → R) : Prop := ∃ v, π.Shares 0 S p.f y v
/-- The value at `a` of the polynomial through the points of `S`. -/
def valueAt {R : Type} [CommRing R] (π : Points p.Party R) (a : R) (S : Finset p.Party) (y : p.Party → R) : R := ∑ j ∈ S, π.weight a S j * y j
/-- The points of the holders in `𝔽`. -/
def ptsF (X : Firm p) : Points p.Party X.F := ⟨fun j => X.emb (X.R.ptsQ.x j), fun j l h => by simpa using (X.R.ptsQ.apart j l h).map X.emb⟩

/-! ## A batch -/
/-- An attempt in stock, with its sum `e` and its commitment `w*`. -/
structure Stock where (attempt : Name) (e : Vec 5 Fq) (w : Digits)
/-- `e` and `w*` from the Commits of the members. -/
def stocked (X : Firm p) (A : Mat) (a : Name) (m : p.Party → Sent) : Stock := let e := ∑ j ∈ p.wide a 0, (m j).1
  ⟨a, e, Moulin.phase fun i => ((q * (2 * ∑ j ∈ p.narrow a 0, (m j).2 i + p.T₂) + 2 ^ X.digits) / 2 ^ (X.digits + 1) : ℕ) + A.app e i⟩
/-- The shares and points in (A1) meet the member's points of the sums. -/
def Claimed.Meets (c : X.Claimed) (a : Name) (slot : X.R.Slot) (w : X.Blend) (j : p.Party) (y : X.Sums) : Prop :=
  (∀ t, ∑ i, w.1 t i * c.shares.1 i = X.R.pr₁ (X.R.pts₁.weight (X.R.slot₁ slot) (p.wide a 0) j * Row.three.k₁ * y.1 t)) ∧
  (∀ t, ∑ i, w.2.1 t i * c.shares.2 i = X.R.pr₂ (X.R.pts₂.weight (X.R.slot₂ slot) (p.narrow a 0) j * Row.three.k₂ * y.2.1 t)) ∧
  ∑ i, w.2.2.1 i * X.emb (c.μ i) = y.2.2.1
/-- The tests of (A2) on one attempt of `K`, for the claims `c` and the points `y` of the preparers `S`. -/
def examine (S : Finset p.Party) (K : Finset Name) (s : Salt) (a : Name) (slot : X.R.Slot) (c : p.Party → X.Claimed) (y : p.Party → X.Sums) : X.Work Unit := do
  let w : X.Blend ← orders (.early (.blend a K s))
  if ¬ ((∀ t, Fits X.R.pts₁ S fun j => (y j).1 t) ∧ (∀ t, Fits X.R.pts₂ S fun j => (y j).2.1 t) ∧ (Fits X.ptsF S fun j => (y j).2.2.1) ∧
      Fits X.R.ptsK S fun j => (y j).2.2.2) then accounts S fun j => .inl (.sums a K s (y j))
  raise { named := {j ∈ members a | ¬ (c j).Meets a slot w j (y j)} }
  let said : X.Keys := Sum.elim (fun j => (c j).η) fun e => (c e.out.1).keys e.out.2
  if (∃ j ∈ members a, ∃ l ∈ (members a).erase j, (c j).keys l ≠ (c l).keys j) ∨
      valueAt X.R.ptsK 0 S (fun j => (y j).2.2.2) ≠ ∑ o ∈ owners a, w.2.2.2 o * said o then
    let z : p.Party → X.Keys ← round S (.single a)
    if ¬ ∀ o ∈ owners a, Fits X.R.ptsK S (z · o) then accounts S fun j => .inl (.keys a (z j))
    let k o := valueAt X.R.ptsK 0 S (z · o)
    raise { named := {j ∈ members a | (c j).η ≠ k (.inl j) ∨ ∃ l ∈ (members a).erase j, (c j).keys l ≠ k (.inr s(j, l))} }
/-- An ideal step that a cheater may end. -/
def settle (b : Name) (K : Option (Finset Name)) : X.Work Unit := do
  let r : Option (p.Party × Bool) ← orders (.settle b K)
  r.elim (pure ()) fun y => throw (if y.2 then { named := {y.1} } else { late := {y.1} })
/-- The root that the openings of `j` give. -/
def rootOf (A : Mat) (b : Name) (K : Finset Name) (j : p.Party) (o : (Name → Salt × Sent) × (Name → Salt × X.Claimed)) : X.Office Dig := do
  let ask (z : X.Early) : X.Office z.Val := order (.early z)
  let leaves : List Dig ← (X.leaves b j).mapM fun a =>
    if a ∈ K then do ask (.leaf a j (o.2 a).1 (← remake ask A a j (o.2 a).2)) else ask (.leaf a j (o.1 a).1 (o.1 a).2)
  ask (.root b j leaves)
/-- One batch with `size` audited attempts. It gives the attempts that may be listed. -/
def prepare (A : Mat) (b : Name) (size : ℕ) : X.Work (List Stock) := do
  let S := X.crew b
  let slot : Name → X.R.Slot ← orders (.make b)
  settle b none
  let roots : p.Party → Dig ← round S (.lock b)
  orders (.notice S (.ready b))
  let K ← does (sample (subsets (X.attempts b).toFinset size))
  settle b (some K)
  let o : p.Party → (Name → Salt × Sent) × (Name → Salt × X.Claimed) ← round S (.opens b K)
  let s ← does (sample (unif Salt))
  let y : p.Party → Name → X.Sums ← round S (.sums K s)
  K.toList.forM fun a => examine S K s a (slot a) (fun j => ((o j).2 a).2) (y · a)
  let again : p.Party → Dig ← does (each p.N fun j => rootOf A b K j (o j))
  raise { named := {j ∈ S | again j ≠ roots j} }
  ((X.attempts b).filter (· ∉ K)).mapM fun a => do
    let x := X.stocked A a fun j => ((o j).1 a).2
    orders (.notice S (.take a x.w)); pure x

/-! ## A list -/
variable (X) in
/-- The record of a list: the last view with its challenges, the open elements of each signer, the summed chains, the number of positions whose bodies have
opened, and the chains over the last of these bodies. The last two are the height and the showings of (D1). -/
structure Walk where
  (view : View p) (chals : List Chal := []) (opens : p.Party → X.Opens := 0)
  (chain : p.Party → Chain X.R := fun _ => (0, [], [])) (height : ℕ := 0) (last : p.Party → Chain X.R := fun _ => (0, [], []))
/-- How a list ends. `signed` and `missed` hold the position that passed and the number of masked positions, and `unpicked` the number of released positions and the position with no
pick. `stalled` is a dispute that names nobody. After an event in (Z1) the coordinator still forms the signature. -/
inductive Ending (p : Profile)
  | signed (i masked : ℕ) (σ : Sig) | missed (i masked : ℕ) | refused | unpicked (released i : ℕ) | stalled
  | event (e : Event p) (made : Option (ℕ × Sig))
/-- A dispute. It returns if all sketches agree and all accounts hold. -/
def dispute (W : X.Walk) : X.Work Unit := do
  let S := W.view.list.signers; let n := W.view.list.coin
  let d : X.Dispute := ⟨W.view, W.chals, W.height, fun j => below W.height (W.opens j)⟩
  let ψ : p.Party → p.Party → X.Both ← round S (.dispute n d.height d.dl W.last)
  if h : ∃ e ∈ S.offDiag, ψ e.1 e.2 ≠ ψ e.2 e.1 then
    let (j, l) := h.choose
    let _ ← round {j, l} (.sign d ψ fun i => if i = j then l else j)
    let r : Option X.Both ← orders (.pair j l d (ψ j l) (ψ l j))
    let π : X.Opens ← does (List.sum <$> (trail W.view).mapM fun y => (fun m : Option (y.Msg X.R) => spread y (y.gather j fun _ => m.getD 0)) <$>
      order (.pads y s(j, l)))
    let t := sketch d (← orders (.late (.weights d))) π (r.getD 0)
    raise { named := (if ψ j l = t then ∅ else {j}) ∪ if ψ l j = t then ∅ else {l} }
  accounts S fun j => .inr (.row d (d.dl j) (ψ j))
/-- One run of (Z1) among `S`, with the test `ok` on the weights and the sums of a signer. -/
def laneTest (v : View p) (i : Fin 16) (c : Chal) (k : p.Party → X.R.K) (S : Finset p.Party)
    (ok : Vec 5 X.F → p.Party → (Fin (p.T - p.f) → X.F) → Prop) : X.Office (Event p) := do
  let s ← sample (unif Salt); let χ : Vec 5 X.F ← order (.late (.lanes v i s))
  let a : p.Party → Option (Fin (p.T - p.f) → X.F) ← order (.round S (.lanes v.list.coin i k s))
  let silent : Event p := { late := {j ∈ S | a j = none} }; let S := S \ silent.late; let y j := (a j).getD 0
  let e ← if ∀ t, Fits X.ptsF S (y · t) then pure {} else verdicts S fun j => .inr (.lanes v i c s (y j))
  pure ((silent.join e).join { named := {j ∈ S \ e.all | ¬ ok χ j (y j)} })
/-- (Z1) and (Z2), on the points `Z` of the response. It gives the event and the response, or nothing if the release has missed. -/
def rescue (v : View p) (i : Fin 16) (c : Chal) (k : p.Party → X.R.K) (Z : p.Party → Vec 5 Fq) : X.Office (Option (Event p × Vec 5 Fq)) := do
  let S := v.list.signers
  let e ← laneTest v i c k S fun χ j y => ∑ s, X.emb (X.R.lanes.weight (X.R.ptsQ.x j) univ s) * y s = ∑ t, χ t * X.emb (Z j t)
  if e.all = ∅ then pure none else do
    let a : p.Party → Option (Vec 5 Fq) ← order (.round (S \ e.all) (.places v.list.coin i k))
    let e := e.join { late := {j ∈ S \ e.all | a j = none} }; let y j := (a j).getD 0
    let e' ← if ∀ t, Fits X.R.ptsQ (S \ e.all) (y · t) then pure {} else laneTest v i c k (S \ e.all) fun χ j w => w = laneSums χ (y j)
    let e := e.join e'
    pure (some (e, fun t => ∑ s with s.val = t.val % (p.T - p.f), valueAt X.R.ptsQ (X.R.lanes.x s) (S \ e.all) (y · t)))
variable (k : Public) (sumOf : Name → Vec 5 Fq)
/-- Pick at position `i`: the shift, and hash and challenge of each candidate. -/
def candidates (l : Listing p) (toss : Toss) (i : ℕ) : X.Office (Plus × (Fin 16 → Bytes × Chal)) := do
  let y : Plus ← order (.plus toss l i); let mu ← digest hashed k.pk l.msg
  pure (y, ← each 16 fun j => challengeOf hashed mu (p.candidate k.1.2 (position { list := l } i).commit y j))
/-- The signature at position `i` on the released value `z`. -/
def assembled (v : View p) (i : ℕ) (z : Vec 5 Fq) : X.Office Sig := do
  let (y, h) ← candidates k v.list v.toss i; let j := (firstRank fun j => (h j).2).getD 0; let x := position v i
  pure (p.assemble k x y j (h j).1 (h j).2 (sumOf x.attempt) z)
/-- The tags that the keys `key` meet. -/
def met (v : View p) (i : Fin 16) (key : p.Party → X.Keyed) (t : p.Party → Tag) : X.Office (Finset p.Party) := do
  let u : p.Party → Tag ← each p.N fun j => order (.late (.tag v i j (key j)))
  pure {j ∈ v.list.signers | u j = t j}
/-- Opens the bodies of the listed positions in order. It gives the record after all are refused, or the end of the list. -/
def release (m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags) : List ℕ → X.Walk → X.Work (X.Walk ⊕ Ending p)
  | [], W => pure (.inl W)
  | n :: rest, W => do
    let v := W.view; let S := v.list.signers; let i : Fin 16 := .ofNat 16 n
    let b : p.Party → (p.Party → X.R.K) × Vec 5 Fq ← does (each p.N fun j => order (.hash (.body v i j (W.chain j))))
    let inner (j g : p.Party) := if g ∈ S then (m j).1.1.2.2.2 i g - (b j).1 g else 0
    let total (g : p.Party) := ∑ j ∈ S, inner j g
    let W := { W with opens := fun j => W.opens j + (0, 0, 0, 0, Pi.single i (inner j)), height := n + 1, last := W.chain }
    let no ← does (met v i (fun j => .seed false (total j)) fun j => (m j).2.2 i false)
    let yes ← does (met v i (fun j => .seed true (total j)) fun j => (m j).2.2 i true)
    if no = S then release m rest { W with chain := fun j => ((W.chain j).1, (W.chain j).2.1, (W.chain j).2.2 ++ [total j]) }
    else if yes = S then do
      let lock : p.Party → Vec 5 Fq ← does (each p.N fun j => order (.hash (.lock v i j (total j))))
      let Z j := (m j).1.2 i - (b j).2 - lock j
      let σ ← does (assembled k sumOf v n (Clerk.decode (R := X.R) ∅ S Z))
      if ← does (accepts hashed 55 k.pk v.list.msg σ) then do
        orders (.notice S (.show v.list.coin n total)); pure (.inr (.signed n W.chals.length σ))
      else match ← does (rescue v i (W.chals.getD n 0) total Z) with
        | none => pure (.inr (.missed n W.chals.length))
        | some (e, z) => do pure (.inr (.event e (some (n, ← does (assembled k sumOf v n z)))))
    else do
      dispute W
      raise { named := if p.f < #yes then S \ yes else if p.f < #no then S \ no else ∅ }
      pure (.inr .stalled)
/-- The requests after List. Each one releases the positions of the last Mask, with the reply `D`, and masks further ones. -/
def rounds (toss : Toss) : List ℕ → List Fp → X.Walk → X.Work (Ending p)
  | [], _, _ => pure .refused
  | more :: plan, D, W => do
    let l := W.view.list; let S := l.signers; let masked := W.chals.length
    let picks ← does ((List.range' masked more).mapM fun i => (fun r => (i, firstAdmitted fun j => (r.2 j).2)) <$> candidates k l toss i)
    match picks.find? (·.2.isNone) with
    | some y => do dispute W; pure (.unpicked W.height y.1)
    | none => do
      let v : View p := ⟨l, toss, W.view.steps ++ [(D, more)]⟩
      let m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags ← round S (.step l.coin toss D more)
      let t (j : p.Party) : Terms X.R := (Label.step v).gather j fun _ => (m j).1.1
      let all : Terms X.R := ∑ j ∈ S, t j
      let W := { W with
        view := v, chals := W.chals ++ picks.filterMap (·.2), opens := fun j => W.opens j + spread (.step v) ((t j).1, (t j).2.1, (t j).2.2.1, 0)
        chain := fun j => (if sent v = 0 then all.1 j else (W.chain j).1,
          if sent v < done v ∧ j ∈ keepers S then (W.chain j).2.1 ++ [all.2.2.1 j] else (W.chain j).2.1, (W.chain j).2.2) }
      let fit ← if sent v < done v then does (met v (.ofNat 16 (sent v)) (fun j => .chain (W.chain j)) fun j => (m j).2.1) else pure S
      if fit = S then
        match ← release k sumOf m (List.range' (sent v) (done v - sent v)) W with
        | .inl W => rounds toss plan ((List.range' masked more).map fun i => all.2.1 (.ofNat 16 i)) W
        | .inr e => pure e
      else do dispute W; raise { named := S \ fit }; pure .stalled
/-- One list, from List to its end. Lists that did not pass are closed. -/
def serve (l : Listing p) (plan : List ℕ) : X.Office (Ending p) := do
  let r ← ExceptT.run do
    let m : p.Party → X.R.K × X.R.K ← round l.signers (.list l)
    let W : X.Walk := { view := { list := l }, opens := fun j => (m j, 0) }; let κ := ∑ j ∈ l.signers, m j
    if κ ∈ Set.range X.R.enc then rounds k sumOf (invFun X.R.enc κ) (plan ++ [0]) [] W else do dispute W; pure .stalled
  order (.notice l.signers (.close l.coin))
  pure (match r with | .ok e => e | .error e => .event e none)

/-! ## Many batches and lists -/
/-- The books: named and late parties, the count of events, the stock, the batches that have begun with their ends, the count of their attempts, and the lists with
the sums `e` of their attempts and their ends. -/
structure Books (p : Profile) where
  (named late : Finset p.Party := ∅) (events : ℕ := 0)
  (attempts : List Stock := []) (kits coins : List Name := [])
  (batches : List (Name × (Event p ⊕ List Stock)) := []) (tries : ℕ := 0)
  lists : List (Listing p × (Name → Vec 5 Fq) × Ending p) := []
/-- The next step: a batch with the size of `K`, or a list with its schedule of Masks. -/
inductive Turn (p : Profile) | batch (b : Name) (size : ℕ) | list (l : Listing p) (plan : List ℕ) | rest
namespace Books
variable (B : Books p)
def active : Finset p.Party := univ \ (B.named ∪ B.late)
/-- A party that is named leaves the late ones. -/
def suffer (e : Event p) : Books p := { B with named := B.named ∪ e.named, late := (B.late ∪ e.late) \ (B.named ∪ e.named), events := B.events + 1 }
/-- What the coordinator asks of a step, under the cap `Q`. A batch is new, and its preparers are neither named nor late. A list has such signers, among the
preparers of its items, which are distinct and in stock. No request is empty. -/
def Admits (X : Firm p) (Q : ℕ) : Turn p → Prop
  | .batch b size => b ∉ B.batches.map (·.1) ∧ X.crew b ⊆ B.active ∧ size ≤ (X.attempts b).length ∧ B.tries + (X.attempts b).length ≤ Q
  | .list l plan => l.signers ⊆ B.active ∧ #l.signers = p.T ∧ (∀ y ∈ .coin l.coin :: l.items, l.signers ⊆ X.makers y) ∧ l.items.Nodup ∧
      l.positions ≠ [] ∧ l.positions.length ≤ 16 ∧ l.coin ∈ B.coins ∧
      (∀ x ∈ l.positions, x.kit ∈ B.kits ∧ ∃ y ∈ B.attempts, y.attempt = x.attempt ∧ y.w = x.commit) ∧
      plan.sum = l.positions.length ∧ (0 :: plan ++ [0]).IsChain fun a b => 0 < a + b
  | .rest => False
/-- The sum `e` of an attempt in stock. -/
def sum (a : Name) : Vec 5 Fq := ((B.attempts.find? (·.attempt = a)).map (·.e)).getD 0
/-- The books after a list. A pass at position `i` with no event frees the later attempts and their kits that were not masked. All other items of the list are spent. -/
def afterList (l : Listing p) (r : Ending p) : Books p :=
  let kept : ℕ × ℕ := match r with | .signed i n _ | .missed i n => (i + 1, n) | _ => (16, 16)
  let B := { B with
    attempts := B.attempts.filter fun y => y.attempt ∉ (l.positions.take kept.1).map (·.attempt)
    kits := B.kits.filter (· ∉ (l.positions.take kept.2).map (·.kit)), coins := B.coins.filter (· ≠ l.coin), lists := (l, B.sum, r) :: B.lists }
  match r with | .event e _ => B.suffer e | _ => B
/-- The books after a batch. After an event nothing of it is used. -/
def afterBatch (X : Firm p) (b : Name) : Except (Event p) (List Stock) → Books p
  | .error e => { B.suffer e with batches := (b, .inl e) :: B.batches, tries := B.tries + (X.attempts b).length }
  | .ok x => { B with
      attempts := B.attempts ++ x, kits := B.kits ++ (X.items b).filterMap fun | .kit κ => some κ | _ => none
      coins := B.coins ++ (X.items b).filterMap fun | .coin n => some n | _ => none
      batches := (b, .inr x) :: B.batches, tries := B.tries + (X.attempts b).length }
end Books
/-- Up to `n` steps by the rule `next`, which reads the books alone, also for the message of a list. A step that the books do not admit is skipped. -/
def session (Q : ℕ) (next : Books p → Turn p) : ℕ → Books p → X.Office (Books p)
  | 0, B => pure B
  | n + 1, B => do
    let B ← if B.Admits X Q (next B) then match next B with
        | .batch b size => B.afterBatch X b <$> (prepare k.1.2 b size).run
        | .list l plan => B.afterList l <$> serve k B.sum l plan
        | .rest => pure B
      else pure B
    session Q next n B
/-- The coordinator, from the key on. -/
def coordinator (X : Firm p) (Q : ℕ) (next : Books p → Turn p) (n : ℕ) : X.Office (Books p) := do
  let k : Option Public ← order .key
  k.elim (pure {}) fun k => session k Q next n {}
end Firm

end RobustTables

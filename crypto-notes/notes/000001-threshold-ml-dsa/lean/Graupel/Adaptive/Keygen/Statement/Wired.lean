import Graupel.Adaptive.Keygen.Statement.Wire
import Graupel.Keygen.Links.Statement.Claim
/-! # Rounds 23 to 32 on real messages under adaptive corruption: the layer for one party, and the claims

The win is split by the least party h that never falls. The layer runs the real code of all other parties on its own tables, and
it dresses the messages of h from the game with one party. Beside the coins of h and its shares from the engine, only four kinds of values are hidden from it: the points that h deals to
honest parties, the check share of h until it opens, and the stored keys and coin keys of honest parties. It leaves their cells
unread, and it writes them at a fall or at the opening. It reads the other commitments from its table of G, and it stops a party
that passes an echo or an opening by a guess.

*Terms.* The layer writes G and four kinds of streams, so both must be random oracles that a reduction may set, and the static steps
from keys do not carry over. The guesses are paid once for each of the T terms, where Theorem B in proofs/adaptive-graupel.md pays them once. Its terms for a
collision of the hash and for a search of keys are in Keyed. Splits and Unforgeable run over the ideal engine of Game.
Alone is the form that an engine on real messages can use.

*Work* is not counted. Looks are free in the counts, and each new look makes the layer draw about 2 ^ 21 bytes for a pair or 2 ^ 30
for coins. Spare has about 2 ^ 37.6 bytes (computed). A search is a program only as an index on the first 64 bytes, and as a scan the
127 searches cost 127 q steps. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Stream Point View Reply follows honest lead checks price)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Lines Coins MaskTape ErrorTape Peer among used guesses)
open MoulinUnaided (Bits shareBits)
open Graupel.Release (Entry)
variable (Λ : Tools) (T N : ℕ) (h : Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count)

/-! ## The tables of the layer -/
/-- A read of G or of a secret stream, a write, a read that takes y if the cell is empty, and a search of G for the first 64 bytes
of a commitment. -/
inductive Note
  | read (z : Spot ⊕ Secret Λ) | write (z : Spot ⊕ Secret Λ) (y : Cell.Ans Λ (.inr z))
  | fill (z : Λ.Paired Λ.Name Λ.Hist) (y : Lines) | search (x : Spot)
abbrev Note.Ans : Note Λ → Type | read z => Cell.Ans Λ (.inr z) | write .. => Unit | fill .. => Lines | search _ => Option Bits
abbrev Notes := Tab fun z => Cell.Ans Λ (.inr z)
def noting {Q : Type} {R : Q → Type} : (x : Note Λ) → Notes Λ → Prog Q R (x.Ans × Notes Λ)
  | .read z, t => (t z).elim ((fun y => (y, update t z y)) <$> sample (Cell.law Λ (.inr z))) fun y => pure (y, t)
  | .write z y, t => pure ((), update t z y)
  | .fill z y, t => let y := (t (.inr (.inl z))).getD y; pure (y, update t (.inr (.inl z)) y)
  | .search x, t => pure (if e : ∃ y : Digest × Vow, t (.inl (x.1, x.2.1, y.1)) = some y.2 ∧ y.2.1 = x.2.2 then some e.choose.2.2 else none, t)
/-- Programs that make the calls R and use the tables. -/
abbrev Over {Q : Type} (R : Q → Type) := Prog (Q ⊕ Note Λ) (Two R (Note.Ans Λ))

/-! ## The key store of the layer -/
/-- Uniform values of the layer: the sealed points of h, and values for cells that it writes. -/
structure Spare where
  (sealed : Party → Point) (dealt : Party → Lines) (hidden named : Party × Party → Lines) (coins : Party → Coins)
/-- What stands for the hidden values: the coins of h, its streams toward honest parties, the keys of honest parties, and the point
of h for the party that moves. The layer takes 0 for all but the point, and keep is false. The proof also uses the true values. -/
structure Stand where
  (keep : Bool) (masks : MaskTape) (errors : ErrorTape) (streams : Party → Point) (keys : Party × Party → Key) (point : Option Point)
/-- The store, the points that h dealt, its pad on the check share, and the last value of G that a party read at each party. -/
structure Vault where (store : Store Λ) (given : Party → Point) (pad : Moulin.F) (opened : Party → Vow)
section
variable {Λ} {Q : Type} {R : Q → Type} (ask : (z : Ask) → Prog Q R z.Ans) (C : Finset Party) (e : Spare) (P : Stand)
def note (x : Note Λ) : Over Λ R x.Ans := call (Sum.inr x)
def reading : (z : Cell Λ) → Over Λ R z.Ans
  | .inl z => (ask z).via fun x => call (R := Two R (Note.Ans Λ)) (.inl x) | .inr z => note (.read z)
/-- The real store on the tables. -/
def Vault.real (w : Vault Λ) (x : (Oracle ⊕ Stream) ⊕ Keygen.Links.Prim Λ) : Over Λ R (Two (Two Oracle.Ans Stream.Ans) (Keygen.Links.Prim.Ans Λ) x × Vault Λ) :=
  (fun r => (r.1, { w with store := r.2 })) <$> running N (reading ask) C (call x) w.store
/-- The cell of the stored key of i with j. -/
def Vault.cell (w : Vault Λ) (i j : Party) (s : Λ.Name) : Λ.Paired Λ.Name Λ.Hist :=
  turned (w.store.2 i) ((w.store.1.names i j, min i j, max i j), min i j, max i j, .stored s)
/-- The store that reads no hidden cell. -/
def guarded : (x : (Oracle ⊕ Stream) ⊕ Keygen.Links.Prim Λ) → Vault Λ → Over Λ R (Two (Two Oracle.Ans Stream.Ans) (Keygen.Links.Prim.Ans Λ) x × Vault Λ)
  | .inr (.pad i ι d x), w => w.real N ask C (.inr (.pad i ι d (if i = h ∧ ¬ P.keep then 0 else x)))
  | .inr (.point i j s d), w => if j = h ∧ ¬ s then pure (P.point.getD (w.given i), w) else
      (fun r => (r.1, if i = h ∧ s then { r.2 with given := update w.given j r.1 } else r.2)) <$>
        if i = h ∧ s ∧ j ∉ C then pure (P.streams j, w) else w.real N ask C (.inr (.point i j s d))
  | .inr (.encrypt i j d x), w => if i ≠ h then w.real N ask C (.inr (.encrypt i j d x)) else
      (fun r => (r.1, { r.2 with given := update w.given j x })) <$>
        if j ∈ C then w.real N ask C (.inr (.encrypt i j d (if P.keep then x else 0))) else pure (e.sealed j, w)
  | .inr (.decrypt i j d x), w => if j = h then pure (P.point.getD (w.given i) + (x - e.sealed i), w)
      else w.real N ask C (.inr (.decrypt i j d x))
  | .inr (.masks i s), w => if i = h then pure (P.masks, w) else w.real N ask C (.inr (.masks i s))
  | .inr (.errors i d), w => if i = h then pure (P.errors, w) else w.real N ask C (.inr (.errors i d))
  | .inr (.vow i d x), w => if i ≠ h then w.real N ask C (.inr (.vow i d x)) else do
      let u ← w.real N ask C (.inr (.pad i 31 d 0)); pure (← sample (unif Vow), { u.2 with pad := u.1.2.2.2 })
  | .inr (.reveal i), w => if i = h then (·, w) <$> sample (unif Digest) else w.real N ask C (.inr (.reveal i))
  | .inr (.stored i j s), w =>
      if j ∈ C then (·.2.2, w) <$> note (.fill (w.cell i j s) (e.named (min i j, max i j))) else pure (P.keys (min i j, max i j), w)
  | .inr (.coinKey i ..), w => pure (P.keys (i, i), w)
  | .inr (.G x), w => (fun r => (r.1, { r.2 with opened := update w.opened x.2.1 r.1 })) <$> w.real N ask C (.inr (.G x))
  | x, w => w.real N ask C x
end

/-! ## The layer -/
/-- Whether the shares are named, the parties, the store, the fallen parties, the history and the view on which each party sent in
each round, the committed values that h heard, the handle, what stands for the point of h in each sum, and whether h has dealt. -/
structure Desk where
  (named : Bool) (seats : Party → Seat Λ) (vault : Vault Λ) (fallen : Finset Party) (said : Party → ℕ → Option (Λ.Hist × View))
  (commits : Party → Moulin.F) (handle : Option Digest) (lists : Party → Option Point) (dealt : Bool)
variable {Λ} (k : Desk Λ) (e : Spare)
/-- What the echoes and the commitments give but for a guess. Party i moves from k.seats i to b on the order o and leaves the store w.
The layer stops a party that passes its tests without this. -/
def Desk.Sound (i : Party) (o : Order Λ) (b : Seat Λ) (w : Vault Λ) : Prop := let a := k.seats i
  (a.round = 28 ∨ 30 ≤ a.round → ∀ j ∈ honest N k.fallen, j ≠ i → k.said j a.round = some (a.hist, a.view) ∧
    w.store.1.names j i = w.store.1.names i j ∧ match o with
      | .reply (.vows x) .. => x j = (k.seats j).vow | .reply (.openings r) .. => r j = (k.seats j).opening | _ => True) ∧
  (a.round = 31 → (∀ d ∈ k.handle, b.group = d) ∧
    ∀ j, Peer N h j → (partialInv shareBits ((a.vows j).2 - (w.opened j).2)).getD 0 = k.commits j)
section
variable {Q : Type} {R : Q → Type} (ask : (z : Ask) → Prog Q R z.Ans)
/-- The step of party i from the state a, and the state of the layer after it. -/
def Desk.step (P : Stand) (i : Party) (a : Seat Λ) (o : Order Λ) : Over Λ R (Option Keygen.Links.Message × Option Secrets × Desk Λ) :=
  (fun r =>
    let b := r.1.2.2
    if r.1.1.isSome ∧ ¬ k.Sound N h i o b r.2 then
      (none, none, { k with seats := update k.seats i { k.seats i with round := 0 }, vault := r.2 }) else
    (r.1.1, r.1.2.1, { k with seats := update k.seats i b, vault := r.2, said :=
      (if r.1.1.isSome then update k.said i (update (k.said i) b.round (b.hist, b.view)) else k.said) })) <$>
    (a.step T N loads o).serve (guarded N h ask k.fallen e P) k.vault
/-- The values in the commitments that b lists, as far as the table of G holds them. -/
def searched (b : Seat Λ) : Over Λ R (Party → Moulin.F) := among (Peer N h) fun j =>
  (fun r => (r.bind fun z => partialInv shareBits ((b.vows j).2 - z)).getD 0) <$> note (.search (Λ.sid b.hist.1, j, (b.vows j).1))
/-- G is set to open the commitment of b to x. -/
def opening (b : Seat Λ) (x : Moulin.F) : Over Λ R Unit := note (.write (.inl (Λ.sid b.hist.1, h, b.opening)) (b.vow.1, b.vow.2 - shareBits x))
/-- The stored keys of honest parties with fallen ones. -/
def Desk.keys : Over Λ R (Party × Party → Key) := (fun y q => y q.1 q.2 + y q.2 q.1) <$> each 128 fun i =>
  among (fun j => i ∈ honest N k.fallen ∧ j ∈ k.fallen ∧ j.val < N) fun j => Prod.fst <$>
    guarded N h ask k.fallen e ⟨false, 0, 0, 0, 0, none⟩ (.inr (.stored i j (k.seats i).hist.1)) k.vault
/-- At the fall of j, with the point x of h, the share y and the keys K of j, the hidden cells are written. -/
def Desk.shows (j : Party) (x : Point) (y : RQ) (K : Party → Key) : Over Λ R Unit := do
  let d := (k.seats h).dealt; let n := (k.vault.store.1.names h j, min h j, max h j); let u := e.dealt j
  if k.dealt then
    (if j ∈ follows T N h then note (.write (.inr (.inl (n, h, j, .point d.1 d))) (u.1, x, u.2.2))
      else note (.write (.inr (.inl (n, h, j, .encrypt d.1 d))) (u.1, e.sealed j - x, u.2.2)))
  if k.handle.isSome then
    let _ ← each 128 fun i => if i ∈ honest N k.fallen ∧ i ≠ j then note (.write (.inr (.inl (k.vault.cell i j (k.seats i).hist.1)))
      ((e.hidden (min i j, max i j)).1, (e.hidden (min i j, max i j)).2.1, K i)) else pure ()
  if (k.seats j).round = 32 then note (.write (.inr (.inr (.coinKey j (k.seats j).hist (Λ.record (y, update K j 0)))))
    ((e.coins j).1, (e.coins j).2.1, (e.coins j).2.2.1, K j))
end
abbrev Under (Λ : Tools) := Over Λ (Tamper.Named (Solo.Call.Ans T N F) Names)
def solo' (x : Solo.Call T N F) : Under T N F Λ x.Ans := call (Sum.inl (Sum.inl x))
/-- The message of h: the layer's own message m, with the parts that read secrets from the message m' of the game. -/
def dressed (ι : ℕ) (m : Keygen.Links.Message) (m' : Keygen.Whole.Message) : Keygen.Links.Message :=
  { m with padded := m.padded + (if ι = 24 ∨ 30 ≤ ι then 0 else used ι m'.padded), rows := m'.rows, shown := m'.shown
           sealed := m.sealed + m'.points }
/-- After a message m of h, which moved from a to b. The game gets the streams toward fallen parties and the committed values,
unless it has given its message early. -/
def own (a b : Seat Λ) (o : Order Λ) (early : Option (Option Keygen.Whole.Message)) (m : Keygen.Links.Message) :
    Under T N F Λ (Option Keygen.Links.Message × Desk Λ) := do
  let x ← if a.round = 30 then searched N h b else pure k.commits
  let m' ← early.elim (solo' T N F (.reply (match o with
    | .begin .. => .begin | .reply p .. => (p.cut N).reply k.vault.given 0 (update x h k.vault.pad) 0 0))) pure
  m'.elim (pure (none, { k with seats := update k.seats h { a with round := 0 } })) fun m' => do
    if a.round = 30 then opening h b (m'.padded.2.2.2 + k.vault.pad)
    pure (some (dressed b.round m m'), { k with
      seats := update k.seats h { b with draw := ⟨0, 0, 0, 0, 0, 0, 0⟩, points := if b.round = 24 then 0 else b.points }
      commits := x, dealt := k.dealt || b.round = 24 })
/-- One order to party i. The test of h on its own widths comes first. The first store names the change. -/
def ordered (i : Party) (o : Order Λ) : Under T N F Λ (Option Keygen.Links.Message × Desk Λ) := do
  let a := k.seats i
  let early ← match o with
    | .reply (.coin ω) .. => if i = h ∧ a.round = 25 then some <$> solo' T N F (.reply (.coin ω)) else pure none
    | _ => pure none
  if early matches some none then pure (none, { k with seats := update k.seats h { a with round := 0 } }) else
  let y ← if a.round = 28 then (·.elim 0 listed) <$> solo' T N F (.list i) else pure 0
  let r ← k.step T N h loads e (toSolo T N F) ⟨false, 0, 0, 0, 0, some y⟩ i (if i = h ∧ a.round = 28 then { a with points := y } else a) o
  let b := r.2.2.seats i; let k' := { r.2.2 with lists := if a.round = 28 ∧ b.round = 29 then update k.lists i y else k.lists }
  match r.1, r.2.1 with
  | some m, some p => if k.handle.isSome then pure (some m, k') else do
      solo' T N F (.change ⟨p.handle, ← k.keys N h e (toSolo T N F),
        fun j => coefficientElement fun n => b.view.opened (.ok n) + (k.seats j).points.1 n⟩)
      pure (some m, { k' with handle := p.handle })
  | some m, none => if i ≠ h then pure (some m, k') else own T N h F k' a b o early m
  | none, _ => pure (none, k')
/-- A state with no key for parties outside the committee. -/
def trim (s : State E) : State E := { s with secrets.keys := fun j => if j.val < N then s.secrets.keys j else 0 }
/-- The parties after the call seat, if the shares are not named whole. -/
def seated (whole : Bool) (C : Finset Party) (s : Party → Seat Λ) (j : Party) (x : Held) : Party → Seat Λ :=
  if ¬ whole ∧ j ∈ honest N C ∧ j ≠ h ∧ (s j).round = 21 then update s j { s j with held := x, round := 22 } else s
variable (Λ) (whole : Bool)
/-- If whole holds, the naming moves all parties, as in Wire. Else it moves h alone, and the call seat moves each other party. -/
def serving : (x : Call Λ T N F ⊕ Names) → Desk Λ → Under T N F Λ (Tamper.Named (Call.Ans Λ T N F) Names x × Desk Λ)
  | .inr σ, k => if k.named then pure ((), k) else if ¬ whole then (fun _ => ((), { k with
      named := true, seats := update k.seats h { k.seats h with held := 0, round := 22 } })) <$> call (Sum.inl (Sum.inr σ)) else do
      let σ := mixed k.fallen σ (← sample (unif _)); let _ ← call (Sum.inl (Sum.inr σ))
      pure ((), { k with named := true, seats := fun j => { k.seats j with held := if j = h then 0 else σ (some j), round := 22 } })
  | .inl (.move x), k => (·, k) <$> if Open Λ T N F k.seats x then solo' T N F (.move x) else pure (refusal T N F x)
  | .inl (.stream z), k => (·, k) <$> solo' T N F (.stream z)
  | .inl (.hash x), k => (·, k) <$> note (.read (.inl x))
  | .inl (.order i o), k => if i ∉ honest N k.fallen then pure (none, k) else ordered T N h loads F k e i o
  | .inl (.fall j), k => if N ≤ j.val then pure (none, k) else solo' T N F (.move (.corrupt j)) >>= (·.elim (pure (none, k)) fun u => do
      let x := (← solo' T N F (.point j)).getD 0; let u := (trim N u.1, u.2.map (trim N)); let a := k.seats j
      k.shows T N h e j x u.1.secrets.share u.1.secrets.keys
      let a := { a with points := a.points + (k.lists j).elim 0 (x - ·) }
      pure (some (a, if a.round = 32 then u else blank T N j), { k with fallen := insert j k.fallen, seats := update k.seats j a }))
  | .inl (.look z), k => if Shown k.fallen z then (fun y => (some y, k)) <$> note (.read (.inr z)) else pure (none, k)
  | .inl (.seat j x), k => pure ((), { k with seats := seated N h whole k.fallen k.seats j x })
instance : Fintype Coins := inferInstance
def Spare.law : PMF Spare := do pure ⟨← unif _, ← unif _, ← unif _, ← unif _, ← unif _⟩
def Desk.start : Desk Λ := ⟨false, Seat.blank, ⟨(⟨default, 0, fun _ => none⟩, fun _ => ∅), 0, 0, 0⟩, ∅, fun _ _ => none, 0, none,
  fun _ => none, false⟩
/-- The adversary in the game with one party. -/
def wired (A : Adversary Λ T N F) : (solo T N h F c).Adversary := fun _ => do
  let e ← sample Spare.law
  let r ← ((A ()).serve (serving Λ T N h loads F e whole) (.start Λ)).serve (fun
    | .inl x, t => (·, t) <$> call x
    | .inr x, t => noting Λ x t) (fun _ => none : Notes Λ)
  pure (kept N h r.1.2.fallen r.1.1)

/-- A party has stored, h is the least party that has not fallen, and the forgery counts. -/
def verdict (f : Forgery types) (s : Party → Seat Λ) (g : Config (scheme F T N)) (l : List Entry) : Keygen.Code Prop :=
  (lead N (fallen T N F g) = h ∧ (∃ i, (s i).round = 32) ∧ ·) <$> onQuery ((model F T N).forged 4 (c.new T N F l) f g)
/-- The real code as a protocol over an engine that hands rows to h alone. The other parties get their rows by seat, and h cannot fall. -/
def cellHost : Keygen.Whole.Host (Forgery types) where
  S := Stage Λ T N F
  Z := Cell Λ
  Q := Call Λ T N F
  I := Unit
  V := Cell.Ans Λ
  R := Call.Ans Λ T N F
  ν := Cell.law Λ
  init := pure ((), false, Seat.blank, (⟨default, 0, fun _ => none⟩, fun _ => ∅), ⟨⟨View.start.table, []⟩, blank T N, ()⟩, [])
  enter x u := pure (true, update u.2.1 h { u.2.1 h with held := x h, round := 22 }, u.2.2)
  answer
    | .seat j x, (b, s, w, g, l) => pure ((), b, seated N h false (fallen T N F g) s j x, w, g, l)
    | .fall i, u => if i = h then pure (none, u) else answer Λ T N loads F (.inl (.fall i)) u
    | x, u => answer Λ T N loads F (.inl x) u
  last f u := onAsk Λ (verdict Λ T N h F c f u.2.1 u.2.2.2.1 u.2.2.2.2)

/-! ## The claims -/
/-- The calls of oracles and streams, the calls of G, and the moves of signing, orders, falls, seats and the end of the engine. Looks at
secret streams are free. -/
def isOracle : Call Λ T N F ⊕ Names → Bool | .inl (.move x) => x.isOracle | .inl (.stream _) => true | _ => false
def isHash : Call Λ T N F ⊕ Names → Bool | .inl (.hash _) => true | _ => false
def isMessage : Call Λ T N F ⊕ Names → Bool | .inl (.move x) => !x.isOracle | .inl (.order ..) | .inl (.fall _) | .inl (.seat ..) | .inr _ => true | _ => false
def Counted (A : Adversary Λ T N F) (qH q M : ℕ) : Prop :=
  Law.Calls (isOracle Λ T N F) (A ()) qH ∧ Law.Calls (isHash Λ T N F) (A ()) q ∧ Law.Calls (isMessage Λ T N F) (A ()) M
def Always (p : ∀ Λ T N (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (_ : Count), Adversary Λ T N F → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ Λ T N loads E F c A qH q M, 2 ≤ T → T ≤ N → N ≤ 128 → Counted Λ T N F A qH q M → p Λ T N loads E F c A qH q M
/-- **The split on real messages.** Each term pays for guessed tags, guessed openings and colliding commitments. -/
def Splits : Prop := Always fun Λ T N loads _ F c A _ q M => forge Λ T N loads F c A ≤
  ∑ h : Party with h.val < T, ((solo T N h F c).chance N (others N h) (wired Λ T N h loads F c true A) + guesses q M)
/-- **One cell**, over the static ideal engine with all parties but h corrupt. -/
def Alone : Prop := Always fun Λ T N loads _ F c A _ q M => ∀ h : Party, h.val < T →
  (cellHost Λ T N h loads F c).chance N (others N h) A ≤ (solo T N h F c).chance N (others N h) (wired Λ T N h loads F c false A) + guesses q M
/-- The calls and other moves of each forger after the ideal key generation. -/
def Costs : Prop := Always fun Λ T N loads _ F c A qH _ M => ∀ h whole,
  After.Bounded F T N (Solo.forger T N F c h (wired Λ T N h loads F c whole A)) (qH + 6 * M) (M + 1)
/-- **Down to the problems of the signing claim.** -/
def Unforgeable : Prop := Always fun Λ T N loads E F c A qH q M => ∀ ε, 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε →
  forge Λ T N loads F c A ≤ ∑ h : Party with h.val < T, (guesses q M + checks (qH + 6 * M) + price (After.limit F T N
    (Solo.forger T N F c h (wired Λ T N h loads F c true A)) After.drawn After.Ideal.table c.late ε (qH + 6 * M) (M + 1)))
/-- The bound with x in place of the generator's term and y in place of the chance of the key-only forger. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  Always fun Λ T N loads E F c A qH q M => ∀ ε, 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε →
  forge Λ T N loads F c A ≤ ∑ h : Party with h.val < T,
    let B := Solo.forger T N F c h (wired Λ T N h loads F c true A); let S := After.central F T N B; let n := calls (qH + 6 * M) (M + 1)
    guesses q M + checks (qH + 6 * M) + price (bound n ε (After.advCollision F T N B + n / 2 ^ 256)
      (After.Ideal.table c.late S + x ((After.Solver.generator After.drawn F T N c.late).run B ()) + After.advLock c.late After.drawn S)
      ((if c.late then 2 ^ (1.21 : ℝ) else 1) * y ((After.Solver.forger After.drawn F T N c.late).run B)))
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
/-- For 128 terms and 2 ^ 64 messages the guesses cost at most 2 ^ (-177) up to 2 ^ 128 calls of G and 2 ^ (-143) up to 2 ^ 180. From
2 ^ 256 calls on one term passes 1. -/
def Figures : Prop := (∀ q M : ℕ, M ≤ 2 ^ 64 → (q ≤ 2 ^ 128 → 128 * guesses q M ≤ 1 / 2 ^ 177) ∧ (q ≤ 2 ^ 180 → 128 * guesses q M ≤ 1 / 2 ^ 143)) ∧
  1 ≤ guesses (2 ^ 256) 0
end Graupel.Adaptive.Keygen.Wire

import MoulinTables.Statement.Two.Numbers
import MoulinTables.Statement.Signers

/-! # Frazil in two rounds: the ideal steps, the honest preparers and the game

The model is that of three rounds (`Vault` and `Signers`), with the points at which the adversary sees more or names more. An attempt holds its kit, so a position names its attempt in the place
of a kit. Answer takes the place of Mask and Release, and shows `v` with the verdict. A pass lets honest parties reclaim on this attempt in each list
in which they have sent its body. The adversary names its pieces of `r`, `γ` and `r̂`, and their `υ` are drawn for it. A request with a
position that has no pick sends no body and closes the list. The adversary can ask for fewer positions instead. -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open Moulin (Digits)

/-- A profile with its row and the prime `p'`. -/
structure Profile extends MoulinTables.Profile where (row : Row) (digit : ℕ)
/-- The bounds on a profile that the proof reads. As in three rounds, they ask no honest majority, and proofs/frazil.md realizes the ideal steps only for
`2f + 1 ≤ T`, `n₀ = C(N, f)`, `N ≤ 25`, which lies under the five primes, and panels of preparers. They do not bound the noise from above. -/
structure Profile.Ok (p : Profile) : Prop where
  /-- Two signer sets share `f + 1` members. -/
  overlap : #p.preparers + p.f < 2 * p.T
  sizes : p.N ≤ 256 ∧ Fits p.row p.seeds p.digit ∧ p.f + 1 ≤ p.T₁ ∧ p.f + 1 ≤ p.T₂
  panels : ∀ a, (∀ i, #(p.wide a i) = p.T₁) ∧ ∀ i, #(p.narrow a i) = p.T₂
  widths : 0 ≤ p.dev.1 ∧ 0 ≤ p.dev.2 ∧ p.row.smooth₁ + 32 * 1183 ^ 2 ≤ (p.T₁ - p.f : ℕ) * p.dev.1 ^ 2 ∧
    p.row.smooth₂ + 1200 ^ 2 ≤ (p.T₂ - p.f : ℕ) * p.dev.2 ^ 2
  ranks : ∀ A w, Injective (p.rank A w)
variable (p : Profile)
abbrev Profile.Party := Fin p.N
abbrev Listing := MoulinTables.Listing p.toProfile
/-- The weighted points of a nonce and the moves of the centres, for each member and place. -/
structure Split where
  (unit₁ base₁ : p.Party → Vec 5 (Ring p.row)) (unit₂ base₂ : p.Party → Vec 6 (ZMod (2 ^ (p.row.n - 1))))
  (move₁ : p.Party → Vec 5 ℝ) (move₂ : p.Party → Vec 6 ℝ)
variable {p}
/-- The units of the honest members of each panel sum to 1. -/
def Split.Sums (s : Split p) (C : Finset p.Party) (a : Name) : Prop :=
  (∀ i, ∑ j ∈ p.wide a i \ C, s.unit₁ j i = 1) ∧ ∀ i, ∑ j ∈ p.narrow a i \ C, s.unit₂ j i = 1
/-- The noise `(y_j, y'_j)` of party `j`, which is zero off its panels. -/
def Split.noise (s : Split p) (a : Name) (x : Pair) (j : p.Party) : PMF Pair := indep₂
  (fun i => if j ∈ p.wide a i then gauss p.dev.1 (q * (s.unit₁ j i * p.row.k₁ * x.1 i + s.base₁ j i).val / 2 ^ p.row.n + s.move₁ j i) else pure 0)
  fun i => if j ∈ p.narrow a i then gauss p.dev.2 (q * (s.unit₂ j i * p.row.k₂ * x.2 i + s.base₂ j i).val / 2 ^ (p.row.n - 1) + s.move₂ j i)
    else pure 0

/-! ## The vault -/
variable (p) in
/-- The calls of the ideal steps. -/
inductive Ask
  | key
  /-- A new attempt with its kit. It shows the known `υ` and the opened values. -/
  | attempt (a : Name) (known : Fin p.seeds → Piece p.row p.seeds)
  | coin (n : Name)
  | commit (a : Name) (C : Finset p.Party) (split : Split p)
  | plus (κ : Toss) (l : Listing p) (i : ℕ)
  | complete (l : Listing p)
  /-- The value `v`, and `μ + c s₁` if the verdict is a pass. -/
  | answer (a : Name) (c : Chal)
abbrev Ask.Reply : Ask p → Type
  | key => Option Public | attempt .. => (Fin p.seeds → Piece p.row p.seeds) × Opened p.row | coin _ => Unit
  | commit .. => Vec 5 Fq × Vec 6 Fq | plus .. => Plus | complete _ => Toss | answer .. => Fm p.seeds × Option (Vec 5 Fq)
variable (p) in
/-- All secrets beside the key, and the table of `H₊`. A name that was not drawn holds zeros. -/
structure Vault where
  attempts : Name → Attempt p.row p.seeds := fun _ => ⟨⟨0, 0, 0⟩, 0, 0, 0, 0, 0⟩
  coins : Name → Toss := 0
  shifts : Toss × Listing p × ℕ → Option Plus := fun _ => none
/-- The true answers. -/
def Vault.answer (key : Key) : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
  | .key, V => pure (if KeyTest key.2 then some key.pub else none, V)
  | .attempt a known, V => do
    let x ← p.row.table; let υ ← unif (Fin p.seeds → Piece p.row p.seeds); let hidden ← unif (Piece p.row p.seeds)
    let dither ← unif (Piece p.row p.seeds); let E ← p.row.coin; let o ← unif Dial; let μ ← unif (Vec 5 Fq)
    let e : Opened p.row := ((fun i : Fin 256 => (product x key.2 i : Ring p.row)) - ∑ U, (known U).1 - hidden.1,
      (fun i : Fin 128 => (p.row.gain * gram key.2 (i.castLE (by norm_num)) : Fp)) - ∑ U, (known U).2.1 - hidden.2.1,
      o - E.1 - (∑ U, (known U).turn (υ U) + hidden.turn dither))
    pure ((υ, e), { V with attempts := update V.attempts a ⟨⟨known, υ, e⟩, x, hidden, dither, E, μ⟩ })
  | .coin n, V => do pure ((), { V with coins := update V.coins n (← unif Toss) })
  | .commit a C split, V => do
    let t := V.attempts a
    let y ← each p.N fun j => if j ∈ C then pure 0 else split.noise a t.x j
    pure ((modq (∑ j, y j).1 - t.mask, modq (∑ j, y j).2 + key.1.2.app t.mask), V)
  | .plus κ l i, V => (fun r => (r.1, { V with shifts := r.2 })) <$> lookUp V.shifts (κ, l, i)
  | .complete l, V => pure (V.coins l.coin, V)
  | .answer a c, V => let t := V.attempts a; let v := t.value c
    pure ((v, if t.Passes (arc p.row p.digit v) then some (t.mask + modq (scale c key.2.1)) else none), V)

/-! ## The book -/
variable (p)
/-- A list, the reported coin, and the numbers of positions that the later requests name. -/
structure View where
  list : Listing p
  toss : Toss := 0
  steps : List ℕ := []
/-- A list at a party: the view, and the number of positions whose bodies were sent. -/
structure Open where (view : View p) (sent : ℕ := 0)
/-- The record of a complete list: its coin, the challenges of the positions that may be asked for, the number that were asked for, and whether
one has passed. -/
structure Record where (list : Listing p) (toss : Toss) (ready : List Chal := []) (asked : ℕ := 0) (passed : Prop := False)
/-- Items and marks are those of three rounds, with no kit. -/
structure Book where
  key : Option Public := none
  keyed : Prop := False
  (made : Set Item := ∅) (committed : Set Name := ∅)
  mark : p.Party → Item → Option Mark := fun _ _ => none
  /-- The value `w*` that a party took. -/
  took : p.Party → Name → Digits := 0
  lists : p.Party → Name → Option (Open p) := fun _ _ => none
  /-- All views on which a party has sent a message. -/
  called : p.Party → Set (View p) := fun _ => ∅
  records : Name → Option (Record p) := fun _ => none
  /-- The attempts that have passed. -/
  passed : Set Name := ∅
  signed : List Bytes := []
  tries : ℕ := 0
/-- The calls of the adversary beside the hash. `step` is a request for Answer on further positions. The reported coin is read at the first one. -/
inductive Call
  | key | attempt (a : Name) (known : Fin p.seeds → Piece p.row p.seeds) | coin (n : Name) | commit (a : Name) (split : Split p)
  | plus (κ : Toss) (l : Listing p) (i : ℕ) | hold (j : p.Party) (y : Item) | take (j : p.Party) (a : Name) (w : Digits)
  | list (j : p.Party) (l : Listing p) | step (j : p.Party) (n : Name) (toss : Toss) (more : ℕ) | ask (n : Name)
  | reclaim (j : p.Party) (n i : ℕ) | close (j : p.Party) (n : Name) | spend (j : p.Party) (y : Item) | restart (j : p.Party)
variable {p} in
/-- A refused call gets `none`. The last honest call of List on one list shows the coin. -/
abbrev Call.Reply : Call p → Type
  | key => Option Public | attempt .. => Option ((Fin p.seeds → Piece p.row p.seeds) × Opened p.row)
  | commit .. => Option (Vec 5 Fq × Vec 6 Fq) | plus .. => Plus | list .. => Option (Option Toss) | step .. => Option Unit
  | ask _ => Option (Fm p.seeds × Option (Vec 5 Fq)) | _ => Unit
/-- Code that calls the hash and the vault. -/
abbrev Code := Prog (Bytes ⊕ Ask p) (Two (fun _ => Out) Ask.Reply)
variable {p}
def hash (x : Bytes) : Code p Out := call (R := Two (fun _ => Out) Ask.Reply) (.inl x)
def vault (x : Ask p) : Code p x.Reply := call (R := Two (fun _ => Out) Ask.Reply) (.inr x)
/-- Pick at position `i`, with the reported coin. -/
def pick (k : Public) (l : Listing p) (toss : Toss) (i : ℕ) : Code p (Option Chal) := match l.positions[i]? with
  | none => pure none
  | some x => do
    let y ← vault (.plus toss l i); let mu ← digest hash k.pk l.msg
    firstAdmitted <$> each 16 fun j => Prod.snd <$> challengeOf hash mu (p.candidate k.1.2 x.commit y j)

namespace Book
variable (C C' : Finset p.Party) (Q : ℕ) (B : Book p)
def setMarks (j : p.Party) (f : Item → Option Mark) : Book p := { B with mark := update B.mark j f }
/-- Forgets a list, frees its attempts that meet `keep`, and spends the others. -/
def leave (j : p.Party) (n : Name) (keep : Item → Prop) : Book p :=
  { B.setMarks j fun y => if B.mark j y = some (.listed n) then some (if keep y then .free else .spent) else B.mark j y with
    lists := update B.lists j (update (B.lists j) n none) }
/-- Party `j` sends on a view of the list `n`. -/
def send (j : p.Party) (n : Name) (o : Open p) : Book p :=
  { B with lists := update B.lists j (update (B.lists j) n (some o)), called := update B.called j (insert o.view (B.called j)) }
def note (n : Name) (r : Record p) : Book p := { B with records := update B.records n (some r) }
/-- All honest signers of the list have sent on this view. -/
def Agreed (v : View p) : Prop := ∀ l ∈ v.list.signers \ C, v ∈ B.called l

/-- One call under the public key `k`. -/
def act (k : Public) : (x : Call p) → Code p (x.Reply × Book p)
  | .key => pure (some k, B)
  | .attempt a known => if .attempt a ∈ B.made then pure (none, B) else
      (fun e => (some e, { B with made := insert (.attempt a) B.made })) <$> vault (.attempt a known)
  | .coin n => if .coin n ∈ B.made then pure ((), B) else (fun _ => ((), { B with made := insert (.coin n) B.made })) <$> vault (.coin n)
  | .commit a split => if .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ split.Sums C a then
      (fun e => (some e, { B with committed := insert a B.committed, tries := B.tries + 1 })) <$> vault (.commit a C split)
    else pure (none, B)
  | .plus κ l i => (·, B) <$> vault (.plus κ l i)
  | .hold j y => pure ((), if j ∈ p.preparers \ C ∧ y ∈ B.made ∧ B.mark j y = none then
      B.setMarks j (update (B.mark j) y (some (match y with | .attempt _ => .waits | _ => .free))) else B)
  | .take j a w => pure ((), if B.mark j (.attempt a) = some .waits ∧ a ∈ B.committed then
      { B.setMarks j (update (B.mark j) (.attempt a) (some .free)) with took := update B.took j (update (B.took j) a w) } else B)
  -- Round 1. The call of the last honest signer on one list completes it.
  | .list j l => let names := l.positions.map (·.attempt)
    if l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ j ∈ l.signers ∧ names ≠ [] ∧ names.length ≤ 16 ∧ names.Nodup ∧
        B.mark j (.coin l.coin) = some .free ∧
        ∀ x ∈ l.positions, x.kit = x.attempt ∧ B.mark j (.attempt x.attempt) = some .free ∧ B.took j x.attempt = x.commit then
      let B := (B.setMarks j fun y => if y = .coin l.coin then some .spent else
        if ∃ a ∈ names, y = .attempt a then some (.listed l.coin) else B.mark j y).send j l.coin { view := { list := l } }
      if B.Agreed C { list := l } then
        (fun κ => (some (some κ), { B.note l.coin { list := l, toss := κ } with signed := l.msg :: B.signed })) <$> vault (.complete l)
      else pure (some none, B)
    else pure (none, B)
  -- Round 2. The bodies open once all honest signers have sent on one view with the true coin.
  | .step j n toss more => (B.lists j n).elim (pure (none, B)) fun o => let l := o.view.list
      if o.sent + more ≤ l.positions.length ∧ 0 < more then do
        let v : View p := ⟨l, if o.view.steps = [] then toss else o.view.toss, o.view.steps ++ [more]⟩
        let picks ← (List.range' o.sent more).mapM (pick k l v.toss)
        if none ∈ picks then pure (none, B.leave j n fun _ => False) else
          let B := B.send j n ⟨v, o.sent + more⟩
          pure (some (), (B.records n).elim B fun r =>
            if B.Agreed C v ∧ v.toss = r.toss then B.note n { r with ready := r.ready ++ picks.filterMap id } else B)
      else pure (none, B)
  -- The positions are asked for in order, up to the first pass.
  | .ask n => (B.records n).elim (pure (none, B)) fun r => match r.list.positions[r.asked]?, r.ready[r.asked]? with
      | some x, some c => if r.passed then pure (none, B) else
          (fun z => (some z, { B.note n { r with asked := r.asked + 1, passed := z.2.isSome } with
            passed := if z.2.isSome then insert x.attempt B.passed else B.passed })) <$> vault (.answer x.attempt c)
      | _, _ => pure (none, B)
  -- Reclaim on a position whose body the party has sent.
  | .reclaim j n i => pure ((), match B.lists j n with
    | some o => if i < o.sent ∧ (j ∈ C' ∨ ∃ x ∈ o.view.list.positions[i]?, x.attempt ∈ B.passed) then
        B.leave j n fun y => ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt
      else B
    | none => B)
  | .close j n => pure ((), B.leave j n fun _ => False)
  | .spend j y => pure ((), match B.mark j y with
    | some (.listed n) => B.leave j n fun _ => False
    | some _ => B.setMarks j (update (B.mark j) y (some .spent))
    | none => B)
  | .restart j => pure ((), { B.setMarks j fun y => (B.mark j y).map fun _ => .spent with lists := update B.lists j fun _ => none })
/-- The reply to a call before a key has passed its test. -/
def _root_.MoulinTables.Two.Call.refuse : (x : Call p) → x.Reply
  | .key | .attempt .. | .commit .. | .list .. | .step .. | .ask _ => none | .plus .. => 0
  | .coin _ | .hold .. | .take .. | .reclaim .. | .close .. | .spend .. | .restart _ => ()
/-- One call of the adversary. All calls wait for a key that has passed its test. -/
def step (x : Call p) (B : Book p) : Code p (x.Reply × Book p) := match B.key with
  | some k => B.act C C' Q k x
  | none => match x with
    | .key => if B.keyed then pure (none, B) else (fun k => (k, { B with key := k, keyed := True })) <$> vault .key
    | x => pure (x.refuse, B)
end Book

/-! ## The game -/
variable (p) in
/-- The adversary calls the hash and the preparers. -/
abbrev Adversary (α : Type) := Prog (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply) α
variable (C C' : Finset p.Party) (Q : ℕ)
/-- The adversary with the honest preparers around it. At most `Q` attempts are committed. -/
def around {α : Type} (A : Adversary p α) : Code p (α × Book p) :=
  A.serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => Book.step C C' Q x B) {}
/-- The vault under a key, beside the hash. -/
def keeper (key : Key) : (x : Bytes ⊕ Ask p) → Vault p → P (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => (·, V) <$> call x
  | .inr x, V => sample (Vault.answer key x V)
/-- The adversary wins with a signature that the stock verifier accepts under a key that passed its test, on a message that is not signed. -/
def game (A : Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, s), B), _) ← (around C C' Q A).serve (keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)

end MoulinTables.Two

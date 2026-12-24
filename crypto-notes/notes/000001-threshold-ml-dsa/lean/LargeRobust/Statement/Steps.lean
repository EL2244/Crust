import LargeTables.Statement.Claims
import SeedEngine.Statement.Points

/-! # Robust Frazil for large groups: the steps after the message, with burns and votes

The steps (D1) to (Z2) are those of proofs/tables-large-robust.md, section 3. Profile, items, Commit, Pick and the verdict are those of LargeTables, with lists of one attempt and
one kit. This file holds the secrets and the code of honest holders for List, Number, Release, both disputes and the long release. The adversary plays the corrupt set
C, the coordinator and the network, and reads the book after each call. Table C of that section lists the steps of holders with their tests. The quorum is N -
f, and Q is the cap on attempts.

**What is real.** Marks, burns, votes and their counts run as code of honest holders, by the rules of that section. A bare point shows the true value of its
wire, whatever was told: the coin, the
value with the trace D, the bit at the told index, or μ + c s₁. The tests of an own point on P and on the polynomial for the bit read true points.

**What is ideal.** Batches, Commit and the sums of List, Number and Release are ideal steps. A vote of an honest holder counts only if it was sent. A signer is
shown its key ξ_j only after Number is complete on its view with the true coin, or after (D2) on this view. It is shown ξ'_j only after a pass. Blinds, subkeys, tags
and the refusal have no part here. So no guessed key and no unsent vote passes, the event B of that section cannot occur, and repeated tries at keys and votes
cost nothing. The game has no request of sections 1, 2 and 5 of proofs/tables-large-robust.md, such as the gate, an opening, the audit, the run for u or a
certificate. One pair of panel sizes with one pair of widths serves all attempts, where proofs/tables-large-absent.md lets them
follow the number of preparers. So absent holders are covered only if this pair serves each admitted number, which takes T₁, T₂ ≤ 67 at 67 of 100, with the panels of
an attempt among its preparers. The profile of LargeTables/Witness has T₂ = 68 and is no instance among 67 preparers.

**Points.** The points of the f holders C⁺ are zero on the wires of a kit. A told polynomial less the known one through the true points of C⁺, with the value zero in
the slot, meets this case. The translator of Wire/Translator makes this shift.

The model differs from proofs/tables-large-robust.md in the following points, and in each the adversary sees more or names more.
* The first honest bare point shows the whole value. The number shows also when Number is complete on a false coin.
* The verdict may be asked for once Number is complete on the true coin, unless (D2) came first, as in the ideal steps of that file.
* A witness takes any challenge.
* A refused request changes nothing, and the adversary may close a list or spend an item at any time. The senders of votes need not be preparers.
* The coin is an item of its own, which is burnt with the other two. A view stands in place of its digest, with c for c̃ and the offset. -/
noncomputable section
namespace LargeRobust
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item Position Plus)
open LargeTables (Profile Listing Split Long statistic index)
open Moulin (Digits)

/-- The ring F of the number, with the trace modulo 2^64 and an element of trace 1, and the field E of the bits, which on messages is the field K. Wires have degree f and their value in the slot. -/
structure Wires (p : Profile) where
  F : Type
  [ring : CommRing F] [fin : Fintype F]
  (pts : Points p.Party F) (slot : F) (tr : F →+ Long) (one : F)
  E : Type
  [field : Field E]
  (ptsE : Points p.Party E) (slotE : E)
attribute [instance] Wires.ring Wires.fin Wires.field
variable {p : Profile} (W : Wires p)
/-- The premises: those of LargeTables with 2T - N > f, lists of one attempt, N > 3f and 2f < T ≤ N - f. The bounds 2T - N > f and N > 3f give 2f < T. The
bounds T ≤ N - f and (N - f)² > N d_z serve
progress only. -/
structure Wires.Ok : Prop where
  (base : p.Ok) (single : p.chain = false) (quorum : 3 * p.f < p.N ∧ 2 * p.f < p.T ∧ p.T ≤ p.N - p.f)
  (slot : W.pts.Slot W.slot ∧ W.ptsE.Slot W.slotE) (one : W.tr W.one = 1)
/-- The index j₀ of the verdict bit. -/
def cell (D : Long) : Fin 128 := .ofNat 128 (index D % 128).toNat

/-! ## The vault -/
/-- The calls of LargeTables, where the number shows as a whole value, and the bare points and tests of the disputes. -/
inductive Ask
  | key | nonce (a : Name) | kit (κ : Name) | coin (n : Name) | commit (a : Name) (C : Finset p.Party) (split : Split p)
  | plus (κ : p.Toss) (l : Listing p) (i : ℕ) | complete (l : Listing p) | verdict (a κ : Name) (c : Chal) (D : Long)
  /-- The value of z + ϖ, at a complete Number if done holds, and else in (D2). -/
  | number (a κ : Name) (c : Chal) (done : Bool)
  /-- The coin in (D2), the bit in (E2), and the response in (E4) and (Z2). -/
  | toss (n : Name) | bit (a κ : Name) (c : Chal) (D : Long) | response (a : Name) (c : Chal)
  /-- The point of j lies on P, or on the polynomial R for the bit, which (E3) of proofs/tables-large-robust.md calls B. -/
  | onP (j : p.Party) (a κ : Name) (c : Chal) (C' : Finset p.Party) (P : W.F[X])
  | onB (j : p.Party) (a κ : Name) (D : Long) (C' : Finset p.Party) (R : W.E[X])
variable {W}
abbrev Ask.Reply : Ask W → Type
  | key => Option Public | nonce _ | kit _ | coin _ => Unit | commit .. => Vec 5 Fq × Vec 6 Fq | plus .. => Plus | complete _ | toss _ => p.Toss
  | verdict .. => Option (Vec 5 Fq) | number .. => W.F | response .. => Vec 5 Fq | bit .. | onP .. | onB .. => Prop
/-- The element y, with its trace put right. It is uniform among the elements with the trace D if y is uniform. -/
def withTrace (y : W.F) (D : Long) : W.F := y + (D - W.tr y).val • W.one
variable (W) in
/-- The vault of LargeTables, with a uniform element for each kit. -/
structure Vault where (base : LargeTables.Vault p := {}) (fill : Name → W.F := 0)
namespace Vault
variable (V : Vault W) (key : Key)
/-- The value of z + ϖ, whose trace is T'(c) + ρ. -/
def value (a κ : Name) (c : Chal) : W.F := withTrace (V.fill κ) (statistic key.2 (V.base.nonces a) c + (V.base.kits κ).mask)
def Bit (κ : Name) (D : Long) : Prop := (V.base.kits κ).Passes (cell D).val
/-- A call of the vault of LargeTables. -/
def below (x : LargeTables.Ask p) : PMF (x.Reply × Vault W) := (fun r => (r.1, { V with base := r.2 })) <$> LargeTables.Vault.answer key x V.base
/-- The true answers. -/
def answer : (x : Ask W) → Vault W → PMF (x.Reply × Vault W)
  | .key, V => V.below key .key | .nonce a, V => V.below key (.nonce a) | .coin n, V => V.below key (.coin n)
  | .kit κ, V => do let y ← unif W.F; { V with fill := update V.fill κ y }.below key (.kit κ)
  | .commit a C s, V => V.below key (.commit a C s) | .plus κ l i, V => V.below key (.plus κ l i) | .complete l, V => V.below key (.complete l)
  | .verdict a κ c D, V => V.below key (.verdict a κ c D)
  | .number a κ c _, V => pure (V.value key a κ c, V)
  | .toss n, V => pure (V.base.coins n, V)
  | .bit _ κ _ D, V => pure (V.Bit κ D, V)
  | .response a c, V => pure (V.base.masks a + modq (scale c key.2.1), V)
  | .onP j a κ c C' P, V => pure (P.eval (W.pts.x j) = W.pts.fill W.slot C' (V.value key a κ c) 0 j, V)
  | .onB j _ κ D C' R, V => pure (R.eval (W.ptsE.x j) = W.ptsE.fill W.slotE C' (if V.Bit κ D then 1 else 0) 0 j, V)
end Vault

/-! ## The book -/
variable (W)
/-- All that d₁, d₂ or d₃ hashes: the list, from Number on the told coin and the challenge or none, and from Release on the polynomial P. -/
structure View where
  list : Listing p
  (toss : Option p.Toss := none) (chal : Option Chal := none) (poly : Option W.F[X] := none)
/-- The mark of an item at a holder. An attempt *waits* until the holder takes w*. -/
inductive Mark | waits | free | listed (n : Name) | burnt (v : View W) | spent
/-- The words burn, pass and open, with their digests. -/
inductive Vote | burn (v : View W) | pass (v : View W) (R : W.E[X]) | unlock (v : View W)
/-- The record of a complete list: its coin, the view on which Number is complete with the value that it shows, whether this came on the true coin and before (D2),
and the verdict if it was asked for. -/
structure Record where (list : Listing p) (toss : p.Toss) (numbered : Option (View W × W.F) := none) (live : Prop := False) (passed : Option Bool := none)
structure Book where
  key : Option Public := none
  keyed : Prop := False
  (made : Set Item := ∅) (committed : Set Name := ∅) (tries : ℕ := 0)
  mark : p.Party → Item → Option (Mark W) := fun _ _ => none
  took : p.Party → Name → Digits := 0
  /-- The lists that a signer holds, under their coins, and the views on which a holder has sent (E2). -/
  (lists : p.Party → Name → Option (View W) := fun _ _ => none) (told : p.Party → Set (View W) := fun _ => ∅)
  /-- The views on which a signer has sent a step, and the votes that a holder has sent. -/
  (called : p.Party → Set (View W) := fun _ => ∅) (votes : p.Party → Set (Vote W) := fun _ => ∅)
  records : Name → Option (Record W) := fun _ => none
  /-- The views on which an honest holder has sent (D2), and those on which one has sent (E4) or (Z2). -/
  (opened : Set (View W) := ∅) (released : Set (View W) := ∅)
  /-- The messages of complete lists, also if their items are burnt or nothing is released. A list takes T - f or more honest approvals, and witnesses approve nothing. -/
  signed : List Bytes := []
/-- The calls of the adversary beside the hash. A set G names the senders of votes. burn is (D1) or (E1), and dispute is (D2) or (E2). -/
inductive Call
  | key | nonce (a : Name) | kit (κ : Name) | coin (n : Name) | commit (a : Name) (split : Split p) | plus (κ : p.Toss) (l : Listing p) (i : ℕ)
  | hold (j : p.Party) (y : Item) | take (j : p.Party) (a : Name) (w : Digits)
  | list (j : p.Party) (l : Listing p) | number (j : p.Party) (n : Name) (toss : p.Toss) | release (j : p.Party) (n : Name) (P : W.F[X]) | ask (n : Name)
  | burn (j : p.Party) (v : View W) (G : Finset p.Party) | dispute (j : p.Party) (v : View W) (G : Finset p.Party)
  | pass (j : p.Party) (v : View W) (R : W.E[X]) | finish (j : p.Party) (v : View W) (R : W.E[X]) (G : Finset p.Party)
  | show (j : p.Party) (n : Name) | help (j : p.Party) (v : View W) (G : Finset p.Party)
  | close (j : p.Party) (n : Name) | spend (j : p.Party) (y : Item) | restart (j : p.Party)
/-- What a call shows: a coin, a value of z + ϖ, a bit and a response. -/
structure Shown where (toss : Option p.Toss := none) (value : Option W.F := none) (bit : Prop := False) (response : Option (Vec 5 Fq) := none)
variable {W} in
/-- A refused call gets none. -/
abbrev Call.Reply : Call W → Type | key => Option Public | commit .. => Option (Vec 5 Fq × Vec 6 Fq) | plus .. => Plus | _ => Option (Shown W)
abbrev Code := Prog (Bytes ⊕ Ask W) (Two (fun _ => Out) Ask.Reply)

variable {W}
def hash (x : Bytes) : Code W Out := call (R := Two (fun _ => Out) Ask.Reply) (.inl x)
def vault (x : Ask W) : Code W x.Reply := call (R := Two (fun _ => Out) Ask.Reply) (.inr x)
namespace View
variable (v : View W)
def attempt : Name := (v.list.positions.headD ⟨0, 0, 0⟩).attempt
def kit : Name := (v.list.positions.headD ⟨0, 0, 0⟩).kit
/-- The view of d₂ under a view of d₃. -/
def second : View W := { v with poly := none }
/-- The told number D*: the trace of the value of P. -/
def number : Long := W.tr ((v.poly.getD 0).eval W.slot)
end View
/-- Pick, as in LargeTables. -/
def pick (k : Public) (l : Listing p) (toss : p.Toss) : Code W (Option Chal) := do
  let y ← vault (.plus toss l 0); let mu ← digest hash k.pk l.msg
  MoulinTables.firstAdmitted <$> each 16 fun j => Prod.snd <$> challengeOf hash mu (p.base.candidate k.1.2 (l.positions.headD ⟨0, 0, 0⟩).commit y j)

namespace Book
variable (C C' : Finset p.Party) (Q : ℕ) (B : Book W)
def setMarks (j : p.Party) (f : Item → Option (Mark W)) : Book W := { B with mark := update B.mark j f }
/-- All three items of the list have this mark at j. -/
def All (j : p.Party) (l : Listing p) (m : Mark W) : Prop := ∀ y ∈ LargeTables.Listing.all l, B.mark j y = some m
def markAll (j : p.Party) (l : Listing p) (m : Mark W) : Book W := B.setMarks j fun y => if y ∈ LargeTables.Listing.all l then some m else B.mark j y
def send (j : p.Party) (v : View W) : Book W :=
  { B with lists := update B.lists j (update (B.lists j) v.list.coin (some v)), called := update B.called j (insert v (B.called j)) }
def vote (j : p.Party) (w : Vote W) : Book W := { B with votes := update B.votes j (insert w (B.votes j)) }
def note (r : Record W) : Book W := { B with records := update B.records r.list.coin (some r) }
/-- Spends all items of the list n that j holds, listed or burnt, and forgets the list. -/
def drop (j : p.Party) (n : Name) : Book W :=
  { B.setMarks j fun y => match B.mark j y with
      | some (.listed n') => if n' = n then some .spent else B.mark j y | some (.burnt v) => if v.list.coin = n then some .spent else B.mark j y | m => m with
    lists := update B.lists j (update (B.lists j) n none) }
/-- All honest signers of the list have sent on this view. -/
def Agreed (v : View W) : Prop := ∀ j ∈ v.list.signers \ C, v ∈ B.called j
/-- k or more votes from the senders G. -/
def Counts (G : Finset p.Party) (k : ℕ) (w : Vote W) : Prop := k ≤ #G ∧ ∀ i ∈ G \ C, w ∈ B.votes i
/-- The tests of List on the set, the position and w*. -/
def Valid (j : p.Party) (l : Listing p) : Prop := #l.signers = p.T ∧ l.positions.length = 1 ∧ ∀ x ∈ l.positions, B.took j x.attempt = x.commit
/-- j takes a view as a witness: it has not joined this list. -/
def Witness (j : p.Party) (v : View W) : Prop := B.Valid j v.list ∧ v.toss ≠ none ∧ ∀ u ∈ B.lists j v.list.coin, u.list ≠ v.list
/-- j holds the list on the view v as a signer, and has not burnt it. -/
def Holds (j : p.Party) (v : View W) : Prop := B.lists j v.list.coin = some v ∧ B.All j v.list (.listed v.list.coin)
/-- The own point lies on P, which has degree f or less. -/
def meets (j : p.Party) (v : View W) (c : Chal) (P : W.F[X]) : Code W Prop :=
  if P.natDegree ≤ p.f then vault (.onP j v.attempt v.kit c C' P) else pure False
def burning (j : p.Party) (v : View W) : Option (Shown W) × Book W := (some {}, (B.markAll j v.list (.burnt v)).vote j (.burn v))

/-- One call under the public key k. -/
def act (k : Public) : (x : Call W) → Code W (x.Reply × Book W)
  | .key => pure (some k, B)
  | .nonce a => if .attempt a ∈ B.made then pure (none, B) else (fun _ => (some {}, { B with made := insert (.attempt a) B.made })) <$> vault (.nonce a)
  | .kit κ => if .kit κ ∈ B.made then pure (none, B) else (fun _ => (some {}, { B with made := insert (.kit κ) B.made })) <$> vault (.kit κ)
  | .coin n => if .coin n ∈ B.made then pure (none, B) else (fun _ => (some {}, { B with made := insert (.coin n) B.made })) <$> vault (.coin n)
  | .commit a split => if .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q then
      (fun e => (some e, { B with committed := insert a B.committed, tries := B.tries + 1 })) <$> vault (.commit a C (split.fixed C a))
    else pure (none, B)
  | .plus κ l i => (·, B) <$> vault (.plus κ l i)
  | .hold j y => pure (if j ∉ C ∧ y ∈ B.made ∧ B.mark j y = none then
      (some {}, B.setMarks j (update (B.mark j) y (some (match y with | .attempt _ => .waits | _ => .free)))) else (none, B))
  | .take j a w => pure (if B.mark j (.attempt a) = some .waits ∧ a ∈ B.committed then
      (some {}, { B.setMarks j (update (B.mark j) (.attempt a) (some .free)) with took := update B.took j (update (B.took j) a w) }) else (none, B))
  -- List. The call of the last honest signer completes the list.
  | .list j l => if j ∈ l.signers ∧ B.Valid j l ∧ B.All j l .free then
      let B := (B.markAll j l (.listed l.coin)).send j { list := l }
      if B.Agreed C { list := l } then
        (fun κ => (some { toss := some κ }, { B.note { list := l, toss := κ } with signed := l.msg :: B.signed })) <$> vault (.complete l)
      else pure (some {}, B)
    else pure (none, B)
  -- Number. At none the signer holds the list.
  | .number j n toss => (B.lists j n).elim (pure (none, B)) fun v => if v.toss = none ∧ B.Holds j v then do
        let v : View W := { v with toss := some toss, chal := ← pick k v.list toss }; let B := B.send j v
        (B.records n).elim (pure (some {}, B)) fun r => v.chal.elim (pure (some {}, B)) fun c => if B.Agreed C v then
            (fun y => (some { value := some y }, B.note { r with numbered := some (v, y), live := toss = r.toss ∧ v ∉ B.opened })) <$>
              vault (.number v.attempt v.kit c true)
          else pure (some {}, B)
      else pure (none, B)
  -- Release. The signer tests its key, and then its point.
  | .release j n P => (B.lists j n).elim (pure (none, B)) fun v => v.chal.elim (pure (none, B)) fun c =>
      if v.poly = none ∧ B.Holds j v ∧ (v ∈ B.opened ∨ ∃ r ∈ B.records n, ∃ y ∈ r.numbered, y.1 = v ∧ v.toss = some r.toss) then
        (fun ok => if ok then (some {}, B.send j { v with poly := some P }) else (none, B)) <$> meets C' j v c P
      else pure (none, B)
  | .ask n => (B.records n).elim (pure (none, B)) fun r => r.numbered.elim (pure (none, B)) fun y => y.1.chal.elim (pure (none, B)) fun c =>
      if r.live ∧ r.passed = none then
        (fun z => (some { bit := z ≠ none, response := z }, B.note { r with passed := some z.isSome })) <$> vault (.verdict y.1.attempt y.1.kit c (W.tr y.2))
      else pure (none, B)
  -- (D1) and (E1). A signer burns on its own view, and a witness on d₂. All other burns on d₃ need f + 1 votes of members and the own point.
  | .burn j v G => if v.toss ≠ none ∧ B.Holds j v ∨ v.poly = none ∧ B.Witness j v ∧ B.All j v.list .free then pure (B.burning j v) else
      v.chal.elim (pure (none, B)) fun c => v.poly.elim (pure (none, B)) fun P =>
        if (B.Holds j v.second ∨ B.Witness j v ∧ B.All j v.list .free) ∧ G ⊆ v.list.signers ∧ B.Counts C G (p.f + 1) (.burn v) then
          (fun ok => if ok then B.burning j v else (none, B)) <$> meets C' j v c P
        else pure (none, B)
  -- (D2) and (E2), on N - f votes for the own burn.
  | .dispute j v G => if B.All j v.list (.burnt v) ∧ B.Counts C G (p.N - p.f) (.burn v) then
      if v.poly = none then do
        let κ : p.Toss ← vault (.toss v.list.coin)
        let y : Option W.F ← v.chal.elim (pure none) fun c => some <$> vault (.number v.attempt v.kit c false)
        pure (some { toss := some κ, value := y }, { B with opened := insert v B.opened })
      else (fun b => (some { bit := b }, { B with told := update B.told j (insert v (B.told j)) })) <$> vault (.bit v.attempt v.kit (v.chal.getD 0) v.number)
    else pure (none, B)
  -- (E3), once.
  | .pass j v R => if v ∈ B.told j ∧ B.All j v.list (.burnt v) ∧ (∀ R', .pass v R' ∉ B.votes j) ∧ R.natDegree ≤ p.f ∧ R.eval W.slotE = 1 then
      (fun ok => if ok then (some {}, B.vote j (.pass v R)) else (none, B)) <$> vault (.onB j v.attempt v.kit v.number C' R)
    else pure (none, B)
  -- (E4).
  | .finish j v R G => if .pass v R ∈ B.votes j ∧ B.All j v.list (.burnt v) ∧ B.Counts C G (p.N - p.f) (.pass v R) then
      (fun z => (some { response := some z }, { B with released := insert v B.released })) <$> vault (.response v.attempt (v.chal.getD 0))
    else pure (none, B)
  -- (Z1).
  | .show j n => pure ((B.lists j n).elim (none, B) fun v =>
      if v.poly ≠ none ∧ ∃ r ∈ B.records n, r.list = v.list ∧ r.passed = some true then (some {}, B.vote j (.unlock v)) else (none, B))
  -- (Z2).
  | .help j v G => if B.Witness j v ∧ v.poly ≠ none ∧ G ⊆ v.list.signers ∧ B.Counts C G (p.f + 1) (.unlock v) ∧
        (B.mark j (.attempt v.attempt) = some .free ∨ B.mark j (.attempt v.attempt) = some (.burnt v)) then
      (fun z => (some { response := some z }, { B.setMarks j (update (B.mark j) (.attempt v.attempt) (some .spent)) with released := insert v B.released })) <$>
        vault (.response v.attempt (v.chal.getD 0))
    else pure (none, B)
  | .close j n => pure (some {}, B.drop j n)
  | .spend j y => pure (some {}, match B.mark j y with
    | some (.listed n) => B.drop j n | some (.burnt v) => B.drop j v.list.coin
    | some _ => B.setMarks j (update (B.mark j) y (some .spent)) | none => B)
  | .restart j => pure (some {}, { B.setMarks j fun y => (B.mark j y).map fun _ => .spent with lists := update B.lists j fun _ => none })
def _root_.LargeRobust.Call.refuse : (x : Call W) → x.Reply
  | .plus .. => 0
  | .key | .nonce _ | .kit .. | .coin _ | .commit .. | .hold .. | .take .. | .list .. | .number .. | .release .. | .ask _ | .burn .. | .dispute .. | .pass ..
  | .finish .. | .show .. | .help .. | .close .. | .spend .. | .restart _ => none
/-- One call of the adversary. All calls wait for a key that has passed its test. -/
def step (x : Call W) (B : Book W) : Code W (x.Reply × Book W) := match B.key with
  | some k => B.act C C' Q k x
  | none => match x with
    | .key => if B.keyed then pure (none, B) else (fun k => (k, { B with key := k, keyed := True })) <$> vault .key
    | x => pure (x.refuse, B)
end Book

/-! ## The game -/
variable (W) in
abbrev Adversary (α : Type) := Prog (Bytes ⊕ Call W) (Two (fun _ => Out) fun x => x.Reply × Book W) α
variable (C C' : Finset p.Party) (Q : ℕ)
/-- The adversary with the honest holders around it. At most Q attempts are committed. -/
def around {α : Type} (A : Adversary W α) : Code W (α × Book W) :=
  A.serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => (fun r => (r, r.2)) <$> Book.step C C' Q x B) {}
def keeper (key : Key) : (x : Bytes ⊕ Ask W) → Vault W → P (Two (fun _ => Out) Ask.Reply x × Vault W)
  | .inl x, V => (·, V) <$> call x
  | .inr x, V => sample (Vault.answer key x V)
/-- The adversary wins with a signature that the stock verifier accepts under a key that passed its test, on a message that is not signed. -/
def game (A : Adversary W (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, s), B), _) ← (around C C' Q A).serve (keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)

end LargeRobust

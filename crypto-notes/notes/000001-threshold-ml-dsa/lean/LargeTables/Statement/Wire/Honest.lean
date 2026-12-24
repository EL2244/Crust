import LargeTables.Statement.Wire.Game
import LargeTables.Statement.Honest

/-! # Frazil for large groups on messages: honest parties sign

The *clerk* runs the coordinator of the ideal steps on messages. It makes the moves that stand for each call, and reads the answers from the sums of the
messages: it adds terms, takes wraps off, hands each keeper the points of the other keepers and its sum of MACs, and opens bodies in order. The adversary names
zero as each point of C⁺, so the terms and points of its signers are zero. As in proofs/frazil.md, a position counts as a pass if the response under the summed keys is
short.

The claims are for fixed functions in place of all oracles but H₊. They need short noise (Tame), and locks that the sums of a refusal do not open to a short
value (Shut). Both are tests on the end of a run, and no chance is claimed for them. As in coordinate, w* is formed from the true sum with the terms of
Choices, and not from the digits of the terms that were sent. -/
noncomputable section
namespace LargeTables.Wire
namespace Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item Sums Shares)
variable {p : Profile} {R : Rings p}

def play (x : Turn R) : Player R x.Reply := call (R := Two (fun _ => Out) Turn.Reply) (.inr x)
def opens (z : Hash R) : Player R z.Val := play (.move (.hash z))
variable (R) in
/-- The messages, and by the coin of a list: the keys of the wraps, the points and MACs under them, the view that released each position, the number of positions
that were opened, and the summed keys of locks and of next. The log holds what each opened position showed at the slots. -/
structure Tally where
  who : Label p → Finset p.Party := fun _ => ∅
  msg : (l : Label p) → p.Party → l.Msg R × l.Shut R := fun _ _ => 0
  (wrap : Name → Terms R := 0) (under : Name → p.Party → Numbers R × Terms R := 0)
  released : Name → ℕ → Option (View p) := fun _ _ => none
  (asked : Name → ℕ := 0) (lock next : Name → ℕ → Terms R := 0)
  log : List (View p × ℕ × Vec 5 Fq) := []
variable (C : Finset p.Party)
def IsShort (z : Vec 5 Fq) : Prop := size (centred z) < 2 ^ 20
namespace Tally
variable (T : Tally R)
def add (j : p.Party) (m : Message R) : Tally R :=
  { T with who := update T.who m.1 (insert j (T.who m.1)), msg := update T.msg m.1 (update (T.msg m.1) j m.2) }
def sum (l : Label p) (S : Finset p.Party) : l.Msg R := ∑ j ∈ S \ C, (T.msg l j).1
/-- Takes the wraps off, and reads each number from the points of the keepers. -/
def unwrap (v : View p) : Player R (List Long × Tally R) := do
  let S := v.list.signers; let ξ : Terms R := T.sum C (.number v) S
  let y : p.Party → Numbers R × Terms R ← each p.N fun l =>
    if l ∈ S \ C then ((T.msg (.number v) l).2 - ·) <$> opens (.wrap v l (ξ l)) else pure 0
  pure ((List.finRange 16).take v.list.positions.length |>.map fun i =>
      ((R.long.tr (R.long.extend (keepers S) (fun l => (y l).1 i) (R.long.slots.a R.base))).val : Long),
    { T with wrap := update T.wrap v.list.coin ξ, under := update T.under v.list.coin y })
/-- Opens the bodies of position i. It gives the sums for lock and next, and the values at the slots under the first. -/
def bodies (v : View p) (i : Fin 16) : Player R ((Terms R × Terms R) × Vec 5 Fq) := do
  let S := v.list.signers; let n := v.list.coin
  let m (j : p.Party) : (Fin 16 → Terms R × Terms R) × (Fin 16 → Vec 5 Fq) := T.msg (.release v) j
  let b : p.Party → (Terms R × Terms R) × Vec 5 Fq ← each p.N fun j =>
    if p.chain then opens (.body v i j (T.wrap n j, (List.range i).map fun k => T.next n k j)) else pure 0
  let total : Terms R × Terms R := (fun l => ∑ j ∈ S \ C, (((m j).1 i).1 l - (b j).1.1 l), fun l => ∑ j ∈ S \ C, (((m j).1 i).2 l - (b j).1.2 l))
  let lock : p.Party → Vec 5 Fq ← each p.N fun j => opens (.lock v i j (total.1 j))
  pure (total, ∑ j ∈ S \ C, weighted (R := R) S j ((m j).2 i - (b j).2 - lock j))
end Tally
/-- The clerk, with what the first pass on each item names and the sums e of Commit. -/
def clerk (named : Item → Named R) (e : Name → Vec 5 Fq) : (x : Bytes ⊕ Call p) → Tally R → Player R (Two (fun _ => Out) Call.Reply x × Tally R)
  | .inl z, T => (·, T) <$> call (R := Two (fun _ => Out) Turn.Reply) (.inl z)
  | .inr .key, T => do let k : Option Public ← play .key; play (.share fun _ => {}); pure (k, T)
  | .inr (.nonce a), T => (·, T) <$> play (.make (.attempt a))
  | .inr (.kit κ), T => (·, T) <$> play (.make (.kit κ))
  | .inr (.coin n), T => (·, T) <$> play (.make (.coin n))
  | .inr (.hold j y), T => (·, T) <$> play (.hold j (named y))
  | .inr (.commit a _), T => do
    let m ← Cᶜ.toList.mapM fun j => (fun | some ⟨.commit _, u⟩ => u.1 | _ => (0 : Vec 5 Fq × Vec 6 Fq)) <$> play (.move (.commit j a))
    pure (some m.sum, T)
  | .inr (.plus κ l i), T => (·, T) <$> play (.move (.late (.plus κ l i)))
  | .inr (.list j l), T => do
    let r : Option (Message R) ← play (.move (.late (.list j l)))
    pure (r.elim (none, T) fun m => let T := T.add j m
      (some (if l.signers \ C ⊆ T.who (.list l) then some (R.enc.symm (T.sum C (.list l) l.signers)) else none), T))
  | .inr (.number j n toss), T => do
    let r : Option (Message R) ← play (.move (.late (.number j n toss)))
    (match r with
      | some ⟨.number v, u⟩ => let T := T.add j ⟨.number v, u⟩
        if v.list.signers \ C ⊆ T.who (.number v) then (fun o => (some (⟨v, []⟩, some o.1), o.2)) <$> T.unwrap C v else pure (some (⟨v, []⟩, none), T)
      | _ => pure (none, T))
  | .inr (.release j n D count), T => do
    let S := univ.filter fun l => ∃ v, l ∈ keepers v.list.signers ∧ v.list.coin = n ∧ j ∈ T.who (.number v)
    let r : Option (Message R) ← play (.move (.release j n D count ⟨S.erase j, fun l => (T.under n l).1, ∑ l ∈ Cᶜ.erase j, (T.under n l).2 j⟩))
    pure (match r with
      | some ⟨.release v, u⟩ => (some ⟨v, []⟩, { T.add j ⟨.release v, u⟩ with
          released := update T.released n fun i => if Released v i then some v else T.released n i })
      | _ => (none, T))
  | .inr (.ask n), T => let i := T.asked n; (T.released n i).elim (pure (none, T)) fun v => do
    let o ← T.bodies C v (.ofNat 16 i)
    pure (some (if IsShort (o.2 + e (position v i).attempt) then some o.2 else none), { T with
      asked := update T.asked n (i + 1), lock := update T.lock n (update (T.lock n) i o.1.1), next := update T.next n (update (T.next n) i o.1.2)
      log := (v, i, o.2) :: T.log })
  | .inr (.reclaim j n i), T => (fun _ => ((), T)) <$> play (.move (.show j n i (T.lock n i j)))
  | .inr (.take j a w), T => (fun _ => ((), T)) <$> play (.move (.late (.take j a w)))
  | .inr (.close j n), T => (fun _ => ((), T)) <$> play (.move (.late (.close j n)))
  | .inr (.spend j y), T => (fun _ => ((), T)) <$> play (.move (.late (.spend j y)))
  | .inr (.restart j), T => (fun _ => ((), T)) <$> play (.move (.late (.restart j)))
/-- The coordinator on messages, with its log. -/
def onMessages (named : Item → Named R) (v : Choices p) (msg msg' : Bytes) : Player R (Outcome × List (View p × ℕ × Vec 5 Fq)) := do
  let (some k, T) ← (ask .key).serve (clerk C named 0) {} | pure ({}, [])
  let (sums, T) ← (stock C v k).serve (clerk C named 0) T
  Prod.map id (·.log) <$> (afterStock C v k sums msg msg').serve (clerk C named fun a => (sums.getD a 0).1) T
variable (Q : ℕ) (C' : Finset p.Party)
/-- The functions H and g as oracles. -/
def oracles (H : Bytes → Out) (g : (z : Table R) → z.Val) : (z : Bytes ⊕ Table R) → Two (fun _ => Out) Table.Val z | .inl x => H x | .inr z => g z
/-- The run on messages under a key and fixed oracles, with exact noise. -/
def wireRun (named : Item → Named R) (H : Bytes → Out) (g : (z : Table R) → z.Val) (v : Choices p) (key : Key) (msg msg' : Bytes) :
    PMF ((Outcome × List (View p × ℕ × Vec 5 Fq)) × Stock R) :=
  fixed (oracles H g) ((onMessages C named v msg msg').serve (fun
    | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn C Q C' (exactNoise p.dev · 0) key x s) {})
/-- The first part of the noise of each attempt, with that of corrupt parties, is under 2^20 - 196, about twice the bound of the verifier. -/
def Tame (sums : List Sums) (V : Vault p) : Prop := ∀ a, size (centred ((sums.getD a 0).1 + V.masks a)) < 2 ^ 20 - 196
/-- At each opened position whose verdict bit at the reported number is a refusal, what the slots showed is not short. -/
def Shut (sums : List Sums) (V : Vault p) (log : List (View p × ℕ × Vec 5 Fq)) : Prop := ∀ y ∈ log, let x := position y.1 y.2.1
  ¬ (V.kits x.kit).Passes (index (y.1.numbers.getD y.2.1 0)) → ¬ IsShort (y.2.2 + (sums.getD x.attempt 0).1)
/-- The points of C⁺ are zero. -/
def Zero : Named R → Prop | .attempt _ _ _ _ _ y => y = fun _ => {} | .kit _ _ _ y => y = fun _ => {} | .coin _ y => y = 0
/-- The premises on rings and points: C ⊆ C⁺, right wires with zero points at C⁺, and a short key. -/
def Wired (named : Item → Named R) (key : Key) : Prop := R.Ok ∧ C ⊆ C' ∧ #C' = p.f ∧ (∀ y, (named y).item = y ∧ (named y).Right ∧ Zero (named y)) ∧
  size key.2.1 ≤ 4
end Clerk
open Common Common.KeyOnly Finset Clerk
open MoulinTables (Item)

/-- **Lists sign on messages.** The claim SignsWhen at each end with short noise and shut locks. -/
def SignsOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (named : Item → Named R) (v : Choices p) (H : Bytes → Out)
  (g : (z : Table R) → z.Val) (key : Key) (msg msg' : Bytes), Runs C Q v key → Wired C C' named key →
  ∀ r ∈ (wireRun C Q C' named H g v key msg msg').support, Tame r.1.1.sums r.2.vault → Shut r.1.1.sums r.2.vault r.1.2 →
    BothServe H key r.2.vault r.2.desk.shifts v msg msg' r.1.1 r.2.desk.book.signed
/-- **All tests can pass together on messages,** under some functions for the further oracles, at an end with short noise and shut locks. -/
def MaySignOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (named : Item → Named R) (v : Choices p) (H : Bytes → Out)
  (key : Key) (msg msg' : Bytes) (i : ℕ), Runs C Q v key → Wired C C' named key → Easy v H key msg msg' → i < v.stock →
  ∃ g : (z : Table R) → z.Val, ∃ r ∈ (wireRun C Q C' named H g v key msg msg').support,
    Tame r.1.1.sums r.2.vault ∧ Shut r.1.1.sums r.2.vault r.1.2 ∧ BothSign H key r.2.vault r.2.desk.shifts v msg msg' r.1.1 i

end LargeTables.Wire

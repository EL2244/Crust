import Coordinator.LedgerStmt
/-! The tests on the answers of one place in a batch name no honest party. -/
namespace Threshold.Moulin.Out
open Skel E2E Terms Classical
noncomputable section

/-- B asks the oracles only. -/
def Player.ask (B : Player Unit) : Orc (List Nat) :=
  (B.via (fun s m => match m with | .xof p => .ask p fun y => .ret ((some y, s), s) | _ => .ret ((none, s), s)) (blank 0 [])).map (·.1)
/-- A start of a batch at party p, replies and their records, handed tags, and what the coordinator adds: replies as it kept them, tags for the last message and for
the disclosure, symbols, sums by message, a false last message, bytes for the scratch and the index in the stored share, and whether the test of
forms gets the hashes in message 2. -/
structure Line where
  p : Id
  (a b : Nat)
  (task coins hand tags shut sym fake : Octets)
  (ys xs zs sums : List Octets)
  junk : Nat → Fin 256
  kept : Bool
variable (code : Entry → Lang.Proc) (J : BatchCoord) (rd : List Nat → Line) (W : Num → Com) (l : Line)
/-- Commands of the game, with the answers. -/
def along (w : World Lang.Store) (cs : List (Cmd XQ)) (m := codeMachine code) : Orc (List Bytes × World Lang.Store) :=
  cs.foldlM (fun x c => (step m W x.2 c).map fun r => (x.1 ++ [match r.1 with | .seen e => heard e | _ => []], r.2)) ([], w)
namespace Line
def k : Nat := (setOf l.task.nat).idxOf l.p.2
def g : Nat := (setOf l.task.nat).length - 1
/-- The length of the hashes of seeds and run keys in message 2; message n without these hashes and without tags. -/
def bound : Nat := 192 * (l.g + if l.k ≤ 2 * (W l.p.1).f then 40 else 0)
def core (n : Nat) (a : Bytes) : Bytes := if n = 2 then a.take (a.length - l.bound W) else
  (a.take (a.length - if n ∈ [3, 11, 17] then 32 * ((holders l.task.nat).erase l.p.2).length else 0)).drop (64 * l.g)
/-- Message n is compared by the first bytes and a hash. -/
def same (s : Stage Unit) (n : Nat) (a : Bytes) (e : Runner := Lang.Proc.events) : Orc (Bytes × Stage Unit) :=
  (hash .shake256 (l.core W n a) 64).bind fun h => s.run J.same (l.sums.getD n []).nat ((l.core W n a).take 64) h [] e
def opens (x y c : Bytes) (t : Nat) : Orc Bool := (hash .cshake ([82, 0, 0] ++ x ++ y ++ [l.p.2, t]) 64).map fun h => x.length = 64 ∧ h = c.take 64
end Line
/-- A call has faulted; or the coordinator's record holds the records of the n replies, each of which followed a message, and: the last answer is
named; or it is a message, and the answer to handed tags, message 20, the disclosure or a message in the replay is named; or the false
message is not named, although its length is false, it is a complaint of no other place, or the seals open and its hash differs. -/
def framed (_ : List Nat) (w : World Lang.Store) (B : Player Unit) (m := codeMachine code) (e : Runner := Lang.Proc.events) : Orc Bool := do
  let l := rd (← B.ask); let h := w.procs.length; let ys := l.ys.take 20; let n := ys.length; let k := l.k % 256
  let (as, w') ← along code W w (.start l.p .batch 0 l.a l.b l.task l.coins :: ys.zipIdx.map fun y => .call h (if y.2 = 0 then .first else .step) y.1 []) m
  let (hand, w₁) ← along code W w' [.call h .handed l.hand []] m
  let (told, w₂) ← along code W w' [.call h .close [] []] m
  let r : Record := ⟨l.task.nat, ((w.input W l.p .batch 0 l.task.nat).getD ([], [])).1.take 8812 ++ [(l.junk (2 ^ 25)).val], l.xs.map (·.nat), l.junk⟩
  let a := as.getD n []; let binds := (as.getD 1 []).drop ((as.getD 1 []).length - l.bound W); let s ← r.ledger J e
  let v₀ ← s.look J.form a [k, 0] l.tags.nat (if l.kept then binds else []) e
  let v₁ ← s.look J.form hand.flatten [k, 1] [] [] e
  let v₂ ← s.look J.load (l.zs.getD 18 []).nat (k :: (l.sums.getD 20 []).nat) a l.sym.nat e
  let v₃ ← (blank l.a (.replicate l.b 0)).run J.tell told.flatten (k :: l.shut.nat) s.phaseCoord.1 binds e
  let v₄ ← (List.range (min n 16)).foldlM (fun x u => do
    let z ← if u = 0 then pure x.1 else x.1.2.run J.step (l.zs.getD u []).nat [] [] [] e
    let y ← l.same J W z.2 (u + 2) (as.getD (u + 1) []) e
    return ((x.1.1 ++ y.1, y.2), z.2)) (v₃, v₃.2)
  let u₀ ← s.look J.form l.fake.nat [k, 0] l.tags.nat (if l.kept then binds else []) e
  let u₁ ← l.same J W v₄.2 (n + 1) l.fake.nat e
  let z := (w'.procs[h]?.map (·.store.1)).getD []; let c := l.core W (n + 1)
  let o₀ ← l.opens (RO.sumOf (tab l.g fun u => cut l.shut.nat (64 * u) 64)) (cut z 9216 64) (told.flatten.drop (128 * l.g)) 1
  let o₁ ← l.opens (l.sums.getD (n + 1) []).nat (cut z 9280 64) (c a) 0
  let d ← hash .shake256 (c a) 64; let d' ← hash .shake256 (c l.fake.nat) 64
  return decide ((∃ x ∈ [w₁.flag, w₂.flag, v₀.2, v₁.2, v₂.2, u₀.2, v₄.1.2.flag, u₁.2.flag], x = true) ∨
    r.Notes (ys.map (·.nat)) ∧ l.xs.length = n ∧ (∀ x ∈ as.take n, 1 < x.length) ∧ (v₀.1 ≠ [0] ∨ 1 < a.length ∧
      ((∃ x ∈ v₁.1 ++ v₂.1 ++ v₄.1.1, x ≠ 0) ∨ u₀.1 ≠ [1] ∧ (1 < l.fake.length ∧ l.fake.length ≠ a.length ∨
        ∃ j, l.fake.nat = [j] ∧ j ∉ (setOf l.task.nat).erase l.p.2) ∨
      u₁.1 ≠ [1] ∧ l.zs = ys ∧ l.fake.length = a.length ∧ l.shut.length = 64 * l.g ∧ o₀ = true ∧ d ≠ d' ∧
        (n = 1 ∨ o₁ = true ∧ (c a).take 64 = (c l.fake.nat).take 64))))
def Lines (red : (Num → Com) → Prog (Cmd XQ) Threshold.Ans (List Nat) → (n k r g : Nat) → KemAdv) : Prop := ∀ rd, Bounded code red (framed code J rd)
end
end Threshold.Moulin.Out

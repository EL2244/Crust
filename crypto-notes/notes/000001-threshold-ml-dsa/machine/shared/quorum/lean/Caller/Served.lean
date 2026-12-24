import Caller.Play
/-! The calling program of a party on a quorum, in the game. It calls entries as the first byte of each test orders, without a test of its own. -/
namespace Threshold.Caller
open Skel Lang Moulin Classical
open E2E (Y advMLWE succSTM)

def entryOf (n : Nat) : Entry := [Entry.make, .keygen, .batch, .leave, .join, .first, .step, .begin, .phase, .close, .handed, .free, .assist].getD n .hear
variable (tests : Test → Proc) {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ) (f : Frame)
/-- The strings of the three tests on a frame. The secret file and the key file under the name in the task are those of the party, or others in their place. -/
def Frame.framed : Args := ⟨f.sheet.nat, f.tag.nat, f.inp.nat ++ f.msg.nat, f.key.nat, []⟩
def Frame.asked : Args := ⟨f.sheet.nat, [], f.inp.nat ++ f.msg.nat, [], []⟩
noncomputable def Frame.started : Args :=
  let x := f.asked
  ⟨x.pub, f.inp.nat, f.msg.nat, f.secret.elim ((w.ek f.who).elim [] fun ek => sealed none (ek ++ w.secret f.who ++ f.who.2 :: x.at fText ++ mark x)) (·.nat),
    f.share.elim ((w.input W f.who .batch 0 f.inp.nat).elim [] fun y => sealed (some (mark x)) (y.1 ++ y.2)) (·.nat)⟩
/-- The switch of serve_on in moulin.c. -/
noncomputable def Frame.order : Order :=
  let x := f.asked
  match (says tests .frame f.framed).1.head? with
  | some 1 => let r := says tests .start (f.started W w)
    if r.1.head? = some 1 then .start (entryOf x.entry) (Fin.ofNat _ x.other) (r.1.drop 138) r.2 else .none
  | some 5 => let r := (says tests .request x).1
    let M : Octets := f.msg.drop 64
    let yes := (f.who, r.drop 1, M.nat)
    if r.head? = some 1 then .call .assist (0 :: 0 :: M) []
    else if r.head? = some 2 ∧ f.yes then .call .begin (0 :: 0 :: M) [yes]
    else if r.head? = some 3 ∧ f.yes then .call .assist (0 :: 0 :: M) [yes] else .none
  | some 6 => .call (entryOf x.entry) [] []
  | _ => .none
/-- What the sheet and the task name, and the line for it. -/
def namedAt (x : Args) : Named :=
  ⟨x.entry, x.number, x.other, x.inp, (x.text.getD [], x.desc.getD []), (x.text'.getD [], x.desc'.getD []), if x.entry = 1 then List.replicate 64 0 else keyHash x⟩
def lineAt (x : Args) : Bytes := (namedAt x).line (mark x)
/-- What is left to the C text and the operator. Strings are bytes, cut at the length in the head. The link serves one party, and the sheet shows the
process in the slot. Files have the lengths of the replies that the caller accepts.
A file in the place of another is not whole, or holds another index, naming or mark (secret), or another name, number or index (key file). If the hash of the
line at hand stands on the sheet, the operator has said yes to a line with this hash that holds, and no collision joins the two. -/
structure Frame.Kept : Prop where
  bytes : f.framed.Ok ∧ f.asked.Ok ∧ (f.started W w).Ok ∧ f.inp.length = f.asked.n
  party : f.asked.number = f.who.1 ∧ f.asked.byte fMe = f.who.2
  slot : f.asked.byte fLive = 1 → ∃ P ∈ w.procs[f.slot]?, P.who = f.who ∧ (P.task.e = .batch → f.asked.at fPk = cut P.task.msg (EK + 64) PK)
  lengths : (∀ k ∈ w.ek f.who, k.length = EK) ∧ ∀ y ∈ w.input W f.who .batch 0 f.inp.nat, y.1.length = FP
  other : (∀ j ∈ f.secret, ∀ b ∈ opened none (EK + SK + 65 + ML) j.nat, b.drop (EK + SK) ≠ f.who.2 :: f.asked.at fText ++ mark f.asked) ∧
    ∀ j ∈ f.share, ∀ b ∈ opened (some (mark f.asked)) (FP + FS) j.nat,
      ¬ (b.take 64 = f.inp.nat.take 64 ∧ cut b (FP - 13) 8 = f.asked.at fNumber ∧ b.getD (FP - 1) 0 = f.who.2)
  heard : let x := f.started W w; x.entry ∈ [1, 3, 4] → x.at fYes = sha3 (lineAt x) →
    ∃ n : Named, n.Ok ∧ n.Holds W w ∧ x.at fYes = sha3 (n.line (mark x)) ∧ (namedAt x).Apart n (mark x)
/-- One move. Entries run as in the game, but on the strings that the order names and on any entry. A frame outside the rules ends the play. -/
noncomputable def serve (s : World σ × List Approval) : Move Q → Prog Q Y (Ans × World σ × List Approval)
  | .xof p => (step m W s.1 (.xof p)).map fun r => (r.1, r.2, s.2)
  | .make p => (step m W s.1 (.make p)).map fun r => (r.1, r.2, s.2)
  | .claim p ek => (step m W s.1 (.claim p ek)).map fun r => (r.1, r.2, s.2)
  | .copy h kg => (step m W s.1 (.copy h kg)).map fun r => (r.1, r.2, s.2)
  | .frame f => if ¬ f.Kept W s.1 then .fail else if ¬ Honest W f.who then .ret (.seen [], s) else
    match f.order tests W s.1, s.1.procs[f.slot]? with
    | .start e other msg priv, _ => let c : Call := ⟨e, other, f.inp.nat, msg, f.coins.nat⟩
      (s.1.run m ⟨f.who, c, [], [], m.blank f.pub f.sec⟩ c priv fun t _ => s.1.procs ++ [⟨f.who, c, [], [], t⟩]).map fun r => (r.1, r.2, s.2)
    | .call e msg yes, some P => let c : Call := ⟨e, 0, f.inp.nat, msg.nat, []⟩
      (s.1.run m P c [] fun t a => s.1.procs.set f.slot (if c.Counts a then
        { P with calls := P.calls ++ [c], said := if a then P.calls ++ [c] else P.said, store := t } else { P with store := t })).map
        fun r => (r.1, r.2, yes ++ s.2)
    | _, _ => .ret (.seen [], s)
/-- T - f honest parties of one committee have approved M under pk for one set A, in which they are, and M' is 0, 0, M. -/
def Approved (log : List Approval) (pk M' : Bytes) : Prop := ∃ (d : Num) (A L : List Nat) (M : Bytes), M' = 0 :: 0 :: M ∧ L.Nodup ∧
  (W d).T - (W d).f ≤ L.length ∧ ∀ i ∈ L, Honest W (d, i) ∧ i ∈ A ∧ ((d, i), sha3 M ++ sha3 pk ++ indices A, M) ∈ log
end Threshold.Caller

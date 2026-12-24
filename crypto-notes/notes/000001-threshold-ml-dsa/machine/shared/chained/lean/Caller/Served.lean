import Caller.Play
/-! The calling program of a party of chained Moulin, in the game. It calls entries as the first byte of each test orders, without a test of its own. -/
namespace Threshold.Caller
open Skel Lang Moulin Classical
open E2E (Y advMLWE succSTM)

def entryOf (n : Nat) : Entry := [Entry.make, .keygen, .batch, .leave, .join, .first, .step, .begin, .phase, .close, .handed, .free].getD n .make
variable (tests : Test → Proc) {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ) (f : Frame)
/-- The strings of the three tests on a frame. The secret file and the key file under the name in the task are those of the party, or others in their place.
tag stands for the hash of the naming in the secret, and key for the list of signers that the slot keeps. -/
def Frame.framed : Args := ⟨f.sheet.nat, [], [], [], []⟩
def Frame.asked : Args := ⟨f.sheet.nat, [], f.msg.nat, [], []⟩
noncomputable def Frame.started : Args :=
  let x := f.asked
  ⟨x.pub, f.inp.nat, [], f.secret.elim ((w.ek f.who).elim [] fun ek => sealed none (ek ++ w.secret f.who ++ f.who.2 :: f.tag.nat ++ mark x)) (·.nat),
    f.share.elim ((w.input W f.who .batch 0 f.inp.nat).elim [] fun y => sealed none (y.1 ++ y.2)) (·.nat)⟩
/-- The list of signers in the reply to a start, and the message after it. -/
def listed (r : Bytes) : Bytes := cut r 205 (num (cut r 203 2))
def message (r : Bytes) : Bytes := r.drop (205 + num (cut r 203 2))
/-- The switch of serve_on in moulin.c. -/
noncomputable def Frame.order : Order :=
  let x := f.asked
  match (says tests .frame f.framed).1.head? with
  | some 1 => let r := says tests .start (f.started W w)
    if r.1.head? = some 1 then .start (entryOf x.entry) (Fin.ofNat _ x.other) (message r.1) r.2 else .none
  | some 5 => let r := (says tests .request x).1
    if r.head? = some 2 ∧ f.yes then .call .begin (0 :: 0 :: f.msg) [(f.who, r.drop 1 ++ f.key.nat, f.msg.nat)] else .none
  | some 6 => .call (entryOf x.entry) [] []
  | _ => .none
/-- What the sheet and the task name, and the line for it. -/
def namedAt (x : Args) : Named :=
  ⟨x.entry, x.own, x.other, x.inp, (x.text.getD [], x.desc.getD []), (x.text'.getD [], x.desc'.getD []), keyHash x⟩
def lineAt (x : Args) : Bytes := (namedAt x).line (mark x)
/-- What is left to the C text and the operator. Strings are bytes. A start reads the files of the number in its head, and the sheet shows the process in
the slot, with the signers of its task (Lists). Files have the lengths of the replies that the caller accepts.
A file in the place of another is not whole, or holds another mark (secret), or another name, number or index (key file). If the hash of the
line at hand stands on the sheet, the operator has said yes to a line with this hash that holds, and no collision joins the two. -/
structure Frame.Kept : Prop where
  bytes : f.framed.Ok ∧ f.asked.Ok ∧ (f.started W w).Ok
  party : (f.asked.entry ∈ [1, 2, 3, 4] → f.asked.own = f.who.1) ∧ f.tag.length = 64
  slot : f.asked.byte fLive = 1 → ∃ P ∈ w.procs[f.slot]?, P.who = f.who ∧
    (P.task.e = .batch → f.asked.at fPk = cut P.task.msg (EK + 64) PK ∧ f.key.nat = indices (signers P.task.inp))
  lengths : (∀ k ∈ w.ek f.who, k.length = EK) ∧ ∀ y ∈ w.input W f.who .batch 0 f.inp.nat, y.1.length = FP
  other : (∀ j ∈ f.secret, ∀ b ∈ opened none (EK + SK + 65 + ML) j.nat, b.drop (EK + SK + 65) ≠ mark f.asked) ∧
    ∀ j ∈ f.share, ∀ b ∈ opened none (FP + FS) j.nat,
      ¬ (b.take 64 = f.inp.nat.take 64 ∧ cut b (FP - 12) 8 = cut (f.asked.at fHead) 2 8 ∧ b.getD (FP - 1) 0 = f.who.2)
  heard : let x := f.started W w; x.entry ∈ [1, 3, 4] → x.at fYes = sha3 (lineAt x) →
    ∃ n : Named, n.Ok ∧ n.Holds W w ∧ x.at fYes = sha3 (n.line (mark x)) ∧ (namedAt x).Apart n (mark x)
/-- The start of a batch lists the signers of the game. -/
def Lists : Prop := ∀ x, x.Ok → x.entry = 2 → (says tests .start x).1.head? = some 1 → listed (says tests .start x).1 = indices (signers x.inp)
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
      (s.1.run m P c [] fun t a => s.1.procs.set f.slot
        { P with calls := P.calls ++ [c], said := if a then P.calls ++ [c] else P.said, store := t }).map fun r => (r.1, r.2, yes ++ s.2)
    | _, _ => .ret (.seen [], s)
/-- T - f honest parties of one committee have approved M under pk for one list A of signers, in which they are, and M' is 0, 0, M. -/
def Approved (log : List Approval) (pk M' : Bytes) : Prop := ∃ (d : Num) (A L : List Nat) (M : Bytes), M' = 0 :: 0 :: M ∧ L.Nodup ∧
  (W d).T - (W d).f ≤ L.length ∧ ∀ i ∈ L, Honest W (d, i) ∧ i ∈ A ∧ ((d, i), sha3 M ++ sha3 pk ++ indices A, M) ∈ log
end Threshold.Caller

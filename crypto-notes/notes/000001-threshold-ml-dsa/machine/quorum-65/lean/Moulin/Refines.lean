import Moulin.Hear
import Moulin.Stmt
import Calls.Bytes
import Lang.Erase
import Lang.Cost
/-! What the join asks of the programs. -/
namespace Threshold.Moulin
open E2E E2E.RO Lang Spec Classical
noncomputable section

/-- The family of the model. -/
def setup (W : Num → Com) (h : ∀ d, (W d).Fit) : Setup where
  com d := cmtOf (comAt W d) d
  fit d := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ : (comAt W d).Fit := h _
    unfold Com.least at h3 h7
    have n : (((cmtOf (comAt W d) d).parties.filter (cmtOf (comAt W d) d).cor).map Fin.val).Nodup :=
      List.Pairwise.map _ (fun _ _ k e => k (Fin.ext e)) (((List.nodup_finRange 128).filter _).filter _)
    have := n.length_le_of_subset (l₂ := (comAt W d).bad) fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact of_decide_eq_true (List.mem_filter.1 hi).2
    rw [List.length_map] at this
    simp only [cmtOf, Cmt.f] at this ⊢
    omega
  fit2 d := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ : (comAt W d).Fit := h _
    unfold Com.least at h3 h7
    simp only [cmtOf, Cmt.f]
    omega
def reveals (l : Events) : List (List Nat) := l.filterMap fun | .reveal x => some x | _ => none
/-- The secret of a party: s, z and the hedge. -/
def secretOf (dk hedge : Bytes) : Bytes := dk.take 1152 ++ dk.drop 2368 ++ hedge
/-- A stored share as the programs write it. -/
structure FileOk (W : Num → Com) (p : Party) (x : File) : Prop where
  key : x.key.t.length = 1536
  share : x.share.Len (2944, 1280)
  pk : ∀ j : Fin 128, j.val < (comAt W p.1).N → j ≠ p.2 → Octs 64 (x.pk (oldId j))
/-- The events l of a call on the store s follow the result r: no fault, the reveals, one reply, and the store of the new state. -/
structure Acts (W : Num → Com) (Rep : Option SP → Store → Prop) (e : Entry) (s : Store) (r : Res) (l : Events) : Prop where
  fault : Ev.fault ∉ l
  shown : reveals l <+: shown e r.1
  reply : replies l = [match r.2.2 with
    | some x => (filePub W r.2.1.p x ++ outOf r.1, fileSec W r.2.1.p x)
    | none => (outOf r.1, [])]
  order : orderly l
  report : ∀ d n k x, r.1 = .report d n k x → ((stored l).getD s).1.take 1953 = 5 :: k.pk
  file : ∀ x, r.2.2 = some x → FileOk W r.2.1.p x
  next : Rep (some r.2.1) ((stored l).getD s)
  born : ∀ pk, ((stored l).getD s).1.take 1953 = 5 :: pk → s.1.take 1953 = 5 :: pk ∨ ∃ d n k x, r.1 = .report d n k x ∧ k.pk = pk
/-- A refusal on a store that holds no process. -/
structure Idle (Rep : Option SP → Store → Prop) (s : Store) (l : Events) : Prop where
  fault : Ev.fault ∉ l
  shown : reveals l = []
  reply : replies l = [([], [])]
  order : orderly l
  next : Rep none ((stored l).getD s)
  born : ((stored l).getD s).1.head? ≠ some 5
/-- The description of committee d with the keys ek. -/
def comDescrOf (W : Num → Com) (d : Num) (ek : Nat → Bytes) : Bytes := head W d ++ (List.range (W d).N).flatMap ek
/-- The hash of a description, as a number. -/
def bound (o : Ops) (r : Bytes) : Nat := num (bytesOf (o.H (255 :: r)))
/-- What the game adds to a start, from the keys of the own and of the other committee and the stored share. -/
def given (W : Num → Com) (p : Party) (e : Entry) (d d' : Num) (ek ek' : Nat → Bytes) (file : Option File) : Option (Bytes × Bytes) :=
  match e with
  | .keygen => some (p.2.val :: comDescrOf W d ek, [])
  | .batch => file.map fun x => (filePub W p x, fileSec W p x)
  | .leave => file.map fun x => (filePub W p x ++ comDescrOf W d' ek', fileSec W p x)
  | .join => some (p.2.val :: comDescrOf W d ek ++ comDescrOf W d' ek', [])
  | _ => none
/-- The key of place j: new places belong to the own committee of a new party, and to the other one of an old party. -/
def keyAt (e : Entry) (ek ek' : Nat → Bytes) (j : Place) : Bytes :=
  if (e = .join ↔ 128 ≤ j.val) ∧ e ≠ .leave then ek (j.val % 128) else ek' (j.val % 128)
/-- The vector t̂ of the key is 0, as in a line that was left blank. -/
def blankKey (ek : Bytes) : Bool := ek.take 1152 = .replicate 1152 0
/-- The key passes the check of FIPS 203 and is not blank. -/
def keyTaken (ek : Bytes) : Bool := Kem.checkKey ek ∧ ¬ blankKey ek
theorem keyTaken_check {ek : Bytes} (h : keyTaken ek = true) : Kem.checkKey ek = true := (of_decide_eq_true h).1

/-- Commits stand in the entry only, name the two stores, and have no patch. -/
def noPatch (top : Bool) : Stmt → Bool
  | .seq a b | .ite _ a b => noPatch top a && noPatch top b
  | .for _ _ _ a => noPatch top a
  | .call _ a .. => noPatch false a
  | .commit ⟨0, _, .lit 0⟩ ⟨_, _, .lit 0⟩ 1 => top
  | .commit .. => false
  | _ => true
/-- room hd a b: stores with parts of a and b bytes serve the task hd. -/
structure Refines (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop)
    (Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop) : Prop where
  make : ∀ O coins, Octs 128 coins → let k := Kem.keyGen (coins.take 64)
    marks O (code .make) [[], [], [], [], [], coins] =
      [.reveal (k.1.drop 1152), .reveal k.1, .reply k.1 (secretOf k.2 (coins.drop 64))]
  start : ∀ W h O o, Tied O o → ∀ (d d' : Num) (i : Fin 128) e seed hedge ek ek' file x a b inp coins, i.val < (W d).N →
    Octs 64 seed → Octs 64 hedge → ek i.val = (Kem.keyGen seed).1 → (∀ j, j < (W d).N → Octs 1184 (ek j)) →
    (∀ j, j < (W d').N → Octs 1184 (ek' j)) → (∀ y, file = some y → FileOk W (d, i) y ∧ bytesOf y.name = inp.take 64) →
    given W (d, i) e d d' ek ek' file = some x → IsBytes inp → IsBytes coins →
    let U := setup W h
    let l := marks O (code e) [.replicate a 0, .replicate b 0, inp, ek i ++ x.1, secretOf (Kem.keyGen seed).2 hedge ++ x.2, coins]
    match taskOf e i d d' (W d) (W d') file inp (bound o (if e = .leave then comDescrOf W d' ek' else comDescrOf W d ek)) with
    | none => Idle (Rep W U o) (.replicate a 0, .replicate b 0) l
    | some t => let me := if e = .join then newId i else oldId i
      if coins.length = 72 ∧ room U t.1 a b ∧ ∀ j ∈ keyPlaces (U.par t.1) me, keyTaken (keyAt e ek ek' j) then
        let r := hello o U (d, i) t.1 t.2 (num (coins.drop 64)) (yAt coins 0) (ek i) (Kem.keyGen seed).2 hedge (keyAt e ek ek') file
        Acts W (Rep W U o) e (.replicate a 0, .replicate b 0) (r.1, r.2, none) l
      else Idle (Rep W U o) (.replicate a 0, .replicate b 0) l
  call : ∀ W h O o, Tied O o → ∀ e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist], ∀ inp msg s, IsBytes inp → IsBytes msg →
    let U := setup W h
    let l := marks O (code e) [s.1, s.2, inp, msg, [], []]
    (Rep W U o none s → Idle (Rep W U o) s l) ∧ ∀ P, Rep W U o (some P) s → Acts W (Rep W U o) e s (call o U P e inp msg) l
  hear : ∀ W O o, (∀ d, (W d).Fit) → Tied O o → ∀ (d : Num) (i : Fin 128) x inp, i.val < (W d).N → FileOk W (d, i) x →
    bytesOf x.name = inp.take 64 → IsBytes inp →
    let a := hear o (W d) (d, i) x inp
    let l := marks O (code .hear) [[], [], inp, filePub W (d, i) x, fileSec W (d, i) x, []]
    Ev.fault ∉ l ∧ reveals l <+: shown .hear a ∧ replies l = [(outOf a, [])] ∧ orderly l
  checked : ∀ e, (code e).entryChecked = true ∧ noPatch true (code e).body = true ∧ ((code e).head.env true).arr 0 = false
  cost : ∀ e, ∃ n, n < 2 ^ 31 ∧ (code e).cost = some n
end
end Threshold.Moulin

import Reshare.Statement.KeyFiles
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Fin.Basic

/-! Runs with committees of three among four hosts, at threshold two. Each control takes one
part of the rule out, and a claim then fails on a run that the whole rule refuses or bears. Reads and controls go by hosts, but for two runs that `hosts_count` refuses. -/

namespace Reshare.KeyFiles.Witness

/-- Committee 0 has two runs of key generation (sharings 0 and 1), and key 0 can move to committees
1 and 2 (sharings 2 and 3), which have one number. Committee 3 holds a key of the adversary
(sharing 4). -/
def setup : Setup (Fin 4) (Fin 4) (Fin 5) (Fin 3) where
  member k := if k = 0 then {0, 1, 2} else {1, 2, 3}
  number k := if k = 0 then 0 else if k = 3 then 2 else 1
  T _ := 2
  f _ := 1
  purpose k := if k = 0 ∨ k = 3 then none else some 0
  home r := if r = 2 then 1 else if r = 3 then 2 else if r = 4 then 3 else 0
  key r := if r = 1 then 1 else if r = 4 then 2 else 0
  outside k := k = 3

abbrev St := State (Fin 4) (Fin 4) (Fin 5) (Fin 3)
abbrev Act := Action (Fin 4) (Fin 4) (Fin 5)

theorem fresh : Fresh setup := by unfold Fresh; decide

theorem apart : Apart setup := by unfold Apart; decide

theorem numbered : Numbered setup := by unfold Numbered; decide

/-- Some slot of the host was read or controlled. -/
def hit (st : St) (p : Fin 4) : Bool := decide (∃ k, (st.place k p).exposed = true)

/-- Some slot of the host is controlled. -/
def taken (st : St) (p : Fin 4) : Bool := decide (∃ k, (st.place k p).word = .broken)

/-- The bounds on exposed and faulty places hold inside the claims, counted by hosts: a host that was read or controlled
counts in each committee that lists it, each record that stands on it is exposed, and none stands on a controlled host. -/
def within (st : St) : Bool :=
  decide ((∀ k, k ≠ 3 → ((setup.member k).filter (hit st · = true)).card ≤ 1 ∧
      ((setup.member k).filter fun p => (st.place k p).faulty = true ∨ taken st p = true).card ≤ 1) ∧
    ∀ k p, (st.place k p).stands = true → taken st p = false ∧ (hit st p = true → (st.place k p).exposed = true))

/-- The bounds hold, key 0 has a file, and no sharing of it has two holders. -/
def lost (st : St) : Bool :=
  within st && st.file 0 && decide (∀ r, setup.key r = 0 → (holders setup st r).card < 2)

/-- The bounds hold, the host has taken the file, and the place is not leaving. -/
def stale (r : Fin 5) (k : Fin 4) (p : Fin 4) (st : St) : Bool :=
  let c := st.place k p
  within st && st.seen p r && !c.exposed && !(c.listed && c.serves) && c.word != .closed &&
    !c.garbled && c.material

/-- The listed hosts store a sharing and send their echoes. -/
def keep (r : Fin 5) (l : List (Fin 4)) : List Act := l.flatMap fun p => [.store r p, .echo r p]

/-- Key generation to its key file. -/
def made : List Act :=
  [.birth 0 0, .birth 0 1, .birth 0 2] ++ keep 0 [0, 1, 2] ++ [.mark 0 0, .mark 0 1, .certify 0]

/-- The hosts of committee k take the first file and draw their places. -/
def born (k : Fin 4) : List Act := [1, 2, 3].flatMap fun p => [.take 0 p, .birth k p]

/-- Steps 6 and 7 on one record. -/
def erase (k : Fin 4) (p : Fin 4) : List Act :=
  [.close k p, .endRuns k p, .wipeSecrets k p, .wipeShare k p, .remove k p]

/-- The move to committee 1, to its key file. -/
def moved : List Act :=
  made ++ born 1 ++ [.deal 2 0] ++ keep 2 [1, 2, 3] ++ [.mark 2 1, .mark 2 2, .certify 2]

/-- The key moves, one host is read with its places in both committees, and the old places go, one across a crash.
Hosts also take a file of the highest order under the adversary's key. -/
def calm : List Act :=
  moved ++ [.birth 3 1, .store 4 1, .forge 4 4, .take 4 1, .take 4 2,
    .read 0 2, .read 1 2, .begin 0 0, .take 2 0, .crash 0] ++ erase 0 0 ++
    [.begin 0 1, .take 2 1] ++ erase 0 1 ++ [.take 2 2] ++ erase 0 2

theorem moves : (run setup full start calm).any (fun st => within st && st.file 2 && st.seen 0 2 &&
    decide ((holders setup st 0).card = 0 ∧ (holders setup st 2).card = 3 ∧
      (exposed setup st 0).card = 1 ∧ (faulty setup st 1).card = 0 ∧
      ∀ p, (st.place 0 p).material = false)) = true := by decide +kernel

/-- The premises of the claims are met, also counted by hosts, by a state with two files, a host that was read, an erased
committee and an idle host that was not. -/
theorem premises : ∃ st, Reached setup st ∧ within st = true ∧ hit st 2 = true ∧ hit st 0 = false ∧ st.file 0 = true ∧
    st.file 2 = true ∧ st.seen 0 2 = true ∧ (st.place 0 0).word = .gone ∧ Idle setup st 0 := by
  have h : (run setup full start calm).any (fun st => decide (
      (∀ r, setup.outside (setup.home r) = false → (exposed setup st (setup.home r)).card ≤ 1) ∧
      within st = true ∧ hit st 2 = true ∧ hit st 0 = false ∧
      st.file 0 = true ∧ st.file 2 = true ∧ st.seen 0 2 = true ∧ (st.place 0 0).word = .gone ∧
      ∀ k, 0 ∈ setup.member k → due (st.held 0) k (st.place k 0) = false ∧
        (st.place k 0).word ≠ .closed ∧ (st.place k 0).garbled = false)) = true := by
    decide +kernel
  obtain ⟨st, a, b⟩ := (Option.any_eq_true _ _).mp h
  have b := of_decide_eq_true b
  exact ⟨st, ⟨apart, numbered, ⟨calm, a⟩, fun r o _ => b.1 r o⟩, b.2⟩

/-- The premises of the claim on progress are met after key generation, beside one controlled
host, which the new committee does not list, once the first file is published. -/
theorem ready : (run setup full start (made ++ [.control 0 0, .publish 0])).any (fun st =>
    within st && taken st 0 && decide (∀ p ∈ setup.member 1, hit st p = false) &&
    st.published 0 && st.file 0 && !st.dealt 2 && decide (2 ≤ (holders setup st 0).card ∧
      (∀ r, st.file r = true → setup.number (setup.home r) < setup.number 1) ∧
      ∀ p, st.retired p = false ∧ (st.place 1 p).word = .unborn ∧
        (st.place 1 p).exposed = false ∧ (st.place 1 p).faulty = false)) = true := by
  decide +kernel

/-- The count by hosts refuses what the count by places lets pass: a read and a control at two hosts of committee 1 through
their slots elsewhere, though it bears each alone, and a control or a read that spares a record of the host. -/
theorem hosts_count :
    (run setup full start (made ++ [.read 0 1, .control 3 3])).any (fun st =>
      decide ((exposed setup st 0).card = 1 ∧ (exposed setup st 1).card = 0) && !within st) = true ∧
    (run setup full start (made ++ [.read 0 1])).any within = true ∧
    (run setup full start (made ++ [.control 3 3])).any within = true ∧
    (run setup full start (moved ++ [.control 3 3])).any within = false ∧
    (run setup full start (moved ++ [.read 0 2])).any within = false := by
  decide +kernel

/-- One new place stores, one is controlled, and the third never gets its share. -/
def hasty : List Act :=
  made ++ born 1 ++ [.deal 2 0, .store 2 1, .control 1 3, .certify 2, .take 2 0, .take 2 1]

theorem lost_without_mark :
    (run setup { full with marks := false } start hasty).any lost = true := by decide +kernel

theorem hasty_refused : (run setup full start hasty).isNone = true := by decide +kernel

/-- Operators give up two places that have stored, while the file is unseen. -/
def rash : List Act := moved ++ [.giveUp 1 1, .giveUp 1 2, .take 2 0, .take 2 1]

theorem lost_without_guard :
    (run setup { full with guard := false } start rash).any lost = true := by decide +kernel

theorem rash_refused : (run setup full start rash).isNone = true := by decide +kernel

/-- Host 0 stalls in key generation, or stores the key of the other run, while the key moves on. -/
def early (other : List Act) : List Act :=
  [.birth 0 0, .birth 0 1, .birth 0 2, .begin 0 0] ++ other ++ keep 0 [1, 2] ++
    [.birth 1 1, .birth 1 2, .birth 1 3, .deal 2 0] ++ keep 2 [1, 2, 3] ++
    [.mark 2 1, .mark 2 2, .certify 2, .take 2 0]

theorem stale_without_first_file :
    (run setup { full with first := false } start (early [])).any (stale 2 0 0) = true ∧
    (run setup { full with first := false } start (early [.store 1 0])).any (stale 2 0 0) = true := by
  decide +kernel

theorem early_refused : (run setup full start (early [])).isNone = true := by decide +kernel

/-- A place of committee 1 is drawn after its host has taken the file of committee 2. -/
def late : List Act :=
  made ++ born 2 ++ [.deal 3 0] ++ keep 3 [1, 2, 3] ++
    [.mark 3 1, .mark 3 2, .certify 3, .take 3 3, .birth 1 3]

theorem stale_without_floor :
    (run setup { full with floor := false } start late).any (stale 3 1 3) = true := by decide +kernel

theorem late_refused : (run setup full start late).isNone = true := by decide +kernel

/-- The record goes before the secrets. -/
def careless : List Act := moved ++ [.take 2 0, .close 0 0, .wipeShare 0 0, .remove 0 0, .crash 0]

theorem stale_without_last :
    (run setup { full with last := false } start careless).any (stale 2 0 0) = true := by
  decide +kernel

theorem careless_refused : (run setup full start careless).isNone = true := by decide +kernel

/-- A crash between the write of the file and the closing of the record. -/
theorem stale_without_repeat :
    (run setup { full with repeats := false } start (moved ++ [.take 2 0, .crash 0])).any
      (stale 2 0 0) = true ∧
    (run setup full start (moved ++ [.take 2 0, .crash 0])).any (stale 2 0 0) = false := by
  decide +kernel

/-- An early read counts as a fault: with a forged echo and one damaged place, one holder is left. -/
theorem early_read_counts :
    (run setup full start (made ++ born 1 ++ [.deal 2 0, .read 1 3, .falseEcho 2 3] ++
      keep 2 [1, 2] ++ [.mark 2 1, .certify 2, .damage 1 2, .take 2 0, .take 2 1])).any
      (fun st => decide ((holders setup st 2).card = 1 ∧ (faulty setup st 1).card = 2)) = true := by
  decide +kernel

/-- The bound on exposed places is needed: two reads forge a file, and no holder is left. -/
theorem lost_by_forgery :
    (run setup full start (made ++ [.read 0 0, .read 0 1, .forge 3 0, .take 3 0, .take 3 1,
      .take 3 2])).any (fun st => decide (∀ r, (holders setup st r).card = 0)) = true := by
  decide +kernel

/-- One unexposed place with the mark gives a file, and one unexposed place deals. -/
theorem one_suffices :
    (run setup full start (made ++ [.control 0 0, .lose 2] ++ born 1 ++ [.deal 2 0] ++
      keep 2 [1, 2, 3] ++ [.mark 2 1, .certify 2])).any (fun st => st.file 2) = true := by
  decide +kernel

/-- Controlled places of a description to which nobody dealt get no file. A removed place cannot be
read, a retired host gives no birth, and no key moves between equal numbers. -/
theorem refused :
    (run setup full start (made ++ [.control 0 2, .control 1 2, .control 1 3, .certify 2])).isNone = true ∧
    (run setup full start (made ++ [.control 0 2, .control 1 2, .control 1 3, .forge 2 2])).isNone = true ∧
    (run setup full start (calm ++ [.read 0 0])).isNone = true ∧
    (run setup full start (made ++ [.retire 3, .take 0 3, .birth 1 3])).isNone = true ∧
    (run setup full start (moved ++ [.deal 3 2])).isNone = true := by
  decide +kernel

/-- Two committees of one number both get files, and only the lower one is listed. -/
theorem tie :
    (run setup full start (made ++ born 1 ++ born 2 ++ [.deal 2 0, .deal 3 0] ++ keep 2 [1, 2, 3] ++
      keep 3 [1, 2, 3] ++ [.mark 2 1, .certify 2, .mark 3 1, .certify 3, .take 3 1, .take 2 2])).any
      (fun st => (st.place 1 1).listed && !(st.place 2 2).listed && !(st.place 2 1).listed) = true := by
  decide +kernel

/-- The limits on damage: a record that cannot be read keeps its material until an operator closes
it, and after the loss of a file an old place stays whole. -/
theorem damage_stays :
    (run setup full start (moved ++ [.garble 0 0, .take 2 0, .crash 0])).any (fun st =>
      (st.place 0 0).material && (step setup full st (.close 0 0)).isNone &&
        (step setup full st (.destroy 0 0)).isSome) = true ∧
    (run setup full start (moved ++ [.take 2 0, .loseFile 2 0, .crash 0])).any (fun st =>
      decide (Keeps setup st 0 0) && !st.seen 0 2) = true := by
  decide +kernel

/-- The limit: a place of a higher committee that has stored outlives the lower file. -/
theorem stalled_target_stays :
    (run setup full start (made ++ born 2 ++ [.deal 3 0, .store 3 3] ++ born 1 ++ [.deal 2 0] ++
      keep 2 [1, 2, 3] ++ [.mark 2 1, .mark 2 2, .certify 2, .take 2 3])).any
      (fun st => stale 2 2 3 st && (step setup full st (.giveUp 2 3)).isNone) = true := by
  decide +kernel

end Reshare.KeyFiles.Witness

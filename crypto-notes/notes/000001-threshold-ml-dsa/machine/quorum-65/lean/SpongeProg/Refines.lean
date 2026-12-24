import SpongeProg.Spec
import Moulin.Refines
/-! What the join asks of the programs in which ML-KEM asks oracles. -/
namespace Threshold.Moulin.Ora
open E2E E2E.RO Lang Spec Classical

/-- room hd a b: stores with parts of a and b bytes serve the task hd. -/
structure Refines [Kit] (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop)
    (Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop) : Prop where
  make : ∀ O coins, Near O → Octs 128 coins → let k := keyGen (coins.take 64)
    marks O (code .make) [[], [], [], [], [], coins] =
      [.reveal (k.1.drop 1152), .reveal k.1, .reply k.1 (secretOf k.2 (coins.drop 64))]
  start : ∀ W h O o, Tied O o → Near O → ∀ (d d' : Num) (i : Fin 128) e seed hedge ek ek' file x a b inp coins, i.val < (W d).N →
    Octs 64 seed → Octs 64 hedge → ek i.val = (keyGen seed).1 → (∀ j, j < (W d).N → Octs 1184 (ek j)) →
    (∀ j, j < (W d').N → Octs 1184 (ek' j)) → (∀ y, file = some y → FileOk W (d, i) y ∧ bytesOf y.name = inp.take 64) →
    given W (d, i) e d d' ek ek' file = some x → IsBytes inp → IsBytes coins →
    let U := setup W h
    let l := marks O (code e) [.replicate a 0, .replicate b 0, inp, ek i ++ x.1, secretOf (keyGen seed).2 hedge ++ x.2, coins]
    match taskOf e i d d' (W d) (W d') file inp (bound o (if e = .leave then comDescrOf W d' ek' else comDescrOf W d ek)) with
    | none => Idle (Rep W U o) (.replicate a 0, .replicate b 0) l
    | some t => let me := if e = .join then newId i else oldId i
      if coins.length = 72 ∧ room U t.1 a b ∧ ∀ j ∈ keyPlaces (U.par t.1) me, keyTaken (keyAt e ek ek' j) then
        let r := hello o U (d, i) t.1 t.2 (num (coins.drop 64)) (yAt coins 0) (ek i) (keyGen seed).2 hedge (keyAt e ek ek') file
        Acts W (Rep W U o) e (.replicate a 0, .replicate b 0) (r.1, r.2, none) l
      else Idle (Rep W U o) (.replicate a 0, .replicate b 0) l
  call : ∀ W h O o, Tied O o → Near O → ∀ e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist], ∀ inp msg s, IsBytes inp → IsBytes msg →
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
end Threshold.Moulin.Ora

import MoulinBinary.Keep
import Moulin.Refines
/-! The code that runs, with its own Keccak, against the specification. -/
namespace Threshold.Moulin
open E2E E2E.RO Lang Spec Processor Classical

/-- At any place, the call of e on ins has reveals, commits and replies in Q, and leaves registers, stack and workspace swept. -/
def Ran {ε : Type} (B : Binary ε) (code : ε → Lang.Proc) (e : ε) (ins : List Bytes) (Q : Events → Prop) : Prop :=
  ∀ P junk s O, let c := B.call code e P ins junk false
    c.Ready s ins → Q (noLeak (B.kept code e P ins junk false O s)) ∧ (B.kept code e P ins junk false O s).getLast? = some (.leak c.swept)
/-- As Refines, under Keccak, for the calls of the binary B. -/
structure JoinedOn (B : Binary Entry) (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop)
    (Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop) : Prop where
  tied : ∃ o, Tied keccakOracle o
  make : ∀ coins, Octs 128 coins → let k := Kem.keyGen (coins.take 64)
    Ran B code .make [[], [], [], [], [], coins] (· = [.reveal (k.1.drop 1152), .reveal k.1, .reply k.1 (secretOf k.2 (coins.drop 64))])
  start : ∀ W h o, Tied keccakOracle o → ∀ (d d' : Num) (i : Fin 128) e seed hedge ek ek' file x a b inp coins, i.val < (W d).N →
    Octs 64 seed → Octs 64 hedge → ek i.val = (Kem.keyGen seed).1 → (∀ j, j < (W d).N → Octs 1184 (ek j)) →
    (∀ j, j < (W d').N → Octs 1184 (ek' j)) → (∀ y, file = some y → FileOk W (d, i) y ∧ bytesOf y.name = inp.take 64) →
    Moulin.given W (d, i) e d d' ek ek' file = some x → IsBytes inp → IsBytes coins →
    let U := setup W h
    Ran B code e [.replicate a 0, .replicate b 0, inp, ek i ++ x.1, secretOf (Kem.keyGen seed).2 hedge ++ x.2, coins] fun l =>
      match taskOf e i d d' (W d) (W d') file inp (bound o (if e = .leave then comDescrOf W d' ek' else comDescrOf W d ek)) with
      | none => Idle (Rep W U o) (.replicate a 0, .replicate b 0) l
      | some t => let me := if e = .join then newId i else oldId i
        if coins.length = 72 ∧ room U t.1 a b ∧ ∀ j ∈ keyPlaces (U.par t.1) me, keyTaken (keyAt e ek ek' j) then
          let r := hello o U (d, i) t.1 t.2 (num (coins.drop 64)) (yAt coins 0) (ek i) (Kem.keyGen seed).2 hedge (keyAt e ek ek') file
          Acts W (Rep W U o) e (.replicate a 0, .replicate b 0) (r.1, r.2, none) l
        else Idle (Rep W U o) (.replicate a 0, .replicate b 0) l
  call : ∀ W h o, Tied keccakOracle o → ∀ e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist], ∀ inp msg s, IsBytes inp → IsBytes msg →
    let U := setup W h
    (Rep W U o none s → Ran B code e [s.1, s.2, inp, msg, [], []] (Idle (Rep W U o) s)) ∧
    ∀ P, Rep W U o (some P) s → Ran B code e [s.1, s.2, inp, msg, [], []] (Acts W (Rep W U o) e s (call o U P e inp msg))
  hear : ∀ W o, (∀ d, (W d).Fit) → Tied keccakOracle o → ∀ (d : Num) (i : Fin 128) x inp, i.val < (W d).N → FileOk W (d, i) x →
    bytesOf x.name = inp.take 64 → IsBytes inp →
    let a := hear o (W d) (d, i) x inp
    Ran B code .hear [[], [], inp, filePub W (d, i) x, fileSec W (d, i) x, []] fun l =>
      Ev.fault ∉ l ∧ reveals l <+: Spec.shown .hear a ∧ replies l = [(outOf a, [])] ∧ orderly l

end Threshold.Moulin

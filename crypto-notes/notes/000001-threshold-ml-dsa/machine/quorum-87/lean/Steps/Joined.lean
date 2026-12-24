import Steps.Ran
import MoulinBinary.Blank
/-! What the code computes, at ML-DSA-87: the statements of MoulinBinary/Joined, End and Blank, with Ended for Ran. -/
namespace Threshold.Moulin.Free
open E2E E2E.RO Lang _root_.Threshold.Moulin.Spec Processor Classical

structure Joined (B : Binary Entry) (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop)
    (Rep : (Num → Com) → Setup → Spec.Ops → Option SP → Store → Prop) : Prop where
  tied : ∃ o, Tied keccakOracle o
  make : ∀ coins, Octs 128 coins → let k := Kem.keyGen (coins.take 64)
    Ended B code .make [[], [], [], [], [], coins] (· = [.reveal (k.1.drop 1536), .reveal k.1, .reply k.1 (secretOf k.2 (coins.drop 64))])
  start : ∀ W h o, Tied keccakOracle o → ∀ (d d' : Num) (i : Fin 128) e seed hedge ek ek' file x a b inp coins, i.val < (W d).N →
    Octs 64 seed → Octs 64 hedge → ek i.val = (Kem.keyGen seed).1 → (∀ j, j < (W d).N → Octs 1568 (ek j)) →
    (∀ j, j < (W d').N → Octs 1568 (ek' j)) → (∀ y, file = some y → FileOk W (d, i) y ∧ bytesOf y.name = inp.take 64) →
    Moulin.given W (d, i) e d d' ek ek' file = some x → IsBytes inp → IsBytes coins →
    let U := setup W h
    Ended B code e [.replicate a 0, .replicate b 0, inp, ek i ++ x.1, secretOf (Kem.keyGen seed).2 hedge ++ x.2, coins] fun l =>
      match taskOf e i d d' (W d) (W d') file inp (bound o (if e = .leave then comDescrOf W d' ek' else comDescrOf W d ek)) with
      | none => Idle (Rep W U o) (.replicate a 0, .replicate b 0) l
      | some t => let me := if e = .join then newId i else oldId i
        if coins.length = 72 ∧ room U t.1 a b ∧ ∀ j ∈ keyPlaces (U.par t.1) me, keyTaken (keyAt e ek ek' j) then
          let r := hello o U (d, i) t.1 t.2 (num (coins.drop 64)) (yAt coins 0) (ek i) (Kem.keyGen seed).2 hedge (keyAt e ek ek') file
          Acts W (Rep W U o) e (.replicate a 0, .replicate b 0) (r.1, r.2, none) l
        else Idle (Rep W U o) (.replicate a 0, .replicate b 0) l
  call : ∀ W h o, Tied keccakOracle o → ∀ e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist], ∀ inp msg s, IsBytes inp → IsBytes msg →
    let U := setup W h
    (Rep W U o none s → Ended B code e [s.1, s.2, inp, msg, [], []] (Idle (Rep W U o) s)) ∧
    ∀ P, Rep W U o (some P) s → Ended B code e [s.1, s.2, inp, msg, [], []] (Acts W (Rep W U o) e s (call o U P e inp msg))
  hear : ∀ W o, (∀ d, (W d).Fit) → Tied keccakOracle o → ∀ (d : Num) (i : Fin 128) x inp, i.val < (W d).N → FileOk W (d, i) x →
    bytesOf x.name = inp.take 64 → IsBytes inp →
    let a := hear o (W d) (d, i) x inp
    Ended B code .hear [[], [], inp, filePub W (d, i) x, fileSec W (d, i) x, []] fun l =>
      Ev.fault ∉ l ∧ reveals l <+: Spec.shown .hear a ∧ replies l = [(outOf a, [])] ∧ orderly l
theorem joined {B code room Rep} (h : JoinedOn B code room Rep) : Joined B code room Rep where
  tied := h.tied
  make coins a := ran_ends (h.make coins a)
  start W g o t d d' i e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 :=
    ran_ends (h.start W g o t d d' i e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
  call W g o t e he inp msg s h1 h2 := have k := h.call W g o t e he inp msg s h1 h2
    ⟨fun r => ran_ends (k.1 r), fun P r => ran_ends (k.2 P r)⟩
  hear W o g t d i x inp h1 h2 h3 h4 := ran_ends (h.hear W o g t d i x inp h1 h2 h3 h4)
end Threshold.Moulin.Free
namespace Threshold.Moulin.Free
open Lang Processor
theorem joins : ∃ Rep, Refines JCode.entry fits Rep ∧ (∀ W U o P s, Rep W U o P s → Wiped s ∧ Staged U P s) ∧
    ∀ i, Joined (moulin JCode.entry i) JCode.entry fits Rep :=
  On.joins.imp fun _ h => ⟨h.1, h.2.1, fun i => joined (h.2.2 i)⟩
theorem assembles (i : Bool) (inp msg : Bytes) (hb : IsBytes inp) :
    ∃ σ, Ended (moulin (fun _ : Unit => JCode.j_asm) i) (fun _ => JCode.j_asm) () [[], [], inp, msg, [], []] (· = [.reply σ []]) ∧ (σ = [] ∨
      Gives keccakOracle (Fips.verify (inp.take 2592) msg σ) (some true) ∨ Gives keccakOracle (Fips.verify (inp.take 2592) msg σ) none) :=
  (On.assembles i inp msg hb).imp fun _ h => ⟨ran_ends h.1, h.2⟩
theorem refuses (i : Bool) (e : Entry) (he : e ∈ [Entry.keygen, .batch, .leave, .join]) (pub sec inp msg priv coins : Bytes)
    (hb : IsBytes inp ∧ IsBytes msg) (h : pub.getD 0 0 ≠ 0 ∨ priv.length ≠ (heads msg e).2 ∨ ∃ o ∈ (heads msg e).1, ¬ InRange msg o) :
    Ended (moulin JCode.entry i) JCode.entry e [pub, sec, inp, msg, priv, coins] (· = [.commit (pub, sec), .reply [] []]) :=
  ran_ends (On.refuses i e he pub sec inp msg priv coins hb h)
theorem hear_refuses (i : Bool) (pub sec inp msg priv coins : Bytes) (hb : IsBytes inp ∧ IsBytes msg)
    (h : msg.length ≠ 8813 ∨ priv.length ≠ 31424 ∨ ¬ InRange msg 8800 ∨ msg.getD 8810 0 ≤ msg.getD 8812 0 ∨ inp.take 64 ≠ msg.take 64) :
    Ended (moulin JCode.entry i) JCode.entry .hear [pub, sec, inp, msg, priv, coins] (· = [.commit (pub, sec), .reply [] []]) :=
  ran_ends (On.hear_refuses i pub sec inp msg priv coins hb h)
theorem blank_refused (i : Bool) : OnBlank fun e ins => Ended (moulin JCode.entry i) JCode.entry e ins Mute :=
  fun W h d d' j e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 r =>
    ran_ends (On.blank_refused i W h d d' j e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 r)
end Threshold.Moulin.Free

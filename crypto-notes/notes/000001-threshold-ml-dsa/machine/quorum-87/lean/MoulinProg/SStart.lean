import MoulinProg.SStartK
import MoulinProg.SStartP
import MoulinProg.SStartL
import MoulinProg.SStartJ
/-! The entries make, keygen, batch, leave and join. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

def startOf : Moulin.Entry → Lang.Proc | .keygen => j_keygene | .batch => j_batche | .leave => j_leavee | _ => j_joine
theorem make_gives (coins : Vec) (h : Octs 128 coins.toList) :
    j_makee.Gives O [#[], #[], #[], #[], #[], coins] fun tr => let k := Kem.keyGen (coins.toList.take 64)
      tr = [.reveal (k.1.drop 1536), .reveal k.1, .reply k.1 (secretOf k.2 (coins.toList.drop 64))] := make_gives' O coins h
/-- The field start of Refines, for the four starts. -/
theorem start_gives (W : Num → Com) (h : ∀ d, (W d).Fit) (o : Ops) (T : Tied O o) (d d' : Num) (i : Fin 128) (e : Moulin.Entry) (seed hedge : Bytes)
    (ek ek' : Nat → Bytes) (file : Option File) (x : Bytes × Bytes) (a b : Nat) (inp coins : Bytes) (hi : i.val < (W d).N)
    (hs : Octs 64 seed) (hh : Octs 64 hedge) (he : ek i.val = (Kem.keyGen seed).1) (h1 : ∀ j, j < (W d).N → Octs 1568 (ek j))
    (h2 : ∀ j, j < (W d').N → Octs 1568 (ek' j)) (hf : ∀ y, file = some y → FileOk W (d, i) y ∧ bytesOf y.name = inp.take 64)
    (hg : Moulin.given W (d, i) e d d' ek ek' file = some x) (bi : IsBytes inp) (bc : IsBytes coins) :
    (startOf e).Gives O [Lang.zeros a, Lang.zeros b, inp.toArray, (ek i ++ x.1).toArray, (secretOf (Kem.keyGen seed).2 hedge ++ x.2).toArray,
      coins.toArray] fun l => let U := setup W h
    match taskOf e i d d' (W d) (W d') file inp (Moulin.bound o (if e = .leave then comDescrOf W d' ek' else comDescrOf W d ek)) with
    | none => Idle (Rep eng W U o) (.replicate a 0, .replicate b 0) l
    | some t => let me := if e = .join then newId i else oldId i
      if coins.length = 72 ∧ room eng U t.1 a b ∧ ∀ j ∈ keyPlaces (U.par t.1) me, keyTaken (keyAt e ek ek' j) then
        let r := hello o U (d, i) t.1 t.2 (num (coins.drop 64)) (yAt coins 0) (ek i) (Kem.keyGen seed).2 hedge (keyAt e ek ek') file
        Acts W (Rep eng W U o) e (.replicate a 0, .replicate b 0) (r.1, r.2, none) l
      else Idle (Rep eng W U o) (.replicate a 0, .replicate b 0) l := by
  have g : Given W d d' i e seed hedge ek ek' file x inp coins := ⟨hi, hs, hh, he, h1, h2, hf, hg, bi, bc⟩
  cases e
  case keygen => exact keygen_gives O T h g a b
  case batch => exact batch_gives O T h g a b
  case leave => exact leave_gives O T h g a b
  case join => exact join_gives O T h g a b
  all_goals cases hg
end Threshold.JPf

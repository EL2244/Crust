import Gyre.Async.Proof.Model.Iface
import Gyre.Async.Proof.Model.OpeningLook
import Gyre.Async.Statement.Model.Claims

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable (c : Ctx K A P)

def Grows (σ σ' : State P A) : Prop := ∀ y, σ.Had y → σ'.Had y

def openFrame : Pay P A → Bool
  | .toKing .. | .fromKing .. | .shown .. | .part .. | .sums .. | .check .. | .mulVec .. | .proof .. | .ends .. => true
  | _ => false

def proves : Pay P A → Option (Step × ℕ × Proof P A)
  | .check st pf => some (st, 1, pf)
  | .proof st pf => some (st, 2, pf)
  | _ => none

def RunMul (σ : State P A) (s : Sid P A) (st : Step) (run : ℕ) (pub : Pub P A) : Prop :=
  (run = 1 ∧ c.PrescribedK Faults.none σ s st pub) ∨ (run = 2 ∧ c.PrescribedM Faults.none σ s st pub)

def PayOk (σ : State P A) (s : Sid P A) (src dst : ℕ) : Pay P A → Prop
  | .toKing st xs => ∃ pub, c.Prescribed Faults.none σ s st pub ∧ c.modeOn Faults.none s pub st = .opn ∧
      xs = kingVec s.f (c.stepVals Faults.none s pub st (c.truePt s src)) dst
  | .fromKing st run xs => ∃ pub, c.Prescribed Faults.none σ s st pub ∧
      ((run = 1 ∧ c.modeOn Faults.none s pub st = .opn) ∨ (run = 2 ∧ c.modeOn Faults.none s pub st = .mul)) ∧
      xs = kingVec s.f (c.stepVals Faults.none s pub st (c.truePt s 0)) src
  | .shown st xs => ∃ pub, c.Prescribed Faults.none σ s st pub ∧ c.modeOn Faults.none s pub st = .shw ∧
      xs = c.stepVals Faults.none s pub st (c.truePt s src)
  | .part st xs => ∃ pub, c.PrescribedK Faults.none σ s st pub ∧
      src ∈ groupOf s.f (Ctx.dealers Faults.none s pub.deal) dst ∧ dst ∈ Ctx.dealers Faults.none s pub.deal ∧
      xs = c.trueParts Faults.none s pub st src dst
  | .sums st xs => ∃ (pub : Pub P A) (vec : ℕ → List A), c.PrescribedK Faults.none σ s st pub ∧
      src ∈ Ctx.dealers Faults.none s pub.deal ∧
      (∀ h, c.honest s h = true → vec h = c.trueParts Faults.none s pub st h src) ∧
      xs = sumParts (groupOf s.f (Ctx.dealers Faults.none s pub.deal) src) (kingVals (Ctx.dealers Faults.none s pub.deal)
        (c.stepVals Faults.none s pub st (c.truePt s 0)).length src).length vec
  | .check st pf => ∃ pub dg, c.PrescribedK Faults.none σ s st pub ∧ σ.Had (.digestHeld dg) ∧ dg.sid = s ∧
      dg.deal = pub.deal ∧ dg.st = st ∧ pf = c.checkOn Faults.none s pub st src dg (c.truePt s src)
  | .mulVec st xs _ => ∃ pub, c.PrescribedM Faults.none σ s st pub ∧
      xs = c.mulVals Faults.none s pub st src dst (c.truePt s src)
  | .proof st pf => ∃ pub salts, c.PrescribedM Faults.none σ s st pub ∧
      pf = c.proofOn Faults.none s pub st src (c.truePt s src) salts
  | .ends st run j xs => ∃ pub pf,
      ((run = 1 ∧ c.PrescribedK Faults.none σ s st pub ∧ (c.shapeOn Faults.none s pub).proved = true) ∨
        (run = 2 ∧ c.PrescribedM Faults.none σ s st pub)) ∧
      σ.Had (.proofHeld s st run j pf) ∧ xs = c.endsOn Faults.none s pub st run j pf (c.truePt s src)
  | _ => True

def MadeOk (σ : State P A) (x : Proc P A) (s : Sid P A) (l : ℕ) (pay : Pay P A) : Prop :=
  openFrame pay = true → ∃ j sh, .joined s j sh ∈ x.mem ∧ PayOk c σ s j l pay ∧
    ∀ st run pf, proves pay = some (st, run, pf) → .proved s st run j pf ∈ x.mem

def GotOk (σ : State P A) (x : Proc P A) (s : Sid P A) (h : ℕ) (pay : Pay P A) : Prop :=
  openFrame pay = true → c.honest s h = true → ∃ j sh, .joined s j sh ∈ x.mem ∧ PayOk c σ s h j pay ∧
    ∀ st run pf, proves pay = some (st, run, pf) → .proved s st run h pf ∈ x.mem ∨ σ.Had (.proved s st run h pf)

def FactOk (σ : State P A) (x : Proc P A) : Fact P A → Prop
  | .made s l pay => MadeOk c σ x s l pay
  | .got s h pay => GotOk c σ x s h pay
  | .opened s st xs => ∃ pub, c.Prescribed Faults.none σ s st pub ∧
      xs = padded s.f (c.stepVals Faults.none s pub st (c.truePt s 0))
  | .used s st run pub =>
      ((run = 1 ∧ c.Prescribed Faults.none σ s st pub) ∨ (run = 2 ∧ c.PrescribedM Faults.none σ s st pub)) ∧
      ∀ D ∈ Ctx.countedAll Faults.none s pub.deals, ∀ d ∈ D, ∃ xs, .pts s d.1 d.2 xs ∈ x.mem
  | .held e => .echoed e ∈ x.mem
  | .joined s j _ => s.party j = some x.party
  | .digestEchoed dg => ∃ pub, c.PrescribedK Faults.none σ dg.sid dg.st pub ∧ dg.deal = pub.deal ∧
      dg.sums.length = (c.stepVals Faults.none dg.sid pub dg.st (c.truePt dg.sid 0)).length
  | .digestHeld dg => .digestEchoed dg ∈ x.mem
  | .proved s _ _ j _ => ∃ sh, .joined s j sh ∈ x.mem
  | .proofEchoed s st run j pf => .got s j (proofPay st run pf) ∈ x.mem ∧ ∃ pub, RunMul c σ s st run pub ∧
      if run = 1 then (c.shapeOn Faults.none s pub).proved = true else pf.ts.length = s.f + 1
  | .proofHeld s st run j pf => .proofEchoed s st run j pf ∈ x.mem
  | .ends s st run j e => ∃ pub pf, RunMul c σ s st run pub ∧ σ.Had (.proofHeld s st run j pf) ∧
      e = c.endsOn Faults.none s pub st run j pf (c.truePt s j)
  | .took s st j k Ds _ xs => ∃ pub, c.PrescribedM Faults.none σ s st pub ∧ pub.deals = Ds ∧
      xs = c.mulVals Faults.none s pub st j k (c.truePt s j)
  | .result s j sg => ∃ r pub, c.Prescribed Faults.none σ s (.lam r) pub ∧ j = pub.msgs.length ∧ ∃ m, pub.msg = some m ∧
      c.attemptResult s (c.shapeOn Faults.none s pub) m
        (valsAt ((.lam r, padded s.f (c.stepVals Faults.none s pub (.lam r) (c.truePt s 0))) :: pub.vals)) r = some sg
  | _ => True

def NetOk (σ : State P A) (y : Ev P (P × Msg P A)) : Prop :=
  ∀ fr, y.x.2 = .frame fr → fr.sid.party fr.dst = some y.x.1 ∧ PayOk c σ fr.sid fr.src fr.dst fr.pay ∧
    ∀ st run pf, proves fr.pay = some (st, run, pf) → σ.Had (.proved fr.sid st run fr.src pf)

structure Inv (σ : State P A) : Prop where
  facts : ∀ x ∈ σ.procs, ∀ y ∈ x.mem, FactOk c σ x y
  net : ∀ y ∈ σ.net, NetOk c σ y
  proved : ∀ x ∈ σ.procs, ∀ s st run j j' pf pf', .proved s st run j pf ∈ x.mem → .proved s st run j' pf' ∈ x.mem →
    pf = pf'
  honest : ∀ x ∈ σ.procs, c.cor x.party = false

structure Premises (σ : State P A) : Prop where
  good : c.Good
  inv : Inv c σ
  oneProc : σ.OneProcess
  oneDec : σ.OneDecision
  oneProof : σ.OneProof
  joinedOk : c.JoinedOk σ
  family : c.OneFamily Faults.none σ
  keys : c.KeysBound σ
  onHeld : c.PointsOnHeld Faults.none σ

variable {c}

theorem had_of_mem {σ : State P A} {x : Proc P A} (hx : x ∈ σ.procs) {y : Fact P A} (hy : y ∈ x.mem) :
    σ.Had y := ⟨x, hx, hy⟩

theorem frameOk_of_payOk {σ : State P A} {fr : Frame P A} (h : PayOk c σ fr.sid fr.src fr.dst fr.pay) :
    c.FrameOk Faults.none σ fr := by
  obtain ⟨s, src, sl, dst, dl, pay⟩ := fr
  cases pay <;> exact h

theorem payOk_plain {σ : State P A} {s : Sid P A} {a b : ℕ} {pay : Pay P A} (h : openFrame pay = false) :
    PayOk c σ s a b pay := by
  cases pay <;> trivial

theorem proves_plain {pay : Pay P A} (h : openFrame pay = false) : proves pay = none := by
  cases pay <;> first | rfl | cases h

variable {σ σ' : State P A} (g : Grows σ σ') {s : Sid P A} {st : Step} {pub : Pub P A}
include g

theorem pubHeld_mono (h : σ.PubHeld s st pub) : σ'.PubHeld s st pub := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun b D k => g _ (h1 b D k), ?_, ?_⟩
  · split_ifs at h2 ⊢
    · exact ⟨h2.1, fun i m k => g _ (h2.2 i m k)⟩
    · exact h2
  · split_ifs at h3 ⊢
    · obtain ⟨js, e, k⟩ := h3
      exact ⟨js, e, g _ k⟩
    · exact h3

theorem prescribed_mono {F : Faults} (h : c.Prescribed F σ s st pub) : c.Prescribed F σ' s st pub :=
  ⟨h.1, pubHeld_mono g h.2.1, h.2.2⟩

theorem prescribedK_mono {F : Faults} (h : c.PrescribedK F σ s st pub) : c.PrescribedK F σ' s st pub :=
  ⟨prescribed_mono g h.1, h.2⟩

theorem prescribedM_mono {F : Faults} (h : c.PrescribedM F σ s st pub) : c.PrescribedM F σ' s st pub :=
  ⟨prescribedK_mono g h.1, pubHeld_mono g h.2.1, h.2.2⟩

theorem runMul_mono {run : ℕ} (h : RunMul c σ s st run pub) : RunMul c σ' s st run pub :=
  h.imp (And.imp_right (prescribedK_mono g)) (And.imp_right (prescribedM_mono g))

theorem payOk_mono {a b : ℕ} {pay : Pay P A} (h : PayOk c σ s a b pay) : PayOk c σ' s a b pay := by
  cases pay
  case toKing st xs => exact h.imp fun _ => And.imp_left (prescribed_mono g)
  case fromKing st run xs => exact h.imp fun _ => And.imp_left (prescribed_mono g)
  case shown st xs => exact h.imp fun _ => And.imp_left (prescribed_mono g)
  case part st xs => exact h.imp fun _ => And.imp_left (prescribedK_mono g)
  case sums st xs => exact h.imp fun _ => Exists.imp fun _ => And.imp_left (prescribedK_mono g)
  case check st pf =>
    obtain ⟨pub, dg, h1, h2, h3⟩ := h
    exact ⟨pub, dg, prescribedK_mono g h1, g _ h2, h3⟩
  case mulVec st xs salt => exact h.imp fun _ => And.imp_left (prescribedM_mono g)
  case proof st pf => exact h.imp fun _ => Exists.imp fun _ => And.imp_left (prescribedM_mono g)
  case ends st run j xs =>
    obtain ⟨pub, pf, h1, h2, h3⟩ := h
    exact ⟨pub, pf, h1.imp (And.imp_right (And.imp_left (prescribedK_mono g))) (And.imp_right (prescribedM_mono g)),
      g _ h2, h3⟩
  all_goals trivial

theorem factOk_mono {x x' : Proc P A} (hp : x'.party = x.party) (hm : ∀ y ∈ x.mem, y ∈ x'.mem) {y : Fact P A}
    (h : FactOk c σ x y) : FactOk c σ' x' y := by
  cases y
  case made s l pay =>
    intro ho
    obtain ⟨j, sh, h1, h2, h3⟩ := h ho
    exact ⟨j, sh, hm _ h1, payOk_mono g h2, fun st run pf e => hm _ (h3 st run pf e)⟩
  case got s h' pay =>
    intro ho hh
    obtain ⟨j, sh, h1, h2, h3⟩ := h ho hh
    exact ⟨j, sh, hm _ h1, payOk_mono g h2, fun st run pf e => (h3 st run pf e).imp (hm _) (g _)⟩
  case opened s st xs => exact h.imp fun _ => And.imp_left (prescribed_mono g)
  case used s st run pub =>
    exact ⟨h.1.imp (And.imp_right (prescribed_mono g)) (And.imp_right (prescribedM_mono g)),
      fun D hD d hd => (h.2 D hD d hd).imp fun _ => hm _⟩
  case held e => exact hm _ h
  case joined s j sh =>
    show s.party j = some x'.party
    rw [hp]
    exact h
  case digestEchoed dg => exact h.imp fun _ => And.imp_left (prescribedK_mono g)
  case digestHeld dg => exact hm _ h
  case proved s st run j pf => exact h.imp fun _ => hm _
  case proofEchoed s st run j pf => exact ⟨hm _ h.1, h.2.imp fun _ => And.imp_left (runMul_mono g)⟩
  case proofHeld s st run j pf => exact hm _ h
  case ends s st run j e =>
    obtain ⟨pub, pf, h1, h2, h3⟩ := h
    exact ⟨pub, pf, runMul_mono g h1, g _ h2, h3⟩
  case took s st j k D pf xs => exact h.imp fun _ => And.imp_left (prescribedM_mono g)
  case result s j sg => exact h.imp fun _ => Exists.imp fun _ => And.imp_left (prescribed_mono g)
  all_goals trivial

theorem netOk_mono {y : Ev P (P × Msg P A)} (h : NetOk c σ y) : NetOk c σ' y := fun fr e =>
  ⟨(h fr e).1, payOk_mono g (h fr e).2.1, fun st run pf k => g _ ((h fr e).2.2 st run pf k)⟩

end Opening

end Gyre.Async

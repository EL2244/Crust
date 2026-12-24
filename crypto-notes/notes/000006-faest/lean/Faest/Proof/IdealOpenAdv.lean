import Faest.Proof.IdealOpenProg
import Faest.Proof.IdealLink
/-! The adversary that computes the expansion of each opening itself. -/
namespace Faest.Ideal.Tree.Open
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {α : Type}

abbrev TS (C : Ctx) := C.TreeSig.cipher C.P.lam 128
abbrev OS (C : Ctx) := C.OpenSig.cipher C.P.lam 128

def viaE (iv : Block) (q : PQ C) : Prog (TS C) Block := ask (S := TS C) (.inr ⟨true, q.1, ivAdd iv q.2.1 q.2.2⟩)
def viaRO (q : Query) : Prog (TS C) C.Ans := ask (S := TS C) (.inl (.ro q))

/-- What follows a tree call. -/
def after (mu : C.Mu) (δ : C.Chal) (o : TreeOut C) : Prog (TS C) (C.OpenSig.R (.tree mu δ)) :=
  ((C.hash .H4 (C.zH4 o.ivpre mu) 128).lift (S := C.O) viaRO).bind fun iv =>
  ((C.uhash iv).lift (S := C.O) viaRO).bind fun uh =>
  ((expandP C uh δ o.nodes).lift (S := PSig C) (viaE iv)).bind fun x => .pure (o, x)

def self : (q : (OS C).Q) → Prog (TS C) ((OS C).R q)
  | .inl (.ro q) => viaRO q
  | .inl (.tree mu δ) => (ask (S := TS C) (.inl (.tree mu δ))).bind (after mu δ)
  | .inr c => ask (S := TS C) (.inr c)

def both {S S' : Sig} {κ n : Nat} (O : (q : S.Q) → Prog S' (S.R q)) (E : Cipher κ n) :
    (q : (S.cipher κ n).Q) → Prog S' ((S.cipher κ n).R q)
  | .inl q => O q
  | .inr c => .pure (E.answer c)

theorem given_lift {S S' : Sig} {κ n : Nat} (O : (q : S.Q) → Prog S' (S.R q)) (E : Cipher κ n)
    (p : Prog (S.cipher κ n) α) : (p.given E).lift O = p.lift (both O E) := by
  unfold given
  rw [lift_lift]
  congr 1; funext q
  cases q with
  | inl q => exact lift_ask _ _
  | inr c => rfl

theorem icmProb_self (B : C.Adv C.OpenSig Bool) (O : C.Ciph → (q : TreeQ C) → Prog C.O (C.TreeSig.R q))
    (hO : ∀ E q, O E (.ro q) = ask (S := C.O) q) :
    C.icmProb B (fun E => C.opened (O E) E) = C.icmProb (S := C.TreeSig) (B.lift self) O := by
  unfold icmProb
  congr 1; funext E
  rw [given_lift, given_lift, lift_lift]
  congr 2; funext q
  have r1 (q) : (viaRO q).lift (S := TS C) (both (S := C.TreeSig) (O E) E) = O E (.ro q) :=
    lift_ask (S := TS C) _ (.inl (.ro q))
  have ro {β : Type} (p : Prog C.O β) :
      (p.lift (S := C.O) viaRO).lift (S := TS C) (both (S := C.TreeSig) (O E) E) = p := by
    rw [lift_lift]
    exact Eq.trans (congrArg (fun g => Prog.lift (S := C.O) g p) (funext fun q => (r1 q).trans (hO E q))) (lift_id p)
  match q with
  | .inl (.ro q) => exact (r1 q).symm
  | .inr c => rfl
  | .inl (.tree mu δ) =>
    have ex (iv uh nodes) := (lift_lift (S := PSig C) (S' := TS C) (viaE iv) (both (S := C.TreeSig) (O E) E)
      (expandP C uh δ nodes)).trans (ev_expand E iv uh δ nodes)
    have t1 : (ask (S := TS C) (.inl (.tree mu δ))).lift (both (S := C.TreeSig) (O E) E) = O E (.tree mu δ) :=
      lift_ask (S := TS C) _ _
    simp only [self, after, lift_bind, ro, ex, pure_bind', t1, lift_pure]
    rfl

theorem after_zero {P : (TS C).Q → Bool} (h1 : ∀ q, P (.inl (.ro q)) = false) (h2 : ∀ c, P (.inr c) = false) (mu δ o) :
    (after mu δ o).AtMost P 0 := by
  have a (q) : (viaRO q).AtMost P 0 := by simpa [h1, viaRO] using atMost_ask (p := P) (.inl (.ro q))
  refine (atMost_lift_zero a _).bind (m := 0) fun iv => (atMost_lift_zero a _).bind (m := 0) fun uh =>
    (atMost_lift_zero (fun q => ?_) _).map _
  simpa [h2, viaE] using atMost_ask (p := P) (.inr ⟨true, q.1, ivAdd iv q.2.1 q.2.2⟩)

theorem asks_self {P : TreeQ C → Bool} (hP : ∀ q, P (.ro q) = false) {B : C.Adv C.OpenSig α} {n} (h : B.Asks P n) :
    Asks (S := C.TreeSig) (B.lift self) P n := by
  refine AtMost.lift (fun q => ?_) h
  match q with
  | .inl (.ro q) => exact atMost_ask (S := TS C) (.inl (.ro q))
  | .inr c => exact atMost_ask (S := TS C) (.inr c)
  | .inl (.tree mu δ) => exact (atMost_ask (S := TS C) (.inl (.tree mu δ))).bind (m := 0) fun o => after_zero hP (fun _ => rfl) mu δ o

theorem calls_self (hP : ParamsOK C.P) {B : C.Adv C.OpenSig α} {p qs} (h : B.Calls p) (hq : B.Asks C.isTree qs) :
    Calls (S := C.TreeSig) (B.lift self) (p + C.W * qs) := by
  have := atMost_simulate₂ (S := OS C) (p' := (Sum.isRight : (TS C).Q → Bool)) (c₁ := 1) (c₂ := C.W)
    (h := fun q (s : Unit) => (self q).bind fun r => .pure (r, s)) (fun q s => AtMost.map ?_ _) h hq ()
  · rw [simulate_forward, Nat.one_mul] at this
    have key {β γ : Type} {P : (TS C).Q → Bool} {f : β → γ} {a : Prog (TS C) β} {n}
        (h : (a.bind fun x => .pure (f x)).AtMost P n) : a.AtMost P n := by
      induction a generalizing n with
      | pure a => trivial
      | unif m k ih => exact fun i => ih i (h i)
      | query q k ih => exact atMost_query.2 ⟨(atMost_query.1 h).1, fun r => ih r ((atMost_query.1 h).2 r)⟩
    exact key this
  · have a (q) : (viaRO (C := C) q).AtMost Sum.isRight 0 := atMost_ask (S := TS C) (.inl (.ro q))
    match q with
    | .inl (.ro q) => exact a q
    | .inr c => exact atMost_ask (S := TS C) (.inr c)
    | .inl (.tree mu δ) =>
      refine ((atMost_ask (S := TS C) (p := Sum.isRight) (.inl (.tree mu δ))).bind (m := 0 + (0 + C.W)) fun o =>
        (atMost_lift_zero (S := C.O) a _).bind fun iv => (atMost_lift_zero (S := C.O) a _).bind fun uh =>
          AtMost.map ?_ _).mono (by simp [isTree])
      refine AtMost.lift (p := fun _ => true) (fun q => atMost_ask (S := TS C) (.inr _))
        (Runs.atMost ((runs_expand hP _ _ _).mono fun _ l ⟨_, _, _, h⟩ => ?_))
      have := h.1.length_le
      have := offs_length hP
      simp at *; omega

end Faest.Ideal.Tree.Open

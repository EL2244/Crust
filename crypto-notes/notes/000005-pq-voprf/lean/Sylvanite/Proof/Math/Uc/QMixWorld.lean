import Sylvanite.Spec.Math.Uc.QMixWorld
import Sylvanite.Spec.Uc.QMixPhys
import Sylvanite.Proof.Math.Quantum.Local
import Sylvanite.Proof.Math.Nizk.RomSound
import Sylvanite.Proof.Math.Sample.Small
import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Proof.Math.Uc.QMixMid
/-! The ideal world as a program over a private oracle and further calls. -/
namespace Sylvanite.Final.Uc
open Quantum Model Sylvanite.Comp
variable {Q O Ω C Leak α : Type} {R : Q → Type} {RΩ : Ω → Type} {RC : C → Type}

/-- The program of the ideal world. -/
noncomputable def idealProg (S : Scheme Q R Leak) {M : Model Q R} {W : World Q R O} (X : Simulator M W Leak)
    {free} (v : Bool) (lim : ℕ∞) (Z : Env M free Leak α) : W.M.Prog α :=
  Prod.fst <$> Z.sim (fun
    | .inl q, s => sim X (.inl q) s
    | .inr q, s => functionality S X v lim q s) (X.init, {})

theorem ideal_eq_prog (S : Scheme Q R Leak) {M : Model Q R} {W : World Q R O} (X : Simulator M W Leak)
    {free} (v lim) (Z : Env M free Leak α) : ideal S X v lim Z = W.M.run (idealProg S X v lim Z) := by
  unfold ideal idealProg
  congr 3; funext q s; cases q <;> rfl

variable [∀ c, Nonempty (RC c)] [∀ q, Nonempty (R q)] {M' : Reg (Ω ⊕ (Q ⊕ Point))} {bytes : O → Bytes} {blank : O}

/-- A program of that world as a quantum program. -/
def toProg (c : (wideWorld R RΩ RC M' bytes blank).M.Prog α) :
    Prog (Wide RΩ R O) M' (C ⊕ (Q ⊕ Point)) (SumR RC (XR R O)) α :=
  c.subst fun
    | .inl (.inl o) => ask (Q := Op _ M' ⊕ _) (R := SumR OpR (SumR RC (XR R O))) (.inl o)
    | .inl (.inr c) => ask (Q := Op _ M' ⊕ _) (R := SumR OpR (SumR RC (XR R O))) (.inr (.inl c))
    | .inr x => ask (Q := Op _ M' ⊕ _) (R := SumR OpR (SumR RC (XR R O))) (.inr (.inr x))

variable {N : Type}
/-- The calls `C`, and requests for outputs. -/
abbrev ROut (RC : C → Type) (N O : Type) : C ⊕ N → Type := SumR RC fun _ => Option O
instance (x : C ⊕ N) : Nonempty (ROut RC N O x) := by cases x <;> infer_instance

variable (N bytes blank) in
/-- A call of a simulator's program in that world. -/
noncomputable def emitWide : ∀ x : Op (Wide RΩ R O) M' ⊕ (C ⊕ YQ Q),
    (wideWorld R RΩ (ROut RC N O) M' bytes blank).M.Adv Triple (fun _ => Option O)
      (SumR OpR (SumR RC (YR R O)) x)
  | .inl o => alone (ask (Q := (Op _ M' ⊕ (C ⊕ N)) ⊕ _) (R := SumR (SumR OpR (ROut RC N O)) (XR R O))
      (.inl (.inl o)))
  | .inr (.inl c) => alone (ask (Q := (Op _ M' ⊕ (C ⊕ N)) ⊕ _)
      (R := SumR (SumR OpR (ROut RC N O)) (XR R O)) (.inl (.inr (.inl c))))
  | .inr (.inr (.inl q)) => alone (hon (ask q))
  | .inr (.inr (.inr p)) => call (RG := fun _ => Option O) p

variable (RC bytes blank) in
/-- An output is asked for by its name. -/
def outWide (nameOf : Mix.Site → Option N) (p : Mix.Site) :
    (wideWorld R RΩ (ROut RC N O) M' bytes blank).M.Prog (Option O) :=
  (nameOf p).elim (.pure none) fun n => ask (Q := (Op _ M' ⊕ (C ⊕ N)) ⊕ _)
    (R := SumR (SumR OpR (ROut RC N O)) (XR R O)) (.inl (.inr (.inr n)))

variable [DecidableEq Q] [∀ q, Fintype (R q)] {M : Reg Q} {X : Type} {RX : X → Type}

variable (N bytes blank) in
/-- Operations and calls of the environment's side, answered by a physical program. -/
noncomputable def wideStep (V : Wired R (Wide RΩ R O) M X RX (C ⊕ YQ Q) (SumR RC (YR R O))) :
    ∀ x : Op R M ⊕ X, V.σ → (wideWorld R RΩ (ROut RC N O) V.reg bytes blank).M.Adv Triple (fun _ => Option O)
      (SumR OpR RX x × V.σ)
  | .inl (.act I), s => (V.wake s).subst (emitWide bytes blank N) >>= fun s =>
      (·, s) <$> emitWide bytes blank N (.inl (.act (I.onLeft V.e)))
  | .inl (.query q), s => ((), ·) <$> (V.query q s).subst (emitWide bytes blank N)
  | .inr x, s => (V.call x s).subst (emitWide bytes blank N)

variable (N bytes blank) in
noncomputable def wideSim (V : Wired R (Wide RΩ R O) M (Q ⊕ SimQ) (SumR R (SimQ.Ans Leak)) (C ⊕ YQ Q)
    (SumR RC (YR R O))) : Simulator (qrom R M) (wideWorld R RΩ (ROut RC N O) V.reg bytes blank) Leak where
  σ := V.σ
  init := V.init
  step
    | .inl (.inl o), s => wideStep bytes blank N V (.inl o) s
    | .inl (.inr q), s => wideStep bytes blank N V (.inr (.inl q)) s
    | .inr q, s => wideStep bytes blank N V (.inr (.inr q)) s

variable (N bytes blank) in
noncomputable def Open.engine (V : Open R O RΩ RC M Leak) :
    Mix.Engine M (wideWorld R RΩ (ROut RC N O) V.reg bytes blank) Leak where
  σ := V.σ
  init := V.init
  step
    | .inl (.inl o), s => wideStep bytes blank N V (.inl o) s
    | .inl (.inr q), s => wideStep bytes blank N V (.inr (.inl (.inl q))) s
    | .inr q, s => wideStep bytes blank N V (.inr (.inl (.inr q))) s
  note n s := Prod.snd <$> wideStep bytes blank N V (.inr (.inr n)) s

variable (bytes blank) in
/-- The middle game on an open engine, as a quantum program. -/
noncomputable def Open.game {S : Scheme Q R Leak} (D : Dummy S) (V : Open R O RΩ RC M Leak)
    (nameOf : Mix.Site → Option N) (v : Bool) (u : ℕ) (lim : ℕ∞)
    (Z : Env (qrom R M) (fun _ => False) Leak α) :
    Prog (Wide RΩ R O) V.reg ((C ⊕ N) ⊕ (Q ⊕ Point)) (SumR (ROut RC N O) (XR R O)) (α × Mix.Mid D) :=
  toProg (Mix.mid D (V.engine bytes blank N) v (fun _ => outWide RC bytes blank nameOf) u lim Z)

end Sylvanite.Final.Uc

namespace Sylvanite.Quantum
open Sylvanite.Comp Final Final.Uc
variable {Ω Ω' C N P A σ α : Type} {RΩ : Ω → Type} {R' : Ω' → Type} {RC : C → Type} {RP : P → Type}
  [DecidableEq Ω] [DecidableEq Ω'] [DecidableEq P] [∀ c, Fintype (RΩ c)] [∀ c, Nonempty (RΩ c)]
  [∀ c, Fintype (R' c)] [∀ c, Nonempty (R' c)] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]

/-! ### Two worlds for programs with calls `C` and outputs `N`, without and with a further oracle `P` -/

@[reducible] def sumFin (q : Ω ⊕ P) : Fintype (SumR RΩ RP q) := by cases q <;> infer_instance
omit [DecidableEq Ω] [DecidableEq P] [∀ c, Fintype (RΩ c)] [∀ p, Fintype (RP p)] in
theorem sumNe (q : Ω ⊕ P) : Nonempty (SumR RΩ RP q) := by cases q <;> infer_instance
attribute [local instance] sumFin sumNe

variable (one : ∀ x : C ⊕ N, σ → Comp Ω RΩ (ROut RC N A x × σ)) (s₀ : σ)

noncomputable def wOne {M : Reg Ω} (c : Prog RΩ M (C ⊕ N) (ROut RC N A) α) : PMF α :=
  (qrom RΩ M).run (Prod.fst <$> c.sim (onCalls one) s₀)

def oneP : ∀ x : (C ⊕ N) ⊕ P, σ → Comp (Ω ⊕ P) (SumR RΩ RP) (SumR (ROut RC N A) RP x × σ)
  | .inl x, s => liftL (one x s)
  | .inr p, s => (·, s) <$> ask (R := SumR RΩ RP) (.inr p)

/-- World 1 with the further oracle. -/
noncomputable def wOneP {M : Reg (Ω ⊕ P)} (c : Prog (SumR RΩ RP) M ((C ⊕ N) ⊕ P) (SumR (ROut RC N A) RP) α) :
    PMF α := (qrom (SumR RΩ RP) M).run (Prod.fst <$> c.sim (onCalls (oneP one)) s₀)

noncomputable def twoG {M : Reg Ω} (Ψ : Phys RΩ R' M C RC Ω' R') (out : N → Ψ.σ → Comp Ω' R' (Option A)) :
    ∀ x : Op RΩ M ⊕ (C ⊕ N), Ψ.σ → Prog R' Ψ.reg Ω' R' (SumR OpR (ROut RC N A) x × Ψ.σ)
  | .inl o, s => Ψ.step (.inl o) s
  | .inr (.inl x), s => Ψ.step (.inr x) s
  | .inr (.inr n), s => (·, s) <$> liftR (out n s)

noncomputable def wTwo {M : Reg Ω} (Ψ : Phys RΩ R' M C RC Ω' R') (out : N → Ψ.σ → Comp Ω' R' (Option A))
    (c : Prog RΩ M (C ⊕ N) (ROut RC N A) α) : PMF α :=
  (qrom R' Ψ.reg).run (Prod.fst <$> c.sim (twoG Ψ out) Ψ.init)

variable {M : Reg (Ω ⊕ P)} (Ψ : Phys RΩ R' M.left C RC Ω' R') (out : N → Ψ.σ → Comp Ω' R' (Option A))

noncomputable def twoP : ∀ x : Op (SumR RΩ RP) M ⊕ ((C ⊕ N) ⊕ P), Ψ.σ →
    Prog (SumR R' RP) Ψ.wide (Ω' ⊕ P) (SumR R' RP) (SumR OpR (SumR (ROut RC N A) RP) x × Ψ.σ)
  | .inl o, s => (Ψ.beside P RP).step (.inl o) s
  | .inr (.inl (.inl x)), s => (Ψ.beside P RP).step (.inr (.inl x)) s
  | .inr (.inl (.inr n)), s => (·, s) <$> liftR (liftL (out n s))
  | .inr (.inr p), s => (Ψ.beside P RP).step (.inr (.inr p)) s

/-- World 2 with the further oracle. -/
noncomputable def wTwoP (c : Prog (SumR RΩ RP) M ((C ⊕ N) ⊕ P) (SumR (ROut RC N A) RP) α) : PMF α :=
  (qrom (SumR R' RP) Ψ.wide).run (Prod.fst <$> c.sim (twoP Ψ out) Ψ.init)

end Sylvanite.Quantum

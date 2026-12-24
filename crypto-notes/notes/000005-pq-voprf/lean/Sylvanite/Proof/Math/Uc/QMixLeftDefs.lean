import Sylvanite.Proof.Math.Uc.QMixSwapGen
import Sylvanite.Proof.Math.Uc.QPhysEq
import Sylvanite.Spec.Uc.QMixEngine
import Sylvanite.Proof.Math.Uc.QMixWorld
/-!
Definitions for the step from the wrapper in the ideal world to the middle game, on fixed functions: the wrapper
`wrapAt`, the `Backend` an engine must match, world 1 `worldAt` and the relation `Rel`.
-/
namespace Sylvanite.Final.Uc.Left
open Quantum Model Inside Swap Mix Wrap
open Sylvanite.Comp hiding pure
variable {Q O Leak α β τ υ : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {M : Reg Q}

abbrev No (Q : Type) : Q → Prop := fun _ => False

/-- The wrapper after its keys, and then `j`. -/
noncomputable def judge (made : List (Scheme.Given Leak)) (lim : ℕ∞) (Z : Env (qrom R M) (No Q) Leak α)
    (j : List (Ask S) → Comp Q R β) : SProg S M (No Q) ((α × Bool) × β) :=
  skel made lim Z >>= fun o => ((o.1, o.2.early), ·) <$> hashed (j o.2.asked)

/-- The wrapper against the outside world `h`, with the function `F` as its table. -/
noncomputable def wrapAt (I : Inside S) (h : ∀ x : XQ (R := R) M (No Q), τ → PMF (Swap.XR (Leak := Leak) M (No Q) x × τ))
    (F : ∀ q, R q) (u : ℕ) (lim : ℕ∞) (Z : Env (qrom R M) (No Q) Leak α) (j : List (Ask S) → Comp Q R β)
    (t₀ : τ) : PMF ((α × Bool) × β) :=
  (Comp.run h (keys (R := R) (M := M) (free := No Q) (Leak := Leak) u) t₀).bind fun o =>
    ((judge o.1 lim Z j).run (atF h (I.foreign (refs o.1)) I F) ([], [], o.2)).map Prod.fst

section
variable {W : World Q R O} (D : Dummy S) (fgn : List Bytes → Q → Bool) (Y : Engine M W Leak) (v : Bool)
  (out : Y.σ → Site → W.M.Prog (Option O))
  (h : ∀ x : XQ (R := R) M (No Q), τ → PMF (Swap.XR (Leak := Leak) M (No Q) x × τ)) (F : ∀ q, R q)
  (g : ∀ x, υ → PMF (SumR W.M.RE (SumR R fun _ => O) x × υ))

/-- Equal answers and related states. -/
abbrev Both {γ : Type} (Φ : τ → Mix.Low Y → υ → Prop) (o : γ × τ) (o' : (γ × Mix.Low Y) × υ) : Prop :=
  o.1 = o'.1.1 ∧ Φ o.2 o'.1.2 o'.2

/-- The outside world and the engine do the same. `Φ (some l) ks` holds once the names `l` are set and
the keys `ks` are noted; `Ok` holds of programmed entries. -/
structure Backend (Φ : Option (List Bytes) → List S.CK → τ → Mix.Low Y → υ → Prop) (Ok : Log Q R → Prop)
    (Valid : Bytes → S.CK → Prop) : Prop where
  call : ∀ l ks q t t' u, Φ l ks t t' u →
    Lift (Both Y (Φ l ks)) 0 (h (.inr q) t) ((fn (S := S) Y v q t').run g u)
  names : ∀ l t t' u, Φ none [] t t' u →
    ∀ o ∈ ((tell Y (.names l) t').run g u).support, Φ (some l) [] t o.1 o.2
  act : ∀ l ks I t t' u, Φ (some l) ks t t' u → Lift (Both Y (Φ (some l) ks)) 0
    (h (.inl (.inl (.act I))) t) ((sim Y.toSimulator (.inl (.inl (.act I))) t').run g u)
  query : ∀ l ks P q t t' u, Φ (some l) ks t t' u → Lift (Both Y (Φ (some l) ks)) 0
    (h (.inl (.inl (.query (overQuery (P ++ tbl F (M.D.toList.filter (fgn l))) q)))) t)
    ((sim Y.toSimulator (.inl (.inl (.query (overQuery P q)))) t').run g u)
  hash : ∀ l ks q t t' u, Φ (some l) ks t t' u → Lift (Both Y (Φ (some l) ks)) 0
    (if fgn l q then PMF.pure (F q, t) else h (.inl (.inr q)) t)
    ((sim Y.toSimulator (.inl (.inr q)) t').run g u)
  nil : Ok []
  append : ∀ P P', Ok P → Ok P' → Ok (P ++ P')
  start : ∀ ck t lens, (D.start ck t lens).Ends fun o => Ok o.2
  valid : ∀ l P pk r t, Ok P → ∀ o ∈ ((S.validate pk r).run (lookF h (fgn l) F P) t).support,
    ∀ ck, o.1.2 = some ck → Valid pk ck
  pinned : ∀ sh r, (S.stored sh r).Ends fun o => ∀ ck, o.2 = some ck → S.cref ck = r
  accept : ∀ l ks pk ck t t' u, Φ (some l) ks t t' u → Valid pk ck →
    ∀ o ∈ ((tell Y (.accepted pk) t').run g u).support, Φ (some l) (ck :: ks) t o.1 o.2
  out : ∀ l ks P ck lb tag x t t' u, Φ (some l) ks t t' u → Ok P → ck ∈ ks → S.cref ck ∉ l →
    (∀ ck' ∈ ks, S.cref ck' = S.cref ck → ck' = ck) →
    Lift (fun o o' => o.1.getD [] = o'.1.elim [] W.bytes ∧ Φ (some l) ks o.2 t' o'.2) 0
      ((D.fn ck lb tag x).run (lookF h (fgn l) F P) t) ((out t'.1 (S.cref ck, lb, tag, x)).run g u)

/-- The results agree, or two keys were accepted under one reference. -/
def Agree (o : (α × Bool) × β) (o' : (α × Mid D) × β) : Prop :=
  o'.1.2.flags.bind ∨ (o.1.1 = o'.1.1 ∧ o.2 = o'.2 ∧ (o.1.2 = true ↔ o'.1.2.flags.early))
end

/-! ### The two sides for the engine -/

variable {Q' C N σ : Type} {R' : Q' → Type} {RC : C → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] [∀ c, Nonempty (RC c)] [Fintype O] [Nonempty O] (K : Kit S O)

/-- The simulator with its oracle fixed. -/
noncomputable def bake {M : Model Q R} (X : Final.Simulator M (rom Q' R') Leak) (H : ∀ q, R' q) :
    Final.Simulator M (rom Q' R') Leak :=
  { X with step := fun q s => (X.step q s).subst fun
      | .inl (.inl e) => e.elim
      | .inl (.inr c) => pure (H c)
      | .inr p => call (RG := fun _ => Option Bytes) p }

variable (X : Final.QSim R R' M Leak) (v : Bool)

noncomputable abbrev simAt (H : ∀ q, R' q) := lifted (W := W₁ K) K (bake X.peel.simulator H)

/-- The ideal world for honest keys, on fixed functions. -/
noncomputable def outside (Y : Simulator (qrom R M) (W₁ K) Leak) (ω : ∀ x, Uc.XR R O x)
    (x : XQ (R := R) M (No Q)) (t : Y.σ × Fn) : PMF (Swap.XR (Leak := Leak) M (No Q) x × (Y.σ × Fn)) :=
  ((idealStep S Y v ⊤ x t).run (at₁ K ω) ()).map Prod.fst

/-- The ideal world of `Y₀` is the mean of those of `Y H`. -/
def Bakes (Y₀ : Simulator (qrom R M) (W₁ K) Leak) (Y : (∀ q, R' q) → Simulator (qrom R M) (W₁ K) Leak) : Prop :=
  ∀ (α : Type) (Z : Env (qrom R M) (No Q) Leak α) (g : α → ENNReal), (∀ a, g a ≤ 1) → ∀ ω,
    Mean (fun H => Ex ((Z.run (outside K v (Y H) ω) ((Y H).init, {})).map Prod.fst) g)
      (Ex ((Z.run (outside K v Y₀ ω) (Y₀.init, {})).map Prod.fst) g)

variable (one : ∀ x : ((Q ⊕ Q') ⊕ C) ⊕ N, σ → Comp (Q ⊕ Q') (RT R R') (ROut (RE R R' RC) N O x × σ))

variable (M' : Reg ((Q ⊕ Q') ⊕ (Q ⊕ Point)))

noncomputable abbrev WE := wideWorld R (RT R R') (ROut (RE R R' RC) N O) M' K.bytes (Classical.arbitrary O)

/-- World 1 on fixed functions. -/
noncomputable def worldAt (F : ∀ q, R q) (H : ∀ q, R' q) (ω : ∀ x, Uc.XR R O x) :
    ∀ x : (WE (R' := R') (RC := RC) (N := N) K M').M.E ⊕ (Q ⊕ Point), Ket M'.W × σ →
      PMF (SumR (WE (R' := R') (RC := RC) (N := N) K M').M.RE (Uc.XR R O) x × (Ket M'.W × σ))
  | .inl (.inl o), s => (opAt (M := M') (joinH (joinH F H) ω) o s.1).map fun r => (r.1, r.2, s.2)
  | .inl (.inr c), s => ((one c s.2).eval (joinH F H)).map fun r => (r.1, s.1, r.2)
  | .inr x, s => PMF.pure (ω x, s)

variable (fgn : List Bytes → Q → Bool) (ld : Bytes → C)

noncomputable abbrev engineOf : Engine M (WE (R' := R') (RC := RC) (N := N) K (openReg X)) Leak :=
  (opened RC K X (Classical.arbitrary O) fgn ld).engine K.bytes (Classical.arbitrary O) N

/-- Waking does not change the list of corrupt keys. -/
def Calm : Prop := ∀ s, (X.wake s).Leaves fun s' => X.corrupt s' = X.corrupt s

/-- Related states; `J` ties the state of `one` to the keys noted. -/
def Rel (I : X.σ → ℕ → List ℕ → Prop) (J : List S.CK → σ → Prop) (H : ∀ q, R' q) (l : Option (List Bytes))
    (ks : List S.CK) (t : (simAt K X H).σ × Fn) (t' : Mix.Low (engineOf (RC := RC) (N := N) K X fgn ld))
    (u : Ket X.reg.W × σ) : Prop :=
  t.2 = t'.2 ∧ t.1.1 = t'.1.2.1 ∧ t.1.2.1.1 = (t'.1.2.2.1, u.1) ∧ t.1.2.2 = t'.1.2.2.2 ∧
    I t'.1.2.2.1 t'.1.2.2.2.book.keys t'.1.2.2.2.book.corrupt ∧ (∀ l', l = some l' → t'.1.1 = l') ∧ J ks u.2

end Sylvanite.Final.Uc.Left

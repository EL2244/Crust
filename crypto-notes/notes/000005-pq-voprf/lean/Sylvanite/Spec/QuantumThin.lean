import Sylvanite.Spec.Math.Quantum.AlgSparse
import Sylvanite.Spec.Math.Quantum.OmuExt
import Sylvanite.Spec.Math.Quantum.KeyGenEmb
/-!
Reductions that hold two short lists. The digests of the Merkle tree's inputs are kept on a
compressed oracle that the reduction may measure; everything else comes from an outer oracle.
-/
namespace Sylvanite
open Sylvanite.Comp hiding pure

namespace Quantum
variable {Q T D β Y α : Type} {R : Q → Type} {RY : Y → Type}

/-- The input `q` stands for `src q`, if any, and `put` writes that value into its answer. -/
structure Carve (R : Q → Type) (T D : Type) where
  src : Q → Option T
  put : ∀ q, D → R q → R q

/-- The function made of the inner values `G` and the outer oracle `H`. -/
def Carve.join (S : Carve R T D) (G : T → D) (H : ∀ q, R q) (q : Q) : R q :=
  (S.src q).elim (H q) fun t => S.put q (G t) (H q)

/-- The same register, querying the inner inputs `DT`. -/
@[reducible] def Reg.on (M : Reg Q) (DT : Finset T) : Reg T where
  W := M.W
  D := DT
  init := M.init

/-- Calls of a reduction: the adversary's operations, reads of the inner and the outer oracle,
measurements of the inner one, and others. -/
abbrev TQry (R : Q → Type) (M : Reg Q) (T D β Y : Type) :=
  ((Op R M ⊕ (T ⊕ Q)) ⊕ (Part (fun _ : T => D) → β)) ⊕ Y
abbrev TAns {M : Reg Q} (RY : Y → Type) : TQry R M T D β Y → Type :=
  SumR (SumR (SumR OpR (SumR (fun _ => D) R)) fun _ => β) RY
abbrev TProg (R : Q → Type) (M : Reg Q) (T D β Y : Type) (RY : Y → Type) :=
  Comp (TQry R M T D β Y) (TAns RY)

variable {M : Reg Q} {DT : Finset T}

def TProg.call (x : TQry R M T D β Y) : TProg R M T D β Y RY (TAns RY x) := ask (R := TAns RY) x

/-- A classical program on the two oracles. -/
def TProg.reads (p : Comp (T ⊕ Q) (SumR (fun _ => D) R) α) : TProg R M T D β Y RY α :=
  p.subst fun q => TProg.call (.inl (.inl (.inr q)))

/-- `DT` holds the inner inputs that the register can query. -/
def Carve.Dom (S : Carve R T D) (M : Reg Q) (DT : Finset T) : Prop :=
  ∀ t, t ∈ DT ↔ ∃ q ∈ M.D, S.src q = some t

/-- That set. -/
def Carve.dom [DecidableEq T] (S : Carve R T D) (M : Reg Q) : Finset T :=
  M.D.biUnion fun q => (S.src q).toFinset

theorem Carve.dom_dom [DecidableEq T] (S : Carve R T D) (M : Reg Q) : S.Dom M (S.dom M) :=
  fun t => by simp [Carve.dom]

/-- A superposition query reads one inner and one outer value. -/
def Carve.mixed (S : Carve R T D) (hD : S.Dom M DT) (q : Query R M) :
    Mixed (fun _ : T => D) (M.on DT) R M.D where
  q H :=
    { at' w := (q.at' w).bind S.src
      σ G := q.σ (S.join G H)
      dom w t h := by
        obtain ⟨c, e, e'⟩ := Option.bind_eq_some_iff.1 h
        exact (hD t).2 ⟨c, q.dom w c e, e'⟩
      reads G G' w h := q.reads _ _ w fun c e => by
        cases e' : S.src c with
        | none => simp [Carve.join, e']
        | some t => simp [Carve.join, e', h t (by simp [e, e'])]
      keeps G w := by rw [q.keeps] }
  rgt := q.at'
  same _ _ := rfl
  dom := q.dom
  reads G H H' w h := q.reads _ _ w fun c e => by simp only [Carve.join, h c e]
  keeps _ _ := q.keeps _

variable [DecidableEq T] [Fintype D] [Nonempty D] [∀ q, Nonempty (R q)]

/-- Each call as operations on the compressed inner oracle, whose classical table is the state. -/
noncomputable def Carve.compile (S : Carve R T D) (hD : S.Dom M DT) :
    ∀ x : TQry R M T D β Y, Log T (fun _ => D) →
    CProg β (fun _ : T => D) R (M.on DT) M.D (Q ⊕ Y) (SumR R RY)
      (Option (TAns RY x × Log T fun _ => D))
  | .inl (.inl (.inl (.act I))), L => (fun j => some (j, L)) <$> cop (.act (M := M.on DT) I)
  | .inl (.inl (.inl (.query q))), L => (fun j => some (j, L)) <$> (S.mixed hD q).compile L
  | .inl (.inl (.inr (.inl t))), L => (AP.ask t).compile L
  | .inl (.inl (.inr (.inr q))), L => (fun j => some (j, L)) <$>
      ask (Q := _ ⊕ (Q ⊕ Y)) (R := SumR COpR (SumR R RY)) (.inr (.inl q))
  | .inl (.inr g), L => (fun j => some (j, L)) <$> cop (.meas g L)
  | .inr y, L => (fun j => some (j, L)) <$>
      ask (Q := _ ⊕ (Q ⊕ Y)) (R := SumR COpR (SumR R RY)) (.inr (.inr y))

/-- The operations of a program; an abort returns `false`. -/
noncomputable def Carve.ops (S : Carve R T D) (hD : S.Dom M DT) (c : TProg R M T D β Y RY Bool) :
    CProg β (fun _ : T => D) R (M.on DT) M.D (Q ⊕ Y) (SumR R RY) Bool :=
  (fun o => o.elim false Prod.fst) <$> c.simE (S.compile hD) []

/-- The algorithm without a random oracle: the inner oracle on a list of at most `n₁` entries
sorted by `κ₁`, the outer one on a list of at most `n₂` sorted by `κ₂`, from the table `L`. -/
noncomputable def Carve.algo [DecidableEq Q] [∀ q, Fintype (R q)] (S : Carve R T D)
    (hD : S.Dom M DT) {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] (κ₁ : DT ↪ K₁)
    (κ₂ : M.D ↪ K₂) (n₁ n₂ : ℕ) (c : TProg R M T D β Y RY Bool) (L : Log Q R) :=
  freeS (M := Reg.withList (M := M.on DT) (fun _ => D) κ₁ n₁ M.D) κ₂ n₂
    (CProg.runS (M := M.on DT) κ₁ n₁ (S.ops hD c)) L false

end Quantum

open Quantum

namespace ProofSys
variable {St Ctx Wit : Type} (P : ProofSys St Ctx Wit)

/-- An extractor that measures only the inner inputs `T`, with values in `D`. After an accepted
proof it reads `aux`, measures `ext` and tests the outcome by `fin`. -/
structure Thin where
  (T D Aux Tab : Type)
  [decT : DecidableEq T] [finD : Fintype D] [neD : Nonempty D]
  src : P.Q → Option T
  val : ∀ q, D → P.R q
  aux : St → P.Proof → Comp P.Q P.R Aux
  ext : St → Ctx → P.Proof → Aux → Part (fun _ : T => D) → Tab
  fin : St → Ctx → Tab → Option Wit
attribute [instance] Thin.decT Thin.finD Thin.neD

variable {P} (E : P.Thin) {Q Y : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q}
  (rd : ∀ q, Comp Q R (P.R q))

/-- A query of the proof system; `rd` reads it from the outer oracle. -/
def Thin.read (q : P.Q) : Comp (E.T ⊕ Q) (SumR (fun _ => E.D) R) (P.R q) :=
  (E.src q).elim (liftR (rd q)) fun t =>
    E.val q <$> ask (Q := E.T ⊕ Q) (R := SumR (fun _ => E.D) R) (.inl t)

/-- Verification and extraction. `none` gives up; `some none` rejects the proof. -/
def Thin.check (st : St) (ctx : Ctx) (π : P.Proof) :
    TProg R M E.T E.D E.Tab Y RY (Option (Option Wit)) :=
  TProg.reads ((P.verify st ctx π).subst (E.read rd)) >>= fun b =>
    if b then TProg.reads (liftR ((E.aux st π).subst rd)) >>= fun xs =>
      (fun W => (E.fin st ctx W).map some) <$> TProg.call (.inl (.inr (E.ext st ctx π xs)))
    else pure (some none)

end ProofSys

/-! ### The one-more experiment on strings -/

namespace Seeding
open Suite Bridge
variable {S : Suite} {Z : Seeding S} {Bq A : Type} [Nonempty A] (β : Bridge Bq A Z.Q Z.R)
  (E : S.cl.Thin) {M : Reg Bq}

/-- A string that encodes a tree input has its digest replaced; the rest of the block stays. -/
noncomputable def carve : Carve (RB Bq A) E.T E.D where
  src b := match β.dec b with
    | some ⟨.inl (.inr (.inl q)), _⟩ => E.src q
    | _ => none
  put b d a := match β.dec b with
    | some ⟨.inl (.inr (.inl q)), i⟩ =>
      (β.split (.inl (.inr (.inl q)))).symm (E.val q d, (β.split _ fun _ => a).2) i
    | _ => a

abbrev SProg (E : S.cl.Thin) (A : Type) (M : Reg Bq) :=
  TProg (RB Bq A) M E.T E.D E.Tab S.SymQ fun _ => S.P.F

variable (ρ : ∀ q : Z.Q, Comp Bq (RB Bq A) (Z.R q))

/-- A string, and a typed query, which `ρ` reads from strings. -/
noncomputable def readS : ∀ q : Bq ⊕ Z.Q,
    Comp (E.T ⊕ Bq) (SumR (fun _ => E.D) (RB Bq A)) (SumR (RB Bq A) Z.R q)
  | .inl b => liftR (ask (R := RB Bq A) b) >>= fun a => ((carve β E).src b).elim (pure a) fun t =>
      (fun d => (carve β E).put b d a) <$>
        ask (Q := E.T ⊕ Bq) (R := SumR (fun _ => E.D) (RB Bq A)) (.inl t)
  | .inr (.inl (.inr (.inl q))) => E.read (fun q => ρ (.inl (.inr (.inl q)))) q
  | .inr q => liftR (ρ q)

/-- The server's hashes are read from strings. -/
noncomputable def lowerS {α} (c : S.SymM α) : SProg E A M α :=
  c.subst fun
    | .inl q => TProg.reads (liftR (ρ (.inl q)))
    | .inr s => TProg.call (.inr s)

/-- One call of the forger. -/
noncomputable def serveS (k : S.Pub) : ∀ x : (Op (RB Bq A) M ⊕ (Bq ⊕ Z.Q)) ⊕ S.OQ, S.WState →
    SProg E A M (Option (SumR (SumR OpR (SumR (RB Bq A) Z.R)) S.OR x × S.WState))
  | .inl (.inl o), s => (fun r => some (r, s)) <$> TProg.call (.inl (.inl (.inl o)))
  | .inl (.inr q), s => (fun r => some (r, s)) <$> TProg.reads (readS β E ρ q)
  | .inr (.hash q), s => (fun r => some (r, s)) <$> TProg.reads (readS β E ρ (.inr (.inl q)))
  | .inr (.eval tag req), s => do
    let some h := S.H.toH (← TProg.reads (liftR (ρ (.inl (.inl (.ht k.kid tag))))))
      | pure (some (none, s))
    let some o ← E.check (fun q => ρ (.inl (.inr (.inl q)))) ⟨k.kid, tag, h, req.ct⟩ k.full req.π
      | pure none
    let some w := o | pure (some (none, s))
    some <$> lowerS E ρ (witServer k (.inr (.eval tag req.ct w)) s)
  | .inr (.check tag input out), s =>
    some <$> lowerS E ρ (witServer k (.inr (.check tag input out)) s)

open Classical in
/-- The forger `B`, run once, then the final test. -/
noncomputable def playR (k : S.Pub) (B : Comp ((Op (RB Bq A) M ⊕ (Bq ⊕ Z.Q)) ⊕ S.OQ)
    (SumR (SumR OpR (SumR (RB Bq A) Z.R)) S.OR) S.Forgery) : SProg E A M Bool := do
  let some (fg, s) ← B.simE (serveS β E ρ k) ⟨fun _ => 0, fun _ _ => none⟩ | pure false
  if S.OneMore s.cnt fg then lowerS E ρ (allC (fg.2.map fun io => checkMS k.kid fg.1 io.1 io.2))
  else pure false

/-- The same with typed queries read in full. -/
noncomputable abbrev playS := playR β E (M := M) β.read

end Seeding
end Sylvanite

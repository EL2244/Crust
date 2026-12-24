import Sylvanite.Spec.QuantumThin
import Sylvanite.Spec.Math.Quantum.PrfPwKey
import Sylvanite.Spec.Math.Quantum.PrfOuter
/-!
The reductions for several keys, on strings. The challenge key gets a uniform number, the other
keys are made by KeyGen, and the adversary's calls become operations on its register, reads,
verifications with extraction, and calls of a server that is given witnesses.
-/
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Seeding Bridge Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {u : ℕ} {M : Reg Bytes} {α : Type}

variable (C N u M) in
/-- Operations, strings and typed queries, verifications, and calls of the server. -/
abbrev FQ := (Op (RB Bytes Block) M ⊕ TQ C N) ⊕
  ((ClSt (C.suite N).H × (C.suite N).cl.Proof) ⊕ PQ (C.suite N) u)
abbrev FR : FQ C N u M → Type := SumR (SumR OpR (TR C N))
  (SumR (fun _ => Option (C.suite N).P.ClWit) (PR (C.suite N) u))
variable (C N u M) in
abbrev FProg := Comp (FQ C N u M) FR

def fcall (x : FQ C N u M) : FProg C N u M (FR x) := ask (R := FR) x

/-- A hash outside the client's proof, as a typed query that `ι` answers. -/
def via₂ {Y : Type} {RY : Y → Type} (ι : ∀ q : (C.seeding N).Q, Comp Y RY ((C.seeding N).R q)) :
    ∀ q : Q₂ C N, Comp Y RY (R₂ C N q)
  | .inl q => ι (.inl (.inl q))
  | .inr (.inl q) => ι (.inl (.inr (.inr q)))
  | .inr (.inr q) => ι (.inr q)

def toF : ∀ x : VQ C N u, FProg C N u M (VR C N u (Option (C.suite N).P.ClWit) x)
  | .inl (.inl q) => fcall (.inl (.inr (.inr (.inl (.inr (.inl q))))))
  | .inl (.inr q) => via₂ (fun q => fcall (.inl (.inr (.inr q)))) q
  | .inr x => fcall (.inr x)

variable (T : Setting C N)

/-- An adversary that has been shown its keys. -/
abbrev RestS (M : Reg Bytes) (α : Type) :=
  List (List ℕ × Option (Bytes × Bytes)) → (T.qmodel M).Adv Srv (Srv.Ans ℕ) α

noncomputable def frontF (at' : ℕ → Option (Fin u)) (pub : Fin u → (C.suite N).Pub)
    (sec : Fin u → Bytes) : ∀ x : (Op (RB Bytes Block) M ⊕ TQ C N) ⊕ Srv,
    FProg C N u M (SumR (SumR OpR (TR C N)) (Srv.Ans ℕ) x)
  | .inl x => fcall (.inl x)
  | .inr q => (transC T at' pub sec id q).subst toF

variable (d : (C.suite N).ServerKey)

/-- The adversary for the keys `ks` with the secret strings `sec`; `d` stands in for keys that were
not made, which are corrupt. -/
noncomputable def advF (A : RestS T M α) (ks : List (Made C N)) (sec : Fin u → Bytes) :
    FProg C N u M α :=
  (failed u ks).forM (fun j => fcall (.inr (.inr (.corrupt j)))) >>= fun _ =>
    Comp.subst (frontF T (pos u ks) (fun j => (sks u d ks j).pub) sec) (A (shown ks))

variable (C N) in
/-- How the other keys are made, and the leakage that is shown with the given key. -/
structure Maker where
  of ::
  mk : Comp (Q₂ C N) (R₂ C N) (Made C N)
  first : (C.suite N).Pub → Comp (Q₂ C N) (R₂ C N) ℕ

/-- KeyGen without leakage. -/
noncomputable def Maker.plain : Maker C N := ⟨mk₂ T, fun _ => pure 0⟩

/-- Chooses the number of the key `k`, makes the others with `rd` and runs `F`. -/
noncomputable def amongS (J : Maker C N) {Y : Type} {RY : Y → Type}
    (rd : ∀ q : Q₂ C N, Comp Y RY (R₂ C N q))
    (F : List (Made C N) → Fin (u + 1) → Comp Y RY Bool) (k : (C.suite N).Pub) : Comp Y RY Bool := do
  let l ← (J.first k).subst rd
  let n ← coin (PMF.uniformOfFintype (Fin (u + 1)))
  let ks ← (iter J.mk u).subst rd
  F (ks.insertIdx n (l, (blank T d k).2)) n

variable (E : (C.suite N).cl.Thin)
  (ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q))

/-- A hash of the honest parties. -/
def rdS (q : Q₂ C N) : SProg E Block M (R₂ C N q) := TProg.reads (liftR (via₂ ρ q))

/-- One call. The server asks for the symbols of key `n`; `none` gives up. -/
noncomputable def seekStep (ks : List (Made C N)) (n : Fin u) : ∀ x : FQ C N u M,
    WSt (C.suite N) u → SProg E Block M (Option (FR x × WSt (C.suite N) u))
  | .inl (.inl o), s => (fun r => some (r, s)) <$> TProg.call (.inl (.inl (.inl o)))
  | .inl (.inr q), s => (fun r => some (r, s)) <$> TProg.reads (readS T.β E ρ q)
  | .inr (.inl v), s => Option.map (·, s) <$> E.check (fun q => ρ (.inl (.inr (.inl q)))) v.1
      (ctxOf (fun j => (sks u d ks j).pub) v.1) v.2
  | .inr (.inr y), s => some <$>
      (symSrv (RR := RR C N) (keysOf (sks u d ks)) (symsOf (sks u d ks)) n (.inr y) s).subst fun
        | .inl q => rdS E ρ q
        | .inr q => TProg.call (.inr q)

open Classical in
/-- The search: `A n` attacks key number `n` and wins if `W` holds of its result. -/
noncomputable def seekG (J : Maker C N) (A : Fin (u + 1) → RestS T M α) (W : α → Prop) :
    (C.suite N).Pub → SProg E Block M Bool :=
  amongS T d J (rdS E ρ) fun ks n => if Distinct (u + 1) ks ∧ ks.length = u + 1 then
    (·.elim false fun o => decide (W o.1)) <$>
      (advF T d (A n) ks (update (secs (u + 1) ks) n [])).simE (seekStep T d E ρ ks n) ([], none)
    else pure false

noncomputable abbrev seekS (A : Fin (u + 1) → RestS T M α) := seekG T d E ρ (.plain T) A

variable {E} in
/-- At most `n` superposition queries, `ops` queries, reads and measurements in all, `e` measurements
and `syms` calls for symbols. -/
structure Counts (c : SProg E Block M Bool) (n ops e syms : ℕ) : Prop where
  queries : c.Cost (fun | .inl (.inl (.inl (.query _))) => 1 | _ => 0) n
  ops : c.Cost (fun | .inl (.inl (.inl (.act _))) => 0 | .inl _ => 1 | _ => 0) ops
  meas : c.Cost (fun | .inl (.inr _) => 1 | _ => 0) e
  syms : c.Cost (Sum.elim (fun _ => 0) fun _ => 1) syms

/-- The slim form of `D` after its keys. -/
noncomputable abbrev _root_.Sylvanite.Final.Setting.restS (D : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) :
    RestS T M α := T.sch.slimRest T.lst T.sim (echo T.W T.Good) D

end Sylvanite.Final.QPrf

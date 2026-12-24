import Refine.Nunatak.Proof.Keygen.Game.History
/-! # The answers from the tables, and the parties' own hashes -/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen

variable {B : Hashes} {Yb : Type} (T : Tables B) (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field)
  (cs : Party → (kem B).Coins)
variable {T F cs} {α : Type}
variable (C : Outside B) (T cs) (n : Str32)
/-- The hashes and the own seed of a party. -/
abbrev hashes : Hashes := onto B (C.H T n cs)
abbrev seedOf : Bytes := ownOf (hashes T cs C n)
variable {C T cs n}
theorem answers_eq (e : Expands B F) (H : Hashes) (own : Bytes) (hr : record (onto B H) = record B)
    (hc : coinsOf (onto B H) own = cs) (x : PCall field (kem B)) (o : ∀ y, x ≠ .oracle y) :
    answers (onto B H) own x = ans T F cs x := by
  subst hc
  cases x with
  | oracle y => exact absurd rfl (o y)
  | derive p ss s => exact (congrArg (fun f => (f ss s).pair) hr).trans (congrArg KRec.pair (e.1 ss s).1.symm)
  | seed p k s => exact (congrFun (congrFun hr k) s).trans (e.1 k s).1.symm
  | keypair j => rfl
  | encaps j ek => rfl
  | decaps j ct => rfl
/-- On a program that asks valid calls alone, the party's hashes give the answers from the tables. -/
theorem run_eq (e : Expands B F) {prog : Program B α} (h : Safe prog) :
    run (hashes T cs C n) (seedOf T cs C n) prog = ev (ans T F cs) prog :=
  (Only.valid (H := B) (A := answers (hashes T cs C n) (seedOf T cs C n)) (A' := ans T F cs) h
    (fun x v => C.tables T n cs x ((proper_iff (H := hashes T cs C n)).1 ((proper_iff (H := B)).2 v))) (answers_eq e _ _ (C.records T n cs) (C.own T n cs).2)).1
theorem fit_step {st : State B} (h : Fit st) {box o} (e : ev (ans T F cs) (st.step noExt expandA box) = some o) : Fit o.2 :=
  ((only_step (ext := noExt) (expand := expandA) h box).agree (A := ans T F cs) fun _ _ => rfl).2 o e

end Refine.Nunatak.Keygen.Game

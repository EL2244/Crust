import Refine.Freshet.Statement.Prepare.Safety
/-!
# A notarization beside a finalization costs a forged identity key

The forger plays the game itself, with the crate's calls, on a table that it holds whole. So the bound is a mean over the tables, and no count shows the work
of the game or of the hashes of the test. The mean is not the advantage of one forger, and only the mean can be assumed small, since on some tables an
adversary reads a signature off H. No term for failed links enters.
-/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas.Code (value)
section
variable [Lock] {Y : Setting}

/-- The calls of a forger: H, and its signer. -/
abbrev Asking := Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option Bytes)
def Asking.sign (m : Bytes) : Asking (Option Bytes) := call (R := Two (fun _ => Out) fun _ => Option Bytes) (.inr m)
/-- A step of the game, which calls nothing. -/
def Asking.play {α : Type} (p : Play α) : Asking α := p.via fun e => e.elim
variable (T : Y.Table) (a : Rho × Mat) (k : Pairs Y) (i : Party Y)
/-- The host of the game, but for the signatures of party i, which come from the signer. -/
def asking : (x : Move Y) → State Y → Asking (x.Reply × State Y)
  | .sign j m, s => if j = i ∧ j ∉ Y.C ∧ ¬ Reserved j m then (·, s) <$> Asking.sign m else .play (host T a k (.sign j m) s)
  | .ask κ l c, s => match s.group with
    | some grp => if l ≠ i ∨ l ∈ Y.C ∨ ¬ c.Fits then .play (host T a k (.ask κ l c) s) else do
      let R ← sample (Fresh.law Y)
      let p := s.hall.enter Proc.read .idle .gone κ l c; let g := groupOf Y a grp
      (value (@run (Y.X (oraclesFor g T a s κ l R p.read c)) grp (Y.sh κ) ⟨.ofNat _ (l.val + 1)⟩ (arr 64#usize R.seed) (Y.lasting l) p c)).elim
        (pure ((none, none), { s with broke := True })) fun y => do
          let u ← Asking.play (closes g T a k s κ l c R p y.1 y.2)
          if s.hall.Admits κ c y.1.read then (fun said => ((said, u.1.2), u.2)) <$> signed (fun m => (·.getD []) <$> Asking.sign m) y.2 else pure u
    | none => pure ((none, none), s)
  | x, s => .play (host T a k x s)
/-- **The reduction to the identity key of party i**, on the table T. It makes the other keys, runs the adversary once and reads the notarization. -/
def toSigner (O : Rho × Mat → Oracles) (B : Giving Y (Code.Output × Slice U8 × Slice U8)) : Y.scheme.Forger (Bytes × Bytes) := fun pk => do
  let a ← sample (unif (Rho × Mat)); let k ← each Y.s.n fun _ => sample Y.keygen
  let k := update k i (pk, (k i).2)
  let r ← (B (a, fun j => (k j).1)).serve (asking T a k i) .start
  pure (signedIn i (O a) (bytes r.1.2.1.val) (bytes r.1.2.2.val))
end

/-- **The chance of a notarization beside a finalization.** The adversary gives a finalization, a message M and a notarization x. The test of x runs on hashes O that
may read the table, the seed and the matrix. Let the host keep its duty for the message of the finalization, let it pass and be no win, and let the test take x on another message
of the view. This has at most the mean over tables of the chances of forgeries of the identity keys. Each forger calls no H and asks for at most n signatures. -/
def NotarizationCost : Prop := ∀ [Lock] (Y : Setting) (B : Giving Y (Code.Output × Slice U8 × Slice U8)) (O : Y.Table → Rho × Mat → Oracles), Y.Ok →
  odds B (fun T a o s => s.Once (bytes o.1.M.val) ∧ Final T a o.1 s ∧ ¬ Forged T a o.1 s ∧ Notarized (O T a) s o.2.1 o.2.2 ∧
    SameView Y (bytes o.1.M.val) (bytes o.2.1.val) ∧ bytes o.1.M.val ≠ bytes o.2.1.val) ≤
      overTables (fun T => .ofReal (∑ i, Y.scheme.euf World.rom.env (toSigner T i (O T) B))) ∧
  ∀ q n u, Counted (fun j => Prod.fst <$> B j) q n u → ∀ T i pk,
    (toSigner T i (O T) B pk).Calls (·.isLeft) 0 ∧ (toSigner T i (O T) B pk).Calls (·.isRight) n

end Refine.Freshet.Whole

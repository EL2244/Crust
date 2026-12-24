import Refine.RangeKeys.Witness.Sound
import Refine.RangeKeys.Statement.Signs
/-! # A run of the game that ends in a signature while all links hold

An honest coordinator plays against the host of the code's game. It is made of the crate's own calls, puts the index and a flag
in front of the last two requests, and reads the tables of the game directly. So the claim is one run at one table and gives
no chance. The corrupt party is silent. The setting is chosen: the other hashes give marks and zeros, ML-KEM and the identity
keys hide and bind nothing, fresh seeds are 0, and one dealer draws the key and the nonce -X^0. -/
noncomputable section
namespace Refine.RangeKeys.Witness
open Aeneas Aeneas.Std Result Common Rust range_keys Spec Code Bridge
open Refine.Nilas.Code (value)
variable {Y : Setting} (T : Table Y.sam) (a : Rho × Mat) (grp : shape.Group) (κ : Fin Y.U)

abbrev Drive (Y : Setting) := OptionT (Prog (Move Y) Move.Reply)
def text (x : Bytes) : Text := (value (vec x)).getD (alloc.vec.Vec.new U8)
/-- One request to each party in turn, and the replies, with an empty string for a refusal or for silence. -/
def asks (c : Fin Y.n → Ask) : Drive Y (alloc.vec.Vec Text) := OptionT.lift do
  let r ← (List.finRange Y.n).mapM fun l => (·.1) <$> (call (Move.ask κ l (c l)) : Prog (Move Y) Move.Reply _)
  pure (among grp (List.range' 1 Y.n) fun l => text ((r[l - 1]!.bind (·.toOption)).getD []))
/-- The value of a call, and the value of a call that gives Ok. -/
def got {α : Type} (r : Result α) : Drive Y α := OptionT.mk (pure (value r))
def okay {α ε : Type} (r : Result (core.result.Result α ε)) : Drive Y α :=
  OptionT.mk (pure ((value r).bind fun | .Ok x => some x | .Err _ => none))
/-- The coordinator, from Hello to Combine. Party l waits at place l of the pool. -/
def drive (u : Inputs) : Drive Y Output := do
  let each (qs : alloc.vec.Vec Text) (l : Fin Y.n) := sentTo qs (l.val + 1)
  let indexed (x : Bytes) := (text (le 4 u.v.val ++ x)).deref
  let ls ← got (@coordinator.lives grp (← asks grp κ fun _ => .hello).deref)
  let c₂ ← okay (@coordinator.Opened.new (Y.X (based Y a)) grp Y.sh u.τ ls.deref (← asks grp κ fun l => .join l u.τ ls.deref).deref)
  let _ : Ext := Y.X (tabled (based Y a) T κ (bytes c₂.1.sid.val))
  let c₃ ← okay (c₂.1.check grp (← asks grp κ fun l => .deal (each c₂.2 l)))
  let c₄ ← okay (c₃.1.count grp (← asks grp κ fun l => .check (each c₃.2 l)).deref (alloc.vec.Vec.new U8).deref u.salt)
  let t₅ ← got (coordinator.relay grp (← asks grp κ fun _ => .echoDeal c₄.2.deref).deref)
  let c₆ ← okay (c₄.1.plan grp (← asks grp κ fun l => .spares (each t₅ l)).deref (u.seed 0 6))
  let t₇ ← got (coordinator.relay grp (← asks grp κ fun _ => .echoPlan c₆.2.deref).deref)
  let k ← okay (c₆.1.open grp (← asks grp κ fun l => .openKey (each t₇ l)).deref (u.seed 0 8))
  let card ← okay (k.1.card grp (← asks grp κ fun _ => .vouch k.2.deref).deref)
  let r ← okay (k.1.request grp u.v u.ctx u.M)
  let t ← got (coordinator.relay grp (← asks grp κ fun _ => .request r.2.deref u.v u.ctx u.M).deref)
  let (.Ok ops, b) ← got (k.1.open grp r.1 (← asks grp κ fun l => .open (indexed (bytes (each t l).val))).deref (u.seed 0 11)) | failure
  let .Signed σ _ ← okay (k.1.combine grp b (← asks grp κ fun _ => .answer (indexed (1 :: bytes ops.val))).deref (u.seed 0 12)) | failure
  pure ⟨card.deref, u.ctx, u.M, [σ.deref]⟩

/-- **Some run of the game signs.** With one corrupt party of four, SHAKE256 as the table H and ExpandA's matrix, the coordinator
ends with a card and a signature while all links hold and every call returns. The game's verifier takes them: they would be a
forgery if no party had approved or vouched, and they are none after this run. FIPS 204's Verify takes the signature too,
under the key that KeyGen gives on the seed of a published case. -/
def SoundSigns : Prop := Wide → ∃ (Y : Setting) (T : Table Y.sam) (a : Rho × Mat) (k : Fin Y.n → Bytes × Y.SK) (grp : shape.Group)
  (κ : Fin Y.U) (u : Inputs), Y.Ok ∧ Y.n = 4 ∧ Y.C.card = 1 ∧ GroupIs grp (groupOf a k) ∧ (∀ i, k i ∈ Y.keygen.support) ∧
  (∀ x i, (T (.h x) : Out) i = Fips204.real.H x i.val) ∧
  (∃ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn a.1), a.2 = Fips204.toMat A) ∧
  ∃ o s, (some o, s) ∈ (Common.fixed (fun _ : Empty => ()) ((drive T a grp κ u).run.serve (host T a k grp) (start Y))).support ∧
    s.sound ∧ ¬ s.broke ∧ Forged T a k grp o (start Y) ∧ ¬ Forged T a k grp o s ∧
    ∃ pk sk σ, Fips204.keyGen Fips204.ml65 Fips204.real .least Fips204.Witness.key65.seed = some (pk, sk) ∧
      (bytes o.card.val).take 1952 = pk ∧ o.sigs = [σ] ∧ Fips204.verify Fips204.ml65 Fips204.real Refine.Mldsa.used pk
        (bytes o.M.val) (bytes σ.val) (bytes o.ctx.val) = some (some true)

end Refine.RangeKeys.Witness

import Refine.FrazilRobust.Statement.Certificate
/-! # Scripts on calls of the engine

A script gives a value or a refusal where the calls of the engine return, their results have the shapes that demand names, and the streams hold
enough good strings. Else it fails, and a claim on it says nothing. Values go to the engine as the words that hold them. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open seed_engine.store (Data)
open seed_engine.firm.account.sheet (Sheet)
open Refine.Frazil.Script (word vec)

/-- A script: a value or a refusal, or a failure. It stops at the first refusal. -/
structure Calling (α : Type) where run : Result (Except Abort α)
instance : Monad Calling where
  pure a := ⟨.ok (.ok a)⟩
  bind x f := ⟨x.run >>= fun | .ok a => (f a).run | .error e => .ok (.error e)⟩
def toExcept {α : Type} : Res α → Except Abort α
  | .Ok a => .ok a
  | .Err e => .error e
/-- A call that may refuse, a call that does not, and a call that may refuse and changes a state, which a refusal drops. -/
def call {α : Type} (x : Result (Res α)) : Calling α := ⟨toExcept <$> x⟩
def ask {α : Type} (x : Result α) : Calling α := ⟨Except.ok <$> x⟩
def changed {σ : Type} (x : Result (Res Unit × σ)) : Calling σ := ⟨(fun y => (toExcept y.1).map fun _ => y.2) <$> x⟩
/-- A test in the clear, a value that the streams give, and a shape that the claim asks of the engine. -/
def plainly {α : Type} (x : Except Abort α) : Calling α := ⟨.ok x⟩
def test (c : Prop) (e : Abort) : Calling Unit := plainly (need c e)
def rich {α : Type} (x : Option α) : Calling α := x.elim ⟨.fail .panic⟩ pure
def demand (c : Prop) : Calling Unit := if c then pure () else ⟨.fail .panic⟩
def tried {α : Type} (x : Try α) : Calling α := ⟨x.run.elim (.fail .panic) .ok⟩
/-- The code returns what the script gives. -/
def Runs {α β : Type} (rel : α → β → Prop) (code : Result (Res α)) (script : Calling β) : Prop :=
  ∀ x, script.run = .ok x → code ⦃ r => Matches rel r x ⦄

/-! ## Words for values -/
def asK (y : K) : seed_engine.k.K := epsilon (elK · = y)
def asF (y : F) : seed_engine.fq.F := epsilon (IsF · y)
def asSix (y : Six) : seed_engine.large.Six := epsilon (IsSix · y)
def dataK (l : List K) : Data := .K (vec (l.map asK))
def dataF (l : List F) : Data := .F (vec (l.map asF))
def dataSix (l : List Six) : Data := .Large (vec (l.map asSix))
def wordsOf (l : List ℕ) : alloc.vec.Vec U64 := Batch.words l
def bytesOf (b : Bytes) : alloc.vec.Vec U8 := vec (b.map fun x => ⟨.ofNat 8 x.val⟩)
def sliceOf {α : Type} (v : alloc.vec.Vec α) : Slice α := alloc.vec.Vec.deref v
def digestOf (b : Bytes) : Digest := epsilon (bytes ·.val = b)
/-- a - b and -a modulo 2^64, place by place. -/
def lessWide (a b : List ℕ) : List ℕ := List.zipWith (fun x y => (x + 2 ^ 64 - y) % 2 ^ 64) a b
def negWide (a : List ℕ) : List ℕ := a.map fun x => (2 ^ 64 - x) % 2 ^ 64

/-! ## Rows on a sheet -/
/-- A call on a sheet: a row with products, plain rows, or rows on points that are held modulo 2^m, in the ring over 2^R. -/
inductive Entry
  | row (ring : Batch.Ring) (left right linear : Data)
  | plain (ring : Batch.Ring) (count : ℕ) (rows : Data)
  | lowered (m R count : ℕ) (rows : List ℕ)
def Entry.on (s : Sheet) : Entry → Calling Sheet
  | .row ring a b c => changed (Sheet.row s ring a b c)
  | .plain ring n x => changed (Sheet.plain s ring (word n) x)
  | .lowered m R n x => changed (Sheet.plain_in s (word m) (word R) (word n) (sliceOf (wordsOf x)))
/-- The sheet on prover j, at a holder with its keys or at a shadow, after these calls. -/
def sheetOn (t : Terms) (j : ℕ) (k : Option Keys) (l : List Entry) : Calling Sheet := do
  let s ← ask (Sheet.new t (word j) k)
  l.foldlM Entry.on s
/-- A holder's sheets on all provers. Each group of calls runs on one sheet after another. -/
def sheetsOn (k : Keys) (provers : List ℕ) (groups : List (List Entry)) : Calling (List Sheet) := do
  let all ← provers.mapM fun j => ask (Sheet.new k.terms (word j) (some k))
  groups.foldlM (fun all l => all.mapM fun s => l.foldlM Entry.on s) all

end Refine.FrazilRobust

import Aggregate.Built.Statement.OnRequest
import Refine.Aggregate.Statement.Game
import Refine.Aggregate.Statement.Lists
open Aggregate.Iop.KeyLists aggregate_verify.api.two_layer

/-! # The game with registration

One function stands for SHA-512 in all its uses: the outer hash, the matrices and the salts. The adversary calls it, and
ends with a key list, a salt and a query. The salt is hashed, or was drawn for this list by an honest registration. The
translated code registers the list, loads the systems for it, and runs the check under the identifier that registration
gave. The reduction draws nothing whole: it answers each call of the hash at its first use. -/

noncomputable section
namespace Refine.Aggregate
open Aeneas Aeneas.Std Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate Common
open _root_.Aggregate Aggregate.Form
open Aggregate.Iop.KeyLists (Addr SName Lst)

/-- A runner of jobs, which the portable form does not call. -/
def idle : register.fast.Runner Unit := { run := fun _ _ _ => .ok () }
/-- The first eight words of a value of the hash. -/
def valOf (id : header.Id) : Val := fun i => (wds id.val).getD i 0
/-- The end of an adversary's run. -/
structure Ending where
  (list : WeightedKeys) (salt : key_list.Salt) (query : Query)
/-- register, load_for and the check. -/
def whole (X : aggregate_verify.Ext) (y : Ending) : OptionT Result (List Shown) :=
  kept (register idle y.list y.salt ()) >>= fun r =>
    Std.bind (load_for r.val.header) fun s => run s (valOf r.val.header.id) y.query

variable (files : Usize → Slice U8 × Slice U8 × Slice U8) (F : Mod.Scheme.Fixed Nw) (b : Fips204.Bound) (U : ℕ)
abbrev Forger := (Fin U → Common.Bytes) →
  Prog ((Built.form F b Built.onRequest).Call U ⊕ Slice U8) (Two Call.Answer fun _ => Block) Ending
variable {F b U} [Fintype (Slice U8)] [Fintype Block]

/-- An honest registration draws the salt, or reads it from h. -/
def salted (h : Sha) : Lst ⊕ SName → Closed KeyLists.Salt
  | .inl _ => sample (unif KeyLists.Salt)
  | .inr z => pure fun i => onBytes h (saltFrame z.1) (i.castLE (by norm_num))
/-- The adversary wins if the code does not return, or accepts with results that bad names. -/
def wholeGame (A : Forger F b U)
    (bad : (Fin U → Common.Bytes) → View (Built.form F b Built.onRequest) U → Lst → List Shown → Prop) : ℝ := chance do
  let h ← sample (unif Sha)
  let keys ← Common.each U fun _ => (mldsa65 Fips204.real b).keygen
  let (y, v) ← ((A (pub keys)).via (withHash h)).serve (host (fun u => (keys u).2)
    (fun u m => inside ((mldsa65 Fips204.real b).sign (keys u).2 m)) (salted h)) ⟨[], [], []⟩
  pure (∀ r, whole ⟨h, files⟩ y = .ok r → ∃ shown ∈ r, bad (pub keys) v (keysOf y.list) shown ∧
    (y.salt matches .Drawn _ → (.inl (keysOf y.list), saltOf h (keysOf y.list) y.salt) ∈ v.lists))

/-- The address and the block of a stream, or the string under a salt, that the bytes x frame. -/
def streamAt (x : Slice U8) : Option (Addr × Fin 906) :=
  if h : ∃ z : Addr × Fin 906, slice (Refine.Digest.frame (List.ofFn z.1) z.2) = x then some h.choose else none
@[inherit_doc streamAt] def saltAt (x : Slice U8) : Option SName :=
  if h : ∃ z : SName, slice (saltFrame z.1) = x then some h.choose else none
/-- The first n bytes from f, and the others from d. -/
def laid (n : ℕ) (f : ℕ → ℕ) (d : Block) : Block :=
  .from (List.ofFn fun k : Fin 64 => if k.val < n then ⟨.ofNat _ (f k)⟩ else d.val[k.val]!) List.length_ofFn
variable (F b U) in
/-- Programs that call the honest parties, the table of streams and G. -/
abbrev Calling := Prog (((Built.form F b Built.onRequest).Call U ⊕ Addr) ⊕ In)
  (Two (Two Call.Answer fun _ => Digest.Stream) fun _ => Val)
/-- The block d under one call of G, one read of a stream or one salt, as the bytes x say. -/
def fresh (x : Slice U8) (d : Block) : Calling F b U Block :=
  match source x, streamAt x, saltAt x with
  | some z, _, _ => .ask (.inr z.1) fun g => pure (block z g d)
  | _, some z, _ => .ask (.inl (.inr z.1)) fun s : Digest.Stream => pure (laid (57936 - 64 * z.2)
      (fun k => (s (.ofNat _ ((64 * z.2 + k) / 6))).val / 256 ^ ((64 * z.2 + k) % 6)) d)
  | _, _, some z => .ask (.inl (.inl (.register (.inr z)))) fun σ : KeyLists.Salt => pure (laid 56 (fun k => σ (.ofNat _ k)) d)
  | _, _, _ => pure d
/-- The answer at x: the one given before, or a fresh one. -/
def answer (x : Slice U8) (seen : Slice U8 → Option Block) : Calling F b U (Block × (Slice U8 → Option Block)) :=
  (seen x).elim (do let y ← fresh x (← sample (unif Block)); pure (y, Function.update seen x (some y))) fun y => pure (y, seen)
/-- Calls to honest parties are passed on. -/
def relay : (c : (Built.form F b Built.onRequest).Call U ⊕ Slice U8) → (Slice U8 → Option Block) →
    Calling F b U (Two Call.Answer (fun _ => Block) c × (Slice U8 → Option Block))
  | .inl c, seen => (·, seen) <$> call (Sum.inl (Sum.inl c))
  | .inr x, seen => answer x seen
/-- The model's adversary. A list that is too long is refused by the code, so it submits none. -/
def reader (A : Forger F b U) : Lazy.Reader (Built.form F b Built.onRequest) U := fun pk _ => do
  let (y, seen) ← (A pk).serve relay fun _ => none
  let l := if (keysOf y.list).length ≤ 16128 then keysOf y.list else []
  let (d, _) ← answer (slice (saltFrame (l.flatMap (KeyLists.tr ·.1)))) seen
  pure (⟨l, saltOf (fun _ => d) l y.salt, (read y.query).com, (read y.query).call, (read y.query).bytes⟩, ())

end Refine.Aggregate

import Aggregate.Built.Statement
import Refine.Aggregate.Statement.Calls
open aggregate_verify aggregate_verify.api.two_layer

/-! # The unforgeability game, played on the translated calls

The adversary registers key lists and asks for signatures as in Aggregate.Statement. It ends with a registered list and
the arguments of a whole check, which the translated code then runs under the identifier of that list. It wins if the
code returns a pair that was never signed under an honest key, or if the code does not return. -/

namespace Refine.Aggregate
open Aeneas Aeneas.Std aggregate_verify
open aggregate_verify.api.need (Need)

/-- What a caller hands to a check. -/
inductive Ask
  | one (m : Said) (need : Need)
  | each (lists : Slice (List (U32 × Said)))
structure Query where
  (com object : Slice U8)
  ask : Ask
/-- The kind of a refusal is forgotten. -/
def kept {α ε : Type} (r : Result (core.result.Result α ε)) : OptionT Result α :=
  Std.bind r fun | .Ok x => .ok (some x) | .Err _ => .ok none
abbrev itself := api.message.Message.Insts.CoreConvertAsRefMessage
def items (A : Type) : core.iter.traits.iterator.Iterator (List A) A where
  next l := .ok (l.head?, l.tail)
def pairListFrom (l : List (U32 × Said)) : OptionT Result pair_list.PairList :=
  (l.mapM fun p => (p.1, ·) <$> kept p.2.make) >>= fun ms =>
    kept (pair_list.PairList.new itself (items _) ms)

end Refine.Aggregate

noncomputable section
namespace Refine.Aggregate
open Aeneas Aeneas.Std Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate Common
open _root_.Aggregate Aggregate.Form
open Aggregate.Iop.KeyLists (Lst Salt Addr addr)

/-! ## One whole check -/

/-- open under the identifier, the constructors of messages and pair lists, and verify or verify_each. -/
def run [aggregate_verify.Ext] (s : systems.Systems) (id : Val) (q : Query) : OptionT Result (List Shown) :=
  kept («open» q.com (arr 8#usize id)) >>= fun c => match q.ask with
    | .one m need => kept m.make >>= fun m => (fun y => [shownOf y]) <$> kept (api.two_layer.verify s c m q.object need)
    | .each lists => List.mapM_with_length pairListFrom lists.val >>= fun ss =>
      (·.val.map shownOf) <$> kept (verify_each s c (.from ss.1 (ss.2.trans_le lists.property)) q.object)
/-- The query as an input of the model. -/
def read (q : Query) : Given Nw :=
  ⟨headerOf q.com, match q.ask with
    | .one m _ => .one m.text
    | .each lists => .each (lists.val.map (·.map fun p => (p.1.val, p.2.text))), bytes q.object.val⟩
/-- The tests that the model leaves out: whole words, a loaded system, and the need. -/
def Allowed (ready : Cls → Prop) (q : Query) : Prop :=
  8 ∣ q.com.length ∧ ready ((read q).bytes.headD 0) ∧
    ∀ m need, q.ask = .one m need → ∀ y ∈ results (read q), Met need y.weight y.total
/-- On all bytes, under the identifier of any commitment com, the check returns what the model gives. -/
def Refined : Prop := ∀ [X : aggregate_verify.Ext] F ready G s, Fit F ready s → Frames X.sha512 G → ∀ com q,
  run s (G (none, .keys com)) q = Result.ok (if Allowed ready q ∧ Accepts F G ⟨com, (read q).com, (read q).call, (read q).bytes⟩
    then some (results (read q)) else none)

/-! ## SHA-512 from G -/

/-- The value that h gives at an input. -/
def framed (h : Sha) (c : In) : Val := fun w => wordAt (h (slice (frame c (w.val / 8)))) (w.val % 8)
/-- The input and the block that the bytes x frame, if any. The fields of a frame have fixed places, so a program reads them
off. -/
def source (x : Slice U8) : Option (In × ℕ) :=
  if h : ∃ z : In × ℕ, 8 * z.2 < width z.1 ∧ slice (frame z.1 z.2) = x then some h.choose else none
/-- Block z.2 of the value v, with the bytes of d past the width. -/
def block (z : In × ℕ) (v : Val) (d : Block) : Block :=
  .from (List.ofFn fun k : Fin 64 => if h : 8 * z.2 + k / 8 < min (width z.1) 110
    then ⟨.ofNat _ ((v ⟨8 * z.2 + k / 8, by omega⟩).val / 256 ^ (k.val % 8))⟩ else d.val[k.val]!) List.length_ofFn
/-- The function that answers from G on frames, and from r elsewhere. -/
def patch (G : In → Val) (r : Sha) : Sha := fun x => (source x).elim (r x) fun z => block z (G z.1) (r x)
/-- Frames are one to one, no frame begins another, and both framed and patch meet Frames. -/
def Apart : Prop :=
  (∀ z z' : In × ℕ, 8 * z.2 < width z.1 → 8 * z'.2 < width z'.1 →
    (slice (frame z.1 z.2) = slice (frame z'.1 z'.2) ∨ frame z.1 z.2 <+: frame z'.1 z'.2) → z = z') ∧
    (∀ h, Frames h (framed h)) ∧ ∀ G r, Frames (patch G r) G

/-! ## The game -/

/-- The end of an adversary's run: a key list with its salt, the systems to load, and a query. -/
structure Play where
  (list : Lst) (salt : KeyLists.Salt) (wanted : Slice U8) (query : Query)
def Play.sub (y : Play) : Built.Sub := ⟨y.list, y.salt, (read y.query).com, (read y.query).call, (read y.query).bytes⟩

variable (files : Usize → Slice U8 × Slice U8 × Slice U8) (F : Fixed Nw) (b : Fips204.Bound) (S : Built.Salting) (U : ℕ)
/-- An adversary that calls the honest parties and a hash from C to V. -/
abbrev Attacker (C V : Type) := (Fin U → Common.Bytes) → (Addr → Digest.Stream) → S.Value →
  Prog ((Built.form F b S).Call U ⊕ C) (Two Call.Answer fun _ => V) Play
variable {F b S U}

/-- Calls of the hash are answered by H, and all other calls are passed on. -/
def withHash {Q C V : Type} {A : Q → Type} (H : C → V) : (c : Q ⊕ C) → Prog Q A (Two A (fun _ => V) c)
  | .inl x => call x
  | .inr c => pure (H c)
/-- The code, with h for SHA-512, loads the systems and runs the check under the identifier of the list. -/
def verdict (h : Sha) (T : Addr → Digest.Stream) (y : Play) : Result (Option (List Shown)) :=
  letI : aggregate_verify.Ext := ⟨h, files⟩
  Std.bind (load y.wanted) fun s => run s (framed h (none, .keys (y.sub.claim F T).com)) y.query
/-- The game draws a function H from C to V, the adversary calls H, and the code runs on sha H. The adversary wins if the
code does not return, or accepts under a registered list with results that bad names. -/
def game {C V : Type} [Fintype C] [Fintype V] [Nonempty V] (sha : (C → V) → Sha) (A : Attacker F b S U C V)
    (bad : (Fin U → Common.Bytes) → View (Built.form F b S) U → Lst → List Shown → Prop) : ℝ := chance do
  let H ← sample (unif (C → V))
  let keys ← each U fun _ => (mldsa65 Fips204.real b).keygen
  let T ← sample (unif (moduleDigest Addr).Table)
  let s₀ ← sample (unif (Built.form F b S).Salt)
  let (y, v) ← ((A (pub keys) T s₀).via (withHash H)).serve (host (fun u => (keys u).2)
    (fun u m => inside ((mldsa65 Fips204.real b).sign (keys u).2 m)) fun _ => sample (unif (Built.form F b S).Salt)) ⟨[], [], []⟩
  pure (∀ r, verdict files (F := F) (sha H) T y = .ok r → ∃ shown ∈ r, (Built.form F b S).admitted T v.lists y.sub ∧
    S.fits s₀ (Built.keys y.list) y.salt ∧ bad (pub keys) v y.list shown)
/-- A returned pair was never signed under its honest key. -/
def forged (pk : Fin U → Common.Bytes) (v : View (Built.form F b S) U) (l : Lst) (shown : List Shown) : Prop :=
  ∃ u, ∃ p ∈ shown.flatMap Shown.pairs, Built.key l p.1 = pk u ∧ u ∉ v.corrupt ∧ (u, p.2) ∉ v.signed
/-- A result names an index past the list, or its weight or total is not that of the list l. A hashed salt does not read the
weights, so they are those that the verifier registered. -/
def misweighed (_ : Fin U → Common.Bytes) (_ : View (Built.form F b S) U) (l : Lst) (shown : List Shown) : Prop :=
  ∃ r ∈ shown, ¬ ((∀ p ∈ r.pairs, p.1 < l.length) ∧ r.total = (l.map Prod.snd).sum ∧
    r.weight = ∑ j ∈ (r.pairs.map Prod.fst).toFinset, (l.getD j ([], 0)).2)

/-- The model's adversary, for one that calls G. It hands on the submission. -/
def plain (A : Attacker F b S U In Val) : (Built.form F b S).Adversary U := fun pk T s =>
  (fun y => (y.sub, ())) <$> A pk T s

end Refine.Aggregate

import Graupel.Adaptive.Keys.Statement.Game
import Graupel.Adaptive.Whole.Statement.Imitate
import Graupel.Statement.IdealKeygen.Layers
/-! # Graupel under adaptive corruption, after influenced keys: the layers down to one ideal signer

Each layer is a layer of Adaptive/Whole that also takes the choice and the change. Before the change it answers oracle
calls and corruptions alone. It passes the choice below and stores the halves c0 of the reply. At the change it moves its
own copies of the table, the handle and the shares, and it passes the change below. Two layers do more after the change.
The layer imitate reads the pads and gate values of a pair with a picked key from its own table of the PRF. The layer
toSign adds to each centre the amount that the named vectors add to the phase. -/
noncomputable section
namespace Graupel.Adaptive.After
export Graupel.Falls (Holding Lower Steps thin wide)
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Layer Nothing)
open Graupel.Tamper (any)

/-! ## Layers in three stages -/
section
variable {I I' Q Q' α α' C D D' Z σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- The replies R, an empty reply to a change in D, and the halves c0 as the reply to a choice in C. -/
abbrev Staged (R : Q → Type) (D C : Type) : (Q ⊕ D) ⊕ C → Type := Drawn (Named R D) C Bodies
/-- A layer with the private oracles ν. Until the change it keeps a state in τ and answers by early. The first choice is
answered by choose. At the first change after it, move says whether the change passes and gives a state in σ, on which
host and last run. The output is lost if no change passed. -/
def staged (host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)) (last : α → σ → Prog (Q' ⊕ Z) (Two R' V) α') (lost : α')
    (first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)) (early : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ))
    (choose : C → τ → Prog (Q' ⊕ Z) (Two R' V) (Bodies × τ)) (move : D → τ → Prog (Q' ⊕ Z) (Two R' V) (Bool × σ)) :
    Layer I (Staged R D C) α I' R' α' where
  σ := Bool × τ ⊕ Bool × σ
  Z := Z
  V := V
  ν := ν
  first i := (fun y => (y.1, .inl (false, y.2))) <$> first i
  host
    | .inl (.inl x), .inl s => (fun r => (r.1, .inl (s.1, r.2))) <$> early x s.2
    | .inl (.inl x), .inr s => (fun r => (r.1, .inr (s.1, r.2))) <$> host x s.2
    | .inl (.inr d), .inl (true, t) => (fun r => ((), .inr r)) <$> move d t
    | .inl (.inr _), s => pure ((), s)
    | .inr c, .inl (false, t) => (fun r => (some r.1, .inl (true, r.2))) <$> choose c t
    | .inr _, s => pure (none, s)
  last a
    | .inr (true, s) => last a s
    | _ => pure lost
/-- The same call, to a game that also takes a change and a choice. -/
def widen : (y : Q' ⊕ Z) → Prog (((Q' ⊕ D') ⊕ C) ⊕ Z) (Two (Staged R' D' C) V) (Two R' V y)
  | .inl x => call (Sum.inl (Sum.inl (Sum.inl x)))
  | .inr z => call (Sum.inr z)
/-- Such a layer above a game in three stages. It sends the choice below and stores the reply by store. It sends the
change below in the form that down gives, and move gives its new state. -/
def through (host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)) (last : α → α') (lost : α')
    (first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)) (early : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ))
    (store : Bodies → τ → τ) (down : D → D') (move : D → τ → σ) : Layer I (Staged R D C) α I' (Staged R' D' C) α' :=
  staged ν (fun x s => (host x s).via widen) (fun a _ => pure (last a)) lost (fun i => (first i).via widen)
    (fun x t => (early x t).via widen)
    (fun c t => (fun (r : Option Bodies) => (r.getD 0, store (r.getD 0) t)) <$> call (Sum.inl (Sum.inr c)))
    fun d t => (fun _ => (true, move d t)) <$> call (Sum.inl (Sum.inl (Sum.inr (down d))))
end
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-! ## The reduction to the hash -/
/-- It plays the whole game, with the keys beside its state, and from the change on it lists what the parties hash. -/
def toCollision : Layer (Given E) (Reply S F T N) (Forgery types) Unit Nothing (Option (HashInput E × HashInput E)) :=
  let L := Falls.toCollision F T N
  staged Query.law L.host L.last none (fun _ => Hop.lower (opening F T N))
    (fun x s => Hop.lower ((fun r => (r.1, s.1, r.2)) <$> early F T N x s.2))
    (fun c s => (fun y => (y.1, withParts s.1 y, s.2)) <$> sample (S.draw c s.1))
    fun d s => pure (true, changed F T N d s.1 s.2, [])

/-! ## From the real game to single attempts -/
/-- The hash, with h as the handle of each sharing. -/
def named (h : Digest) : Primitives E := { F with hash := fun | .sharing .. => h | x => F.hash x }
/-- The answers of the layer front, where the handle is the one that the parties hold. -/
def fronting : (x : Move (scheme F T N)) → Holding F T N → Lower E (x.Reply × Holding F T N)
  | .step i run x, g => if Steps F T N g.log i run x then
      let s := g.state i
      (fun y => (some (y.1, notes y.1), ⟨g.log.add (.step i run x y.1 (notes y.1)), update g.state i y.2.1, y.2.2⟩)) <$>
        (input s.secrets x).elim (pure (.refused, s, g.notes)) fun x => sample (unif Seed) >>= fun string =>
          thin ⟨named F s.secrets.handle, T, N, g.log.pub⟩ s
            { g.notes with past := update g.notes.past i ((run, x, string) :: g.notes.past i) } run x string
    else pure (none, g)
  | x, g => Falls.fronting F T N x g
/-- The answers before the change, on the log alone. A corruption asks below for the share. -/
def waiting : (x : Move (scheme F T N)) → Log (scheme F T N) → Lower E (x.Reply × Log (scheme F T N))
  | .oracle z, w => (·, w) <$> wide (.ora z)
  | .step .., w => pure (none, w)
  | .corrupt i, w => if (model F T N).corruptible w i ∧ ¬ w.Corrupt i then
      (fun (v : Option RQ) => (some ((⟨⟨i, T, N, fill 0 w.pub, 0, v.getD 0, 0⟩, fun _ => .idle, fun _ => none⟩ : State E), []),
        w.add (.corrupt i))) <$> wide (.mark i)
    else pure (none, w)
  | .ideal _ x, _ => x.elim
/-- **From the real game to single attempts.** At the change the layer makes states with no secret on the changed table
and the handle. -/
def front : Layer (Given E) (Reply S F T N) (Forgery types) (Wide.Public engine)
    (Staged (Wide.Call.Reply (E := E)) Change S.Choice) Wide.Output :=
  through (V := Nothing) (fun e => e.elim) (fronting F T N) (fun f => if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) none
    (fun i => (fun y => (y.1, y.2.log)) <$> (Falls.front F T N).first i) (waiting F T N) (fun b w => { w with pub := fill b w.pub }) id
    fun d w => let t := d.table w.pub
      ⟨{ w with pub := t }, fun i => ⟨⟨i, T, N, t, handle F T N d t, 0, 0⟩, fun _ => .idle, fun _ => none⟩,
        ⟨fun _ _ => none, fun _ => [], [], []⟩⟩

/-! ## From single attempts to sums -/
section
open Wide
instance (z : Query) : Nonempty z.Ans := ⟨(Query.law z).support_nonempty.some⟩
instance (x : Wide.Call E) : Nonempty x.Reply := by cases x <;> infer_instance
/-- The rules before the change. Oracle calls are answered, and a corruption gives the share and ends at once. -/
def beforeChange {Z σ : Type} {R : Z → Type} (P : Setting E) (c : Wide.Code R E σ) :
    (x : Wide.Call E) → Memory E × σ → Prog Z R (x.Reply × Memory E × σ)
  | .ora z, s => c.serve P (.ora z) s
  | .mark i, s => (fun r => (r.1, { r.2.1 with falling := none }, r.2.2)) <$> c.serve P (.mark i) s
  | x, s => pure (any x, s)
/-- A key for some pairs. -/
abbrev Picked := Party × Party → Option Key
/-- The picked keys of the pairs with one party in C and one outside. No honest party reads a key of two parties of C. -/
def picked (d : Change) (C : Finset Party) : Picked := fun p => if p.1 ∈ C ↔ p.2 ∈ C then none else some (d.keys p)
/-- The quadruple with v in the part that k reads. -/
def whole : (k : Masked) → k.Pad → Pads
  | .w, v => (v, 0) | .value, v => (0, v, 0) | .lock, v => (0, 0, v, 0) | .response, v => (0, 0, 0, v)
variable (K : Picked)
/-- A pad of a pair with a picked key is read from the table of the PRF at this key. -/
def route : (y : Sums.Call ⊕ Wide.Cell) → Wide.Below (Two Sums.Call.Reply Wide.Cell.Ans y)
  | .inr (.pad ((k, x), i, j)) => (K (i, j)).elim (cell (.pad ((k, x), i, j))) fun key => whole k <$> cell (.prf key (.pad i j k x))
  | y => call y
/-- A gate value of such a pair is read from this table before its first use. -/
def load (s : Store E) (e : Gate.Edge) : Wide.Below (Store E) := match K e.1, s.gate.value e with
  | some key, none => (fun (v : Key) => { s with gate := { s.gate with value := update s.gate.value e (some v) } }) <$>
      cell (.prf key (.gate e.1.1 e.1.2 e.2.1 e.2.2))
  | _, _ => pure s
/-- The code of imitate, which loads the gate values that a call reads. -/
def picking (P : Setting E) : Wide.Code (Two Sums.Call.Reply Wide.Cell.Ans) E (Store E) := { imitating P with
  value e s := load K s e >>= (imitating P).value e
  emit j string W s := (W.t.signers.sort.flatMap fun i => [Gate.edgeOf (W.view P) j i, Gate.edgeOf (W.view P) i j]).foldlM (load K) s >>=
    (imitating P).emit j string W }
end
/-- **From single attempts to sums.** At the change the layer notes the handle and the picked keys, counts these keys as
shown, and adds the named vectors to the shares that it has seen. -/
def imitate : Layer (Wide.Public engine) (Staged (Wide.Call.Reply (E := E)) Change S.Choice) Wide.Output (Wide.Public engine)
    (Staged Sums.Call.Reply Change S.Choice) Wide.Output :=
  through (σ := (Wide.Setting E × Picked) × Wide.Memory E × Wide.Store E) (τ := Table × Wide.Memory E × Wide.Store E) Wide.Cell.law
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> ((picking s.1.2 s.1.1).serve s.1.1 x s.2).via (route s.1.2)) id none
    (Wide.imitate F T N).first
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> beforeChange ⟨F, T, N, s.1⟩ (Wide.imitating ⟨F, T, N, s.1⟩) x s.2)
    (fun b s => (fill b s.1, s.2)) id fun d s => let t := d.table s.1; let K := picked d s.2.1.book.marked
      ((⟨named F (handle F T N d t), T, N, t⟩, K), { s.2.1 with keys := K }, { s.2.2 with share := s.2.2.share + d.shares })

/-! ## From sums to one ideal signer -/
section
open Sums
variable {k : Kind} (v : Party → RQ)
/-- The values that the signers scale, when v j is added to the share of j. -/
def shift (y : Family k) : Family k := { y with part := fun j u => y.part j (u + v j) }
/-- What these vectors add to each sum, scaled to the modulus. -/
def gain (y : Family k) (i : Fin k.n) : ℝ := k.m * ((∑ j ∈ y.S, (y.part j (v j) i - y.part j 0 i)).val / Q)
/-- What is known of each centre, with this amount. -/
def known (s : Held) (y : Family k) (H : Finset Party) : PMF ((Party → Fin k.n → ℤ) × (Fin k.n → ℝ)) :=
  (s.known (shift v y) H).map fun e => (e.1, e.2 + gain v y)
set_option exponentiation.threshold 500 in
variable (E) in
/-- The code of toSign for the shares f j + v j. It keeps the parts f j of the corrupted parties. It repeats the code of
Adaptive/Whole with known and shift put in. -/
def calling (t : Table) : Sums.Code (Two (Signer.Reply caps engine) Place.Ans) (Option (Fin P4) × Vec 5 Fq) Held := { Sums.calling E t with
  shown x wide narrow _ H s := do
    let (e, o) ← sample (known v s wide H); let (e', o') ← sample (known v s narrow H)
    let (y, s) ← sample (s.draw (shift v wide) H e 0); let (y', s) ← sample (s.draw (shift v narrow) H e' 0)
    let own := Common.image t.A (y, y')
    let r ← below (.moment ⟨x.τ, x.no, Attempt.position x.τ.2, some x.m, (7884, 1314), ⟨le_rfl, le_rfl⟩,
      (-o, -o'), x.uo + own, x.sh, ⟨0, by decide⟩⟩)
    pure ((r.getD (0, none)).1 + own, ((r.getD (0, none)).2, modq y), s)
  told h y _ H s := do
    let (e, o) ← sample (known v s y H); let (r, s) ← sample (s.draw (shift v y) H e o)
    pure ((2 ^ 8 * (h.y.1.getD 0).val : ℕ) + (r 0 : ValueShare), s)
  sealed h y keys H s := do
    let (e, o) ← sample (known v s y H); let (r, s) ← sample (s.draw (shift v y) H e o)
    let z ← below (.round (.seal h.x.τ H))
    pure (z.getD 0 + raised h.y.2 + Up.fine r,
      { s with string := fun z => if z.j ∈ H ∧ z = h.string keys z.j then some h.x.τ else s.string z })
  locked h y _ l' _ _ H s := do
    let (e, o) ← sample (known v s y H)
    let Y ← below (.round (.lock h.x.τ l' h.x.S H)); let V ← sample (each _ fun _ : LockPlace => lockError (2 ^ caps.bits))
    let (r, s) ← sample (s.draw (shift v y) H e fun π =>
      if π.val < lockPlaces #h.x.S then Centre.centre _ (Y.getD 0 π) (o π) else o π + V π)
    pure (fun π => if π.val < lockPlaces #h.x.S then (r π : ZMod (2 ^ 11)) else 0, s)
  fall i s := (fun r => (r.1 + v i, r.2)) <$> (Sums.calling E t).fall i s }
instance (x : Sums.Call) : Nonempty x.Reply := by cases x <;> infer_instance
/-- Marks the requests for sums that are answered before the change. -/
def isEarly : Sums.Call → Bool | .ora _ | .fall _ => true | _ => false
end
variable (E) in
/-- **From sums to one ideal signer.** At the change the layer keeps the named vectors, and it sends the moves of the
generator's seed and of Γ below. -/
def toSign : Layer (Wide.Public engine) (Staged Sums.Call.Reply Change S.Choice) Wide.Output (Wide.Public engine)
    (Staged (Signer.Reply caps engine) (GeneratorSeed × Near) S.Choice) Wide.Output :=
  through (σ := (Table × (Party → RQ)) × Sums.Tries (Option (Fin P4) × Vec 5 Fq) × Sums.Held)
    (τ := Table × Sums.Tries (Option (Fin P4) × Vec 5 Fq) × Sums.Held) Sums.Place.law
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> (calling E s.1.2 s.1.1).serve E s.1.1 T x s.2) id none (Sums.toSign E T).first
    (fun x s => if isEarly x then (Sums.toSign E T).host x s else pure (any x, s)) (fun b s => (fill b s.1, s.2))
    (·.shift) fun d s => ((d.table s.1, d.shares), s.2)
end Graupel.Adaptive.After

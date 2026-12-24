import RobustTables.Witness.Batches.Run.Steps

/-! # An honest run of a batch on messages: the coordinator and the hosts -/
noncomputable section
namespace RobustTables.Batch.Witness.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra)
open RobustTools.Witness.Batch (Fn Sure host begin)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} (X : Rules F ∅ C') {α β : Type}

variable (Y E) in
/-- What the coordinator fixes: the request, its ways to write requests and replies with notes and to read packed values, and all that an adversary names. -/
structure Choice where
  o : Request F
  ask : Request F → Bytes
  write : (F.setting ∅ C').Msg → (p.Party → F.Dg) → F.Str
  back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V
  (named : Option Public → Named F.R) (known : (F.setting ∅ C').Table) (marks : E.Marks) (beside : Beside Y)
variable (c : Choice Y E)
/-- The program of the batch. -/
abbrev Choice.prog : (F.setting ∅ C').Program := c.o.program (X.layout c.o)
/-- The request fits under all salts, strings read as they were written, and packed values read back. -/
structure Choice.Fits : Prop where
  asks : ∀ ν, X.request (c.ask { c.o with salt := ν }) = some { c.o with salt := ν }
  layout : ∀ ν, X.layout { c.o with salt := ν } = X.layout c.o
  reads : ∀ r m h, X.read (c.prog X) r (c.write m h) = some m ∧ E.notes (c.write m h) = h
  back : ∀ x b, (c.prog X).bundle x = some b → ∀ τ : F.Values, c.back x b ((c.prog X).joined b (fun y => (F.kind _).up (τ y)) ((c.prog X).maskSlot x)) = τ x
/-- The plan of the engine for this batch, on the known streams `k`. -/
def Choice.plan (k : (F.setting ∅ C').Table) (lead : p.Party) : (F.setting ∅ C').Plan where
  prog := c.prog X
  known := k
  lasting _ _ := none
  priv _ := ()
  salt := c.o.salt
  name ν := .inr (c.ask { c.o with salt := ν })
  source _ x := x.elim
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ _ := 0
  write _ m := c.write m c.o.salt
  lead := lead
  back := c.back
/-- The reply to a round: sums of messages, and packed values read back. -/
def Choice.gather (o : p.Party → (F.setting ∅ C').Msg) : (F.setting ∅ C').Msg
  | .prog x => (((c.prog X).bundle x).map fun b => c.back x b ((F.carrier b).slots.decode c.o.crew (fun j => o j (.bundle b)) ((c.prog X).maskSlot x))).getD
      (∑ j, o j (.prog x))
  | y => ∑ j, o j y

/-! ## The coordinator -/
def asks (x : Turn Y E) : Player Y E x.Reply := call (R := Two (fun _ => Out) (Turn.Reply (Y := Y) (E := E))) (.inr x)
/-- A reply in the first run of a party. -/
def post (j : p.Party) (z : Post E) : Player Y E E.Answer := Prod.fst <$> asks (.post j 1 z)
/-- One action for each member of `S` in turn, and the values `z` for all others. -/
def all (S : Finset p.Party) (z : p.Party → β) (f : p.Party → Player Y E β) : Player Y E (p.Party → β) := S.toList.foldlM (fun t j => update t j <$> f j) z
/-- The digest, the reveal, the message and the string in an answer. -/
def digest : E.Answer → Option F.Dg | .salt a | .started _ a | .commit a | .round _ a => a | _ => none
def shown : E.Answer → E.tallies.Entry × E.Salt | .reveal a => a | _ => (0, Classical.arbitrary _)
def sent : E.Answer → (F.setting ∅ C').Msg | .round m _ => m | _ => 0
def string : E.Answer → E.Seed | .locked (some a) => a | _ => Classical.arbitrary _
/-- A tally on the commits in `o`. -/
def tally (κ : E.commits.Key) (o : p.Party → E.Answer) : Player Y E (p.Party → E.Answer) := do
  let ρ : F.Dg ← asks (.hash (.inr (.inl (.root κ fun j => if j ∈ c.o.crew then digest (o j) else none))))
  let l ← all c.o.crew (fun _ => .refused) fun j => post j (.root ρ)
  all c.o.crew (fun _ => .refused) fun j => post j (.list fun i => shown (l i))
/-- `n` rounds from round `r` on, after the digest `d` and the answers `o`. -/
def rounds (notes : p.Party → F.Dg) : ℕ → ℕ → F.Dg → (p.Party → E.Answer) → Player Y E (F.Dg × (p.Party → E.Answer))
  | 0, _, d, o => pure (d, o)
  | n + 1, r, d, o => do
    let e := c.write ((c.prog X).keep r (c.gather X fun j => sent (o j))) notes
    let a : F.Dg × _ ← asks (.hash (.inl (.chain r d e)))
    rounds notes n (r + 1) a.1 (← all c.o.crew (fun _ => .refused) fun j => post j (.reply e))
/-- The key, the known streams, salts, the request, Join, all rounds, the last tally with the locks, and the strings. At the end each preparer is asked to take its result. -/
def coordinator : Player Y E (p.Party → Prop) := do
  let _ ← asks (.key c.named)
  asks (.fix c.known c.marks c.beside)
  let ν ← all c.o.crew c.o.salt fun j => (fun a => (digest a).getD (c.o.salt j)) <$> asks (.draw j)
  let s := c.ask { c.o with salt := ν }
  let rid : F.Dg ← asks (.hash (.inl (.name (.inr s))))
  let o ← tally c (rid, none) (← all c.o.crew (fun _ => .refused) fun j => asks (.start j s))
  let (d, o) ← rounds X c (fun j => (digest (o j)).getD rid) (c.prog X).last 1 rid o
  let l ← tally c (rid, some d) o
  let _ ← all c.o.crew (fun _ => .refused) fun j => post j (.ready fun i => string (l i))
  all c.o.crew (fun _ => False) fun j => asks (.collect j 1)

/-! ## Hosts -/
section Hosts
variable {Q : Type} {A : Q → Type} (N : ℕ) (late : Bool) (W : Ports E Q A) (key : Key) (υ : F.Dg → Finset p.Party → F.Rounds)
/-- The holders of `play`. -/
def turns : (x : Bytes ⊕ Turn Y E) → Home Y → Code Y Q A (Two (fun _ => Out) Turn.Reply x × Home Y)
  | .inl z, s => (·, s) <$> hashed z
  | .inr x, s => turn X N late W key υ x s
/-- The run of a player under a key, beside the oracles of the holders. -/
def played (ν : Shares → PMF Pair) (P : Player Y E α) : Prog Q A (α × Home Y) := aside (Inner.law ν) (P.serve (turns X N late W key υ) {})
/-- A host for the batches. -/
abbrev Host (E : Extra (F.setting ∅ C')) (A : Q → Type) := (z : Q) → E.Mem × E.Held → RobustTools.Witness.Batch.Code E (A z × E.Mem × E.Held)
/-- Behind the ports stand the honest parties of the batches. -/
structure Behind (h : Host E A) : Prop where
  ask : ∀ z e, (W.ask z).serve h e = host X.profile z e
  peek : ∀ j n e, ∃ a, (W.peek j n).serve h e = pure (a, e)
end Hosts
/-- The ports and the host of `onMessages`. -/
def peekPorts : Ports E (E.Call ⊕ p.Party × ℕ) (Two (Extra.Call.Ans E) fun _ => Option (F.setting ∅ C').Result) :=
  ⟨fun z => lift (call z), fun j n => own (V := fun _ => Option (F.setting ∅ C').Result) (j, n)⟩
def peekHost {G : SeedEngine.Setting} [G.Chosen] {E : Extra G} (X : G.Profile) : (z : E.Call ⊕ G.H × ℕ) → E.Mem × E.Held →
    RobustTools.Witness.Batch.Code E (Two (Extra.Call.Ans E) (fun _ => Option G.Result) z × E.Mem × E.Held)
  | .inl z, s => host X z s
  | .inr (j, n), s => pure ((s.2.runs j n).map fun L => L.result (s.2.table L.req.prog) j, s)
/-- These are the hosts of the games. -/
theorem hosts_eq {G : SeedEngine.Setting} [G.Chosen] (E : Extra G) (X : G.Profile) :
    (∀ P : Prog _ _ α, withPeeks E X P = (unif _).bind fun t => (E.beside G.oracle).law (Prod.fst <$> P.serve (peekHost X) (begin t))) ∧
    ∀ P : Prog _ _ α, E.real X P = (unif _).bind fun t => (E.beside G.oracle).law (Prod.fst <$> P.serve (host X) (begin t)) :=
  ⟨fun P => by unfold withPeeks; congr, fun _ => rfl⟩
theorem behind_peeks : Behind X (peekPorts (E := E)) (peekHost X.profile) := ⟨fun _ _ => serve_call .., fun _ _ _ => ⟨_, serve_call ..⟩⟩
theorem behind_late : Behind X (⟨call, fun _ _ => pure none⟩ : Ports E _ _) (host X.profile) := ⟨fun _ _ => serve_call .., fun _ _ _ => ⟨none, rfl⟩⟩
/-- Each preparer has taken its result, is ready and holds all items of the request. -/
def Collected (r : (p.Party → Prop) × Home Y) : Prop := ∃ rid, ∀ j ∈ c.o.crew,
  r.1 j ∧ r.2.front.stage j (Y.lot rid c.o.crew) = .ready ∧ ∀ y, c.o.Makes Y rid y → y ∈ r.2.has j

end RobustTables.Batch.Witness.Run

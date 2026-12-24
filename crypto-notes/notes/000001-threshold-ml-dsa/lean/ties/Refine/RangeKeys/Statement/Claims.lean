import Refine.RangeKeys.Statement.Holds
/-!
# The claims on the code

One claim for each step of a party, of the coordinator and of the verifier. The parts that they call have one lemma each
in Refine.RangeKeys.Proof. In f x ⦃ r => P r ⦄ the call f x returns some r for which P r holds, so it does not panic,
overflow or read out of range. Incoming bytes are any strings. Each claim gives the whole result: the reply, the next
state with its invariant, or the kind of refusal.
-/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Result Common Rust range_keys Spec Classical
open Refine.Nilas (terms listOf ListWf)

/-- The Rust result r reads as s, and a value that it holds meets I. -/
def Gives {α β ε ε' : Type} (e : ε → ε') (f : α → β) (I : α → Prop) (r : core.result.Result α ε) (s : Except ε' β) : Prop :=
  match r with
  | .Ok a => s = .ok (f a) ∧ I a
  | .Err k => s = .error (e k)
/-- The same for a next state with a reply. -/
abbrev Moves {α β ε ε' : Type} (e : ε → ε') (f : α → β) (I : α → Prop) :=
  Gives e (fun y : α × alloc.vec.Vec U8 => (f y.1, bytes y.2.val)) fun y => I y.1
abbrev Replies {ε ε' : Type} (e : ε → ε') := Gives e (fun v : alloc.vec.Vec U8 => bytes v.val) fun _ => True
/-- A call of the coordinator in key generation gives its result, or it stops and gives its state x back. -/
def Keeps {σ α β : Type} (x : σ) (f : α → β) (I : α → Prop) (r : core.result.Result α (coordinator.Stopped σ))
    (s : Except Stop β) : Prop := Gives stopOf f I r s ∧ ∀ e, r = .Err e → e.state = x
abbrev Goes {σ α β : Type} (x : σ) (f : α → β) (I : α → Prop) :=
  Keeps x (fun y : α × alloc.vec.Vec U8 => (f y.1, bytes y.2.val)) fun y => I y.1
/-- Words have 64 bits, the outside calls answer as O, and the Rust group holds g. -/
structure Under (X : Ext) (O : Oracles) (grp : shape.Group) (g : Group) : Prop where
  (wide : Wide) (runs : Runs X O) (group : GroupIs grp g)
/-- A state of a party or of the coordinator that holds the name of g keeps its invariant for g. On a group of another name
each step refuses. Two groups under one name, as from a collision of the hash of the list, have no claim, nor has an attempt to sign that is too wide for g. -/
def Own (g : Group) (group : Std.Array U8 96#usize) (I : Prop) : Prop := bytes group.val = g.mark → I
abbrev A32 := Std.Array U8 32#usize
abbrev A64 := Std.Array U8 64#usize
abbrev Strings := Slice (alloc.vec.Vec U8)
variable (O : Oracles)

/-- The group from the deployment's domain and the list, what it shows, and the default shapes. -/
def Groups : Prop :=
  (∀ [X : Ext] (domain : A32) (list : Slice U8), Wide → Runs X O → shape.Group.new domain list ⦃ r =>
    let x := bytes list.val; let L := (listOf x).1; let ρ := fix 32 (short O "range-keys/rho" (bytes domain.val))
    if ¬ ListWf x then r = .Err .Malformed
    else if L.n < 4 ∨ L.t ≠ (L.n - 1) / 3 + 1 ∨ ¬ L.keys.Nodup then r = .Err .List
    else ∃ grp, r = .Ok grp ∧ nilas.params.row grp.list.t = ok grp.row ∧ Refine.Nilas.RowFor grp.row L.t ∧
      GroupIs grp ⟨(listOf x).2, L, dig O "range-keys/list" x, grp.row, ρ, O.mat ρ⟩ ⦄) ∧
  (∀ grp g, GroupIs grp g → shape.Group.impl.list grp = ok grp.list ∧ shape.Group.impl.row grp = ok g.row ∧
    shape.Group.rho grp ⦃ r => fixed 32 r.val = g.a.1 ⦄ ∧ shape.Group.impl.n grp ⦃ r => r.val = g.n ⦄ ∧
    shape.Group.impl.f grp ⦃ r => r.val = g.f ⦄ ∧ shape.Group.«name» grp ⦃ r => bytes r.val = g.mark ⦄ ∧
    shape.Group.rule grp ⦃ r => bytes r.val = g.rule ⦄) ∧
  (∀ n, shape.Shape.new n ⦃ r => shapeOf r = ⟨n.val, 48, 15⟩ ⦄) ∧
  ∀ grp, shape.Shape.standard grp ⦃ r => shapeOf r = ⟨min (grp.row.budget.val / 64) 1024, 48, 15⟩ ⦄

variable (g : Group)
/-- Rounds 1 to 4 of key generation. -/
def Dealings : Prop := ∀ [X : Ext] (grp : shape.Group), Under X O grp g → ∀ (seed : A64) (lasting rnd : A32) (req : Slice U8),
  (∀ me, keygen.hello grp me seed lasting ⦃ r =>
    Moves id greetedOf (GreetedGood g) r (hello O g me.val (bytes seed.val) (bytes lasting.val)) ⦄) ∧
  (∀ x id' sh τ, Own g x.group (GreetedGood g x) → keygen.Greeted.join x grp id' sh τ req seed lasting rnd ⦃ r =>
    Moves id joinedOf (JoinedGood g) r ((greetedOf x).join O g (identityOf id') (shapeOf sh) (terms τ) (bytes req.val)
      (bytes seed.val) (bytes lasting.val) (bytes rnd.val)) ⦄) ∧
  (∀ x, Own g x.group (JoinedGood g x) → keygen.Joined.deal x grp req seed lasting rnd ⦃ r => Moves id dealtOf (DealtGood g) r
    ((joinedOf x).deal O g (bytes req.val) (bytes seed.val) (bytes lasting.val) (bytes rnd.val)) ⦄) ∧
  ∀ x, Own g x.session.group (DealtGood g x) → keygen.Dealt.check x grp req ⦃ r =>
    Moves id checkedOf (CheckedGood g) r ((dealtOf x).check O g (bytes req.val)) ⦄
/-- Rounds 5 to 9. -/
def Decisions : Prop := ∀ [X : Ext] (grp : shape.Group), Under X O grp g → ∀ req : Slice U8,
  (∀ x, Own g x.session.group (CheckedGood g x) → keygen.Checked.echo x grp req ⦃ r =>
    Moves id echoedOf (EchoedGood g) r ((checkedOf x).echo O g (bytes req.val)) ⦄) ∧
  (∀ x, Own g x.session.group (EchoedGood g x) → keygen.DealEchoed.spares x grp req ⦃ r =>
    Moves id echoedOf (EchoedGood g) r ((echoedOf x).spares O g (bytes req.val)) ⦄) ∧
  (∀ x : keygen.DealEchoed, Own g x.session.group (EchoedGood g x) → keygen.Spared.echo x grp req ⦃ r =>
    Moves id plannedOf (PlannedGood g) r ((echoedOf x).echo O g (bytes req.val)) ⦄) ∧
  (∀ x, Own g x.earlier.session.group (PlannedGood g x) → keygen.PlanEchoed.open x grp req ⦃ r =>
    Moves id openedOf (OpenedGood g) r ((plannedOf x).open O g (bytes req.val)) ⦄) ∧
  ∀ x id' (rnd : A32), Own g x.session.group (OpenedGood g x) → keygen.KeyOpened.vouch x grp id' req rnd ⦃ r =>
    Moves id signerOf (SignerGood g) r ((openedOf x).vouch O g (identityOf id') (bytes req.val) (bytes rnd.val)) ⦄
/-- The reply and the signer after a step are those of p. -/
def Does (p : Step Bytes) (x : signer.Signer) (r : core.result.Result (alloc.vec.Vec U8) range_keys.Abort)
    (y : signer.Signer) : Prop :=
  Replies id r (p (signerOf x)).1 ∧ signerOf y = (p (signerOf x)).2 ∧ Own g y.session.group (SignerGood g y)
/-- The three rounds of signing, the wiping of a nonce, and what a signer shows. A message has under 2^61 bytes. -/
def Signing : Prop := ∀ [X : Ext] (grp : shape.Group), Under X O grp g → ∀ x, Own g x.session.group (SignerGood g x) →
  (∀ (req ctx M : Slice U8) u, M.val.length < 2 ^ 61 → signer.Signer.echo x grp req u ctx M ⦃ r y =>
    Does g (echo O g (bytes req.val) u.val (bytes ctx.val) (bytes M.val)) x r y ⦄) ∧
  (∀ req : Slice U8, signer.Signer.open x grp req ⦃ r y => Does g («open» O g (bytes req.val)) x r y ⦄) ∧
  (∀ req : Slice U8, signer.Signer.answer x grp req ⦃ r y => Does g (answer O g (bytes req.val)) x r y ⦄) ∧
  (∀ v, signer.Signer.forget x v ⦃ y => signerOf y = (signerOf x).forget v.val ∧ Own g y.session.group (SignerGood g y) ⦄) ∧
  signer.Signer.public_key x ⦃ k => bytes k.val = (signerOf x).pk ⦄ ∧
  signer.Signer.terms x ⦃ τ => terms τ = (signerOf x).session.terms ⦄ ∧
  signer.Signer.impl.nonces x ⦃ n => n.val = (signerOf x).nonces.length ⦄ ∧
  signer.Signer.«name» x ⦃ a d => bytes a.val = (signerOf x).session.group ∧ bytes d.val = (signerOf x).plan ⦄
def CardedGood (k : card.Carded) : Prop := k.key.set = .MlDsa65 ∧ Refine.Mldsa.IsPublic k.key (bytes k.pk.val)
/-- The test of a card, and of a signature under it by FIPS 204's Verify with the crate's bounds on loops. A card has under 2^61 bytes. -/
def Cards : Prop :=
  (∀ [X : Ext] (grp : shape.Group), Under X O grp g → ∀ x : Slice U8, x.val.length < 2 ^ 61 → card.check grp x ⦃ r =>
    Gives id (fun k => (bytes k.pk.val, terms k.terms)) CardedGood r (checkCard O g (bytes x.val)) ⦄) ∧
  ∀ (k : card.Carded) (now : U64) (ctx M σ : Slice U8), CardedGood k → card.Carded.verify k now ctx M σ ⦃ b => b = true ↔
    (terms k.terms).notBefore ≤ now.val ∧ now.val ≤ (terms k.terms).notAfter ∧ Fips204.verify Fips204.ml65 Fips204.real
      Refine.Mldsa.used (bytes k.pk.val) (bytes M.val) (bytes σ.val) (bytes ctx.val) = some (some true) ⦄

/-- The coordinator in key generation, on any list of replies. The note of its terms has at most 2^32 bytes. -/
def Coordinates : Prop := ∀ [X : Ext] (grp : shape.Group), Under X O grp g → ∀ (rs : Strings) (seed : A64),
  coordinator.lives grp rs ⦃ r => bytes r.val = lives g (owned rs.val) ⦄ ∧
  coordinator.relay grp rs ⦃ r => owned r.val = relay g (owned rs.val) ⦄ ∧
  (∀ sh τ (ls : Slice U8), τ.note.val.length ≤ 2 ^ 32 → coordinator.Opened.new grp sh τ ls rs ⦃ r =>
    Gives faultOf (fun y => (coOpenedOf y.1, owned y.2.val)) (fun y => (coOpenedOf y.1).Ok g) r
      (Opened.new O g (shapeOf sh) (terms τ) (bytes ls.val) (owned rs.val)) ⦄) ∧
  (∀ x (vs : alloc.vec.Vec (alloc.vec.Vec U8)), Own g x.group ((coOpenedOf x).Ok g) → coordinator.Opened.check x grp vs ⦃ r =>
    Keeps (x, vs) (fun y => (checkingOf y.1, owned y.2.val)) (fun y => (checkingOf y.1).Ok g) r
      ((coOpenedOf x).gated g (enough g ((coOpenedOf x).check O g (owned vs.val)))) ⦄) ∧
  (∀ x (barred : Slice U8) (salt : A32), Own g x.opened.group ((checkingOf x).Ok g) → coordinator.Checking.count x grp rs barred salt ⦃ r =>
    Goes x countedOf (fun y => (countedOf y).Ok g) r
      ((coOpenedOf x.opened).gated g ((checkingOf x).count O g (owned rs.val) (nats barred.val) (bytes salt.val))) ⦄) ∧
  (∀ x, Own g x.opened.group ((countedOf x).Ok g) → coordinator.Counted.plan x grp rs seed ⦃ r => Goes x coPlannedOf
    (CoPlannedGood g) r ((coOpenedOf x.opened).gated g ((countedOf x).plan O g (owned rs.val) (bytes seed.val))) ⦄) ∧
  (∀ x, Own g x.counted.opened.group (CoPlannedGood g x) → coordinator.Planned.open x grp rs seed ⦃ r => Goes x keyOf
    (KeyGood g) r ((coOpenedOf x.counted.opened).gated g ((coPlannedOf x).open O g (owned rs.val) (bytes seed.val))) ⦄) ∧
  ∀ x, Own g x.counted.opened.group (KeyGood g x) → coordinator.Key.card x grp rs ⦃ r =>
    Replies faultOf r ((coOpenedOf x.counted.opened).gate g ((keyOf x).card O g (owned rs.val))) ⦄
/-- The coordinator when parcels go to their receivers directly. -/
def Fronts : Prop := ∀ [X : Ext] (grp : shape.Group), Under X O grp g →
  (∀ x (vs : alloc.vec.Vec (alloc.vec.Vec U8)), Own g x.group ((coOpenedOf x).Ok g) →
    coordinator.Opened.check_fronts x grp vs ⦃ r => Goes (x, vs) checkingOf (fun y => (checkingOf y).Ok g) r
      ((coOpenedOf x).gated g (enough g ((coOpenedOf x).checkFronts O g (owned vs.val)))) ⦄) ∧
  (∀ x (i l : Usize) (pc : Slice U8), Own g x.opened.group ((checkingOf x).Ok g) → coordinator.Checking.supply x grp i l pc ⦃ b y =>
    (b, checkingOf y) = (checkingOf x).supply O g i.val l.val (bytes pc.val) ∧ Own g y.opened.group ((checkingOf y).Ok g) ⦄) ∧
  ∀ x, (checkingOf x).Ok g → ∀ i : Usize,
    coordinator.Checking.leave_out x i ⦃ y => checkingOf y = (checkingOf x).leaveOut i.val ∧ (checkingOf y).Ok g ⦄ ∧
    ∀ l : Usize, coordinator.Checking.shows x i l ⦃ b =>
      b = true ↔ i.val ∈ g.parties ∧ l.val ∈ g.parties ∧ (checkingOf x).Shows i.val l.val ⦄
/-- The coordinator in signing, and what its key shows. -/
def Combines : Prop := ∀ [X : Ext] (grp : shape.Group), Under X O grp g → ∀ x, Own g x.counted.opened.group (KeyGood g x) →
  let o := coOpenedOf x.counted.opened
  (∀ v (ctx M : Slice U8), M.val.length < 2 ^ 61 → coordinator.Key.request x grp v ctx M ⦃ r =>
    Moves faultOf (attemptOf g.b) (AttemptGood g) r (o.gate g ((keyOf x).request O g v.val (bytes ctx.val) (bytes M.val))) ⦄) ∧
  (∀ t (rs : Strings) (seed : A64), AttemptGood g t →
    coordinator.Key.open x grp t rs seed ⦃ r u =>
      let s := (keyOf x).open O g (attemptOf g.b t) (owned rs.val) (bytes seed.val)
      Replies faultOf r (o.gate g s.1) ∧ attemptOf g.b u = (if o.group = g.mark then s.2 else attemptOf g.b t) ∧ AttemptGood g u ⦄ ∧
    coordinator.Key.combine x grp t rs seed ⦃ r => Gives faultOf outcomeOf (fun _ => True) r
      (o.gate g ((keyOf x).combine O g (attemptOf g.b t) (owned rs.val) (bytes seed.val))) ⦄) ∧
  coordinator.Key.public_key x ⦃ k => bytes k.val = (keyOf x).pk ⦄ ∧
  coordinator.Key.nonces x ⦃ n => n.val = (keyOf x).layout.nonces ⦄ ∧
  coordinator.Key.impl.plan x ⦃ d => bytes d.val = (keyOf x).plan ⦄

end Refine.RangeKeys

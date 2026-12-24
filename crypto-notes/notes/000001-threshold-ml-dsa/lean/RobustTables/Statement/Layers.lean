import RobustTables.Statement.Parties

/-! # Robust Frazil: three games between, and the reduction

The reduction is a chain of short programs, each of which runs the one above once.

* `ahead` makes up roots, leaves, (A1), (A2) and single keys. It plays the *middle* game, in which Commit is that of Frazil on messages, and an item that nobody
  has taken may be *revealed*, which bars it for good (Lemma 1 (c) of proofs/frazil-robust.md).
* `after` makes up tags, sketches, disputes, (Z1), (Z2) and accounts. It plays the *low* game: Frazil on messages, with tests on keys and a
  look at a response on a true showing (Lemma 2).
* `moving` names moves of the centres in place of the sampler, as in `MoulinTables/Statement/Sampled`.
* `lower` is the translator of Frazil on messages with these moves added. It plays the *base* game: the ideal steps, with revealed items.
* `bare` draws revealed items itself, and plays the game of `MoulinTables/Statement/Signers`.

No program reads a secret, makes a search or runs its adversary twice. `ahead` sets leaves and `lower` sets streams after the fact, which are classical steps. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile}

/-! ## Revealed items -/
/-- The items that a call has named for use, and those that were revealed. -/
structure Spare where (used shown : Set Item := ∅)
namespace Spare
variable (U : Spare)
/-- A revealed item is neither taken nor committed. -/
def Lets : Call p → Prop | .hold _ y => y ∉ U.shown | .commit a _ => .attempt a ∉ U.shown | _ => True
/-- Notes an item that a call names for use. -/
def after : Call p → Spare
  | .hold _ y => { U with used := insert y U.used } | .commit a _ => { U with used := insert (.attempt a) U.used } | _ => U
/-- A nonce or a kit may be revealed if it was made and no call has named it for use. -/
def reveal (made : Set Item) (y : Item) (v : Hidden y) : Option (Hidden y) × Spare :=
  if y ∈ made ∧ y ∉ U.used ∧ ∀ n, y ≠ .coin n then (some v, { U with shown := insert y U.shown }) else (none, U)
end Spare
/-- The law of what is revealed. -/
def Hidden.law : (y : Item) → PMF (Hidden y)
  | .attempt _ => do pure (← Row.three.table, ← unif (Vec 5 Fq)) | .kit _ => do pure (← unif (Fp × Fp), ← Row.three.coin) | .coin _ => pure ()

/-! ## The base game -/
variable (p) in
/-- The calls of the ideal steps, a reveal, and the response that a list has released. -/
inductive Base | call (x : Call p) | reveal (y : Item) | again (n : Name)
abbrev Base.Reply : Base p → Type | call x => x.Reply | reveal y => Option (Hidden y) | again _ => Option (Vec 5 Fq)
variable (p) in
abbrev BasePlayer := Prog (Bytes ⊕ Base p) (Two (fun _ => Out) Base.Reply)
/-- The record of released responses after a call. -/
def recorded (said : Name → Option (Vec 5 Fq)) : (x : Call p) → x.Reply → Name → Option (Vec 5 Fq)
  | .ask n, some (some z) => update said n (some z) | _, _ => said
section
variable (C C' : Finset p.Party) (Q : ℕ)
/-- One move of the base game. -/
def baseMove (key : Key) : (x : Base p) → (Spare × (Name → Option (Vec 5 Fq))) × Book p × Vault p →
    P (x.Reply × (Spare × (Name → Option (Vec 5 Fq))) × Book p × Vault p)
  | .call x, ((U, said), B, V) => if U.Lets x then
      (fun r => (r.1.1, (U.after x, recorded said x r.1.1), r.1.2, r.2)) <$> (Book.step C C' Q x B).serve (keeper key) V
    else pure (x.refuse, (U, said), B, V)
  | .reveal y, ((U, said), B, V) => let r := U.reveal B.made y (hidden V y); pure (r.1, (r.2, said), B, V)
  | .again n, s => pure (s.1.2 n, s)
def baseRun {α : Type} (key : Key) (A : BasePlayer p α) : P (α × (Spare × (Name → Option (Vec 5 Fq))) × Book p × Vault p) :=
  A.serve (fun | .inl z, s => (·, s) <$> call z | .inr x, s => baseMove C C' Q key x s) (({}, fun _ => none), {}, {})
end
/-- The nonces and kits that a reply shows to be made. -/
def madeBy (made : Set Item) : (x : Call p) → x.Reply → Set Item
  | .nonce a _, some _ => insert (.attempt a) made | .kit κ _, some _ => insert (.kit κ) made | _, _ => made
/-- The adversary on the ideal steps. It draws each revealed item once. -/
def bare {α : Type} (A : BasePlayer p α) : Adversary p α := Prod.fst <$> aside Hidden.law
  (A.serve (σ := (Spare × (Name → Option (Vec 5 Fq))) × Set Item) (fun
    | .inl z, s => (·, s) <$> lift (call (R := Two (fun _ => Out) Call.Reply) (.inl z))
    | .inr (.call x), ((U, said), made) => if U.Lets x then
        (fun r : x.Reply => (r, (U.after x, recorded said x r), madeBy made x r)) <$> lift (call (R := Two (fun _ => Out) Call.Reply) (.inr x))
      else pure (x.refuse, (U, said), made)
    | .inr (.reveal y), ((U, said), made) => (fun v => let r := U.reveal made y v; (r.1, (r.2, said), made)) <$> own (V := Hidden) y
    | .inr (.again n), s => pure (s.1.2 n, s)) (({}, fun _ => none), ∅))

namespace Firm
variable (X : Firm p)

/-! ## The low game -/
/-- The moves of Frazil on messages, a test on a key, the public record, the response at a position on a true showing, and a reveal. -/
inductive Low
  | wire (x : Wire.Move X.R) | probe (v : View p) (i : Fin 16) (j : p.Party) (k : X.Keyed) | core
  | peek (j : p.Party) (n : Name) (i : Fin 16) (k : X.R.K) | reveal (y : Item)
variable {X} in
abbrev Low.Reply : X.Low → Type
  | wire x => x.Reply | probe .. => Prop | core => X.Core | peek .. => Option (Vec 5 Fq) | reveal y => Option (Hidden y)
abbrev LowPlayer := Prog (Bytes ⊕ X.Low) (Two (fun _ => Out) Low.Reply)
/-- The middle game has the moves after the message, Commit, the public record and a reveal. -/
inductive Mid | late (x : X.Step) | commit (j : p.Party) (a : Name) | core | reveal (y : Item)
variable {X} in
abbrev Mid.Reply : X.Mid → Type | late x => x.Reply | commit .. => Option (Message X.R) | core => X.Core | reveal y => Option (Hidden y)
abbrev MidPlayer := Prog (Bytes ⊕ X.Mid) (Two (fun _ => Out) Mid.Reply)
/-- A host for the moves of Frazil on messages. -/
abbrev Host := (x : Wire.Move X.R) → Desk X.R × Vault p → With X.R Bytes (fun _ => Out) (x.Reply × Desk X.R × Vault p)
variable {X} (C C' : Finset p.Party) (Q : ℕ)
/-- The record after a move that leaves the desk `D`. -/
def Core.after (W : X.Core) (D : Desk X.R) : (x : Wire.Move X.R) → x.Reply → X.Core
  | .call x _, r => ⟨D, fun j c => if r.2.isSome ∧ listOf x = some (j, c) then D.book.lists j c else W.seen j c⟩
  | _, _ => ⟨D, W.seen⟩
/-- The public record, with no moves of centres. -/
def Core.still (W : X.Core) : X.Core :=
  { W with desk := { W.desk with named := fun y => (W.desk.named y).map fun m => { m with move₁ := 0, move₂ := 0 } } }
/-- A test on a key, for any code with the oracles of Frazil on messages. -/
def probed {Z : Type} {Y : Z → Type} (W : Desk X.R) (v : View p) (i : Fin 16) (j : p.Party) (k : X.Keyed) : With X.R Z Y Prop :=
  (fun t => j ∉ C' ∧ k.Right C' (W.setting []) t v i j) <$> secretsOf (.step v)
/-- A true showing of a party outside `C⁺` on a position whose body it has sent gives `g` of its list. -/
def peeked {Z : Type} {Y : Z → Type} (W : X.Core) (j : p.Party) (n : Name) (i : Fin 16) (k : X.R.K) (g : Open p → With X.R Z Y (Option (Vec 5 Fq))) :
    With X.R Z Y (Option (Vec 5 Fq)) := (W.seen j n).elim (pure none) fun o =>
  if j ∉ C' ∧ i.val < o.sent then do
    let κ := (position o.view i).kit
    if k = (W.desk.at' (some (.kit κ))).accept C' (← look (.kitKeys κ)) j then g o else pure none
  else pure none
/-- One move of the low game, with the host `mv` for Frazil on messages. -/
def lowMove (mv : X.Host) (key : Key) : (x : X.Low) → Spare × X.Core × Vault p → With X.R Bytes (fun _ => Out) (x.Reply × Spare × X.Core × Vault p)
  | .wire (.call x named), (U, W, V) => if U.Lets x ∧ W.desk.Admits x then
      (fun r => (r.1, U.after x, W.after r.2.1 (.call x named) r.1, r.2.2)) <$> mv (.call x named) (W.desk, V) else pure ((x.refuse, none), U, W, V)
  | .wire x, (U, W, V) => (fun r => (r.1, U, W.after r.2.1 x r.1, r.2.2)) <$> mv x (W.desk, V)
  | .probe v i j k, s => (·, s) <$> probed C' s.2.1.desk v i j k
  | .core, s => pure (s.2.1.still, s)
  | .peek j n i k, (U, W, V) => (·, U, W, V) <$> peeked C' W j n i k fun o =>
      pure (some ((V.nonces (position o.view i).attempt).mask + modq (scale (o.chals.getD i 0) key.2.1)))
  | .reveal y, (U, W, V) => let r := U.reveal W.desk.book.made y (hidden V y); pure (r.1, r.2, W, V)
def lowRun {α : Type} (mv : X.Host) (key : Key) (A : X.LowPlayer α) : P (α × Spare × X.Core × Vault p) := aside Table.law
  (A.serve (fun | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => lowMove C' mv key x s) ({}, {}, {}))

/-! ## The middle game -/
/-- One move of the middle game. -/
def midMove (ν : Shares → PMF Pair) (key : Key) : (x : X.Mid) → Spare × X.Held × Vault p → X.Rear (x.Reply × Spare × X.Held × Vault p)
  | .late (.call x named), (U, s) => if U.Lets x ∧ s.1.desk.Admits x then (fun r => (r.1, U.after x, r.2)) <$> step C C' Q key (.call x named) s
      else pure ((x.refuse, none), U, s)
  | .late x, (U, s) => (fun r => (r.1, U, r.2)) <$> step C C' Q key x s
  | .commit j a, (U, W, V) => (fun r => (r.1, U, { W with desk := r.2.1 }, r.2.2)) <$> lift (moveWith ν C C' Q key (.commit j a) (W.desk, V))
  | .core, s => pure (s.2.1.toCore.still, s)
  | .reveal y, (U, W, V) => let r := U.reveal W.desk.book.made y (hidden V y); pure (r.1, r.2, W, V)
def midRun {α : Type} (ν : Shares → PMF Pair) (key : Key) (A : X.MidPlayer α) : P (α × Spare × X.Held × Vault p) := aside Table.law (aside After.law
  (A.serve (fun | .inl z, s => (·, s) <$> lift (call (R := Two (fun _ => Out) Table.Val) (.inl z)) | .inr x, s => midMove C C' Q ν key x s) ({}, {}, {})))

/-! ## Ahead of the message -/
variable (X) in
/-- The record of the batches, the leaves that were drawn, and the values that were set over the oracle for leaves. -/
structure Grove where
  front : X.Front := {}
  leaf : p.Party → Name → Dig := 0
  set : (z : X.Early) → Option z.Val := fun _ => none
abbrev AheadCode (X : Firm p) := Prog ((Bytes ⊕ X.Mid) ⊕ X.Ahead) (Two (Two (fun _ => Out) Mid.Reply) Ahead.Val)
def mid (x : X.Mid) : X.AheadCode x.Reply := lift (call (R := Two (fun _ => Out) Mid.Reply) (.inr x))
def drawnEarly (z : X.Early) : X.AheadCode z.Val := own (V := Ahead.Val) (.inl z)
def drawnKeys (a : Name) : X.AheadCode X.Keys := own (V := Ahead.Val) (.inr a)
/-- The nonce and the mask of an audited attempt. -/
def audited (a : Name) : X.AheadCode (Pair × Vec 5 Fq) := (·.getD 0) <$> mid (.reveal (.attempt a))
/-- Sets the leaf when its message leaves. -/
def Grove.opens (G : X.Grove) (j : p.Party) (a : Name) (m : Sent) : X.Grove :=
  { G with set := update G.set (.leaf a j (G.front.formed j a).1 m) (some (G.leaf j a)) }
def aheadMove : (x : X.Move) → X.Grove → X.AheadCode (x.Reply × X.Grove)
  | .ask z, G => (·, G) <$> (G.set z).elim (drawnEarly z) pure
  | .keys a, G => (fun k => (fun o => if o.Known C then k o else 0, G)) <$> drawnKeys a
  | .shown y, G => (·, G) <$> if X.batch y ∈ G.front.spoiled then mid (.reveal y) else pure none
  | .lock j b, G => if G.front.MayLock C j b then do
      let rows ← (X.leaves b j).mapM fun a => do pure (a, ← sample (unif Salt), ← sample (unif Dig))
      let r : Dig ← drawnEarly (.root b j (rows.map (·.2.2)))
      pure (some r, { G with
        front := { G.front.move j b .locked with
          formed := update G.front.formed j (rows.foldl (fun g x => update g x.1 (x.2.1, 0)) (G.front.formed j)) }
        leaf := update G.leaf j (rows.foldl (fun g x => update g x.1 x.2.2) (G.leaf j)) })
    else pure (none, G)
  | .hold j y, G => if G.front.MayHold j y then (fun _ => ((), G)) <$> mid (.late (.call (.hold j y) G.front.at')) else pure ((), G)
  | .commit j a, G => if G.front.MayHold j (.attempt a) then do
      let some ⟨.commit _, u⟩ ← mid (.commit j a) | pure (none, G)
      if j ∈ members a then do
        let k ← drawnKeys a
        let π : p.Party → Vec 5 Fq × Vec 6 Fq ← each p.N fun l =>
          if l ∈ (members a).erase j ∩ C then drawnEarly (.pad a s(j, l) (k (.inr s(j, l)))) else pure 0
        let m := X.cut (u.1 + X.commitTerms 0 a j 0 0 π)
        pure (some (some ((G.front.formed j a).1, m)), G.opens j a m)
      else pure (some none, G)
    else pure (none, G)
  | .audit j a, G => if G.front.Audits j a ∧ j ∈ members a then do
      let W : X.Core ← mid .core; let y ← audited a
      let c := claimed C' (G.front.at' (some (.attempt a))) a y.1 y.2 (← drawnKeys a) j
      let m ← remake drawnEarly (W.desk.setting []).A a j c
      pure (some ((G.front.formed j a).1, c), G.opens j a m)
    else pure (none, G)
  | .sums j a s, G => let F := G.front; if F.Audits j a ∧ (j, a) ∉ F.summed then do
      let K := (F.chosen (X.batch (.attempt a))).getD ∅; let y ← audited a
      let z := sums C' (F.at' (some (.attempt a))) (F.points a) a y.1 y.2 (← drawnKeys a) (← drawnEarly (.blend a K s)) j
      pure (some z, { G with front := { F.tell j (.sums a K s z) with summed := insert (j, a) F.summed } })
    else pure (none, G)
  | .single j a, G => if G.front.Audits j a then
      (fun k => let y := keyPoints C' (G.front.points a) a k j; (some y, { G with front := G.front.tell j (.keys a y) })) <$> drawnKeys a
    else pure (none, G)
  -- The points of a corrupt party are named, so zeros serve for all values.
  | .judge j c, G => let F := G.front; if j ∈ C then match c with
      | .sums a K s y => (fun w => (y = sums C' (F.at' (some (.attempt a))) (F.points a) a 0 0 0 w j, G)) <$> drawnEarly (.blend a K s)
      | .keys a y => pure (y = keyPoints C' (F.points a) a 0 j, G)
    else pure (c ∈ F.told j, G)
  | .late (.call (.hold ..) _), G => pure (((), none), G)
  | .late x, G => (·, { G with front := G.front.note ∅ (.late x) }) <$> mid (.late x)
  | .name y m n, G => (fun W : X.Core => ((), { G with front := G.front.note W.desk.book.made (.name y m n) })) <$> mid .core
  | .spoil b, G => pure ((), { G with front := G.front.note ∅ (.spoil b) })
  | .ready j b, G => pure ((), { G with front := G.front.note ∅ (.ready j b) })
  | .pass j b K, G => pure ((), { G with front := G.front.note ∅ (.pass j b K) })
  | .dismiss j b, G => pure ((), { G with front := G.front.note ∅ (.dismiss j b) })
def ahead {α : Type} (ν : Shares → PMF Pair) (A : X.Player α) : X.MidPlayer α := Prod.fst <$> aside (Ahead.law ν)
  (A.serve (fun | .inl z, G => (·, G) <$> lift (call (R := Two (fun _ => Out) Mid.Reply) (.inl z)) | .inr x, G => aheadMove C C' x G) {})

/-! ## After the message -/
/-- The place of a tag: view, position, owner and kind. -/
abbrev Spot (p : Profile) := View p × Fin 16 × p.Party × Option Bool
def Keyed.kind : X.Keyed → Option Bool | .chain _ => none | .seed b _ => some b
abbrev AfterCode (X : Firm p) := Prog (((Bytes ⊕ X.Low) ⊕ X.After) ⊕ Spot p) (Two (Two (Two (fun _ => Out) Low.Reply) After.Val) fun _ => Tag)
def low (x : X.Low) : X.AfterCode x.Reply := lift (lift (call (R := Two (fun _ => Out) Low.Reply) (.inr x)))
def drawnLate (z : X.Late) : X.AfterCode z.Val := lift (own (V := After.Val) (.inl z))
def drawnMasks (d : X.Dispute) : X.AfterCode (Sym2 p.Party → X.Both) := lift (own (V := After.Val) (.inr d))
/-- The tag on the true key of a party outside `C⁺` has a cell of its own. -/
def ownTag (j : p.Party) (v : View p) (i : Fin 16) (k : X.Keyed) : X.AfterCode Tag :=
  if j ∈ C' then drawnLate (.tag v i j k) else own (V := fun _ => Tag) (v, i, j, k.kind)
/-- The chain at an earlier position `i`, whose body was sent in the view `u`. -/
def earlier (u : View p) (i : ℕ) (ch : Chain X.R) : Chain X.R := (ch.1, ch.2.1.take (starts 0 (u.steps.dropLast.map (·.2))).length, ch.2.2.take i)
/-- On a true showing, runs `f` on the points of `j`, formed from the released response with `s₁ = 0`. -/
def showing {β : Type} (j : p.Party) (n : Name) (i : Fin 16) (k : X.R.K) (W : X.Held) (f : Open p → Vec 5 Fq → X.AfterCode (β × X.Held)) :
    X.AfterCode (Option β × X.Held) := do
  let D : X.Core ← low .core
  (D.seen j n).elim (pure (none, W)) fun o => if (j, n) ∈ W.holds ∧ i.val < o.sent then do
      let z : Option (Vec 5 Fq) ← if j ∈ C' then pure (if k = (D.desk.at' (some (.kit (position o.view i).kit))).accept C' 0 j then some 0 else none)
        else low (.peek j n i k)
      z.elim (pure (none, W)) fun z => do
        let _ ← low (.wire (.show j n i k))
        (fun r => (some r.1, r.2)) <$> f o (places C' (D.desk.at' none) (D.desk.at' (some (.attempt (position o.view i).attempt))) 0 z (o.chals.getD i 0) j)
    else pure (none, W)
/-- The program keeps the record of held lists beside the public one, and the messages of List and of later requests. -/
def afterStep : (x : X.Step) → X.Held × (p.Party → (l : Label p) → l.Msg X.R) → X.AfterCode (x.Reply × X.Held × (p.Party → (l : Label p) → l.Msg X.R))
  | .hash z, s => (·, s) <$> low (.wire (.hash z))
  | .ask (.tag v i j k), s => do
      let t : Prop ← low (.probe v i j k)
      (·, s) <$> if t then ownTag C' j v i k else drawnLate (.tag v i j k)
  | .ask z, s => (·, s) <$> drawnLate z
  | .masks d, s => (fun r => (fun e => if Meets C e then r e else 0, s)) <$> drawnMasks d
  | .pads l e, s => if e ∈ s.1.opened then (fun π : Sym2 p.Party → l.Msg X.R => (some (π e), s)) <$> drawnLate (.known l) else pure (none, s)
  | .probe v i j k, s => (·, s) <$> low (.probe v i j k)
  | .call x named, (W, mail) => if X.Allows x then do
      let r : x.Reply × Option (Message X.R) ← low (.wire (.call x named))
      match r.2, listOf x with
      | some ⟨l, u⟩, some (j, n) => do
        let D : X.Core ← low .core; let π : Sym2 p.Party → l.Msg X.R ← drawnLate (.known l)
        let m := u.1 + l.gather j fun O => ∑ i ∈ (O ∩ C).erase j, signed j i (π s(j, i))
        let t ← tags C' (ownTag C' j) (D.desk.setting []) 0 j l
        pure ((r.1, some (⟨l, m, u.2⟩, t)), { W with holds := insert (j, n) W.holds }, update mail j (update (mail j) l m))
      | _, _ => pure ((r.1, none), { W with holds := {y ∈ W.holds | x ≠ .restart y.1} }, mail)
    else pure ((x.refuse, none), W, mail)
  | .show j n i k, s => (·, s) <$> low (.wire (.show j n i k))
  | .dispute j n h dl ch, (W, mail) => do
    let D : X.Core ← low .core
    (D.seen j n).elim (pure (none, W, mail)) fun o => if (j, n) ∈ W.holds ∧ W.answered j n = none ∧ h ≤ o.sent then do
        let u := bodyView o.view (h - 1); let i : Fin 16 := .ofNat 16 (h - 1)
        let t : Prop ← if h = 0 then pure True else if j ∈ C' then pure (ch = (D.desk.setting []).chain C' u 0 i j) else low (.probe u i j (.chain ch))
        if t then do
          let _ ← low (.wire (.call (.close j n) fun _ => {}))
          let d : X.Dispute := ⟨o.view, o.chals, h, dl⟩; let S := o.view.list.signers.erase j
          let ω : X.Weights ← drawnLate (.weights d); let r ← drawnMasks d
          let π : p.Party → X.Opens ← List.sum <$> (trail o.view).mapM fun l =>
            (fun (π : Sym2 p.Party → l.Msg X.R) i => spread l (l.gather j fun _ => π s(j, i))) <$> drawnLate (.known l)
          -- A sketch of an honest pair is the drawn value itself.
          let ψ l := if l ∈ S then (if l ∈ C then sketch d ω (π l) (r s(j, l)) else r s(j, l)) else 0
          let b : Fin 16 → (p.Party → X.R.K) × Vec 5 Fq ← each 16 fun i => if i.val < h then
            low (.wire (.hash (.body (bodyView o.view i) i j (earlier (bodyView o.view i) i ch)))) else pure 0
          let mine := below h (((trail o.view).map fun l => spread l (mail j l)).sum -
            (0, 0, 0, 0, fun i g => if g ∈ o.view.list.signers then (b i).1 g else 0))
          pure (some (mine, ψ), { W with
            answered := update W.answered j (update (W.answered j) n (some (d, ψ))), told := update W.told j (insert (.row d mine ψ) (W.told j)) }, mail)
        else pure (none, W, mail)
      else pure (none, W, mail)
  | .sign j n l, (W, mail) => pure ((W.answered j n).elim (False, W, mail) fun a => if (j, n) ∈ W.holds ∧ l ∈ a.1.view.list.signers.erase j then
      (True, { W with signed := insert (j, l, a.1, a.2 l) W.signed }, mail) else (False, W, mail))
  | .pair j l d ψ ψ', (W, mail) => if j ≠ l ∧ ψ ≠ ψ' ∧ (j ∈ C ∨ (j, l, d, ψ) ∈ W.signed) ∧ (l ∈ C ∨ (l, j, d, ψ') ∈ W.signed) then
      (fun r => (some (r s(j, l)), { W with opened := insert s(j, l) W.opened }, mail)) <$> drawnMasks d
    else pure (none, W, mail)
  | .lanes j n i k s, (W, mail) => (fun r => (r.1, r.2, mail)) <$> showing C' j n i k W fun o z => do
      let v := bodyView o.view i; let y := laneSums (← drawnLate (.lanes v i s)) z
      pure (y, { W with told := update W.told j (insert (.lanes v i (o.chals.getD i 0) s y) (W.told j)) })
  | .places j n i k, (W, mail) => (fun r => (r.1, r.2, mail)) <$> showing C' j n i k W fun _ z => pure (z, W)
  | .dismiss j n, (W, mail) => pure ((), { W with holds := W.holds \ {(j, n)} }, mail)
  | .judge j c, s => if j ∈ C then do
      let D : X.Core ← low .core
      match c with
      | .lanes v i c t y => do
        let χ : Vec 5 X.F ← drawnLate (.lanes v i t)
        pure (y = laneSums χ (places C' (D.desk.at' none) (D.desk.at' (some (.attempt (position v i).attempt))) 0 0 c j), s)
      | .row d mine ψ => do
        let ω : X.Weights ← drawnLate (.weights d)
        pure (rowSum d ω j (terms C' D.desk {} 0 d.view d.chals j) mine ψ (← drawnMasks d) = 0, s)
    else pure (c ∈ s.1.told j, s)
def after {α : Type} (A : X.MidPlayer α) : X.LowPlayer α := Prod.fst <$> aside After.law (aside (fun _ : Spot p => unif Tag) (A.serve (σ := X.Held × (p.Party → (l : Label p) → l.Msg X.R)) (fun
  | .inl z, s => (·, s) <$> lift (lift (call (R := Two (fun _ => Out) Low.Reply) (.inl z)))
  | .inr (.late x), s => afterStep C C' x s
  | .inr (.commit j a), s => (·, s) <$> low (.wire (.commit j a))
  | .inr .core, s => (·, s) <$> low .core
  | .inr (.reveal y), s => (·, s) <$> low (.reveal y)) ({}, fun _ _ => 0)))

/-! ## From the low game to the base game -/
/-- Names moves of the centres, drawn from `μ`, at each pass on an attempt. -/
def moving {α : Type} (μ : PMF Shift) (A : X.LowPlayer α) : X.LowPlayer α :=
  let ask := call (R := Two (fun _ => Out) (Low.Reply (X := X)))
  A.via fun
    | .inr (.wire (.call (.hold j (.attempt a)) named)) => do
      let δ ← sample (each p.N fun _ => μ)
      ask (.inr (.wire (.call (.hold j (.attempt a)) (update named (some (.attempt a))
        { named (some (.attempt a)) with move₁ := fun l => (δ l).1, move₂ := fun l => (δ l).2 }))))
    | x => ask x
abbrev LowerCode (X : Firm p) := With X.R (Bytes ⊕ Base p) (Two (fun _ => Out) Base.Reply)
def base (x : Bytes ⊕ Base p) : X.LowerCode (Two (fun _ => Out) Base.Reply x) := lift (call (R := Two (fun _ => Out) Base.Reply) x)
/-- The code of the translator on messages, with its calls passed to the base game. -/
def relayed {α : Type} (x : Relay X.R α) : X.LowerCode α :=
  x.via fun | .inl (.inl z) => base (.inl z) | .inl (.inr y) => base (.inr (.call y)) | .inr z => look z
def lowerMove : (x : X.Low) → Spare × X.Core × Notes X.R → X.LowerCode (x.Reply × Spare × X.Core × Notes X.R)
  | .wire (.call x named), (U, W, M) => if U.Lets x ∧ W.desk.Admits x then
      (fun r => (r.1, U.after x, W.after r.2.1 (.call x named) r.1, r.2.2)) <$> relayed (relay C C' Q (.call x named) (W.desk, M))
    else pure ((x.refuse, none), U, W, M)
  | .wire x, (U, W, M) => (fun r => (r.1, U, W.after r.2.1 x r.1, r.2.2)) <$> relayed (relay C C' Q x (W.desk, M))
  | .probe v i j k, s => (·, s) <$> probed C' s.2.1.desk v i j k
  | .core, s => pure (s.2.1.still, s)
  | .peek j n i k, (U, W, M) => (·, U, W, M) <$> peeked C' W j n i k fun o => if (o.view.list, i.val) ∈ M.passed then base (.inr (.again n)) else pure none
  | .reveal y, (U, W, M) => (fun r : Option (Hidden y) => (r, (if r.isSome then { U with shown := insert y U.shown } else U), W, M)) <$> base (.inr (.reveal y))
def lower {α : Type} (A : X.LowPlayer α) : BasePlayer p α := Prod.fst <$> aside Table.law
  (A.serve (fun | .inl z, s => (·, s) <$> base (.inl z) | .inr x, s => lowerMove C C' Q x s) ({}, {}, {}))

/-- The whole reduction: the adversary on the ideal steps of Frazil. -/
def reduce {α : Type} (ν : Shares → PMF Pair) (μ : PMF Shift) (A : KeyShown → X.Player α) : Adversary p α :=
  bare (lower C C' Q (moving μ (after C C' (ahead C C' ν (feigning A)))))
end Firm

end RobustTables

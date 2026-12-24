import OutsideTables.Statement.Wire.Game
import OutsideTables.Statement.Claims

/-! # Frazil for outside signers, on messages: the translator and the claims

The translator is the simulator of Lemma 2 in proofs/outside-tables.md. It turns an adversary on messages into an adversary on the ideal steps. It passes each
call on, keeps a copy of the book, and makes up the messages. Rows, the messages for `y` and for the wraps, and commitments are uniform values of its own. A
message of a signer, or a term `d_a`, is uniform unless it is the last one under its label. Then it completes the sum to what the ideal step has shown. The
translator answers `G` itself, notes the calls on commitments of coins, and sets `G` when seeds or tokens show. It draws no lock key, screen or factor, and reads no
secret. It makes no search, if a function with point updates is read as a table. At each List it reads one entry for each keeper in its table of calls. Running time is not counted, so the claims have content only for rings, rules and numbers of holders that are cheap.

The claims are over ideal batches, for one key with exact noise. Setting `G` after the fact is a classical step.

**Against proofs/outside-tables.md.** Guesses of lock keys count complete Answers, at most `cap`, where that file counts all items. A call names its coin and keeper, so there is no term
in `h Q_Σ`. Collisions of `Hash`, repeated salts and digests that are given later are not priced, since digests, names and salts are ideal. An early call of `H₊` is paid on
the ideal steps. The terms `ε_eng`, `ε_keys`, `κ₀`, `Λ_n`, `n_key` and `2^-320` have no part here. -/
noncomputable section
namespace OutsideTables.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal bits smoothFactor)
open MoulinTables (Name Item Position Row Fp floor)
variable {p : Profile} (R : Rings p)

/-- A table of answered calls on commitments of coins. By coin, keeper and value it holds the first seed that gave this value. -/
abbrev Seen (p : Profile) := Name × p.Helper × Long → Option Word
def Seen.note (T : Seen p) (k : Name × p.Helper × Long) (e : Word) : Seen p := fun k' => if k' = k then (T k).or (some e) else T k'
/-- What the translator keeps beside the desk. -/
structure Notes where
  /-- Who has sent under a label, and what. -/
  (who : Label R → Finset p.Holder := fun _ => ∅) (sent : (l : Label R) → p.Holder → l.Msg := fun _ _ => 0)
  /-- The values `Ω`, the terms `d_a` that were sent, and the commitments that a helper has sent. -/
  (image : Name → Vec 6 Fq := 0) (terms : Name → p.Helper → Vec 6 Fq := 0) (given : Name → p.Helper → Option (Sealed p) := fun _ _ => none)
  /-- The values that were set over `G`, and the answered calls on commitments of coins. -/
  (set : (z : Oracle R) → Option z.Val := fun _ => none) (log : Seen p := fun _ => none)
/-- The translator's own oracles: `G` and the MACs, the rows, what a maker or keeper sends for an attempt beside `d_a`, the commitments of a coin, and the sum of the
honest messages of Respond. -/
inductive Own
  | oracle (z : Oracle R) | mac (b : Name) (a : p.Helper) (j : p.Holder) (s : Sealed p) | rows (z : Home p) | gifts (n : Name) | seals (n : Name) | ahead (n : Name)
variable {R}
abbrev Own.Val : Own R → Type
  | oracle z => z.Val | mac .. => Word | rows _ => p.Helper → Rows R | gifts _ => p.Helper → Vec 5 Fq × Wrap R × (Bool → Word)
  | seals _ => p.Helper → Long | ahead _ => Vec 5 Fq
def Own.law : (z : Own R) → PMF z.Val | oracle z => z.law | mac .. | rows _ | gifts _ | seals _ | ahead _ => unif _
variable (R) in
/-- Code that calls a family `Q` of calls and these oracles. -/
abbrev Making (Q : Type) (A : Q → Type) := Prog (Q ⊕ Own R) (Two A Own.Val)
variable (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)
section Making
variable {Q : Type} {A : Q → Type} (W : Desk R) (M : Notes R)
def mine (z : Own R) : Making R Q A z.Val := call (R := Two A Own.Val) (.inr z)
/-- The oracle `G`, with the values that were set. -/
def Notes.read (z : Oracle R) : Making R Q A z.Val := (M.set z).elim (mine (.oracle z)) pure
/-- Notes a call with its answer. -/
def Notes.hear : (z : Oracle R) → z.Val → Notes R
  | .commit n a e, c => { M with log := M.log.note (n, a, c) e }
  | _, _ => M
def Notes.put (z : Oracle R) (v : z.Val) : Notes R := { M with set := update M.set z (some v) }
/-- The rows of `a` for a home. -/
def rowsOf (z : Home p) (a : p.Helper) : Making R Q A (Rows R) :=
  (fun r k => if k.group = z.group ∧ a ∈ R.senders z k then r a k else 0) <$> mine (.rows z)
/-- The batch of a home. -/
def Home.batch : Home p → Name | enrol _ => 0 | attempt a => a.unpair.1 | kits b _ => b
/-- What the values under a label hold beside the shares of the honest signers: the weighed rows of honest senders and points of corrupt ones. -/
def rest (l : Label R) : Making R Q A l.Msg := do
  let z := homes (R := R) l.listing.signers l.position; let r ← each 3 fun g => mine (.rows (z g))
  pure (term (fun k => let z := z k.group; let kits := ((W.book.orders z.batch).map (·.kits)).getD 0
    (k.grid R).weigh (R.senders z k) ∅ fun a => if a ∈ C then ((W.naming z.batch).points a).packed kits z a k else r k.group a k) 0 0 l)
/-- The seeds that the calls so far give for the corrupt keepers of a list, or `⊥`. -/
def Notes.found (l : Listing p) : Option (Seeds p) :=
  let f (t : p.Place) := M.log (l.coin, p.keeper (.coin l.coin) t, l.sealed t)
  if ∀ t, p.keeper (.coin l.coin) t ∈ C → (f t).isSome then some fun t => (f t).getD 0 else none
/-- The hand-off. -/
def handing (a : p.Helper) (b : Name) (x : Order p) : Making R Q A (Handed R × Notes R) := do
  let g ← each p.most fun i => let n := nameOf b i; if i < x.attempts then do
      let r ← rowsOf (.attempt n) a; let y ← mine (.gifts n); let u ← sample (unif (Vec 6 Fq)); let O := (p.narrow n \ C).erase a
      let d := if a ∉ p.narrow n then 0 else if ∀ l ∈ O, (l, b) ∈ W.handed then M.image n - ∑ l ∈ O, M.terms n l else u
      pure ((r, d, if a ∈ p.wide n then (y a).1 else 0, if ∃ t, p.keeper (.attempt n) t = a then (y a).2.1 else 0), (y a).2.2)
    else pure (0 : Gift R × (Bool → Word))
  let k ← each p.most fun t => if R.κ * t < x.kits then rowsOf (.kits b t) a else pure 0
  let c ← each p.most fun i => if i < x.coins then (· a) <$> mine (.seals (nameOf b i)) else pure 0
  let s := own (fun i _ => beyond (g · |>.2) i, fun i _ => beyond c i) b x a
  let macs ← each p.N fun j => if j ∈ x.signers \ Cs then mine (.mac b a j s) else pure 0
  pure (⟨(g · |>.1), k, s, macs⟩, { M with
    terms := fun n => if n.unpair.1 = b then update (M.terms n) a (beyond (g · |>.1.2.1) n.unpair.2) else M.terms n
    given := update M.given b (update (M.given b) a (some s)) })
/-- The sum of all honest messages of a complete Answer, from a uniform value `u`. The number `v` is the true one, and `release` asks the functionality. If the told number
or `e^P` is false, all sums are uniform. Else the tokens `κ^P` show, and with a true `e²` the tokens `κ^b` show under the wraps, and `G` is set.
`H` holds the places of honest keepers, `e'` the true `e^P` and `e²`, `under` the sum of their streams for the wraps, and `T` the sum of Respond. `G` is read at the wraps, and set at
`cm^b` and, at a pass, at the stream of the first honest keeper. -/
def closing {σ : Type} (l : Listing p) (i : ℕ) (c : Pick) (v v' : Fp) (e : R.L × R.K) (u : p.Place → R.Tok × (Bool → R.K))
    (release : σ → Making R Q A (Option (Vec 5 Fq) × σ)) (s : σ) : Making R Q A ((p.Place → R.Tok × (Bool → R.K)) × Notes R × σ) := do
  let n := (l.at i).attempt; let a := p.keeper (.attempt n); let H := univ.filter (a · ∉ C); let part := (W.naming n.unpair.1).token n
  let e' : R.L × R.K := ∑ j ∈ l.signers \ Cs, M.sent (.open l i c v') j + (← rest C W (.open l i c v'))
  let r : p.Place → R.Tok × (Bool → R.K) ← rest C W (.answer l i c v' e)
  if ¬ (v' = v ∧ e.1 = e'.1) then pure (u, M, s) else
  let u := fun t => (if t ∈ H then (u t).1 else 0, (u t).2); let κ (t) := (u t).1 + (part (a t)).1
  if e.2 ≠ e'.2 then pure (u - r, M, s) else do
  let (z, s) ← release s; let b := z.isSome; let y ← mine (.gifts n)
  let w : p.Place → Wrap R ← each (p.h + 1) fun t => if t ∈ H then M.read (.wrap n (a t) (κ t)) else pure 0
  let under (t) := ∑ t' ∈ H, (w t' t b - (y (a t')).2.1 t b)
  let u := fun t => ((u t).1, if t ∈ H then (u t).2 else update (u t).2 b (under t)); let κ' (t) := (u t).2 b - under t + (part (a t)).2 b
  let M := H.toList.foldl (fun M t => M.put (.show n (a t) b (κ' t)) ((y (a t)).2.2 b)) M
  match z, H.toList with
  | some z, t₀ :: ts => do
    let V : List (Vec 5 Fq) ← ts.mapM fun t => M.read (.cover n (a t) (κ t) (κ' t))
    let r' : Vec 5 Fq ← rest C W (.respond l i c v'); let T : Vec 5 Fq ← mine (.ahead n)
    pure (u - r, M.put (.cover n (a t₀) (κ t₀) (κ' t₀)) (z - r' - T - ∑ l ∈ p.wide n \ C, (y l).1 - V.sum), s)
  | _, _ => pure (u - r, M, s)
/-- The message of `j` under the label `l`. The seeds `e` and the number `v` are those that the ideal steps have shown. -/
def fake {σ : Type} (j : p.Holder) (l : Label R) (e : Seeds p) (v : Fp) (release : σ → Making R Q A (Option (Vec 5 Fq) × σ)) (s : σ) :
    Making R Q A (l.Msg × Notes R × σ) := if j ∈ M.who l then pure (M.sent l j, M, s) else do
  let u ← sample (unif l.Msg); let O := (l.listing.signers \ Cs).erase j
  let total : Making R Q A (l.Msg × Notes R × σ) := match l, u with
    | .list l, _ => do
      let a := p.keeper (.coin l.coin); let c ← mine (.seals l.coin); let H := univ.filter (a · ∉ C)
      pure (fun t => if t ∈ H then e t - (W.naming l.coin.unpair.1).seed l.coin (a t) else 0,
        H.toList.foldl (fun M t => M.put (.commit l.coin (a t) (e t)) (c (a t))) M, s)
    | .mask l i c, _ => (fun r : Fp => (v - r, M, s)) <$> rest C W (.mask l i c)
    | .open .., u => pure (u, M, s)
    | .answer l i c v' y, u => closing C Cs W M l i c v v' y u release s
    | .respond l i .., _ => (·, M, s) <$> mine (.ahead (l.at i).attempt)
  let (m, M, s) ← if O ⊆ M.who l then (fun r => (r.1 - ∑ i ∈ O, M.sent l i, r.2)) <$> total else pure (u, M, s)
  pure (m, { M with who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m) }, s)
/-- The calls of `G` in a test, which are noted like those of the adversary. -/
def Notes.reads {β : Type} (z : p.Place → Word) (n : Name) (g : (p.Place → Long) → β) : Making R Q A (β × Notes R) :=
  (fun c => (g c, (List.finRange _).foldl (fun M t => M.hear (.commit n (p.keeper (.coin n) t) (z t)) (c t)) M)) <$>
    each (p.h + 1) fun t => M.read (.commit n (p.keeper (.coin n) t) (z t))
end Making

variable (R) in
/-- Code that calls `H`, the game on ideal steps and oracles of its own. -/
abbrev Relay := Making R (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply)
def pass (x : Bytes ⊕ Call p) : Relay R (Two (fun _ => Out) Call.Reply x) := call (R := Two (Two (fun _ => Out) Call.Reply) Own.Val) (.inl x)
/-- The copy of the book reads the reply of the game, and calls `H₊` through it. -/
def echo : (x : Call p) → x.Reply → (y : Ask p) → Relay R y.Reply
  | .key, r, .key => pure r
  | .list .., r, .complete .. | .mask .., r, .mask .. => pure (r.join.getD 0)
  | .ask .., r, .verdict .. => pure r.join
  | _, _, .plus e l i => pass (.inr (.plus e l i))
  | _, _, y => pure (blank y)
/-- A call of the game, with the step of the copy. -/
def both (x : Call p) (W : Desk R) : Relay R (x.Reply × Desk R) := do
  let r : x.Reply ← pass (.inr x)
  (fun o => (r, { W with book := o.2 })) <$> (Book.step C Cs cap (W.book.Lets x) x W.book).via fun | .inl z => pass (.inl z) | .inr z => echo x r z
/-- A step with a test: the call `x` if the test holds, and else the call `no`, which has the effect of a failed test. -/
def tested (ok : Prop) (x no : Call p) (g : x.Reply → Prop) (W : Desk R) : Relay R (Prop × Desk R) :=
  if ok then (fun r => (g r.1, r.2)) <$> both C Cs cap x W else (fun r => (False, r.2)) <$> both C Cs cap no W
/-- The reply on messages: zeros in place of seeds and numbers. -/
def muted : (x : Call p) → x.Reply → x.Reply
  | .list .., r | .mask .., r => r.map (·.map fun _ => 0)
  | _, r => r
/-- A call with its message. -/
def relaying (x : Call p) (e : R.L × R.K) (W : Desk R) (M : Notes R) : Relay R ((x.Reply × Option (Message R)) × Desk R × Notes R) := do
  let (r, W) ← both C Cs cap x W
  (sends W.book e x r).elim (pure ((muted x r, none), W, M)) fun y => do
    let n := y.2.listing.coin; let i := match y.2 with | .mask _ i _ | .answer _ i .. => i | _ => 0; let rec' := W.book.records n
    let (u, M, W) ← fake C Cs W M y.1 y.2 ((rec'.map (·.seeds)).getD 0) (((rec'.bind (·.masks i)).map (·.2)).getD 0)
      (fun W => (fun r => (Option.join r.1, r.2)) <$> both C Cs cap (.ask n i) W) W
    pure ((muted x r, some ⟨y.2, u⟩), W, M)
/-- One move of the adversary on messages. -/
def relay : (x : Move R) → Desk R × Notes R → Relay R (x.Reply × Desk R × Notes R)
  | .oracle z, (W, M) => (fun v => (v, W, M.hear z v)) <$> M.read z
  | .key named, (W, M) => (fun r : Option Public × Desk R =>
      (r.1, if W.book.key = none then { r.2 with key := r.1.elim r.2.key named } else r.2, M)) <$> both C Cs cap .key W
  | .enrol a S, (W, M) => if a ∉ C ∧ W.book.key ≠ none ∧ #S = p.T then (fun u => (some u, W, M)) <$> rowsOf (.enrol S) a else pure (none, W, M)
  | .hand a b ν, (W, M) => (W.book.orders b).elim (pure (none, W, M)) fun x => if W.Ready C a b x then do
      let ν := W.naming b ν
      let (W, M) ← (List.range x.attempts).foldlM (fun (s : Desk R × Notes R) i => let n := nameOf b i
        (fun r : Option (Vec 6 Fq) × Desk R => (r.2, { s.2 with image := update s.2.image n (r.1.getD (s.2.image n)) })) <$>
          both C Cs cap (.commit n (ν.split C' n)) s.1) (W, M)
      let W := { W with named := update W.named b (some ν) }
      if ∀ i < x.attempts, nameOf b i ∈ W.book.committed then
        (fun u => (some u.1, { W with handed := insert (a, b) W.handed }, u.2)) <$> handing C Cs W M a b x
      else pure (none, W, M)
    else pure (none, W, M)
  | .take j b w c mac, (W, M) => do
    let ok ← (W.book.orders b).elim (pure False) fun x => (fun g => mac = ∑ a, g a ∧ ∀ a ∉ C, M.given b a = some (own c b x a)) <$>
      each p.M fun a => if a ∈ C then pure 0 else mine (.mac b a j (own c b x a))
    (fun r => (r.1, r.2, M)) <$> tested C Cs cap ok (.take j b w c) (.drop j b) id W
  | .seeds j n e, (W, M) => do
    let (ok, M) ← (W.book.lists j n).elim (pure (False, M)) fun o => M.reads e n (· = o.list.sealed)
    (fun r => (r.1, r.2, M)) <$> tested C Cs cap ok (.seeds j n e) (.close j n) id W
  | .answer j n i e, (W, M) => (fun r => (r.1.2, r.2)) <$> relaying C Cs cap (.answer j n i) e W M
  | .show j n i b κ, (W, M) => do
    let ok ← (W.shown j n i b).elim (pure False) fun c =>
      (· = c.2) <$> each (p.h + 1) fun t => M.read (.show c.1 (p.keeper (.attempt c.1) t) b (κ t))
    (fun r => (r.1, r.2, M)) <$> tested C Cs cap ok (.show j n i b) (.close j n) id W
  | .call (.list j n msg pairs _), (W, M) => relaying C Cs cap (.list j n msg pairs (M.found C (W.book.listing j n msg pairs))) 0 W M
  | .call x, (W, M) => if Plain x then relaying C Cs cap x 0 W M else pure ((x.refuse, none), W, M)
/-- The adversary on the ideal steps. It runs the adversary on messages once. -/
def translate {α : Type} (P' : Player R α) : Adversary p α := Prod.fst <$> aside Own.law
  (P'.serve (σ := Desk R × Notes R) (fun | .inl z, s => (·, s) <$> pass (.inl z) | .inr x, s => relay C C' Cs cap x s) ({}, {}))

/-! ## The claims -/
/-- The adversary makes at most `h` calls of `H`, `g` calls of `G` and `m` other moves. At most `u` of these are hand-offs or tests: Take, replies to List and showings. -/
def Player.Calls {α : Type} (P' : Player R α) (h g m u : ℕ) : Prop := Law.Calls Sum.isLeft P' h ∧
  Law.Calls (fun | .inr (.oracle _) => true | _ => false) P' g ∧ Law.Calls (fun | .inl _ | .inr (.oracle _) => false | _ => true) P' m ∧
  Law.Calls (fun | .inr (.hand ..) | .inr (.take ..) | .inr (.seeds ..) | .inr (.show ..) => true | _ => false) P' u
/-- The error of the layer, for at most `cap` attempts. The number `n` counts the calls of `G` by the adversary and in tests. The terms pay for guesses of seeds, tokens and MACs, second preimages,
guesses of the lock keys, one for each attempt, and collisions of commitments. -/
def layer (p : Profile) (cap g u : ℕ) (ε ε' : ℝ) : ℝ := let n : ℝ := g + (p.h + 1) * u
  (2 * n + u + cap + 1) * ε + cap * ε' + (n + 1) ^ 2 * bits 511
/-- The premises: a profile and rings in bounds, a set `C⁺ ⊇ C` of `h` helpers, and fewer than `T` corrupt holders. -/
structure Fine (R : Rings p) (ε ε' : ℝ) : Prop where (ok : p.Ok) (rings : R.Ok ε ε') (sub : C ⊆ C') (card : #C' = p.h) (few : #Cs < p.T)
/-- An event on the key, the output, nonces and kits, the stored key, the views on which signers have called and the signed messages. It may call `H`. -/
abbrev Event (p : Profile) (α : Type) := Key → α → MoulinTables.Vault p.helpers → Option Public → (p.Holder → Set (View p)) → List Bytes → P Prop
/-- The event at the end of a run on messages, and of a run on the ideal steps. -/
def onWire {α : Type} (E : Event p α) (P' : Player R α) : P Prop := do
  let key ← sample (ideal Stock.key); let r ← run C C' Cs cap key P'
  E key r.1 r.2.2.items r.2.1.book.key r.2.1.book.called r.2.1.book.signed
def onSteps {α : Type} (E : Event p α) (A : Adversary p α) : P Prop := do
  let key ← sample (ideal Stock.key); let r ← (around C Cs cap A).serve (keeper key) {}
  E key r.1.1 r.2.items r.1.2.key r.1.2.called r.1.2.signed
/-- **Lemma 2, for each such event.** -/
def Realizes : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (α : Type) (E : Event p α) (P' : Player R α)
  (h g m u : ℕ) (ε ε' : ℝ), Fine C C' Cs R ε ε' → P'.Calls h g m u →
  Pr (onWire C C' Cs cap E P') ≤ Pr (onSteps C Cs cap E (translate C C' Cs cap P')) + layer p cap g u ε ε'
/-- **On messages a signer answers only after true numbers and refusals at all earlier positions,** but for the error of the layer (a part of Lemma 3 (a)). -/
def RarelyLate : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (α : Type) (P' : Player R α)
  (h g m u : ℕ) (ε ε' : ℝ), Fine C C' Cs R ε ε' → P'.Calls h g m u →
  Pr (onWire C C' Cs cap (fun key _ V _ called _ => pure (Late key V called)) P') ≤ layer p cap g u ε ε'
/-- **On messages a signer masks only on a complete list, and all mask under one pick,** but for the same error (a further part of Lemma 3 (a)). No event reads seeds, so the
clause on lists with `⊥`, which is the binding of the coin, is claimed on the ideal steps alone (`InOrder`). On messages it enters through the bound on forgery. -/
def RarelyEarly : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (α : Type) (P' : Player R α)
  (h g m u : ℕ) (ε ε' : ℝ), Fine C C' Cs R ε ε' → P'.Calls h g m u →
  Pr (onWire C C' Cs cap (fun _ _ _ _ called _ => pure (Early Cs called)) P') ≤ layer p cap g u ε ε'
/-- **A forger on messages gives a forger on the ideal steps.** -/
def Translates : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (P' : Player R (Bytes × Sig))
  (h g m u : ℕ) (ε ε' : ℝ), Fine C C' Cs R ε ε' → P'.Calls h g m u →
  Pr (game C C' Cs cap P') ≤ Pr (OutsideTables.game C Cs cap (translate C C' Cs cap P')) + layer p cap g u ε ε'
/-- The translator makes at most `h + 34 m` calls of `H` and `3 m + most · u` calls of the game. -/
def TranslatorCalls : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (α : Type) (P' : Player R α)
  (h g m u : ℕ), P'.Calls h g m u → (translate C C' Cs cap P').Calls (h + 34 * m) (3 * m + p.most * u)
/-- **The theorem on messages,** for one key, over ideal key generation and batches, and in numbers. -/
def UnforgeableOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (P' : Player R (Bytes × Sig))
  (h g m u : ℕ) (ε ε' a : ℝ), Fine C C' Cs R ε ε' → cap ≤ 2 ^ 65 → P'.Calls h g m u →
  let h' := h + 34 * m; let m' := 3 * m + p.most * u; let y := endTerm C Cs cap (translate C C' Cs cap P') h' m'
  Pr (game C C' Cs cap P') ≤ layer p cap g u ε ε' + m' * bits 256 + floor cap h' m' + smoothFactor ^ (3 * cap) * Real.exp (cap * Row.three.loss) * y ^ (1 - 1 / 256 : ℝ) ∧
  Pr (game C C' Cs cap P') ≤ layer p cap g u ε ε' + m' * bits 256 + floor cap h' m' + 2 ^ (0.19 + a / 256) * max y (bits a)
/-- **The premises can hold,** at the fields of proofs/outside-tables.md for `ℓ = 256`, for each size of its Table 2 and each `T ≤ N`. -/
def SomeRings : Prop := ∀ M h κ N T : ℕ, 1 ≤ κ → 2 * h + κ ≤ M → M ≤ 25 → 1 ≤ T → T ≤ N → ∃ (p : Profile) (R : Rings p) (C' : Finset p.Helper),
  p.M = M ∧ p.h = h ∧ p.N = N ∧ p.T = T ∧ R.κ = κ ∧ p.seeds + 1 = M.choose h ∧ p.rank = Moulin.ranked ∧ Fintype.card R.K = 2 ^ 256 ∧
  Fintype.card R.L = MoulinTables.prime ^ 4 ∧ Fintype.card R.Tok = MoulinTables.prime ^ 6 ∧ Fine ∅ C' ∅ R (bits 256) (1 / MoulinTables.prime ^ 4)
/-- **The added terms in numbers.** Take the fields of proofs/outside-tables.md, at most 12 corrupt helpers and batches under `2^19` items. At `2^128` calls of
`G`, `2^128` other moves, among them
the calls of `H₊`, `2^100` hand-offs and tests and `2^65` attempts, the layer and the guesses of a coin add under `2^-125`. This is below the floor from `2^34`
attempts on, and the floor is `2^-94` at `2^65`. At these counts `TranslatorCalls` and `ForgerCalls` allow the forger about `2^139` calls of the hash. `Work/Statement` has a finer count. -/
def LayerNumbers : Prop := ∀ (p : Profile) (cap g m u : ℕ), p.h ≤ 12 → p.most ≤ 2 ^ 19 → cap ≤ 2 ^ 65 → g ≤ 2 ^ 128 → m ≤ 2 ^ 128 → u ≤ 2 ^ 100 →
  layer p cap g u (bits 256) (1 / MoulinTables.prime ^ 4) + (3 * m + p.most * u : ℕ) * bits 256 ≤ bits 125

end OutsideTables.Wire

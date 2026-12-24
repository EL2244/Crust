import Ml87.Glaze.Joined.Proof.Pool.Base
-- A copy of `Glaze.Joined.Proof.Pool.Defs` at the constants of ML-DSA-87.
/-! # The pool in layers: coins, seats and the caller -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Glaze.Game.Hybrid (Paid Ends odds)
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ))

/-! ## The coins -/
inductive CoinOp (Γ : Setting)
  | net (x : Late.Net Γ) | own (i : Party Γ.ρ) (x : Run Γ) | touch (i : Party Γ.ρ) (id : Sid) (l : Party Γ.ρ) (g : ℕ)
  | share (i : Party Γ.ρ) (id : Sid) (n : ℕ) | link (i : Party Γ.ρ) (id : Sid) (lam : Columns) | tie (i : Party Γ.ρ) (id : Sid) (shift : Four)
abbrev CoinOp.Ans : CoinOp Γ → Type
  | net x => x.Reply | touch .. => Unit | own _ x => x.Ans | share .. => Score | link .. => ℕ → Four | tie .. => Four
/-- `lam` holds the columns on which a member linked, `tied` the members that sent their ties, and `real` the shares that the check would deal, short of known pads. -/
structure CoinSt (Γ : Setting) where
  (coins : Sid → Option (Late Γ) := fun _ => none) (lam : Sid × Party Γ.ρ → Option Columns := fun _ => none) (tied : Set (Sid × Party Γ.ρ) := ∅)
  (real : Sid × ℕ → Option (Party Γ.ρ → Score) := fun _ => none)
/-- Uniform shares of the coin of attempt `n` among the honest members, which sum to the coin less the part that the network named. -/
def sharing (p : Late Γ) (n : ℕ) : PMF (Party Γ.ρ → Score) := do
  let E ← p.order.line.coin
  given (Common.unif _) fun u => ∑ l ∈ p.set \ C, u l = E.1 - ((p.due.getD 0) (n / 4)).1 (Fin.ofNat _ n)
section
variable {Q : Type} {R : Q → Type}
def padCall (x : PadOp Γ) : Prog (PadOp Γ ⊕ Q) (Two (fun _ => Quartet) R) Quartet := call (R := Two (fun _ => Quartet) R) (.inl x)
/-- The pads that the honest member `i` shares with other honest members. -/
def part (S : Finset (Party Γ.ρ)) (id : Sid) (i : Party Γ.ρ) (g : ℕ) : Prog (PadOp Γ ⊕ Q) (Two (fun _ => Quartet) R) Quartet :=
  signed (S \ C) i <$> forMembers ((S \ C).erase i) 0 fun l => padCall (id, i, l, g)
/-- A call of the session by a member. An honest member vouches only after its seal and on the columns of its links, and at the pass it gets the links of its shares alone. -/
def owning (i : Party Γ.ρ) (s : CoinSt Γ) : (x : Run Γ) → PMF (x.Ans × CoinSt Γ)
  | .vouch id v => if i ∈ C ∨ s.lam (id, i) = some v.lam ∧ ∀ p ∈ s.coins id, i ∈ p.sealed then ((late Γ).own (· ∈ C) i (.vouch id v) s.coins).map fun r => (r.1, { s with coins := r.2 }) else .pure ((), s)
  | .passed id => .pure (((s.coins id).bind fun p => (p.vouched i).bind fun _ => p.shares).map fun u g => if i ∈ C then u i g else (0, linkOf ((s.lam (id, i)).getD 0) (u i g).1 (u i g).2), s)
  | x => ((late Γ).own (· ∈ C) i x s.coins).map fun r => (r.1, { s with coins := r.2 })
/-- With `split`, the shares of coins that enter scores are dealt apart from the session, and a tie is the mask alone. -/
def coinLayer (split : Bool) : (x : CoinOp Γ ⊕ Q) → CoinSt Γ → Prog (PadOp Γ ⊕ Q) (Two (fun _ => Quartet) R) (Two CoinOp.Ans R x × CoinSt Γ)
  | .inr x, s => (·, s) <$> call (R := Two (fun _ => Quartet) R) (.inr x)
  | .inl (.net x), s => (fun r => (r.1, { s with coins := r.2 })) <$> sample ((late Γ).net (· ∈ C) x s.coins)
  | .inl (.own i x), s => sample (owning C i s x)
  | .inl (.touch i id l g), s => (fun _ => ((), s)) <$> padCall (id, i, l, g)
  | .inl (.share i id n), s => (s.coins id).elim (pure (0, s)) fun p => p.shares.elim (pure (0, s)) fun u =>
      if i ∈ p.set \ C ∧ n < p.order.size then
        if split then (fun r => (r.1 i, { s with real := r.2 })) <$> cell s.real (id, n) (sample (sharing C p n))
        else (fun c => ((u i (n / 4) + c).1 (Fin.ofNat _ n), s)) <$> part C p.set id i (n / 4)
      else pure (0, s)
  | .inl (.link i id lam), s => (s.coins id).elim (pure (0, s)) fun p =>
      if i ∈ p.set \ C ∧ s.lam (id, i) = none then
        (fun c => (padWith 0 fun g => linkOf lam (c g).1 (c g).2, { s with lam := update s.lam (id, i) (some lam) })) <$>
          each p.order.quartets fun g => part C p.set id i g
      else pure (0, s)
  | .inl (.tie i id shift), s => if (id, i) ∉ s.tied then
      (fun c => (c.2 + if split then 0 else shift, { s with tied := insert (id, i) s.tied })) <$> padCall (id, i, i, 0) else pure (0, s)
end

/-! ## The upper layer -/
abbrev Low (Γ : Setting) := Prog (CoinOp Γ ⊕ Rest Γ) (Two CoinOp.Ans Rest.Ans)
def coin (x : CoinOp Γ) : Low Γ x.Ans := call (R := Two CoinOp.Ans Rest.Ans) (.inl x)
def keyed (x : KeyOp Γ) : Low Γ x.Ans := call (R := Two CoinOp.Ans Rest.Ans) (.inr (.inl x))
def sec (x : SecOp Γ) : Low Γ x.Ans := call (R := Two CoinOp.Ans Rest.Ans) (.inr (.inr (.inl x)))
def toss (x : TossOp Γ) : Low Γ x.Ans := call (R := Two CoinOp.Ans Rest.Ans) (.inr (.inr (.inr x)))
/-- A public call of an oracle of the pool goes to the part that holds it. -/
def oracle : (z : Ora₂ Γ) → Low Γ z.Ans
  | .tossCommit id i s => sec (.ask ((id, i), s))
  | .pads key id a b g => keyed (.pub (.pads key id a b g))
  | z => toss (.ask z)
/-- A round with no coins, pads, masks or secrets in it. It holds the pads shared with cheaters, the parts of links that it sent, its shares of the links, its entries and their `κ`. -/
structure Seat (Γ : Setting) extends Round Γ where
  (known : ℕ → Quartet := 0) (sent mine : ℕ → Four := 0) (entries : ℕ → Option Entry := fun _ => none) (key : Fin 128 → ℤ := 0)
/-- Honest nodes bind nothing on this board. `clash` says that an honest node was in use before, and `tr` is the first hash of the key that came. -/
structure Up (Γ : Setting) where
  (seats : Party Γ.ρ → Sid → Option (Seat Γ) := fun _ _ => none) (board : Board Γ := {})
  (lists : Sid → Option (Party Γ.ρ → Listed) := fun _ => none) (joins : List (Sid × Order Γ) := []) (clash : Prop := False) (tr : Option Bytes := none)
def Up.sit (s : Up Γ) (i : Party Γ.ρ) (id : Sid) (p : Seat Γ) : Up Γ := { s with seats := update s.seats i (update (s.seats i) id (some p)) }
/-- The node is bound, or a statement was proved on it. -/
def Used (z : Board Γ) (r : Node Γ) : Prop := z.bound r ≠ none ∨ ∃ x, z.proved (r, x) ≠ none
/-- By how much the values of block `b` of member `l` miss those of its key block. -/
def gapAt (z : Board Γ) (id : Sid) (L : Party Γ.ρ → Listed) (l : Party Γ.ρ) (b : ℕ) : Option ((Fin 128 → Score) × Four) := do
  let y ← (z.bound (id, l, b, (L l).nodes.getD b 0)).join; let x ← (z.keyed (id, l, (L l).key)).join
  pure (y.2.hat - hat x.2.1, y.2.ν - x.2.2)
inductive Mid (Γ : Setting)
  | ora (z : Ora Γ) | key (a b : Party Γ.ρ) | mask (a b : Party Γ.ρ) (label : Dig) | ora₂ (z : Ora₂ Γ)
  | ideal (c : Option (Party Γ.ρ)) (x : Late.Net Γ ⊕ Ask₂ Γ) | ask (i : Party Γ.ρ) (marked : Party Γ.ρ → Bool) (x : Ask Γ)
  | pool (i : Party Γ.ρ) (tr : Bytes) (id : Sid) (x : In₂ Γ) | look (i : Party Γ.ρ) (id : Sid)
abbrev Mid.Ans : Mid Γ → Type
  | ora z => z.Ans | key .. => B32 | mask .. => Response | ora₂ z => z.Ans | ideal _ x => Option ((late Γ).Ans x) | ask _ _ x => x.Ans
  | pool .. => Option (Said₂ Γ) | look .. => Option (Listed × Trial)
/-- A call of the board. -/
def posting (c : Option (Party Γ.ρ)) (x : Post Γ) (s : Up Γ) : Low Γ (x.Ans × Up Γ) :=
  (fun r => (r.1, { s with board := r.2 })) <$> sample (board (fun _ => ν) (· ∈ C) c x s.board)
/-- The calls of the check at the honest party `i`. -/
def asking (Qa : ℕ) (i : Party Γ.ρ) (marked : Party Γ.ρ → Bool) : (x : Ask Γ) → Up Γ → Low Γ (x.Ans × Up Γ)
  | .join id S B, s => if ∑ p ∈ insert (id, B) s.joins.toFinset, p.2.size ≤ Qa ∧ B.blocks ≠ 0 ∧ s.seats i id = none then do
      let some _ ← coin (.own i (.take id S B.bare)) | pure (false, s)
      let r ← each B.quartets fun g => forMembers (S.erase i) 0 fun l =>
        if l ∈ C then keyed (.known id i l g) else (fun _ => 0) <$> coin (.touch i id l g)
      pure (true, { s.sit i id { set := S, order := B, coins := 0, late := true, known := padWith 0 fun g => signed S i (r g) } with joins := (id, B) :: s.joins })
    else pure (false, s)
  | x, s => match x, s.seats i x.pool with
    | .enter id e, some p => if p.step = 0 then do
        coin (.touch i id i 0)
        let r ← posting ν C (some i) (.commit id p.order.blocks 0 0 fun _ => none) s
        let own : Listed := ⟨r.1.1, r.1.2, ← sec (.make (id, i))⟩
        pure ((), { r.2.sit i id { p with step := 1, own, entries := fun n => (e n).map (·.entry), key := (e 0).elim 0 (·.entry.κ) } with
          clash := s.clash ∨ ∃ b, ∃ d ∈ own.nodes[b]?, Used s.board (id, i, b, d) })
      else pure ((), s)
    | .tag _, some p => pure (if p.step = 5 then some (p.seed, p.lam) else none, s)
    | .spin _ b, some p => if p.step = 5 then do
        let w ← oracle (.turn p.seed i b); let δ ← each p.order.K fun k => oracle (.shifts p.seed i (p.order.number b k))
        pure (some fun _ => (w, padWith 0 δ), s)
      else pure (none, s)
    | .share id n, some p => if p.step = 5 then (fun E => (some (E + (p.known (n / 4)).1 (Fin.ofNat _ n)), s)) <$> coin (.share i id n) else pure (none, s)
    | .link _ g, some p => pure (if p.step = 5 then p.links[g]?.map (·, fun _ => p.mine g) else none, s)
    | .prove id x r, some p => if p.step = 5 then do
        let claim ← p.toRound.claim oracle x; let E ← coin (.share i id x.n)
        let ok := (∃ y, s.board.bound (p.toRound.node id i x.n) = some (some (some i, y))) ∧ x.link = p.mine (x.n / 4) ∧
          ∃ e ∈ p.entries x.n, e.Proves p.order.line claim.w x.pick.2 r (x.o - (E + (p.known (x.n / 4)).1 (Fin.ofNat _ x.n)))
        let t ← if ok then sample ν else pure none
        let s := s.sit i id { p with trial := t.getD 0 }
        pure (t.isSome, if t = none then s else { s with board.proved := update s.board.proved (p.toRound.node id i x.n, claim.shown) (some 0) })
      else pure (false, s)
    | .check id x, some p => if p.step = 5 ∧ ¬ marked x.who then
        (fun claim => (s.board.proved (p.toRound.node id x.who x.n, claim.shown) ≠ none, s)) <$> p.toRound.claim oracle x
      else pure (false, s)
    | x, _ => pure (x.refuse, s)
/-- When a list is complete, its toss is set. -/
def completing (tr : Bytes) (id : Sid) (p : Seat Γ) (s : Up Γ) : Low Γ (Up Γ) := do
  let seen ← sec .seen
  if h : s.lists id = none ∧ (∀ l ∈ p.set \ C, ∃ p' ∈ s.seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) ∧
      ∃ sd : Party Γ.ρ → B32, ∀ l ∈ p.set, seen ((id, l), sd l) = some (p.lines l).commit then do
    toss (.fix id tr p.order (onSet p.set p.lines) (onSet p.set h.2.2.choose) fun l b => if l ∈ p.set ∩ C then gapAt s.board id p.lines l b else none)
    pure { s with lists := update s.lists id (some p.lines) }
  else pure s
/-- The board once the lists of all members are accepted. -/
def accepting (z : Board Γ) (id : Sid) (S : Finset (Party Γ.ρ)) (L : Party Γ.ρ → Listed) : Board Γ := { z with
  bound := fun r => if r.1 = id ∧ r.2.1 ∈ S ∧ (L r.2.1).nodes[r.2.2.1]? = some r.2.2.2 then (z.bound r).or (some none) else z.bound r
  keyed := fun r => if r.1 = id ∧ r.2.1 ∈ S ∧ r.2.2 = (L r.2.1).key then (z.keyed r).or (some none) else z.keyed r }
/-- Toss, Link, Check and the end of the final check in the pool `id` at the honest party `i`. The name of the pool in the input is not read. -/
def pooling (i : Party Γ.ρ) (tr : Bytes) (id : Sid) (p : Seat Γ) (s : Up Γ) : In₂ Γ → Low Γ (Option (Said₂ Γ) × Up Γ)
  | .toss _ lines => if p.step = 1 ∧ lines i = p.own ∧ ∀ l ∈ p.set, (lines l).nodes.length = p.order.blocks then do
      let _ ← forMembers p.set () fun l => sec (.accept (id, l) (lines l).commit)
      coin (.own i (.seal id (onSet p.set lines)))
      let secret ← sec (.show (id, i)); let p := { p with step := 2, lines }
      (some (.secret secret), ·) <$> completing C tr id p { s.sit i id p with board := accepting s.board id p.set lines }
    else (none, ·) <$> completing C tr id p s
  | .link _ secrets => do
    let cms ← forMembers p.set 0 fun l => oracle (.tossCommit id l (secrets l))
    if p.step = 2 ∧ ∀ l ∈ p.set, cms l = (p.lines l).commit then
      let seed ← oracle (.toss tr p.order.sn id (onSet p.set p.lines) (onSet p.set secrets)); let lam ← oracle (.link seed)
      let Υ : Tie ← oracle (.tie seed i)
      if ∃ x, s.board.keyed (id, i, p.own.key) = some (some (some i, x)) then
        coin (.own i (.open id (onSet p.set secrets) lam))
        let tie ← coin (.tie i id (Υ *ᵥ hat p.key)); let t ← coin (.link i id lam)
        let sent (g) := t g + linkOf lam (p.known g).1 (p.known g).2
        pure (some (.links ((List.range p.order.quartets).map sent) tie), { s.sit i id { p with step := 3, secrets, seed, lam, tie, sent } with
          board.tied := insert ((id, i, p.own.key), ⟨seed, Υ, tie⟩) s.board.tied })
      else pure (none, s)
    else pure (none, s)
  | .check _ links ties marked => if p.step = 3 ∧ ties i = p.tie ∧ links.length = p.order.quartets then do
      let ok ← forMembers (before p.set i) true fun l => if marked l then pure false else
        (fun Υ : Tie => decide (((id, l, (p.lines l).key), (⟨p.seed, Υ, ties l⟩ : KeyClaim)) ∈ s.board.tied)) <$> oracle (.tie p.seed l)
      if ∀ l, ok l then
        coin (.own i (.vouch id ⟨onSet p.set p.lines, onSet p.set p.secrets, p.lam, links, onSet p.set ties⟩))
        pure (some (.inner .done), s.sit i id { p with step := 4, links, ties })
      else pure (none, s)
    else pure (none, s)
  | .ready _ => if p.step = 4 then
      (·.elim (none, s) fun u => (some (.inner .done), s.sit i id { p with step := 5, mine := fun g => (u g).2 + p.sent g })) <$> coin (.own i (.passed id))
    else pure (none, s)
  | _ => pure (none, s)
def upper (Qa : ℕ) : (x : Mid Γ) → Up Γ → Low Γ (x.Ans × Up Γ)
  | .ora z, s => (·, s) <$> keyed (.ora z)
  | .key a b, s => (·, s) <$> keyed (.key a b)
  | .mask a b label, s => (·, s) <$> keyed (.mask a b label)
  | .ora₂ z, s => (·, s) <$> oracle z
  | .ideal c x, s => if ∀ i ∈ c, i ∈ C then match x with
      | .inl x => (some ·, s) <$> coin (.net x)
      | .inr (.inl x) => c.elim (pure (some x.refuse, s)) fun i => (some ·, s) <$> coin (.own i x)
      | .inr (.inr x) => (fun r => (some r.1, r.2)) <$> posting ν C c x s
    else pure (none, s)
  | .ask i marked x, s => if i ∉ C then asking ν C Qa i marked x s else pure (x.refuse, s)
  | .pool i tr id x, s => if i ∉ C then (s.seats i id).elim (pure (none, s)) fun p =>
      pooling C i (s.tr.getD tr) id p { s with tr := some (s.tr.getD tr) } x else pure (none, s)
  | .look i id, s => pure ((s.seats i id).map fun p => (p.own, p.trial), s)
/-- What a call of the upper layer costs. The calls whose number grows with the size of a pool are bounded by the cap. -/
def cost : Mid Γ → ℕ
  | .ora (.mask ..) | .mask .. | .ora₂ _ | .ideal .. => 1
  | .ask _ _ (.prove ..) | .ask _ _ (.check ..) => 4
  | .ask _ _ (.join ..) | .ask _ _ (.enter ..) => 32
  | .pool .. => 64
  | .ask _ _ (.spin ..) => 512
  | _ => 0
/-- The end of a run: the result, and the states of the layers. -/
abbrev End (Γ : Setting) (α : Type) := ((α × Up Γ) × CoinSt Γ) × BaseSt Γ
/-- A run of `D` over the layers, with the three switches. -/
def run {α : Type} (Qa : ℕ) (priv set split : Bool) (D : Prog (Mid Γ) Mid.Ans α) : PMF (End Γ α) :=
  (Common.unif (Party Γ.ρ → Party Γ.ρ → B32)).bind fun K =>
    lawWith (base C priv set) ((D.serve (upper ν C Qa) {}).serve (coinLayer C split) {}) ({ K := K }, {}, {})

/-! ## The caller -/
/-- A program on the upper layer and on `H`. -/
abbrev Top (Γ : Setting) := Prog (Mid Γ ⊕ Bytes) (Two Mid.Ans fun _ => Out)
def mid (x : Mid Γ) : Top Γ x.Ans := call (R := Two Mid.Ans fun _ => Out) (.inl x)
def hash (x : Bytes) : Top Γ Out := call (R := Two Mid.Ans fun _ => Out) (.inr x)
/-- `operate`, with masks under handles. The pair keys in the vault are not read. -/
def operating (k : Public) (i : Party Γ.ρ) (marked : Party Γ.ρ → Bool) : (x : Op Γ) → Vault Γ → Top Γ (x.Ans × Vault Γ)
  | .respond id S n _ label x .., s => (fun r => (modp ((s.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) x.2 (s.key.share S i) + r, s)) <$>
      masks (fun l => mid (.mask i l label)) S i
  | x, s => (operate k i x s).via fun | .inl (.inl y) => hash y | .inl (.inr z) => mid (.ora z) | .inr a => mid (.ask i marked a)
abbrev Own (Γ : Setting) := Ledger Γ × Vault Γ
def within (k : Public) (i : Party Γ.ρ) (run : ℕ) (marked : Party Γ.ρ → Bool) (x : Command (types Γ) ⊕ In Γ) (s : Own Γ) :
    Top Γ (Said Γ × Own Γ) := (fun r => (r.1.1, r.1.2, r.2)) <$> (control k i run x s.1).serve (operating k i marked) s.2
/-- `step₂`, through the upper layer. -/
def stepping (k : Public) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : Own Γ) : Top Γ (Said₂ Γ × Own Γ) :=
  let plain (x) := (fun r => (Said₂.inner r.1, r.2)) <$> within k i run (fun _ => true) x s
  let pool (id : Sid) (x : In₂ Γ) : Top Γ (Said₂ Γ × Own Γ) := do
    if (← mid (.look i id)) = none then pure (.inner .refused, s) else
      (·.getD (.inner .refused), s) <$> mid (.pool i (take 64 (← hash k.pk.encode)) id x)
  match x with
  | .inl t => plain (.inl t)
  | .inr (.list id S B) => if B.blocks = 0 ∨ #S ≠ B.line.T' ∨ 2 ^ 17 ≤ B.size then pure (.inner .refused, s) else do
    let r ← within k i run (fun _ => true) (.inr (.join id S B)) s
    if r.1 = .done then (fun v => (.listed (v.elim 0 (·.1)), r.2)) <$> mid (.look i id) else pure (.inner .refused, r.2)
  | .inr (.toss id x) => pool id (.toss id x) | .inr (.link id x) => pool id (.link id x) | .inr (.check id x y z) => pool id (.check id x y z)
  | .inr (.ready id) => do let _ ← pool id (.ready id); plain (.inr (.ready id))
  | .inr (.commit id b) => plain (.inr (.commit id b))
  | .inr (.reveal id b e) => plain (.inr (.reveal id b e))
  | .inr (.score id b picks) => plain (.inr (.score id b picks))
  | .inr (.prove id b n sum path seeds os) => do
    let r ← within k i run (fun _ => true) (.inr (.prove id b n sum path seeds os)) s
    match r.1 with
    | .proved ℓ => (fun v => (.proved ℓ (v.elim 0 (·.2)), r.2)) <$> mid (.look i id)
    | y => pure (.inner y, r.2)
  | .inr (.answer id b ls marked) => (fun r => (.inner r.1, r.2)) <$> within k i run marked (.inr (.answer id b ls)) s
def oracles : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → Top Γ (Hashes₂ Γ y)
  | .inl x => hash x | .inr (.inl z) => mid (.ora z) | .inr (.inr z) => mid (.ora₂ z)
def calling (Qa Qs : ℕ) (k : Public) : (x : Move (pooled Γ ν)) → Log (pooled Γ ν) × (Party Γ.ρ → Own Γ) →
    Top Γ (x.Reply × Log (pooled Γ ν) × (Party Γ.ρ → Own Γ))
  | .oracle y, g => (·, g) <$> oracles y
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => (·, g) <$> mid (.ideal c x)
  | .step i run x, g => if i ∉ C ∧ (model₂ Γ _ _ Qa Qs).allows g.1 i run x ∧ (x.isLeft → ∀ t, ¬ g.1.Started i run t) then
      (fun r => (some (r.1, []), g.1.add (.step i run x r.1 []), update g.2 i r.2)) <$> stepping k i run x (g.2 i)
    else pure (none, g)
/-- The game from the deal on, with its verdict. -/
def playing (Qa Qs : ℕ) (A : Adversary (pooled Γ ν) (Forgery (types Γ))) (a : Rho × Mat) (d : Deal Γ.ρ) : Top Γ Prop := do
  let k : Public := (a, image a.2 d.secret); let pub := (k, d.estimate ∅)
  let K ← each _ fun i => each _ fun l => mid (.key i l)
  let (f, g) ← (A (pub, fun i => if i ∈ C then some ((k, {}, { key := d.heldBy i, pair := K i }), fun _ => none) else none)).serve
    (calling ν C Qa Qs k) (⟨pub, C.toList.map .corrupt⟩, fun i => ({}, { key := d.heldBy i, pair := 0 }))
  ((model₂ Γ _ _ Qa Qs).unapproved 0 f ⟨g.1, fun i => (dealt k d 0 i, fun _ => none), fun _ => none, {}⟩).via oracles
def caller (Qa Qs : ℕ) (A : Adversary (pooled Γ ν) (Forgery (types Γ))) : Prog (Mid Γ) Mid.Ans Prop :=
  aside (fun _ => Common.unif Out) do
    playing ν C Qa Qs A (← sample (Common.unif (Rho × Mat))) (← sample (given (deal Γ.ρ) Γ.Δ.pass))

end Glaze.Game.Joined.Hybrid

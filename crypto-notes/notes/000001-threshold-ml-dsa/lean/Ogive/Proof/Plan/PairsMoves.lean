import Ogive.Proof.Plan.PairsCode
/-! # Two pairs: the chain and the moves on names

If flat holds, a party of B sends uniform strings for dead places, as the front does. -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Finset Function Common
open Ogive.Front (Shadow Inner AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α : Type}
abbrev Place := ℕ × Attempt × Pick
/-- Puts the body number m, if it is sent, and the slot number used, if it is filled. -/
def put (out : Bodies) (m used : ℕ) (sent full flag : Bool) (pad : ZMod 2 × Key) (key : Key) (slot : Slot) : Bodies :=
  (fun e => if sent ∧ e.val = m then (if flag then 1 else 0) + pad.1 else out.1 e, fun e => if sent ∧ e.val = m then key + pad.2 else out.2.1 e,
    fun e => if full ∧ e.val = used then slot else out.2.2 e)
section Steps
variable (flat : Bool) (A : Mat) (t : Vec 6 Fq) (rest : Pair) (i : Γ.Party) (pid : Hash) (S : Seats slots Γ) (k : Keeper slots Γ) (p : Fin 4) (x : Key) (w : ℕ)

/-! ## A party of A -/
def bodiesA : List Place → ℕ → ℕ → Bodies → Chain → Code slots Γ (Bodies × Chain)
  | [], _, _, out, c => pure (out, c)
  | y :: l, m, used, out, c => do
    let sent : Bool := w = 0 ∨ used < w
    let (flag, z) ← run (tested S A (fun _ => rest) (groupOf p) y.2.1 y.2.2.c)
    mark (.bit c.d y.1 flag)
    let pad ← run (H (.body c.ch (S p) x)); let key ← via pid S p x (.key c.d y.1 flag)
    let shown ← run do H (.shows c.ch (← keys pid S (groupOf p) c.d y.1 true))
    let cover ← run (H (.slot c.ch shown (S p) x))
    let ch ← run do H (.chain c.ch flag (← if flag then keys pid S (groupOf p) c.d y.1 false else pure 0))
    let full : Bool := 0 < w ∧ sent ∧ flag
    bodiesA l (m + 1) (if full then used + 1 else used) (put out m used sent full flag pad key (pack20 (partOf p z) + cover))
      { c with ch := ch, kept := update c.kept y.1 (some ⟨shown, flag, sent, y.2.1, y.2.2⟩) }
def enterA (d₁ : Hash) : Option Chain → Option (Fin 2 → Key) → OptionT (Code slots Γ) (Option (Key × Key) × Chain)
  | none, some coin => do
    test (coin (groupOf p) = (← OptionT.lift (run (coinOf pid S d₁ (groupOf p)))))
    OptionT.lift do
      let d ← run (H (.opened d₁ coin))
      mark (.home d pid S); mark (.side d true)
      pure (some (← run (stream pid S (groupOf p) (.mate d (S p))), ← via pid S p x (.start d)), ⟨coin, d, ← run (begin pid S (groupOf p) d), 0, fun _ => none⟩)
  | some c, none => pure (none, c)
  | _, _ => failure
def flagsA (d₁ : Hash) (start n : ℕ) (coin : Option (Fin 2 → Key)) :
    Code slots Γ (Option (Option (Key × Key) × Bodies) × Keeper slots Γ) := orElse (k.setList d₁ none) do
  let l ← need (k.lists d₁); let P ← need (k.pools l.pid); let x := P.more.string.getD 0
  test (start = l.more.chain.elim 0 (·.done) ∧ 1 ≤ n ∧ start + n ≤ l.places.length ∧ (slots → n = l.places.length))
  OptionT.lift (seated i l.pid P.S P.p)
  let (first, c) ← enterA l.pid P.S P.p x d₁ l.more.chain coin
  OptionT.lift do
    let places ← run (picks A t d₁ l c.coin start n)
    let (out, c) ← bodiesA A rest l.pid P.S P.p x l.more.w places 0 0 (← run (filled l.pid P.S P.p x c.d places.length l.more.w)) c
    pure ((first, out), k.setList d₁ (some { l with more.chain := some { c with done := start + n } }))
def callA (d₁ : Hash) (n : ℕ) (value : Key) : Pairs.Code slots Γ (Option (Option Resp) × Keeper slots Γ) := orElse (k.setList d₁ none) do
  let l ← need (k.lists d₁); let P ← need (k.pools l.pid); let y ← need (l.more.chain.bind (·.kept n))
  test (y.sent ∧ value = y.shown ∧ y.flag)
  let z ← up (tested P.S A (fun _ => rest) (groupOf P.p) y.x y.pick.c)
  pure (if slots then none else some (partOf P.p z.2), (k.setList d₁ none).release (l.places.drop (n + 1)))

/-! ## A party of B -/
/-- The state of a Flags: the slots used, what is sent, the chain and the names. -/
structure Run where (used : ℕ) (out : Bodies) (c : Chain) (node : Option Node) (sym : ℕ → Option (Hash ⊕ Node)) (gone : ℕ → Option Kept)
/-- The response of B at a place that it passed. -/
def response (y : Attempt) (c : Rime.Challenge) : Code slots Γ (Vec 5 ℤ) := do
  mark (.seat y.pid S); mark (.frees y.pid y.j c); op (.look (.resp y.pid S y.j c))
/-- At a live place that B passed: the showing if it is open, the cover of the slot, and the next chain value if it is open. -/
def passed (c : Chain) (y : Place) (full : Bool) : Code slots Γ (Option Key × Slot × Option Hash) := do
  let other ← (·.1) <$> run (tested S A (fun _ => rest) (hidden Γ + 1) y.2.1 y.2.2.c)
  mark (.bit c.d y.1 other); mark (.link c.ch c.d y.1)
  if other then do
    let shown ← run (H (.shows c.ch (← pairOf pid S (.key c.d y.1 true))))
    pure (some shown, ← run (H (.slot c.ch shown (S p) x)), none)
  else do
    let cover ← if full then op (.get (.slo pid S c.d (.inl c.ch) y.1 p x)) else pure (0 : Slot)
    pure (none, cover, some (← run (H (.chain c.ch true (← pairOf pid S (.key c.d y.1 false))))))
def alive (live : List Bool) : List Place → ℕ → Run → Code slots Γ Run
  | [], _, r => pure r
  | y :: l, m, r => do
    check (r.node = none ∧ y.1 < 64)
    let sent : Bool := w = 0 ∨ r.used < w; let flag := live.getD y.1 false; let full : Bool := 0 < w ∧ sent ∧ flag
    let pad ← run (H (.body r.c.ch (S p) x)); let key ← via pid S p x (.key r.c.d y.1 flag)
    let z ← if flag then response S y.2.1 y.2.2.c else pure 0
    let (shown, cover, ch) ← if flag then passed A rest pid S p x r.c y full else
      (fun ch => (none, 0, some ch)) <$> run (H (.chain r.c.ch false 0))
    alive live l (m + 1) { r with
      used := if full then r.used + 1 else r.used, out := put r.out m r.used sent full flag pad key (pack20 (partOf p z) + cover)
      c := { r.c with ch := ch.getD r.c.ch, kept := update r.c.kept y.1 (some ⟨shown.getD 0, flag, sent, y.2.1, y.2.2⟩) }
      node := if ch.isSome then none else some (.root r.c.ch y.1), sym := update r.sym y.1 (if shown.isSome then none else some (.inl r.c.ch)) }
def dead : List Place → ℕ → Run → Code slots Γ Run
  | [], _, r => pure r
  | y :: l, m, r => do
    let c := r.node.getD .first
    check r.node.isSome; op (.make (.ch pid S r.c.d c)); mark (.step r.c.d c y.1)
    let sent : Bool := w = 0 ∨ r.used < w
    let flag ← op (.look (.flag y.2.1.pid S y.2.1.j y.2.2.c)); let z ← op (.look (.resp y.2.1.pid S y.2.1.j y.2.2.c))
    let full : Bool := 0 < w ∧ sent ∧ flag
    let pad ← op (.once (.bod pid S r.c.d c p x)); let key ← via pid S p x (.key r.c.d y.1 flag)
    let cover ← if full then op (.once (.slo pid S r.c.d (.inr c) y.1 p x)) else pure (0 : Slot)
    dead l (m + 1) { r with
      used := if full then r.used + 1 else r.used, out := put r.out m r.used sent full flag pad key (pack20 (partOf p z) + cover)
      node := some (.next c flag y.1), sym := update r.sym y.1 (some (.inr c)), gone := update r.gone y.1 (some ⟨0, flag, sent, y.2.1, y.2.2⟩) }
def enterB (d₁ : Hash) (node : Option Node) : Option Chain → Option (Fin 2 → Key) → OptionT (Code slots Γ) (Option (Key × Key) × Chain × Option Node)
  | none, some coin => do
    test (coin (hidden Γ) = (← OptionT.lift (pieceOf pid S d₁)))
    OptionT.lift do
      let d ← run (H (.opened d₁ coin)); let fit : Bool := coin (hidden Γ + 1) = (← run (coinOf pid S d₁ (hidden Γ + 1)))
      mark (.home d pid S); mark (.side d fit)
      let first := (← op (.get (.str pid S (.mate d (S p)))), ← via pid S p x (.start d))
      if fit then do
        let mates := (← op (.get (.str pid S (.mate d (S (inB Γ 0))))), ← op (.get (.str pid S (.mate d (S (inB Γ 1))))))
        pure (some first, ⟨coin, d, ← run (H (.begin d (S.group (hidden Γ)) mates (← pairOf pid S (.start d)))), 0, fun _ => none⟩, none)
      else pure (some first, ⟨coin, d, 0, 0, fun _ => none⟩, some .first)
  | some c, none => pure (none, c, node)
  | _, _ => failure
def fillOf (d : Hash) (n : ℕ) : Code slots Γ Bodies :=
  if w = 0 then pure 0 else (fun y : Bodies => (below n y.1, below n y.2.1, below w y.2.2)) <$> op (.once (.str pid S (.fill d (S p) x)))
/-- A test that must fail. -/
def refuse (e : Test slots Γ) : OptionT (Code slots Γ) α := do OptionT.lift do check ((← op (.test e)) = false)
                                                               failure
def flagsB (live : Option (List Bool)) (d₁ : Hash) (start n : ℕ) (coin : Option (Fin 2 → Key)) :
    Code slots Γ (Option (Option (Key × Key) × Bodies) × Keeper slots Γ) := orElse (k.setList d₁ none) do
  let l ← need (k.lists d₁); let P ← need (k.pools l.pid); let x := P.more.string.getD 0
  OptionT.lift (seated i l.pid P.S P.p)
  let live ← live.elim (coin.elim failure fun coin => refuse (.coin l.pid P.S d₁ (coin (hidden Γ)))) pure
  test (start = l.more.chain.elim 0 (·.done) ∧ 1 ≤ n ∧ start + n ≤ l.places.length ∧ (slots → n = l.places.length))
  let (first, c, node) ← enterB l.pid P.S P.p x d₁ l.more.node l.more.chain coin
  OptionT.lift do
    let places ← run (picks A t d₁ l c.coin start n)
    places.forM fun y => mark (.seat y.2.1.pid P.S)
    let real := coinWith Γ (← run (coinOf l.pid P.S d₁ (hidden Γ + 1))) (← pieceOf l.pid P.S d₁)
    let lives := places.filter fun y => c.coin = real ∧ y.1 < live.length
    let fill ← fillOf l.pid P.S P.p x l.more.w c.d places.length
    let r ← alive A rest l.pid P.S P.p x l.more.w live lives 0 ⟨0, fill, c, node, l.more.sym, l.more.gone⟩
    let r ← if flat then do
        let u ← (sample (unif (Word × (Fin 64 → Key))) : Below slots Γ _)
        let late (m : Fin 64) : Prop := lives.length ≤ m ∧ m < places.length
        pure { r with out := (fun m => if late m then u.1 m else r.out.1 m, fun m => if late m then u.2 m else r.out.2.1 m, r.out.2.2) }
      else dead l.pid P.S P.p x l.more.w (places.drop lives.length) lives.length r
    pure ((first, r.out), k.setList d₁ (some { l with more :=
      { l.more with chain := some { r.c with done := start + n }, node := r.node, sym := r.sym, gone := r.gone } }))
def callB (d₁ : Hash) (n : ℕ) (value : Key) : Code slots Γ (Option (Option Resp) × Keeper slots Γ) := orElse (k.setList d₁ none) do
  let l ← need (k.lists d₁); let P ← need (k.pools l.pid); let c ← need l.more.chain; let y ← need (c.kept n <|> l.more.gone n)
  test (y.sent ∧ y.flag)
  (l.more.sym n).elim (test (value = y.shown)) fun e => refuse (.shown l.pid P.S c.d e n value)
  let z ← OptionT.lift (response P.S y.x y.pick.c)
  pure (if slots then none else some (partOf P.p z), (k.setList d₁ none).release (l.places.drop (n + 1)))
end Steps

/-! ## Names, read as values -/
/-- A keeper under a map on what its lists add. -/
def _root_.Ogive.Keeper.map {f : Form} {X Y Y' : Type} (j : Y → Y') (k : Ogive.Keeper f Γ X Y) : Ogive.Keeper f Γ X Y' :=
  ⟨k.seen, k.pools, k.blocks, k.free, fun d => (k.lists d).map fun l => ⟨l.pid, l.mu, l.places, j l.more⟩⟩
def After.read (v : Vals slots Γ) (y : After slots Γ) : Pairs.After := ⟨y.w, y.chain.map fun c => { c with
  ch := y.node.elim c.ch fun e => v (.ch y.pid y.S c.d e)
  kept := fun n => (c.kept n <|> y.gone n).map fun z => { z with shown := (y.sym n).elim z.shown fun e => v (.sho y.pid y.S c.d e n) } }⟩

/-! ## The moves -/
/-- key holds the piece of A if there is a key. -/
structure State (slots : Bool) (Γ : Setting) where
  (dealt : Bool) (key : Option Pair) (runs : List (Option (Tossed slots Γ))) (attempts : Finset (Hash × ℕ))
  (keepers : Γ.Party → Keeper slots Γ) (log : List (Entry (.pairs slots) Γ)) (live : Hash → Option (List Bool))
def State.start : State slots Γ := ⟨false, none, [], ∅, fun _ => .empty, [], fun _ => none⟩
def State.at (σ : State slots Γ) (i : Γ.Party) (step : Keeper slots Γ → Code slots Γ (α × Keeper slots Γ)) :
    Code slots Γ (α × State slots Γ) := (fun r => (r.1, { σ with keepers := update σ.keepers i r.2 })) <$> step (σ.keepers i)
variable (flat : Bool) (a : Rho × Mat) (s : Pair)
/-- Both pieces, from the piece of A. -/
def piecesOf (Γ : Setting) (s rest : Pair) : Fin 2 → Pair := update (fun _ => rest) (hidden Γ) s
def sumOf (rest : Pair) : Vec 6 Fq := image a.2 s + image a.2 rest
def listAt (σ : State slots Γ) (i : Γ.Party) (r : Ask (.pairs slots) Γ) : Code slots Γ (Option (Key × Key) × State slots Γ) := orElse σ do
  let rest ← need σ.key
  let (d₁, P, k) ← OptionT.mk (run (Ogive.list (.of a (sumOf a s rest)) (σ.keepers i) r (·.string.isSome)
    fun _ => ⟨r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩).run)
  OptionT.lift do
    seated i r.pid P.S P.p; mark (.home d₁ r.pid P.S)
    let log := ⟨i, d₁, r⟩ :: σ.log
    let live ← if AllListed log r.S d₁ then (k.lists d₁).elim (pure none) fun l => some <$> opening a.2 (sumOf a s rest) rest r.pid r.S d₁ l else pure none
    mark (.listed i d₁)
    let half ← if groupOf P.p = hidden Γ then op (.get (.str r.pid P.S (.half d₁ (P.S P.p)))) else run (halfOf r.pid P.S d₁ (groupOf P.p) P.p)
    pure ((half, ← via r.pid P.S P.p (P.more.string.getD 0) (.across d₁)),
      { σ with keepers := update σ.keepers i k, log := log, live := update σ.live d₁ live })
def answer : (m : Move slots Γ) → State slots Γ → Code slots Γ (m.Reply × State slots Γ)
  | .deal rest, σ => pure <| if σ.dealt then (none, σ) else (some (image a.2 s),
      { σ with dealt := true, key := (some rest).filter fun rest => ∀ g, Γ.ρ.Checked (piecesOf Γ s rest g) })
  | .toss i S J, σ => if h : σ.key.isSome ∧ i ≠ Γ.u ∧ Seated _ S ∧ 1 ≤ J ∧ J ≤ 4096 ∧ ∃ p, S p = i then
      (fun r => (some r, { σ with runs := σ.runs ++ [some ⟨S, h.2.2.2.2.2.choose, J, r⟩] })) <$> (sample (unif Salt) : Below slots Γ _)
    else pure (none, σ)
  | .keep h r, σ => let σ' := { σ with runs := σ.runs.set h none }
    ((σ.runs[h]?.join).filter fun x => r x.p = x.r).elim (pure ((), σ')) fun x => σ'.at (x.S x.p) fun k =>
      (fun pid => ((), k.keep pid ⟨x.S, x.p, pid, x.J, 0, ⟨none⟩⟩)) <$> run (H (.pool x.S x.J r))
  | .commit i pid b K, σ => σ.at i fun k => if InB i then commitB i pid k b K else run (commitA a.2 i pid k b K)
  | .open i pid b K cm sum link, σ => if #(σ.attempts ∪ block pid b K) ≤ Γ.Qa then
      (fun r => (r.1, if r.1.isSome then { r.2 with attempts := σ.attempts ∪ block pid b K } else r.2)) <$>
        σ.at i fun k => linked pid k b link (if InB i then openB a.2 i pid k b K cm sum else run (Ogive.open i k pid b K cm sum))
    else pure (none, σ)
  | .take i pid b K sd, σ => σ.at i fun k => run (takeBlock k pid b K sd)
  | .list i r, σ => listAt a s σ i r
  | .flags i d₁ start n coin, σ => σ.key.elim (pure (none, σ)) fun rest => σ.at i fun k =>
      if InB i then flagsB flat a.2 (sumOf a s rest) rest i k (σ.live d₁) d₁ start n coin else flagsA a.2 (sumOf a s rest) rest i k d₁ start n coin
  | .call i d₁ n value, σ => σ.key.elim (pure (none, σ)) fun rest => σ.at i fun k =>
      if InB i then callB k d₁ n value else run (callA a.2 rest k d₁ n value)
abbrev All (slots : Bool) (Γ : Setting) := State slots Γ × Shadow (.pairs slots) Γ
def reply : (x : Ora slots Γ ⊕ Move slots Γ) → All slots Γ → Below slots Γ (Reply slots Γ x × All slots Γ)
  | .inl z, (σ, t) => (fun y => (y.1, σ, y.2)) <$> run z.answer t
  | .inr m, (σ, t) => (fun y => (y.1.1, y.1.2, y.2)) <$> answer flat a s m σ t
def verdict (o : Forgery) (σ : State slots Γ) : Code slots Γ Bool := σ.key.elim (pure false) fun rest => do
  let pk : PK := .of a (sumOf a s rest)
  if ← run (wins Unopened pk σ.log o) then do mark (.fresh (← run (digest fips pk o.1))); pure true else pure false
/-- The whole run around the adversary B, as one caller. -/
def whole (B : Prog (Ora slots Γ ⊕ Move slots Γ) (Reply slots Γ) Forgery) : Below slots Γ Bool := do
  let r ← B.serve (reply flat a s) (.start, .start)
  Prod.fst <$> verdict a s r.1 r.2.1 r.2.2
end Ogive.Pairs.Sym

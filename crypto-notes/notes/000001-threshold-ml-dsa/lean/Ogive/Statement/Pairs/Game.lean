import Ogive.Statement.Keeper
/-! # Two pairs with local tests: pools, links, the chain, and the game

Section 3 of proofs/ogive.md and sections 7, 8 and 11 of specs/ogive.md, in three rounds (slots = false) and in two (slots = true). The adversary is
the network, every coordinator and the party u.

*The key is ideal.* The matrix is uniform. The piece of the team that lacks u is one draw, which only its image and signing read. The adversary
names the piece of the team of u before this image shows, and there is a key only if both pieces pass the key check. Pools run as specified. -/
noncomputable section
namespace Ogive.Pairs
open Classical Finset Function Common
variable {slots : Bool} {Γ : Setting}
abbrev Seats (slots : Bool) (Γ : Setting) := Ogive.Seats (.pairs slots) Γ
abbrev Code (slots : Bool) (Γ : Setting) := Ogive.Code (.pairs slots) Γ
abbrev Step (slots : Bool) (Γ : Setting) := Ogive.Step (.pairs slots) Γ

/-! ## Places -/
/-- The group of a place, the two places of a group, and the mate of a place. -/
def groupOf (p : Fin 4) : Fin 2 := ⟨p / 2, by omega⟩
def seat (g : Fin 2) (b : Fin 2) : Fin 4 := ⟨2 * g + b, by omega⟩
def mateOf (p : Fin 4) : Fin 4 := p + 2
/-- The group whose team lacks u. Group 0 lies in the team that the description names. -/
def hidden (Γ : Setting) : Fin 2 := if Γ.u ∈ Γ.team then 1 else 0
/-- A value for both places of a group. -/
def both {α : Type} (g : Fin 2) (x : Fin 4 → Code slots Γ α) : Code slots Γ (α × α) := do pure (← x (seat g 0), ← x (seat g 1))

/-! ## Links -/
/-- What a pool of two pairs adds: the own link string once it is taken. -/
structure Links where (string : Option Key)
/-- What a place of a list keeps: the value show, the flag, whether the body was sent, and the attempt with its pick. -/
structure Kept where (shown : Key) (flag sent : Bool) (x : Attempt) (pick : Pick)
/-- The chain of a list after its first Flags: the coin, d, the chain value, the places covered, and what each place keeps. -/
structure Chain where (coin : Fin 2 → Key) (d ch : Hash) (done : ℕ) (kept : ℕ → Option Kept)
/-- What a list of two pairs adds: the number of slots, and the chain. -/
structure After where (w : ℕ) (chain : Option Chain)
abbrev Keeper (slots : Bool) (Γ : Setting) := Ogive.Keeper (.pairs slots) Γ Links After
abbrev Pool (slots : Bool) (Γ : Setting) := Ogive.Pool (.pairs slots) Γ Links
section Steps
variable (pid : Hash) (S : Seats slots Γ)
/-- Link: the link key of the place j, from the stream of the group that lacks it. -/
def link (j : Fin 4) : Code slots Γ Key := stream pid S (groupOf j + 1) (.link (S j))
/-- The link key that the place p took, from its link string x. -/
def taken (p : Fin 4) (x : Key) : Code slots Γ Key := (x + ·) <$> F (.link (S (mateOf p)) (S p) pid)
variable (A : Mat) (t : Vec 6 Fq) (s : Fin 2 → Pair) (i : Γ.Party) (k : Keeper slots Γ)
/-- Commit. Each reply also holds the link key of the mate under the pad of both. -/
def commit (a K : ℕ) : Code slots Γ (Option (Hash × (Fin 64 → Γ.ρ.Half) × Key) × Keeper slots Γ) := do
  let (r, k) ← Ogive.commit A i k pid a K
  match r, k.pools pid with
  | some r, some P => do pure (some (r.1, r.2, (← link pid P.S (mateOf P.p)) + (← F (.link i (P.S (mateOf P.p)) pid))), k)
  | _, _ => pure (none, k)
/-- Open. The first one that passes takes the link string x, and later ones refuse another string. -/
def «open» (a K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) (x : Key) :
    Code slots Γ (Option (Salt × (Fin 4 → Salt)) × Keeper slots Γ) :=
  ((k.pools pid).filter fun P => P.more.string.getD x = x).elim (pure (none, k.setBlock (pid, a) none)) fun P =>
    (fun r => (r.1, if r.1.isSome then r.2.setPool pid { P with more.string := some x } else r.2)) <$>
      Ogive.open i k pid a K cm sum
/-- List. The reply holds the half and the value across. -/
def list (pk : PK) (r : Ask (.pairs slots) Γ) : Step slots Γ ((Key × Key) × Hash × Keeper slots Γ) := do
  let (d₁, P, k) ← Ogive.list pk k r (·.string.isSome) fun _ => ⟨r.w, none⟩
  up do pure ((← halfOf r.pid P.S d₁ (groupOf P.p) P.p, ← H (.across (← taken r.pid P.S P.p (P.more.string.getD 0)) d₁)), d₁, k)
/-- The piece of the coin of the group g: both halves, and across of both places outside g. -/
def coinOf (d₁ : Hash) (g : Fin 2) : Code slots Γ Key := do
  let y ← both (g + 1) fun j => do H (.across (← link pid S j) d₁)
  pure ((← halves pid S d₁ g) + y.1 + y.2)
/-- The keys of both places outside the group g, for the place n of a list and the bit b. -/
def keys (g : Fin 2) (d : Hash) (n : ℕ) (b : Bool) : Code slots Γ (Key × Key) := both (g + 1) fun j => do H (.key (← link pid S j) d n b)
/-- The first chain value of the group g. -/
def begin (g : Fin 2) (d : Hash) : Code slots Γ Hash := do
  H (.begin d (S.group g) (← both g fun j => stream pid S g (.mate d (S j))) (← both (g + 1) fun j => do H (.start (← link pid S j) d)))
/-- The flag of the group g at an attempt and a challenge, and the first part of its response. -/
def tested (g : Fin 2) (x : Attempt) (c : Rime.Challenge) : Code slots Γ (Bool × Vec 5 ℤ) := do
  let y := (← nonce A x.pid S x.toss x.j g).getD 0
  pure (Γ.ρ.accept (s g) c y (← stream x.pid S g (.accept x.j)), y.1 + scale c (s g).1)
/-- The half of a response that the place p sends. -/
def partOf (p : Fin 4) (z : Vec 5 ℤ) : Resp := half 640 (p.val % 2 = 1) fun e : Fin (5 * 256) => ((z e : ℤ) : ZMod p')
/-- Steps 4 to 7 of Flags for the place p with the link string x. The arguments after the list are the number of the next body, the slots used, what is
sent, and the chain. how gives the flag and the response of the own group. -/
def bodies (p : Fin 4) (x : Key) (w : ℕ) (how : ℕ × Attempt × Pick → Code slots Γ (Bool × Vec 5 ℤ)) :
    List (ℕ × Attempt × Pick) → ℕ → ℕ → Bodies → Chain → Code slots Γ (Bodies × Chain)
  | [], _, _, out, c => pure (out, c)
  | y :: l, m, used, out, c => do
    let sent : Bool := w = 0 ∨ used < w
    let (flag, z) ← how y
    let pad ← H (.body c.ch (S p) x); let key ← H (.key (← taken pid S p x) c.d y.1 flag)
    let shown ← H (.shows c.ch (← keys pid S (groupOf p) c.d y.1 true))
    let cover ← H (.slot c.ch shown (S p) x)
    let ch ← H (.chain c.ch flag (← if flag then keys pid S (groupOf p) c.d y.1 false else pure 0))
    let full : Bool := 0 < w ∧ sent ∧ flag
    bodies p x w how l (m + 1) (if full then used + 1 else used)
      (fun e => if sent ∧ e.val = m then (if flag then 1 else 0) + pad.1 else out.1 e, fun e => if sent ∧ e.val = m then key + pad.2 else out.2.1 e,
        fun e => if full ∧ e.val = used then pack20 (partOf p z) + cover else out.2.2 e)
      { c with ch := ch, kept := update c.kept y.1 (some ⟨shown, flag, sent, y.2.1, y.2.2⟩) }
/-- The start of Flags. The first request holds the coin, with (L4), and its reply holds mate and start. -/
def enter (p : Fin 4) (x : Key) (d₁ : Hash) : Option Chain → Option (Fin 2 → Key) → Step slots Γ (Option (Key × Key) × Chain)
  | none, some coin => do
    test (coin (groupOf p) = (← up (coinOf pid S d₁ (groupOf p))))
    up do
      let d ← H (.opened d₁ coin)
      pure (some (← stream pid S (groupOf p) (.mate d (S p)), ← H (.start (← taken pid S p x) d)),
        ⟨coin, d, ← begin pid S (groupOf p) d, 0, fun _ => none⟩)
  | some c, none => pure (none, c)
  | _, _ => failure
/-- The bytes that stand where nothing is sent: fill, or zeros with no slots, at the lengths for n bodies and w slots. -/
def filled (p : Fin 4) (x : Key) (d : Hash) (n w : ℕ) : Code slots Γ Bodies :=
  if w = 0 then pure 0 else (fun y => (below n y.1, below n y.2.1, below w y.2.2)) <$> stream pid S (groupOf p) (.fill d (S p) x)
/-- Flags, with (R0). With slots it is the one Answer. -/
def flags (d₁ : Hash) (start n : ℕ) (coin : Option (Fin 2 → Key)) :
    Code slots Γ (Option (Option (Key × Key) × Bodies) × Keeper slots Γ) := orElse (k.setList d₁ none) do
  let l ← need (k.lists d₁); let P ← need (k.pools l.pid); let x := P.more.string.getD 0
  test (start = l.more.chain.elim 0 (·.done) ∧ 1 ≤ n ∧ start + n ≤ l.places.length ∧ (slots → n = l.places.length))
  let (first, c) ← enter l.pid P.S P.p x d₁ l.more.chain coin
  up do
    let places ← picks A t d₁ l c.coin start n
    let (out, c) ← bodies l.pid P.S P.p x l.more.w (fun y => tested P.S A s (groupOf P.p) y.2.1 y.2.2.c) places 0 0
      (← filled l.pid P.S P.p x c.d places.length l.more.w) c
    pure ((first, out), k.setList d₁ (some { l with more.chain := some { c with done := start + n } }))
/-- Call, with (R1) and (R2). It frees the places after n, and sends the part of the response unless the form has slots. -/
def «call» (d₁ : Hash) (n : ℕ) (value : Key) : Code slots Γ (Option (Option Resp) × Keeper slots Γ) := orElse (k.setList d₁ none) do
  let l ← need (k.lists d₁); let P ← need (k.pools l.pid); let y ← need (l.more.chain.bind (·.kept n))
  test (y.sent ∧ value = y.shown ∧ y.flag)
  let z ← up (tested P.S A s (groupOf P.p) y.x y.pick.c)
  pure (if slots then none else some (partOf P.p z.2), (k.setList d₁ none).release (l.places.drop (n + 1)))
end Steps

/-! ## The game -/
inductive Move (slots : Bool) (Γ : Setting)
  | deal (rest : Pair) | toss (i : Γ.Party) (S : Seats slots Γ) (J : ℕ) | keep (h : ℕ) (r : Fin 4 → Salt)
  | commit (i : Γ.Party) (pid : Hash) (a K : ℕ)
  | «open» (i : Γ.Party) (pid : Hash) (a K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) (link : Key)
  | take (i : Γ.Party) (pid : Hash) (a K : ℕ) (sd : Fin 4 → Salt) | list (i : Γ.Party) (r : Ask (.pairs slots) Γ)
  | flags (i : Γ.Party) (d₁ : Hash) (start n : ℕ) (coin : Option (Fin 2 → Key)) | «call» (i : Γ.Party) (d₁ : Hash) (n : ℕ) (value : Key)
abbrev Move.Reply : Move slots Γ → Type
  | deal _ => Option (Vec 6 Fq) | toss .. => Option Salt | keep .. => Unit | commit .. => Option (Hash × (Fin 64 → Γ.ρ.Half) × Key)
  | «open» .. => Option (Salt × (Fin 4 → Salt)) | take .. => Option Unit | list .. => Option (Key × Key)
  | flags .. => Option (Option (Key × Key) × Bodies) | «call» .. => Option (Option Resp)
abbrev Reply (slots : Bool) (Γ : Setting) : Ora (.pairs slots) Γ ⊕ Move slots Γ → Type := Two Ora.Reply Move.Reply
abbrev Adversary (slots : Bool) (Γ : Setting) := Rho × Mat → Prog (Ora (.pairs slots) Γ ⊕ Move slots Γ) (Reply slots Γ) Forgery
/-- A run of Toss: the set, the place, J and the fresh bytes. -/
structure Tossed (slots : Bool) (Γ : Setting) where (S : Seats slots Γ) (p : Fin 4) (J : ℕ) (r : Salt)
/-- Whether Deal was asked, the pieces of both groups if there is a key, the runs of Toss by number, the attempts of blocks on which an honest party sent
Open, the keepers and the Lists that were answered. The keeper of u stays empty. -/
structure State (slots : Bool) (Γ : Setting) where
  (dealt : Bool) (key : Option (Fin 2 → Pair)) (runs : List (Option (Tossed slots Γ))) (attempts : Finset (Hash × ℕ))
  (keepers : Γ.Party → Keeper slots Γ) (log : List (Entry (.pairs slots) Γ))
def State.start : State slots Γ := ⟨false, none, [], ∅, fun _ => .empty, []⟩
def State.at {α : Type} (σ : State slots Γ) (i : Γ.Party) (step : Keeper slots Γ → Code slots Γ (α × Keeper slots Γ)) :
    Code slots Γ (α × State slots Γ) := (fun r => (r.1, { σ with keepers := update σ.keepers i r.2 })) <$> step (σ.keepers i)
def vector (A : Mat) (s : Fin 2 → Pair) : Vec 6 Fq := image A (∑ g, s g)
/-- The attempts of a block. -/
def block (pid : Hash) (a K : ℕ) : Finset (Hash × ℕ) := (range K).image fun t => (pid, a + t)
/-- Toss with (P1), and Keep with (P2), which uses the fresh bytes up. -/
def toss (σ : State slots Γ) (i : Γ.Party) (S : Seats slots Γ) (J : ℕ) : Code slots Γ (Option Salt × State slots Γ) :=
  if h : σ.key.isSome ∧ i ≠ Γ.u ∧ Seated _ S ∧ 1 ≤ J ∧ J ≤ 4096 ∧ ∃ p, S p = i then
    (fun r => (some r, { σ with runs := σ.runs ++ [some ⟨S, h.2.2.2.2.2.choose, J, r⟩] })) <$> sample (unif Salt)
  else pure (none, σ)
def keep (σ : State slots Γ) (h : ℕ) (r : Fin 4 → Salt) : Code slots Γ (Unit × State slots Γ) :=
  let σ' := { σ with runs := σ.runs.set h none }
  ((σ.runs[h]?.join).filter fun x => r x.p = x.r).elim (pure ((), σ')) fun x => σ'.at (x.S x.p) fun k =>
    (fun pid => ((), k.keep pid ⟨x.S, x.p, pid, x.J, 0, ⟨none⟩⟩)) <$> H (.pool x.S x.J r)
/-- The answers, for the seed and matrix a and the hidden piece x. An Open that would pass the cap is refused. -/
def answer (a : Rho × Mat) (x : Option Pair) : (m : Move slots Γ) → State slots Γ → Code slots Γ (m.Reply × State slots Γ)
  | .deal rest, σ => pure <| if σ.dealt then (none, σ) else (x.map (image a.2),
      { σ with dealt := true, key := (x.map (update (fun _ => rest) (hidden Γ))).filter fun s => ∀ g, Γ.ρ.Checked (s g) })
  | .toss i S J, σ => toss σ i S J
  | .keep h r, σ => keep σ h r
  | .commit i pid b K, σ => σ.at i fun k => commit pid a.2 i k b K
  | .open i pid b K cm sum link, σ => if #(σ.attempts ∪ block pid b K) ≤ Γ.Qa then
      (fun r => (r.1, if r.1.isSome then { r.2 with attempts := σ.attempts ∪ block pid b K } else r.2)) <$>
        σ.at i fun k => «open» pid i k b K cm sum link
    else pure (none, σ)
  | .take i pid b K sd, σ => σ.at i fun k => takeBlock k pid b K sd
  | .list i r, σ => orElse σ do
    let (reply, d₁, k) ← list (σ.keepers i) (.of a (vector a.2 (← need σ.key))) r
    pure (reply, { σ with keepers := update σ.keepers i k, log := ⟨i, d₁, r⟩ :: σ.log })
  | .flags i d₁ start n coin, σ => σ.key.elim (pure (none, σ)) fun s => σ.at i fun k => flags a.2 (vector a.2 s) s k d₁ start n coin
  | .call i d₁ n value, σ => σ.key.elim (pure (none, σ)) fun s => σ.at i fun k => «call» a.2 s k d₁ n value
/-- **The game.** The adversary wins with a signature on a new message. -/
def game (new : Goal (.pairs slots) Γ) : Game (Rho × Mat) (Reply slots Γ) Forgery :=
  .on Ora.law (do let a ← sample (unif (Rho × Mat)); let x ← sample Γ.D.piece; pure (a, a, x, (State.start : State slots Γ)))
    (fun | .inl z, σ => (·, σ) <$> z.answer
         | .inr m, (a, x, σ) => (fun r => (r.1, a, x, r.2)) <$> answer a x m σ)
    fun o (a, _, σ) => σ.key.elim (pure false) fun s => wins new (.of a (vector a.2 s)) σ.log o
end Ogive.Pairs

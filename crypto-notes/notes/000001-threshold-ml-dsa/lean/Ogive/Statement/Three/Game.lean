import Ogive.Statement.Keeper
/-! # Three signers under one test: the steps after the message, and the game

Section 2 of proofs/ogive.md and section 10 of specs/ogive.md. The adversary is the network, every coordinator and the party u.

*The key is ideal.* It has the properties that Lemma 1 of proofs/rime.md gives to a key generation. The matrix is uniform. The piece that u lacks is one
draw, which only its image and signing read. The adversary names all other pieces before this image shows, and there is a key only if all
shares pass the key check.

*The pool is ideal.* It has the properties of Lemma 2 of proofs/ogive.md. The game draws pid. The adversary then names the masks and the pieces of verdict bits for the
groups of u, and after this the game draws the second toss. The numbers E and the masks of the other groups are secrets of the game, and the
pieces of each verdict bit sum to it. The adversary says which honest parties keep the pool. So the circuit, its check and ε_pool are outside the model, but for guesses
of the keys of streams. -/
noncomputable section
namespace Ogive.Three
open Classical Finset Function Common
variable {Γ : Setting}
abbrev Seats (Γ : Setting) := Ogive.Seats .three Γ
abbrev Code (Γ : Setting) := Ogive.Code .three Γ
abbrev Step (Γ : Setting) := Ogive.Step .three Γ

/-! ## Shares and kits -/
/-- The integer share 3 x_G of the group g, which lacks the place g + 2. The piece s u is that of the block {u}. -/
def triple (s : Γ.Party → Pair) (S : Seats Γ) (g : Fin 3) : Pair := 3 • s (S (g + 2)) + ∑ v ∈ (univ.image S)ᶜ, s v
/-- All shares pass the key check. Each of them has an honest holder. -/
def Checked (s : Γ.Party → Pair) : Prop := ∀ S : Seats Γ, Seated .three S → ∀ g, Γ.ρ.Passes (triple s S g)
/-- The group does not hold u. -/
def Hidden (S : Seats Γ) (g : Fin 3) : Prop := Γ.u ∉ S.group g
/-- The masks and the pieces of verdict bits that the adversary names, by kit and group. Only those of the groups of u are read. -/
structure Named (Γ : Setting) where (mask : ℕ → Fin 3 → Γ.ρ.Circle) (piece : ℕ → Fin 3 → Γ.ρ.Circle → ZMod 2)
section Kits
variable (pid : Hash) (S : Seats Γ) (x : Named Γ) (n : ℕ)
/-- The mask r_G of kit n. -/
def mask (g : Fin 3) : Code Γ Γ.ρ.Circle := if Hidden S g then F (.mask pid n g) else pure (x.mask n g)
/-- The first hidden group, whose pieces complete the sums. -/
def last : Fin 3 := if Hidden S 0 then 0 else if Hidden S 1 then 1 else 2
def loose (g : Fin 3) : Code Γ (Γ.ρ.Circle → ZMod 2) := if Hidden S g then F (.piece pid n g) else pure (x.piece n g)
/-- The pieces of the verdict bits of kit n for the group g. -/
def piece (g : Fin 3) : Code Γ (Γ.ρ.Circle → ZMod 2) := if g = last S then do
    let E ← F (.number pid n); let r ← each 3 (mask pid S x n); let b ← loose pid S x n (g + 1); let b' ← loose pid S x n (g + 2)
    pure fun v => Γ.ρ.verdict E (∑ g, r g) v + b v + b' v
  else loose pid S x n g
end Kits
/-- What a pool of three signers adds: the number J' of kits, their counter, and the values that the adversary named. -/
structure Kits (Γ : Setting) where (count next : ℕ) (named : Named Γ)

/-! ## The tables of a stage -/
/-- The entries k to s - 1 of a word. -/
def clip (s : ℕ) (k : Fin 64) (w : Word) : Word := fun e => if k ≤ e ∧ e.val < s then w e else 0
/-- The piece of the group g of the vector e_k, and the cancelling mask χ[k]. -/
def veiled (g : Fin 3) (x : Masks Γ) (k : Fin 64) : Word := fun e => if k < e then x.1 k e else if e = k ∧ g = 0 then 1 else 0
def cancel (x : Masks Γ) (k : Fin 64) : Word := fun e => if k < e then x.2.1 k e else if e = k then ∑ k' with k' < k, x.2.1 k' e else 0
/-- The rows and the pads that a place sends. -/
abbrev Tables (Γ : Setting) := (Fin 64 → Γ.ρ.Circle → Word) × (Fin 64 → Word)
/-- Step 9 of Score at the place p, from the values o, the pieces b and the streams x of its groups p (led) and p + 2 (held). -/
def tables (s : ℕ) (p : Fin 3) (o : Fin 3 → Counts Γ) (b : Fin 3 → Fin 64 → Γ.ρ.Circle → ZMod 2) (x : Fin 3 → Masks Γ) : Tables Γ :=
  let η (k : Fin 64) (v : Option Γ.ρ.Circle) : Word := (x p).2.2.1 k v + (x (p + 2)).2.2.1 k v
  (below s fun k y => let v := o p k + o (p + 2) k + y + Γ.ρ.lo
      clip s k (b p k v • (veiled p (x p) k + veiled (p + 2) (x (p + 2)) k) + b (p + 2) k v • veiled p (x p) k + η k (some v) +
        cancel (x p) k + (x p).2.2.2 k y),
    below s fun k => clip s k ((x (p + 2)).2.2.2 k (o p k) + η k none))

/-! ## The steps -/
/-- A stage: its places, each with its number in the list, the number of its first kit, and the values o of the own groups. -/
structure Stage (Γ : Setting) where (places : List (ℕ × Attempt × Pick)) (kit : ℕ) (o : Fin 3 → Counts Γ)
inductive Phase (Γ : Setting)
  | listed | scored (coin : Fin 3 → Key) (d₂ d : Hash) (done : ℕ) (st : Stage Γ) | released (sealed : Key) (called : ℕ)
/-- What a list of three signers adds: the digest pb and the last step. done counts the places that stages have covered. -/
structure After (Γ : Setting) where (pb : Hash) (phase : Phase Γ)
abbrev Keeper (Γ : Setting) := Ogive.Keeper .three Γ (Kits Γ) (After Γ)
abbrev Pool (Γ : Setting) := Ogive.Pool .three Γ (Kits Γ)
/-- A value for each own group of the place p, and zero for the group that it lacks. -/
def own {α : Type} [Zero α] (p : Fin 3) (x : Fin 3 → Code Γ α) : Code Γ (Fin 3 → α) := each 3 fun g => if g = p + 1 then pure 0 else x g
/-- A value for each place of a stage. -/
def staged {α β : Type} [Zero α] (l : List β) (x : Fin 64 → β → Code Γ α) : Code Γ (Fin 64 → α) :=
  each 64 fun k => l[k.val]?.elim (pure 0) (x k)
variable (A : Mat) (t : Vec 6 Fq) (s : Γ.Party → Pair) (i : Γ.Party) (k : Keeper Γ)
/-- List. The reply holds the party's half for each own group. -/
def list (pk : PK) (r : Ask .three Γ) : Step Γ ((Fin 3 → Key) × Hash × Keeper Γ) := do
  let (d₁, P, k) ← Ogive.list pk k r (fun _ => True) fun d₁ => ⟨d₁, .listed⟩
  pure (← up (own P.p fun g => halfOf r.pid P.S d₁ g P.p), d₁, k)
/-- The count of the group g for an attempt and a challenge. -/
def count (S : Seats Γ) (x : Attempt) (c : Rime.Challenge) (g : Fin 3) : Code Γ ℤ := do
  let y ← nonce A x.pid S x.toss x.j g; let ξ ← stream x.pid S g (.noise x.toss x.j)
  pure (ξ.elim 0 fun ξ => Γ.D.count ξ (y.getD 0) c (triple s S g))
/-- The pieces of the verdict bits of the own groups, for the kits of a stage. -/
def pieces (pid : Hash) (P : Pool Γ) (st : Stage Γ) : Code Γ (Fin 3 → Fin 64 → Γ.ρ.Circle → ZMod 2) :=
  own P.p fun g => staged st.places fun m _ => piece pid P.S P.more.named (st.kit + m) g
/-- Claim. It tests the length of told, and nothing else. -/
def claim (pid : Hash) (P : Pool Γ) (d : Hash) (st : Stage Γ) (told : Counts Γ) (claimed : Word) (n : ℕ) : Step Γ Hash := do
  test (told = below st.places.length told)
  let o := update st.o (P.p + 1) told; let b ← up (pieces pid P st)
  let pc (g : Fin 3) : Word := below n fun m => b g m (∑ g, o g m + Γ.ρ.lo)
  up (H (.claim d o n claimed (update pc (P.p + 1) (pc P.p + pc (P.p + 2) + claimed))))
/-- The start of Score: (L4) at the first stage, and else a Claim of zeros. It gives n, the kit, the coin, d₂, d and the places covered so far. -/
def enter (d₁ : Hash) (l : Listed (After Γ)) (P : Pool Γ) : Request Γ → Step Γ (ℕ × ℕ × (Fin 3 → Key) × Hash × Hash × ℕ)
  | .first n kit coin => match l.more.phase with
    | .listed => do
      test (update coin (P.p + 1) 0 = (← up (own P.p (halves l.pid P.S d₁))))
      let d₂ ← up (H (.opened d₁ coin)); pure (n, kit, coin, d₂, d₂, 0)
    | _ => failure
  | .later n kit told => match l.more.phase with
    | .scored coin d₂ d done st => do pure (n, kit, coin, d₂, ← claim l.pid P d st told 0 st.places.length, done)
    | _ => failure
  | .release .. => failure
/-- The veil of the group g for each place of a stage. -/
def veils (pid : Hash) (P : Pool Γ) (d₂ : Hash) (places : List (ℕ × Attempt × Pick)) (kit : ℕ) (g : Fin 3) : Code Γ (Counts Γ) :=
  staged places fun m x => stream pid P.S g (.veil d₂ x.1 (kit + m))
/-- Score, with (S1). The reply holds the led values o under their veils, the veils of the held group, the rows and the pads. -/
def score (d₁ : Hash) (r : Request Γ) : Code Γ (Option (Counts Γ × Counts Γ × Tables Γ) × Keeper Γ) := orElse (k.setList d₁ none) do
  let l ← need (k.lists d₁); let P ← need (k.pools l.pid)
  let (n, kit, coin, d₂, d, done) ← enter d₁ l P r
  test (1 ≤ n ∧ done + n ≤ l.places.length ∧ P.more.next ≤ kit ∧ kit + n ≤ P.more.count)
  up do
    let pb ← H (.asked l.more.pb r)
    let places ← picks A t d₁ l coin done n
    let d ← H (.stage d n kit (places.map (·.2.2.ctilde)))
    let o ← own P.p fun g => staged places fun m x => do
      pure ((← mask l.pid P.S P.more.named (kit + m) g) + (← count A s P.S x.2.1 x.2.2.c g))
    let st : Stage Γ := ⟨places, kit, o⟩
    let x ← own P.p fun g => stream l.pid P.S g (.stage d)
    pure ((o P.p + (← veils l.pid P d₂ places kit P.p), ← veils l.pid P d₂ places kit (P.p + 2),
        tables places.length P.p o (← pieces l.pid P st) x),
      (k.setPool l.pid { P with more.next := kit + places.length }).setList d₁ (some { l with more := ⟨pb, .scored coin d₂ d (done + n) st⟩ }))
/-- z_G = y_G + 3⁻¹ c X_G modulo p', on first parts. -/
def response (y : Vec 5 ℤ) (c : Rime.Challenge) (X : Pair) : Vec 5 (ZMod p') := fun e => (y e : ℤ) + 699049 * (scale c X.1 e : ℤ)
/-- The coded half of the place p, with the common mask R. -/
def coded (p : Fin 3) (z : Fin 3 → Vec 5 (ZMod p')) (R : Resp) : Resp :=
  Form.three.part id (fun g => half 640 false (z g)) (fun g => half 640 true (z g)) p + if p = 2 then -R else R
/-- The seal of the place p, and the key that it sends for the partner l under the cover of the group that l lacks. -/
def sealOf (S : Seats Γ) (p : Fin 3) (lb : Hash) : Code Γ Key := do
  pure ((← F (.seal (S p) (S (p + 1)) lb)) + (← F (.seal (S p) (S (p + 2)) lb)))
def covered (pid : Hash) (S : Seats Γ) (p : Fin 3) (lb : Hash) : Code Γ (Fin 3 → Key) := each 3 fun l =>
  if l = p then pure 0 else do pure ((← F (.seal (S l) (S p) lb)) + (← stream pid S (l + 1) (.cover lb)))
/-- Release on the n-th place of the stage, counted from 1, with (S2). -/
def release (d₁ : Hash) (n : ℕ) (told : Counts Γ) : Code Γ (Option (Resp × (Fin 3 → Key)) × Keeper Γ) := orElse (k.setList d₁ none) do
  let l ← need (k.lists d₁); let P ← need (k.pools l.pid)
  match l.more.phase with
  | .scored _ _ d _ st => do
    test (1 ≤ n); let (called, x, pk) ← need st.places[n - 1]?
    let d ← claim l.pid P d st told (fun e => if e.val + 1 = n then 1 else 0) n
    up do
      let lb ← H (.call d n); let pb ← H (.asked l.more.pb (.release n told))
      let sealed ← sealOf P.S P.p lb
      let z ← own P.p fun g => (fun y => response (y.getD 0).1 pk.c (triple s P.S g)) <$> nonce A x.pid P.S x.toss x.j g
      let R ← H (.blind (← F (.common (univ.image P.S) l.pid)) lb)
      pure ((coded P.p z R + (← H (.mask pb i sealed)), ← covered l.pid P.S P.p lb),
        k.setList d₁ (some { l with more := ⟨pb, .released sealed called⟩ }))
  | _ => failure
/-- Reclaim, with (S3). It frees the places of the list after the called one. -/
def reclaim (d₁ : Hash) (value : Key) : Option Unit × Keeper Γ := match k.lists d₁ with
  | some ⟨_, _, places, _, .released sealed called⟩ =>
    if value = sealed then (some (), (k.setList d₁ none).release (places.drop (called + 1))) else (none, k.setList d₁ none)
  | _ => (none, k.setList d₁ none)

/-! ## The game -/
inductive Move (Γ : Setting)
  | deal (rest : Γ.Party → Pair) | pool (S : Seats Γ) (J J' : ℕ) | toss (pid : Hash) (named : Named Γ) | keep (i : Γ.Party) (pid : Hash)
  | commit (i : Γ.Party) (pid : Hash) (a K : ℕ)
  | «open» (i : Γ.Party) (pid : Hash) (a K : ℕ) (cm : Fin 3 → Hash) (sum : Fin 64 → Γ.ρ.Wrap)
  | take (i : Γ.Party) (pid : Hash) (a K : ℕ) (sd : Fin 3 → Salt) | list (i : Γ.Party) (r : Ask .three Γ)
  | score (i : Γ.Party) (d₁ : Hash) (r : Request Γ) | release (i : Γ.Party) (d₁ : Hash) (n : ℕ) (told : Counts Γ)
  | reclaim (i : Γ.Party) (d₁ : Hash) (value : Key)
abbrev Move.Reply : Move Γ → Type
  | deal _ => Option (Vec 6 Fq) | pool .. | toss .. => Option Hash | keep .. => Unit | commit .. => Option (Hash × (Fin 64 → Γ.ρ.Half))
  | «open» .. => Option (Salt × (Fin 3 → Salt)) | take .. | reclaim .. => Option Unit | list .. => Option (Fin 3 → Key)
  | score .. => Option (Counts Γ × Counts Γ × Tables Γ) | release .. => Option (Resp × (Fin 3 → Key))
abbrev Reply (Γ : Setting) : Ora .three Γ ⊕ Move Γ → Type := Two Ora.Reply Move.Reply
/-- The adversary gets the seed ρ with its matrix. -/
abbrev Adversary (Γ : Setting) := Rho × Mat → Prog (Ora .three Γ ⊕ Move Γ) (Reply Γ) Forgery
/-- A pool in the making: its set, J, J', and after the second toss its value and what the adversary named. -/
structure Making (Γ : Setting) where (S : Seats Γ) (J J' : ℕ) (tossed : Option (Hash × Named Γ))
/-- Whether Deal was asked, all pieces if there is a key, the pools in the making, the attempts of tossed pools, the keepers and the Lists that were
answered. The keeper of u stays empty, so each request to u is refused. -/
structure State (Γ : Setting) where
  (dealt : Bool) (key : Option (Γ.Party → Pair)) (making : Hash → Option (Making Γ)) (attempts : ℕ) (keepers : Γ.Party → Keeper Γ)
  (log : List (Entry .three Γ))
def State.start : State Γ := ⟨false, none, fun _ => none, 0, fun _ => .empty, []⟩
def State.at {α : Type} (σ : State Γ) (i : Γ.Party) (step : Keeper Γ → Code Γ (α × Keeper Γ)) : Code Γ (α × State Γ) :=
  (fun r => (r.1, { σ with keepers := update σ.keepers i r.2 })) <$> step (σ.keepers i)
/-- The vector t of the key. -/
def vector (A : Mat) (s : Γ.Party → Pair) : Vec 6 Fq := image A (∑ v, s v)
/-- (P1) on a set and on the numbers of attempts and kits. -/
def Sized (S : Seats Γ) (J J' : ℕ) : Prop := Seated .three S ∧ 16 ∣ J ∧ 16 ∣ J' ∧ 16 ≤ J ∧ J ≤ J' ∧ J' ≤ 4096
/-- The answers, for the seed and matrix a and the hidden piece x, which is none if its draw failed. A toss that would pass the cap is refused. -/
def answer (a : Rho × Mat) (x : Option Pair) : (m : Move Γ) → State Γ → Code Γ (m.Reply × State Γ)
  | .deal rest, σ => pure <| if σ.dealt then (none, σ) else
    (x.map (image a.2), { σ with dealt := true, key := (x.map (update rest Γ.u)).filter (Checked ·) })
  | .pool S J J', σ => if σ.key.isSome ∧ Sized S J J' then
      (fun pid => (some pid, { σ with making := update σ.making pid (σ.making pid <|> some ⟨S, J, J', none⟩) })) <$> sample (unif Hash)
    else pure (none, σ)
  | .toss pid named, σ => ((σ.making pid).filter fun P => P.tossed.isNone ∧ σ.attempts + P.J ≤ Γ.Qa).elim (pure (none, σ)) fun P =>
    (fun toss => (some toss, { σ with
      making := update σ.making pid (some { P with tossed := some (toss, named) }), attempts := σ.attempts + P.J })) <$> sample (unif Hash)
  | .keep i pid, σ => pure <| match σ.making pid with
    | some ⟨S, J, J', some (toss, named)⟩ => ((), if h : i ≠ Γ.u ∧ ∃ p, S p = i then
        { σ with keepers := update σ.keepers i ((σ.keepers i).keep pid ⟨S, h.2.choose, toss, J, 0, J', 0, named⟩) } else σ)
    | _ => ((), σ)
  | .commit i pid b K, σ => σ.at i fun k => commit a.2 i k pid b K
  | .open i pid b K cm sum, σ => σ.at i fun k => «open» i k pid b K cm sum
  | .take i pid b K sd, σ => σ.at i fun k => takeBlock k pid b K sd
  | .list i r, σ => orElse σ do
    let (reply, d₁, k) ← list (σ.keepers i) (.of a (vector a.2 (← need σ.key))) r
    pure (reply, { σ with keepers := update σ.keepers i k, log := ⟨i, d₁, r⟩ :: σ.log })
  | .score i d₁ r, σ => σ.key.elim (pure (none, σ)) fun s => σ.at i fun k => score a.2 (vector a.2 s) s k d₁ r
  | .release i d₁ n told, σ => σ.key.elim (pure (none, σ)) fun s => σ.at i fun k => release a.2 s i k d₁ n told
  | .reclaim i d₁ value, σ => σ.at i fun k => pure (reclaim k d₁ value)
/-- **The game.** The adversary wins with a signature on a new message. -/
def game (new : Goal .three Γ) : Game (Rho × Mat) (Reply Γ) Forgery :=
  .on Ora.law (do let a ← sample (unif (Rho × Mat)); let x ← sample Γ.D.piece; pure (a, a, x, (State.start : State Γ)))
    (fun | .inl z, σ => (·, σ) <$> z.answer
         | .inr m, (a, x, σ) => (fun r => (r.1, a, x, r.2)) <$> answer a x m σ)
    fun o (a, _, σ) => σ.key.elim (pure false) fun s => wins new (.of a (vector a.2 s)) σ.log o
end Ogive.Three

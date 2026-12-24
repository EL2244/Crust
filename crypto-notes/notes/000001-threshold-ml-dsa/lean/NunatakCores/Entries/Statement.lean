import NunatakCores.Statement.Signers
/-! # Nunatak on cores: all honest entries

`Statement.Signers` takes the first step of proofs/nunatak-cores.md, section 2, as given: one signer of each set is hidden, and the
adversary names the values of the others. This file writes steps 2 to 5 of proofs/cores.md, section 1, and the sum that the last step
shows, with all honest signers alike, and the reduction to the game of `Statement.Online`. All other acts are those of the book.

* Each signer of a nonce has bits `u_j`, uniform outside `C⁺` and named inside. Each honest signer enters once, in any order, with masks
  of its own. It shows the cells of a uniform `d_j`, or *void*, and the last `d_j` is fixed by the sum, with the `R` of the last call.
* The dither is a hidden uniform part plus parts of a public distribution, whose sum shows at the start of the attempt.
* The rounding needs all honest entries, and a list of voids that holds each honest one. A spoiled batch is not rounded, since it never passes.
* The spoil of proofs/cores.md shows all at once. Here each item and each dither shows at a call of its own (two more calls than slots for an attempt), and a
  signer enters in a spoiled batch once
  the items and the dither of the attempt have shown.

What `Statement.Signers` says on ideal parts holds here too: no share shows, so this is no proof for a threshold. The tests that it leaves
out stay out: helpers are left out, a signer may enter after it has failed the batch, restarted or dropped the nonce, and nothing compares
`g*` with `g`, also for a carried nonce. Leaving out these tests favours the adversary.

**Cost.** The reduction makes at most one act of the book for each call, and draws uniform values, masks and the seen parts of dithers.
Time is not counted, so the claims have content only where the maps `signers`, `hidden` and `plus` and the draw `parts` are cheap and
do not read the key. -/
noncomputable section
namespace NunatakCores.Entries
open Classical Finset Function Common Common.KeyOnly
variable (p : Profile) (Γ : Parties)

/-- The set `C⁺` of each crew, fixed before the key, and the distribution of the sum of the seen parts of a dither. -/
structure Extra where (plus : Γ.Crew → Finset Γ.Party) (parts : PMF (Vec 6 ℤ))
variable {Γ} in
/-- `C⁺` holds the corrupt signers of the set and has `f` holders. The signer `h` of each set, which the reduction alone reads, lies outside
it. The proof reads `parties` and `hidden` alone. -/
structure Extra.Ok (x : Extra Γ) : Prop where
  (parties : Γ.Ok) (plus : ∀ c, Γ.C ∩ Γ.signers c ⊆ x.plus c ∧ #(x.plus c) = Γ.f) (hidden : ∀ c, Γ.hidden c ∉ x.plus c)
abbrev Bits := Γ.Party → Vec 5 (ZMod 8)

/-- The acts of steps 2, 3, 4 and 5 in a batch. -/
inductive Step
  | nonce (i : ℕ) (v : p.Named) (named : Bits Γ) | start (i : ℕ)
  /-- `R` counts at the last honest entry alone, and `g*` at the entry of the first signer of the set. -/
  | enter (i : ℕ) (j : Γ.Party) (R : Vec 6 Fq) (g : Vec 5 (ZMod 8))
  | round (i : ℕ) (ρ : Round p) (void : Bool) | showNonce (m : Name) | showBlock (b : Block p) | showDither (i : ℕ)
variable {p Γ} in
/-- An entry shows the cells, and all of `d_j` in `C⁺`. A shown nonce holds `U` modulo 8, beside all bits. -/
abbrev Step.Shows : Step p Γ → Type
  | nonce .. => Vec 5 (ZMod 8) | start _ => Vec 6 ℤ | enter .. => Option (Vec 6 ℕ) × Option (Vec 6 Fq) | round .. => Unit
  | showNonce _ => Nonce p × Bits Γ | showBlock _ => Core p | showDither _ => High
variable {p Γ} in
/-- The calls of `Statement.Signers` that stay as they are. -/
def Stays : Call p Γ → Prop
  | .act _ (.nonce ..) | .act _ (.enter ..) | .act _ (.round ..) | .act _ (.showNonce _) | .act _ (.showBlock _)
  | .act _ (.showAttempt _) => False
  | _ => True
inductive Move | old (x : Call p Γ) (h : Stays x) | step (n : ℕ) (x : Step p Γ)
variable {p Γ} in
abbrev Move.Reply : Move p Γ → Type | old x _ => x.Reply | step _ x => Option x.Shows

/-- What the functionality notes in public beside the book. -/
structure Notes where
  /-- The seen parts of the dither, from the start of an attempt on. -/
  seen : Name → Option (Vec 6 ℤ) := fun _ => none
  /-- The honest signers that have entered, and the attempts with an honest entry. -/
  (ins : Name → Finset Γ.Party := fun _ => ∅) (begun : Finset Name := ∅)
  /-- Attempts with an honest void, attempts whose dither has shown, and items that have shown. -/
  (voids bared : Set Name := ∅) (shown : Set (Item p) := ∅)
variable {p Γ}
/-- The tests of a step in batch `n` with the request `r`. At most `Q` attempts have an honest entry. -/
def Notes.Admits (Q : ℕ) (B : Book p Γ) (N : Notes p Γ) (n : ℕ) (r : Request p Γ) : Step p Γ → Prop :=
  let On := ∀ j ∈ Γ.honest r.crew, B.status j n ≠ .idle
  fun
  | .nonce i .. => On ∧ r.New n (.nonce (n, i)) ∧ .nonce (n, i) ∉ B.made
  | .start i => On ∧ i < r.size ∧ N.seen (n, i) = none
  | .enter i j .. => N.seen (n, i) ≠ none ∧ j ∈ Γ.honest r.crew \ N.ins (n, i) ∧ #(insert (n, i) N.begun) ≤ Q ∧
      (∀ y, r.Names n i y → y ∈ B.made) ∧ (n ∈ B.spoiled → (n, i) ∈ N.bared ∧ ∀ y, r.Names n i y → y ∈ N.shown)
  | .round i ρ void => B.rounds (n, i) = none ∧ p.OnGrid ρ.J ∧ N.ins (n, i) = Γ.honest r.crew ∧ ((n, i) ∈ N.voids → void) ∧ n ∉ B.spoiled
  | .showNonce m => n ∈ B.spoiled ∧ (r.New n (.nonce m) ∨ r.Carries (.nonce m)) ∧ .nonce m ∈ B.made
  | .showBlock b => n ∈ B.spoiled ∧ (r.New n (.block b) ∨ r.Carries (.block b)) ∧ .block b ∈ B.made
  | .showDither i => n ∈ B.spoiled ∧ N.seen (n, i) ≠ none
def Notes.note (N : Notes p Γ) (n : ℕ) : (x : Step p Γ) → x.Shows → Notes p Γ
  | .nonce .., _ | .round .., _ => N
  | .start i, U => { N with seen := update N.seen (n, i) (some U) }
  | .enter i j .., o => { N with
      ins := update N.ins (n, i) (insert j (N.ins (n, i))), begun := insert (n, i) N.begun
      voids := if o.1 = none then insert (n, i) N.voids else N.voids }
  | .showNonce m, _ => { N with shown := insert (.nonce m) N.shown }
  | .showBlock b, _ => { N with shown := insert (.block b) N.shown }
  | .showDither i, _ => { N with bared := insert (n, i) N.bared }
/-- The sum of the seen parts, over 16. -/
def Notes.sixteenth (N : Notes p Γ) (a : Name) : Vec 6 Fq := (16⁻¹ : Fq) • modq ((N.seen a).getD 0)
/-- The rounding reads `U' + υ`, which is the hidden part plus the seen parts plus `υ`. -/
def Notes.turned (N : Notes p Γ) (a : Name) (ρ : Round p) : Round p := { ρ with turn := fun i => ρ.turn i + (N.seen a).getD 0 i }
/-- The entry is the last honest one. -/
def Notes.Last (N : Notes p Γ) (a : Name) (c : Γ.Crew) (j : Γ.Party) : Prop := insert j (N.ins a) = Γ.honest c
/-- The bits of a new nonce. -/
def bits (x : Extra Γ) (c : Γ.Crew) (named : Bits Γ) : PMF (Bits Γ) := each _ fun j => if j ∈ x.plus c then pure (named j) else unif _
/-- The term `A (g*/8 - c₀)` of the first signer of the set. -/
def first (A : Mat) (c : Γ.Crew) (j : Γ.Party) (g : Vec 5 (ZMod 8)) : Vec 6 Fq :=
  if ∀ l ∈ Γ.signers c, j ≤ l then A.app ((8⁻¹ : Fq) • up g - fun _ => (G : Fq)) else 0
/-- `m'_j - A (u_j/8 + m_j)`. -/
def entry (A : Mat) (u : Vec 5 (ZMod 8)) (m : Pair) : Vec 6 Fq := modq m.2 - A.app ((8⁻¹ : Fq) • up u + modq m.1)
/-- What an entry shows of `d_j`. -/
def Extra.cells (x : Extra Γ) (c : Γ.Crew) (j : Γ.Party) (d : Vec 6 Fq) : Option (Vec 6 ℕ) × Option (Vec 6 Fq) :=
  (p.cells d, if j ∈ x.plus c then some d else none)
/-- The sum of `8 m_j + u_j`. -/
def released (J : Finset Γ.Party) (m : Γ.Party → Pair) (u : Bits Γ) : Vec 5 ℤ := fun i => ∑ j ∈ J, (8 * (m j).1 i + (u j i).val)

/-! ## The functionality -/
variable (p Γ) in
/-- Its secrets, but for the hidden parts of the dithers. A nonce holds `U` modulo 8 in place of `u`. -/
structure Full where
  nonces : Name → Nonce p := fun _ => ⟨0, default, 0⟩
  bits : Name → Bits Γ := 0
  cores : Block p → Core p := fun _ => ⟨0, default⟩
  named : Block p → p.Named := default
  masks : Name → Γ.Party → Pair := 0
  /-- The sum of `W_j - d_j` over the entries so far. -/
  sums : Name → Vec 6 Fq := 0
  /-- The items and the honest signers of an attempt, and `J` from the settling on. -/
  (plans : Name → Plan p := fun _ => ⟨0, 0⟩) (crews : Name → Finset Γ.Party := fun _ => ∅) (grids : Name → Vec 6 ℕ := 0)
/-- The items of an attempt with the hidden part `u'` of its dither. -/
def Full.draw (X : Full p Γ) (a : Name) (u' : High) : Draw p :=
  ⟨(X.nonces (X.plans a).nonce, fun b => X.cores ((X.plans a).block b)), 0, u'⟩
/-- `A ξ/8 + (u' - ξ')/16`. -/
def hiddenSum (A : Mat) (x : Draw p) : Vec 6 Fq := A.app ((8⁻¹ : Fq) • x.items.1.xi) + (16⁻¹ : Fq) • (up x.dither - x.xi')
/-- Its answers to the acts of the book. The last step shows the sum over the honest signers. -/
def deep (key : Key) : (x : Bytes ⊕ Ask p) → Full p Γ × (Name → High) → P (Two (fun _ => Out) Ask.Reply x × Full p Γ × (Name → High))
  | .inl x, s => (·, s) <$> call x
  | .inr .key, s => pure (some key.pub, s)
  | .inr (.block b v), (X, U) =>
    (fun c => (some (), { X with cores := update X.cores b c, named := update X.named b v }, U)) <$> sample (newCore v)
  | .inr (.settle a msg ρ), (X, U) => do
    let mu ← digest call key.pub.pk msg
    let w := (X.draw a (U a)).top ⟨⟨default, 0, 0⟩, fun b => X.named ((X.plans a).block b), 0⟩ ρ
    pure (some (w, (← challengeOf call mu w).2), { X with grids := update X.grids a ρ.J }, U)
  | .inr (.low a b c), s => pure (some (onSlot b ((s.1.draw a 0).low key.2 (s.1.grids a) c)), s)
  | .inr (.resp a c), s => pure (some ((s.1.draw a 0).resp key.2 c), s)
  | .inr (.release a), s => pure (some (some (released (s.1.crews a) (s.1.masks a) (s.1.bits (s.1.plans a).nonce))), s)
  | .inr _, s => pure (none, s)
variable (e : Extra Γ)
/-- Its answers to the steps. -/
def answers (A : Mat) (n : ℕ) (r : Request p Γ) (N : Notes p Γ) :
    (x : Step p Γ) → Book p Γ × Full p Γ × (Name → High) → PMF (x.Shows × Book p Γ × Full p Γ × (Name → High))
  | .nonce i v named, (B, X, U) => do
    let ξ ← unif (Vec 5 Fq); let ω ← p.coins v ξ; let u ← bits e r.crew named
    let x : Nonce p := ⟨ξ, ω, ∑ j ∈ Γ.signers r.crew, u j⟩
    pure (x.arc v 0, { B with made := insert (.nonce (n, i)) B.made },
      { X with nonces := update X.nonces (n, i) x, bits := update X.bits (n, i) u }, U)
  | .start i, (B, X, U) => do
    let u' ← unif High
    pure (← e.parts, B, { X with plans := update X.plans (n, i) (r.plan n i), crews := update X.crews (n, i) (Γ.honest r.crew) },
      update U (n, i) u')
  | .enter i j R g, (B, X, U) => do
    let a := (n, i); let m ← Stock.key
    let W := entry A (X.bits (X.plans a).nonce j) m + first A r.crew j g
    let d ← (if N.Last a r.crew j then pure (X.sums a + W + hiddenSum A (X.draw a (U a)) + N.sixteenth a + R) else unif _ : PMF _)
    pure (e.cells (p := p) r.crew j d, B, { X with masks := update X.masks a (update (X.masks a) j m), sums := update X.sums a (X.sums a + W - d) }, U)
  | .round i ρ void, (B, s) => pure ((), { B with rounds := update B.rounds (n, i) (some (N.turned (n, i) ρ, void)) }, s)
  | .showNonce m, s => pure ((s.2.1.nonces m, s.2.1.bits m), s)
  | .showBlock b, s => pure (s.2.1.cores b, s)
  | .showDither i, s => pure (s.2.2 (n, i), s)
variable (Q : ℕ)
variable (p Γ) in
abbrev State := Notes p Γ × Book p Γ × Full p Γ × (Name → High)
/-- One call under one key. -/
def move (key : Key) : (x : Move p Γ) → State p Γ → P (x.Reply × State p Γ)
  | .old x _, (N, B, s) => (fun o => (o.1.1, N, o.1.2, o.2)) <$> (Book.step Q x B).serve (deep key) s
  | .step n x, (N, B, s) => match B.key, B.requests[n]? with
    | some _, some r => if N.Admits Q B n r x then (fun o => (some o.1, N.note n x o.1, o.2)) <$> sample (answers e key.1.2 n r N x (B, s))
      else pure (none, N, B, s)
    | _, _ => pure (none, N, B, s)
variable (p Γ) in
abbrev Network (α : Type) := Prog (Bytes ⊕ Move p Γ) (Two (fun _ => Out) Move.Reply) α
/-- The game for one key. -/
def signing (A : Network p Γ (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), _, B, _) ← A.serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => move e Q key x s) ({}, {}, {}, 0)
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ msg ∉ B.signed)

/-! ## The reduction -/
variable (p Γ) in
/-- What the reduction keeps: the values of the signers other than `h`, and the values that a spoil has shown. -/
structure Side where
  (bits : Name → Bits Γ := 0) (masks : Name → Γ.Party → Pair := 0)
  /-- The sum of `W_j - d_j`, with `A ξ/8 + (u' - ξ')/16` once `h` has entered. -/
  sums : Name → Vec 6 Fq := 0
  nonces : Name → Nonce p := fun _ => ⟨0, default, 0⟩
  cores : Block p → Core p := fun _ => ⟨0, default⟩
  (dithers : Name → High := 0) (known : Set Name := ∅)
section
variable (n : ℕ) (r : Request p Γ)
def act (x : Act p Γ) (B : Book p Γ) : Adversary p (Option x.Shows × Book p Γ) := Book.step Q (.act n x) B
/-- Asks for all that a spoil shows of an attempt that `h` has entered. -/
def bare (i : ℕ) (s : Book p Γ × Side p Γ) : Adversary p (Book p Γ × Side p Γ) :=
  (fun o => (o.2, o.1.elim s.2 fun y => let π := r.plan n i; { s.2 with
    nonces := update s.2.nonces π.nonce y.1.1, cores := fun b => if b = π.block b.2 then y.1.2 b.2 else s.2.cores b
    dithers := update s.2.dithers (n, i) y.2, known := insert (n, i) s.2.known })) <$> act Q n (.showAttempt i) s.1
/-- Makes an item known, with its attempt or else by `alone`. -/
def fetch (y : Item p) (alone : Adversary p (Book p Γ × Side p Γ)) (s : Book p Γ × Side p Γ) : Adversary p (Book p Γ × Side p Γ) :=
  if y ∈ s.1.shown then pure s else if h : ∃ i, r.Names n i y ∧ s.1.entered (n, i) ≠ none then bare Q n r h.choose s else alone
/-- The entry of `h`: a call, or in a spoiled batch a draw of masks on shown values. -/
def hidden (A : Mat) (i : ℕ) (R : Vec 6 Fq) (s : Book p Γ × Side p Γ) : Adversary p (Option (Option (Vec 6 ℕ)) × Book p Γ) :=
  let π := r.plan n i
  if n ∈ s.1.spoiled then (fun m => (some (p.cells (Draw.term ⟨(s.2.nonces π.nonce, fun b => s.2.cores (π.block b)), m,
    s.2.dithers (n, i)⟩ A R)), s.1)) <$> sample Stock.key
  else act Q n (.enter i R) s.1
/-- The answers to the steps. If `h` is not the last to enter, `R` is `-D` for a uniform `D`, which joins the sum. -/
def mimic (A : Mat) (N : Notes p Γ) : (x : Step p Γ) → Book p Γ × Side p Γ → Adversary p (Option x.Shows × Book p Γ × Side p Γ)
  | .nonce i v named, (B, W) => do
    let u ← sample (bits e r.crew named)
    (fun o => (o.1, o.2, { W with bits := update W.bits (n, i) u })) <$>
      act Q n (.nonce i v (∑ j ∈ (Γ.signers r.crew).erase (Γ.hidden r.crew), u j)) B
  | .start _, s => (fun U => (some U, s)) <$> sample e.parts
  | .enter i j R g, (B, W) =>
    let a := (n, i); let π := r.plan n i; let one := first A r.crew j g
    if j = Γ.hidden r.crew then do
      let D ← sample (unif (Vec 6 Fq))
      let R' := if N.Last a r.crew j then W.sums a + one + N.sixteenth a + R else -D
      let o ← hidden Q n r A i R' (B, W)
      pure (o.1.map (·, none), o.2, { W with sums := update W.sums a (W.sums a + one + D) })
    else do
      let m ← sample Stock.key; let w := entry A (W.bits π.nonce j) m + one
      let d ← sample (if N.Last a r.crew j then pure (W.sums a + w + N.sixteenth a + R) else unif _)
      pure (some (e.cells (p := p) r.crew j d), B,
        { W with masks := update W.masks a (update (W.masks a) j m), sums := update W.sums a (W.sums a + w - d) })
  | .round i ρ void, (B, W) => (fun o => (o.1, o.2, W)) <$> act Q n (.round i (N.turned (n, i) ρ) void) B
  | .showNonce m, s => (fun s => let x := s.2.nonces m; let u := update (s.2.bits m) (Γ.hidden r.crew) x.u
      (some ({ x with u := ∑ j ∈ Γ.signers r.crew, u j }, u), s)) <$> fetch Q n r (.nonce m) ((fun o =>
        (o.2, o.1.elim s.2 fun x => { s.2 with nonces := update s.2.nonces m x })) <$> act Q n (.showNonce m) s.1) s
  | .showBlock b, s => (fun s => (some (s.2.cores b), s)) <$> fetch Q n r (.block b) ((fun o =>
        (o.2, o.1.elim s.2 fun x => { s.2 with cores := update s.2.cores b x })) <$> act Q n (.showBlock b) s.1) s
  | .showDither i, s => (fun s => (some (s.2.dithers (n, i)), s)) <$>
      if (n, i) ∈ s.2.known then pure s else if s.1.entered (n, i) ≠ none then bare Q n r i s else
        (fun u => (s.1, { s.2 with dithers := update s.2.dithers (n, i) u, known := insert (n, i) s.2.known })) <$> sample (unif High)
end
/-- Adds the terms of the other honest signers to what the last step shows. -/
def complete (B : Book p Γ) (W : Side p Γ) : (x : Call p Γ) → x.Reply → x.Reply
  | .act n (.finish i ..), o => o.map (Option.map fun v => B.requests[n]?.elim v fun r =>
      v + released ((Γ.honest r.crew).erase (Γ.hidden r.crew)) (W.masks (n, i)) (W.bits (r.plan n i).nonce))
  | _, o => o
def relay : (x : Move p Γ) → Notes p Γ × Book p Γ × Side p Γ → Adversary p (x.Reply × Notes p Γ × Book p Γ × Side p Γ)
  | .old x _, (N, B, W) => (fun o => (complete B W x o.1, N, o.2, W)) <$> Book.step Q x B
  | .step n x, (N, B, W) => match B.key, B.requests[n]? with
    | some k, some r => if N.Admits Q B n r x then (fun o => (o.1, o.1.elim N (N.note n x), o.2)) <$> mimic e Q n r k.1.2 N x (B, W)
      else pure (none, N, B, W)
    | _, _ => pure (none, N, B, W)
/-- The adversary against the game of `Statement.Online`. It runs the network once. -/
def hide (A : Network p Γ (Bytes × Sig)) : Adversary p (Bytes × Sig) :=
  Prod.fst <$> A.serve (fun | .inl x, s => (·, s) <$> hash x | .inr x, s => relay e Q x s) ({}, {}, {})

/-! ## Many keys -/
variable (p Γ) in
abbrev AnyNetwork (K : ℕ) := Prog (Bytes ⊕ Fin K × Move p Γ) (Two (fun _ => Out) fun x => x.2.Reply) (Fin K × Bytes × Sig)
variable {K : ℕ}
/-- The game with `K` runs of key generation under one profile, one `C` and one choice of the sets `C⁺`. -/
def signingMany (A : AnyNetwork p Γ K) : P Prop := do
  let key ← sample (each K fun _ => ideal Stock.key)
  let ((k, msg, σ), st) ← A.serve (σ := Fin K → State p Γ) (fun
    | .inl x, st => (·, st) <$> call x
    | .inr x, st => (fun r => (r.1, update st x.1 r.2)) <$> move e Q (key x.1) x.2 (st x.1)) fun _ => ({}, {}, {}, 0)
  pure ((← accepts call 55 (key k).pub.pk msg σ) ∧ msg ∉ (st k).2.1.signed)
/-- The adversary against one key. It guesses a place for this key, and runs the other keys itself. -/
def anyKey [NeZero K] (A : AnyNetwork p Γ K) : Network p Γ (Bytes × Sig) := do
  let k ← sample (unif (Fin K)); let key ← sample (each K fun _ => ideal Stock.key)
  let ask := call (R := Two (fun _ => Out) (Move.Reply (p := p) (Γ := Γ)))
  (·.1.2) <$> A.serve (σ := Fin K → State p Γ) (fun
    | .inl x, st => (·, st) <$> ask (.inl x)
    | .inr x, st => if x.1 = k then (·, st) <$> ask (.inr x.2) else
      (fun r => (r.1, update st x.1 r.2)) <$> (move e Q (key x.1) x.2 (st x.1)).via fun y => ask (.inl y)) fun _ => ({}, {}, {}, 0)

/-! ## The claims -/
/-- **One hidden signer.** The network wins at most as often as the reduction does in the game under the rules. -/
def Hides : Prop := ∀ (p : Profile) (Γ : Parties) (e : Extra Γ) (Q : ℕ) (A : Network p Γ (Bytes × Sig)), e.Ok →
  Pr (signing e Q A) ≤ Pr (game Q (hide e Q A)) ∧
  ∀ h m, Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → (hide e Q A).Calls (h + 4 * m) m
/-- **The theorem,** for `K = n_key` keys, with all honest entries and ideal pads. -/
def Unforgeable : Prop := ∀ (p : Profile) (Γ : Parties) (e : Extra Γ) (Q K : ℕ) [NeZero K] (A : AnyNetwork p Γ K) (h m : ℕ),
  p.Ok → e.Ok → Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m →
  Pr (signingMany e Q A) ≤ K * bound Q (hide e Q (anyKey e Q A)) (h + 8 * m) m
/-- **The bound in numbers,** at up to `2^67` attempts for each key, `h + 8 m ≤ 2^128` and `2^100` other calls. The forger and the
solvers make at most `h + 12 m + 4` calls of the hash (`Costs`, at the counts that are claimed here). -/
def InNumbers : Prop := ∀ (p : Profile) (Γ : Parties) (e : Extra Γ) (Q K : ℕ) [NeZero K] (A : AnyNetwork p Γ K) (h m : ℕ),
  Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → let B := hide e Q (anyKey e Q A)
  B.Calls (h + 8 * m) m ∧ ∀ ε : ℝ, p.Ok → e.Ok → Q ≤ 2 ^ 67 → h + 8 * m ≤ 2 ^ 128 → m ≤ 2 ^ 100 →
    (∀ k < Q, (∀ copies, |World.rom.mlwe p.mask (detach Q B copies k)| ≤ ε) ∧ World.rom.mlwe p.mask (swap Q B k) ≤ ε) →
    Pr (signingMany e Q A) ≤ K * (World.rom.nma65 true (forger Q B) + 3 * Q * ε + 1 / 2 ^ 231)
end NunatakCores.Entries

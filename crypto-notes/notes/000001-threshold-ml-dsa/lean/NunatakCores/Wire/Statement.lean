import NunatakCores.Statement.Signers
import SeedEngine.Statement.Points
import Common.Tools.Mean
/-! # Nunatak on cores: signing on messages

`Statement.Signers` opens values through the functionality and reads Check off the true values. Here steps 6 to 8 are the messages of
section 4 of specs/nunatak-cores.md (section 2 of proofs/cores.md, step 8 by tags). Each honest signer holds points of degree `f` of the key,
of the items, of `W` and of the values for tags. It sends weighted points under pads, tests the reported values by its tags, and then sends its
masks under pads. The adversary reads each message, adds them up as it likes and reports any values.

* **Shares.** A value and the points of `f` holders `C⁺ ⊇ C` fix all points. The adversary names the points of `C⁺`, anew for each message. To draw them
  once and uniformly, as a dealer or a batch does, is one way to name them.
* **Pads.** The pad of two honest signers under a label is drawn when the first of them sends. This one adds it and the other subtracts it.
  A label holds the attempt and the view in place of their digest. Pads with a corrupt end are known, and are left out.
* **Tags.** The keys of honest signers are drawn once and serve all attempts. It names those of corrupt signers at its first call for the key, before the key shows. The adversary
  names `ϑ_v`, and its reply to `v` holds the two private sums plus the `ϑ_v` that `v` was told. A false Check is refused and drops nothing, so it may come again.
* The memory and the tests of the signers are those of `Book.step`, but for Check. A call still shows the sum that opens once all honest signers
  have sent on one view, but for the last step. As there, the adversary names the masks and bits of all signers but the hidden one.

**Still ideal:** key generation, batches (steps 1 to 5), pair keys and digests. One key, static corruption, a classical random oracle. The
reduction runs the adversary once, draws one uniform message for each call and computes the points that were named. Time is not counted. -/
noncomputable section
namespace NunatakCores.Wire
open Classical Finset Function Common Common.KeyOnly SeedEngine
variable {p : Profile} {Γ : Parties}

abbrev Place := Fin (6 * 256)
/-- Four bits for each place of `W`. -/
abbrev Bits := Place × Fin 4 → ZMod 2
/-- What the tags read: the bits of `W`, `ψ' - x₀` and `ψ`. -/
abbrev Tagged := Bits × Vec 6 Fq × Vec 5 Fq

variable (Γ) in
/-- Points of bits lie in `E`, those of residues in `Fq`, and those of tags in `F` and `K`. Each value stands at a slot, which is 0 in plain Shamir sharing. -/
structure Rings where
  (E F K Keys : Type)
  [ringE : CommRing E] [ringF : CommRing F] [ringK : CommRing K] [finF : Fintype F] [finK : Fintype K] [fin : Fintype Keys] [some : Nonempty Keys]
  (bit : Points Γ.Party E) (res : Points Γ.Party Fq) (low : Points Γ.Party F) (top : Points Γ.Party K)
  (atBit : Place → E) (atRes : Fq) (atLow : F) (atTop : K)
  (up : ZMod 2 → E) (pr : E →+ ZMod 2) (upLow : Fq →+* F) (upTop : ZMod 2 → K)
  /-- The weights that the keys `(K_v, K'_v)` of a signer give. -/
  (weighResp : Keys → Vec 5 F) (weighLow : Keys → Vec 6 F) (weighTop : Keys → Place × Fin 4 → K)
  /-- The modulus of the last step. -/
  modulus : ℕ
  [pos : NeZero modulus]
attribute [instance] Rings.ringE Rings.ringF Rings.ringK Rings.finF Rings.finK Rings.fin Rings.some Rings.pos

variable (R : Rings Γ)
abbrev Tag := R.F × R.K
def Rings.tag (k : R.Keys) (x : Tagged) : Tag R :=
  (∑ i, R.weighLow k i * R.upLow (x.2.1 i) + ∑ i, R.weighResp k i * R.upLow (x.2.2 i), ∑ e, R.weighTop k e * R.upTop (x.1 e))
/-- The premises on the rings, with the error `ε`. -/
structure Rings.Ok (ε : ℝ) : Prop where
  slots : (∀ i, R.bit.Slot (R.atBit i)) ∧ R.res.Slot R.atRes ∧ R.low.Slot R.atLow ∧ R.top.Slot R.atTop
  back : ∀ d, R.pr (R.up d) = d
  large : 1 / (Fintype.card (Tag R) : ℝ) ≤ ε
  /-- The tags of two values differ by a given amount with a chance of at most `ε`. -/
  apart : ∀ x x' : Tagged, x ≠ x' → ∀ y, mean (unif R.Keys) (fun k => ind (R.tag k x - R.tag k x' = y)) ≤ .ofReal ε

/-! ## Labels and terms -/
variable (p) in
inductive Label
  | top (a : Name) (msg : Bytes) | block (a : Name) (b : p.Slot) (v : Told) | nonce (a : Name) (v : Told)
  | release (a : Name) (v : Told) (ψ : Vec 5 Fq)
def Label.attempt : Label p → Name | top a _ | block a .. | nonce a _ | release a .. => a
/-- The step on the nonce also holds the terms of the tags toward each signer. -/
abbrev Label.Msg : Label p → Type
  | top .. => Bits | block .. => Vec 6 Fq | nonce .. => Vec 5 Fq × (Γ.Party → Tag R) | release .. => Vec 5 (ZMod R.modulus)
instance (l : Label p) : AddCommGroup (l.Msg R) := match l with | .top .. | .block .. | .nonce .. | .release .. => inferInstance
instance (l : Label p) : Fintype (l.Msg R) := match l with | .top .. | .block .. | .nonce .. | .release .. => inferInstance

/-- What the adversary names with a call. Of points, only those of `C⁺` are read. -/
structure Named where
  top : Place × Fin 4 → Γ.Party → R.E := 0
  (core s₂ : Place → Γ.Party → Fq := 0) (nonce s₁ : Fin (5 * 256) → Γ.Party → Fq := 0)
  /-- For each signer `v`: `ϑ_v`, the points of `ζ_v`, and those of `σ_v`. -/
  (theta : Γ.Party → Tag R := 0) (zeta : Γ.Party → Γ.Party → Tag R := 0) (sigma : Γ.Party → Fin 256 → Γ.Party → R.F := 0)
  /-- `8 m_j + u_j` of a signer that is not hidden. -/
  rest : Vec 5 ℤ := 0
  reply : Tag R := 0
  /-- The tag keys of corrupt signers. -/
  bad : Γ.Party → R.Keys := fun _ => Classical.arbitrary _
/-- The shared values that the messages of an attempt read, and `8 m + u` of the hidden signer. -/
structure Shared where
  top : Place × Fin 4 → R.E := 0
  (core s₂ : Vec 6 Fq := 0) (nonce s₁ : Vec 5 Fq := 0)
  (zeta : Γ.Party → Tag R := 0) (sigma : Γ.Party → Fin 256 → R.F := 0)
  own : Vec 5 ℤ := 0
variable {R}
/-- The bits of `W = w₁ - ⌊J/2^(r - 4)⌋`. -/
def bitsOf (p : Profile) (J : Vec 6 ℕ) (w : High) : Bits := fun e => ((w e.1 - (J e.1 / 2 ^ (p.r - 4) : ℕ)).val / 2 ^ e.2.val : ℕ)
/-- The values of a draw under the key `s` and the tag keys `k`. Here `σ_v` has one entry for each power of `X`, a public linear change of its form by slots. -/
def shared (s : Pair) (k : Γ.Party → R.Keys) (θ : Γ.Party → Tag R) (W : Bits) (x : Draw p) : Shared R where
  top e := R.up (W e)
  core := x.xi'
  s₂ := modq s.2
  nonce := x.items.1.xi
  s₁ := modq s.1
  zeta v := R.tag (k v) (W, x.xi', x.items.1.xi) - θ v
  sigma v n := (R.tag (k v) (0, (-16 : Fq) • scale (Pi.single n 1) (modq s.2), (8 : Fq) • scale (Pi.single n 1) (modq s.1))).1
  own := x.release
variable (C' : Finset Γ.Party)
/-- The term of signer `j` of the crew `c`: the table in section 4 of the specification. -/
def term (c : Γ.Crew) (j : Γ.Party) (N : Named R) (o : Shared R) : (l : Label p) → l.Msg R :=
  let S := Γ.signers c
  let pt {n : ℕ} (v : Vec n Fq) (y : Fin (n * 256) → Γ.Party → Fq) : Vec n Fq := fun i => R.res.fill R.atRes C' (v i) (y i) j
  fun
  | .top .. => fun e => R.pr (R.bit.weight (R.atBit e.1) S j * R.bit.fill (R.atBit e.1) C' (o.top e) (N.top e) j)
  | .block _ b v => onSlot b (R.res.weight R.atRes S j • (pt o.core N.core - (16 : Fq) • scale v.chal (pt o.s₂ N.s₂)))
  | .nonce _ v => (R.res.weight R.atRes S j • (pt o.nonce N.nonce + (8 : Fq) • scale v.chal (pt o.s₁ N.s₁)), fun t => if t ∈ S then
      (R.low.weight R.atLow S j * (R.low.fill R.atLow C' (o.zeta t).1 (fun i => (N.zeta t i).1) j +
          ∑ n, v.chal n * R.low.fill R.atLow C' (o.sigma t n) (N.sigma t n) j),
        R.top.weight R.atTop S j * R.top.fill R.atTop C' (o.zeta t).2 (fun i => (N.zeta t i).2) j) else 0)
  | .release .. => fun i => (if j = Γ.hidden c then o.own i else N.rest i : ℤ)
/-- A signer keeps the entry of the tags toward itself. -/
def Label.shown (j : Γ.Party) : (l : Label p) → l.Msg R → l.Msg R
  | nonce .., y => (y.1, update y.2 j 0)
  | _, y => y
variable (p R) in
abbrev Kept := Name → Told → Γ.Party → Tag R
def Label.keep (j : Γ.Party) (k : Kept R) : (l : Label p) → l.Msg R → Kept R
  | nonce a v, y => update k a (update (k a) v (update (k a v) j (y.2 j)))
  | _, _ => k

/-! ## The game -/
variable (p R) in
/-- Who has sent under a label, the pad that a sender has added for each other signer, and the entries that were kept. -/
structure Links where
  who : Label p → Finset Γ.Party := fun _ => ∅
  pads : (l : Label p) → Γ.Party → Γ.Party → l.Msg R := 0
  kept : Kept R := 0
variable (p R) in
abbrev Message := (l : Label p) × l.Msg R
/-- Signer `j` of the honest signers `H` sends its term `t`, once. -/
def Links.send (W : Links p R) (H : Finset Γ.Party) (j : Γ.Party) (l : Label p) (t : l.Msg R) : PMF (Option (Message p R) × Links p R) :=
  if j ∈ H \ W.who l then (unif (Γ.Party → l.Msg R)).map fun u =>
    let y := t + ∑ i ∈ H.erase j, if i ∈ W.who l then -W.pads l i j else u i
    (some ⟨l, l.shown j y⟩, ⟨update W.who l (insert j (W.who l)), update W.pads l (update (W.pads l) j u), l.keep j W.kept y⟩)
  else .pure (none, W)
/-- The values for step 4. -/
def roundOf (B : Book p Γ) (a : Name) : Round p := (B.rounds a).elim ⟨0, 0, default⟩ (·.1)
/-- The sender and the label of a call that was taken, read off the book after it. -/
def sends (B : Book p Γ) : (x : Call p Γ) → x.Reply → Option (Γ.Party × Label p)
  | .act n (.top i j msg), some _ => some (j, .top (n, i) msg)
  | .act n (.openBlock i j b), some _ => (B.phase j (n, i)).map fun t => (j, .block (n, i) b t.2)
  | .act n (.openNonce i j), some _ => (B.phase j (n, i)).map fun t => (j, .nonce (n, i) t.2)
  | _, _ => none
/-- The view on which `j` has opened the nonce. -/
def waits (B : Book p Γ) (a : Name) (j : Γ.Party) : Option Told := match B.phase j a with
  | some (.after s, v) => if s = p.slots then some v else none
  | _ => none
/-- What `j` was told, in the form that the tags read. -/
def told (B : Book p Γ) (a : Name) (w : High) (ψ' : Vec 6 Fq) (ψ : Vec 5 Fq) : Tagged :=
  (bitsOf p (roundOf B a).J w, ψ' - (16 : Fq) • p.moved (roundOf B a).J, ψ)
/-- (T2). -/
def Passes (p : Profile) (ψ : Vec 5 Fq) : Prop := ∀ l, p.above l + 8 * 196 ≤ (ψ l).val ∧ (ψ l).val + p.below l + 8 * 196 < q

variable (p R) in
abbrev Move := Call p Γ × Named R
abbrev Move.Reply (x : Move p R) : Type := x.1.Reply × Option (Message p R)
/-- Each move also shows the book, which holds no secret. -/
abbrev Move.Shows (x : Move p R) : Type := x.Reply × Book p Γ
variable (p R) in
abbrev Player (α : Type) := Prog (Bytes ⊕ Move p R) (Two (fun _ => Out) Move.Shows) α
variable (p R) in
abbrev State := (Book p Γ × Seen p × Vault p) × Links p R
variable (Q : ℕ) (key : Key) (k : Γ.Party → R.Keys)
/-- The message of `j` under `l`, on the values of the attempt. -/
def post (N : Named R) (s : State p R) (j : Γ.Party) (l : Label p) : PMF (Option (Message p R) × Links p R) :=
  let a := l.attempt; let ρ := roundOf s.1.1 a; let x := s.1.2.2.draw s.1.2.1 a
  s.1.1.requests[a.1]?.elim (.pure (none, s.2)) fun r => s.2.send (Γ.honest r.crew) j l
    (term C' r.crew j N (shared key.2 k N.theta (bitsOf p ρ.J (x.top (s.1.2.1.tries a).setting ρ)) x) l)
/-- One move. Step 4 of the signers runs Check on the reply, and on *true* tests `ψ`, closes the attempt and sends the masks. -/
def move : (x : Move p R) → State p R → P (x.Reply × State p R)
  | (.act n (.finish i j ψ), N), (⟨B, s⟩, W) => match waits B (n, i) j with
    | some v => if N.reply + W.kept (n, i) v j = R.tag (k j) (told B (n, i) v.top v.low ψ) then
        if Passes p ψ then
          let B := { B.close j (n, i) with sent := update B.sent (n, i) (insert j (B.sent (n, i))) }
          (fun o => ((some none, o.1), (B, s), o.2)) <$> sample (post C' key k N ((B, s), W) j (.release (n, i) v ψ))
        else pure ((some none, none), (B.close j (n, i), s), W)
      else pure ((none, none), (B, s), W)
    | none => pure ((none, none), (B, s), W)
  | (x, N), (s, W) => do
    let o ← whole Q key x s
    (fun m => ((o.1, m.1), o.2, m.2)) <$> sample ((sends o.2.1 x o.1).elim (.pure (none, W)) fun z => post C' key k N (o.2, W) z.1 z.2)
/-- The tag keys of all signers, if the corrupt ones hold `bad`. -/
def keys (bad k : Γ.Party → R.Keys) : Γ.Party → R.Keys := fun j => if j ∈ Γ.C then bad j else k j
/-- The tag keys of corrupt signers after a call. -/
def named (B : Book p Γ) (bad : Γ.Party → R.Keys) : Move p R → Γ.Party → R.Keys
  | (.key, N) => if B.key = none then N.bad else bad
  | _ => bad
/-- The game for one key. -/
def game (A : Player p R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let k ← sample (unif (Γ.Party → R.Keys))
  let ((msg, σ), (s, _), _) ← A.serve (σ := State p R × (Γ.Party → R.Keys)) (fun
    | .inl x, s => (·, s) <$> call x
    | .inr x, s => (fun o => ((o.1, o.2.1.1), o.2, named s.1.1.1 s.2 x)) <$> move C' Q key (keys s.2 k) x s.1) ((({}, {}, {}), {}), ({} : Named R).bad)
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ msg ∉ s.1.signed)

/-! ## The reduction -/
variable (p R) in
/-- Who has sent under a label, and the sum of the messages less their named parts. -/
structure Notes where
  who : Label p → Finset Γ.Party := fun _ => ∅
  excess : (l : Label p) → l.Msg R := 0
variable (bad : Γ.Party → R.Keys)
/-- The sum that opens under a label, from the values that have shown. Entries toward honest signers stay as in `u`. -/
def opened (B : Book p Γ) (c : Γ.Crew) (z : Vec 5 ℤ) : (l : Label p) → (rest u : l.Msg R) → l.Msg R := fun l rest u =>
  let t := B.truth l.attempt; let x := told B l.attempt t.1 t.2.1 t.2.2
  match l, rest, u with
  | .top .., rest, _ => x.1 + rest
  | .block _ b _, rest, _ => onSlot b x.2.1 + rest
  | .nonce .., rest, u => (x.2.2 + rest.1, fun v => if v ∈ Γ.honest c then u.2 v else
      (if v ∈ Γ.signers c then R.tag (bad v) x else 0) + rest.2 v)
  | .release .., rest, _ => (fun i => (z i : ZMod R.modulus)) + rest
/-- A message is uniform, unless it is the last under its label. It reads no secret. -/
def fake (N : Named R) (B : Book p Γ) (M : Notes p R) (z : Vec 5 ℤ) (j : Γ.Party) (l : Label p) : PMF (Option (Message p R) × Notes p R) :=
  B.requests[l.attempt.1]?.elim (.pure (none, M)) fun r => let H := Γ.honest r.crew
    if j ∈ H \ M.who l then (unif (l.Msg R)).map fun u =>
      let known := term C' r.crew j N { zeta := -N.theta } l
      let y := l.shown j (if H.erase j ⊆ M.who l then opened bad B r.crew z l (known - M.excess l) u else u)
      (some ⟨l, y⟩, ⟨update M.who l (insert j (M.who l)), update M.excess l (M.excess l + y - known)⟩)
    else .pure (none, M)
/-- Check is *true* if all honest signers have sent on this view, the reply is the true sum, and the book finds the reported values true. -/
def relay : (x : Move p R) → Book p Γ × Notes p R → Adversary p (x.Reply × Book p Γ × Notes p R)
  | (.act n (.finish i j ψ), N), (B, M) => match waits B (n, i) j, B.requests[n]? with
    | some v, some r => if Γ.honest r.crew ⊆ M.who (.nonce (n, i) v) ∧ N.reply = (M.excess (.nonce (n, i) v)).2 j then do
        let o ← Book.step Q (.act n (.finish i j ψ)) B
        match o.1 with
        | some z =>
          if Passes p ψ then (fun m => ((some none, m.1), o.2, m.2)) <$> sample (fake C' bad N o.2 M (z.getD 0) j (.release (n, i) v ψ))
          else pure ((some none, none), o.2, M)
        | none => pure ((none, none), o.2, M)
      else pure ((none, none), B, M)
    | _, _ => pure ((none, none), B, M)
  | (x, N), (B, M) => do
    let o ← Book.step Q x B
    (fun m => ((o.1, m.1), o.2, m.2)) <$> sample ((sends o.2 x o.1).elim (.pure (none, M)) fun z => fake C' bad N o.2 M 0 z.1 z.2)
/-- The adversary against the game of `Statement.Online`. -/
def simulate {α : Type} (A : Player p R α) : Adversary p α :=
  Prod.fst <$> A.serve (σ := (Book p Γ × Notes p R) × (Γ.Party → R.Keys)) (fun
    | .inl x, s => (·, s) <$> hash x
    | .inr x, s => (fun o => ((o.1, o.2.1), o.2, named s.1.1 s.2 x)) <$> relay C' Q s.2 x s.1) (({}, {}), ({} : Named R).bad)

/-! ## The claims -/
/-- **Messages show no more than the ideal steps** (Lemma 2 on cores, first kind, for a forgery). Each call pays for one false *true* in Check. -/
def Realizes : Prop := ∀ (p : Profile) (Γ : Parties) (R : Rings Γ) (C' : Finset Γ.Party) (Q : ℕ)
    (A : Player p R (Bytes × Sig)) (h m : ℕ) (ε : ℝ), Γ.Ok → R.Ok ε → Γ.C ⊆ C' → #C' = Γ.f →
  Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m →
  Pr (game C' Q A) ≤ Pr (NunatakCores.game Q (simulate C' Q A)) + m * ε ∧ (simulate C' Q A).Calls (h + 4 * m) m
/-- **The theorem on messages,** for one key. -/
def Unforgeable : Prop := ∀ (p : Profile) (Γ : Parties) (R : Rings Γ) (C' : Finset Γ.Party) (Q : ℕ)
    (A : Player p R (Bytes × Sig)) (h m : ℕ) (ε : ℝ), p.Ok → Γ.Ok → R.Ok ε → Γ.C ⊆ C' → #C' = Γ.f →
  Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m →
  Pr (game C' Q A) ≤ bound Q (simulate C' Q A) (h + 4 * m) m + m * ε
/-- **In numbers,** at up to `2^67` attempts, `h + 4 m ≤ 2^128`, `2^100` other calls and tags that fail with a chance of `2^-252`. -/
def InNumbers : Prop := ∀ (p : Profile) (Γ : Parties) (R : Rings Γ) (C' : Finset Γ.Party) (Q : ℕ)
    (A : Player p R (Bytes × Sig)) (h m : ℕ) (ε : ℝ), p.Ok → Γ.Ok → R.Ok (1 / 2 ^ 252) → Γ.C ⊆ C' → #C' = Γ.f →
  Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → Q ≤ 2 ^ 67 → h + 4 * m ≤ 2 ^ 128 → m ≤ 2 ^ 100 →
  let B := simulate C' Q A
  (∀ n < Q, (∀ copies, |World.rom.mlwe p.mask (detach Q B copies n)| ≤ ε) ∧ World.rom.mlwe p.mask (swap Q B n) ≤ ε) →
  Pr (game C' Q A) ≤ World.rom.nma65 true (forger Q B) + 3 * Q * ε + 1 / 2 ^ 231 + m / 2 ^ 252
end NunatakCores.Wire

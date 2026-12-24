import Ogive.Statement
import Common.Hops.Proof.Eval
/-! # Witnesses and controls

The games can be played and won, honest values decode, and rules of section 6 of proofs/ogive.md matter. The honest runs have a positive chance and no more, and the proofs play them on
a toy setting with zero pieces and nonces. No run here has real samplers or a helper, and Witness/Runs adds a corrupt signer, a grid, a later stage, two pools and slots. No claim joins an
honest run at another key to a signature, and none says what Commit and Open send, but for the link string, or List and Score among three signers. A control drops one rule from a function of the protocol and shows what the coordinator then reads, or shows what a rule refuses. No control
wins a game, and single use of a nonce rests on the claims FrontStep. -/
noncomputable section
namespace Ogive.Witness
open Classical Function Common Common.Hop
open Finset hiding image
open Rime (Challenge)
variable {f : Form} {Γ : Setting} {Q α : Type} {R : Q → Type}

/-! ## Honest coordinators -/
abbrev Moves (f : Form) (Γ : Setting) (R : Q → Type) := Prog (Ora f Γ ⊕ Q) (Two Ora.Reply R)
def send (x : Q) : Moves f Γ R (R x) := call (R := Two Ora.Reply R) (.inr x)
/-- Runs code that calls the hashes alone. -/
def open' (p : Code f Γ α) : Moves f Γ R α := p.via fun
  | .inl y => call (R := Two Ora.Reply R) (.inl (.inl y)) | .inr (.inl x) => call (R := Two Ora.Reply R) (.inl (.inr (.inl x)))
  | .inr (.inr x) => pure x.law.support_nonempty.some
def nothing : Forgery := ([], ⟨[], 0, fun _ => false⟩)
/-- The attempts of a block of K from index 0 on, as Take opens them, and d₁ and μ of the list that holds them in order. -/
def listed (pk : PK) (r : Ask f Γ) (toss : Hash) (cm : Fin f.places → Hash) (sum : Fin 64 → Γ.ρ.Wrap) (sd : Fin f.places → Salt) :
    Code f Γ (Hash × Listed Unit) := do
  let K := r.places.length
  let pad ← each f.places fun l => (fun x => (padsOf K x.2).getD 0) <$> H (.commit r.pid 0 K (r.S l) (sd l))
  let ct ← H (.content r.pid r.S 0 K cm sum); let mu ← digest fips pk r.msg
  let l : List Attempt := ((List.finRange 64).take K).map fun t : Fin 64 => ⟨r.pid, t, toss, Γ.ρ.opened (sum t - f.add fun l => pad l t), ct⟩
  pure (← H (.list r.pid r.S r.approvers r.w mu (l.map fun x => (x.j, x.ct))), ⟨r.pid, mu, l, ()⟩)
/-- The signature from both halves of the summed response at the place n: it adds the shift and the offset modulo p', lifts the sum, and runs Combine. -/
def signature (A : Mat) (t : Vec 6 Fq) (msg : Bytes) (d₁ : Hash) (coin : Fin f.groups → Key) (y : ℕ × Attempt × Pick) (z : Resp × Resp) :
    Code f Γ Forgery := do
  let u := (← H (.shift coin d₁ y.1)).getD 0; let C := Rime.cells A Γ.ρ.hid (y.2.1.w + A.app (modq u))
  let sum : Vec 5 (ZMod p') := fun e => join z (m := 5 * 256) (by decide) e + (u e : ℤ) + (centred (Rime.shiftOf C.shift) e : ℤ)
  pure (((List.finRange 8).findSome? fun j => Rime.combine A t (C.w1 j) y.2.2.ctilde y.2.2.c (modq fun e => (sum e).valMinAbs)).elim nothing (msg, ·))
/-- The request for a list of the first K attempts of a pool on the empty message, with all places as approvers. -/
def request (pid : Hash) (S : Seats f Γ) (w K : ℕ) : Ask f Γ := ⟨pid, S, univ.image S, w, (List.range K).map (pid, ·), []⟩

/-- Three honest signers: a pool, a block of K, one list and one stage. All known pieces are zero. After Release it reclaims the later places and lists them again. It gives up
unless the first pass is at the place n and each request has a reply. -/
def three (S : Three.Seats Γ) (K n : ℕ) : Three.Adversary Γ := fun a => do
  let t := (← send (Three.Move.deal 0)).getD 0
  let pid := (← send (Three.Move.pool S 16 16)).getD 0; let toss := (← send (Three.Move.toss pid ⟨0, 0⟩)).getD 0
  let _ ← each 3 fun p => send (Three.Move.keep (S p) pid)
  let c ← each 3 fun p => send (Three.Move.commit (S p) pid 0 K)
  let cm (l : Fin 3) := ((c l).getD 0).1; let sum (j : Fin 64) := Form.three.add fun p => ((c p).getD 0).2 j
  let o ← each 3 fun p => send (Three.Move.open (S p) pid 0 K cm sum)
  let sd (p : Fin 3) := ((o p).getD 0).1 + ∑ l, ((o l).getD 0).2 p
  let took ← each 3 fun p => send (Three.Move.take (S p) pid 0 K sd)
  let r := request pid S 0 K
  let (d₁, l) ← open' (listed (.of a t) r toss cm sum sd)
  let h ← each 3 fun p => send (Three.Move.list (S p) r)
  let coin := ∑ p, (h p).getD 0
  let x ← each 3 fun p => send (Three.Move.score (S p) d₁ (.first K 0 coin))
  let told (g : Fin 3) := ((x g).getD 0).1 - ((x (g + 1)).getD 0).2.1
  let word := ∑ p, Three.Front.share p told ((x p).getD 0).2.2
  let places ← open' (picks a.2 t d₁ l coin 0 K)
  places[n]?.elim (pure nothing) fun y => do
    let z ← each 3 fun p => send (Three.Move.release (S p) d₁ (n + 1) (told (p + 1)))
    let sealed (p : Fin 3) := ∑ l, ((z l).getD 0).2 p
    let m ← each 3 fun p => open' do
      let pb ← H (.asked (← H (.asked d₁ (.first K 0 coin))) (.release (n + 1) (told (p + 1))))
      pure (((z p).getD 0).1 - (← H (.mask pb (S p) (sealed p))))
    let freed ← each 3 fun p => send (Three.Move.reclaim (S p) d₁ (sealed p))
    let again ← each 3 fun p => send (Three.Move.list (S p) { r with places := r.places.drop (y.1 + 1), msg := [0] })
    if ((List.finRange 64).find? (word · = 1)).map (·.val) = some n ∧ ∀ p, (c p).isSome ∧ (o p).isSome ∧ (took p).isSome ∧ (h p).isSome ∧ (x p).isSome ∧
        (z p).isSome ∧ (freed p).isSome ∧ (again p).isSome then open' (signature a.2 t [] d₁ coin y (Form.three.add m)) else pure nothing

/-- Two honest pairs in three rounds: a pool, a block of K, one list, one request Flags, and the Call of the place n. It reads the flags, keys and values show at
the places up to n from the bodies. It gives up unless a pair missed at each place before n, all four flags at n are 1, and each request has a reply. -/
def pairs (S : Pairs.Seats false Γ) (K n : ℕ) : Pairs.Adversary false Γ := fun a => do
  let t := (← send (Pairs.Move.deal 0)).getD 0
  let fresh ← each 4 fun p => (·.getD 0) <$> send (Pairs.Move.toss (S p) S K)
  let _ ← each 4 fun p => send (Pairs.Move.keep (slots := false) (Γ := Γ) p fresh)
  let pid ← open' (H (.pool S K fresh))
  let c ← each 4 fun p => send (Pairs.Move.commit (S p) pid 0 K)
  let cm (l : Fin 4) := ((c l).getD (0, 0, 0)).1; let sum (j : Fin 64) := (Form.pairs false).add fun p => ((c p).getD (0, 0, 0)).2.1 j
  let link (p : Fin 4) := ((c (Pairs.mateOf p)).getD (0, 0, 0)).2.2
  let o ← each 4 fun p => send (Pairs.Move.open (S p) pid 0 K cm sum (link p))
  let sd (p : Fin 4) := ((o p).getD 0).1 + ∑ l, ((o l).getD 0).2 p
  let took ← each 4 fun p => send (Pairs.Move.take (S p) pid 0 K sd)
  let r := request pid S 0 K
  let (d₁, l) ← open' (listed (.of a t) r pid cm sum sd)
  let h ← each 4 fun p => send (Pairs.Move.list (S p) r)
  let coin (g : Fin 2) := ∑ p, if Pairs.groupOf p = g then ((h p).getD 0).1 else ((h p).getD 0).2
  let x ← each 4 fun p => send (Pairs.Move.flags (S p) d₁ 0 K (some coin))
  let first (p : Fin 4) := ((x p).getD (none, 0)).1.getD 0; let sent (p : Fin 4) := ((x p).getD (none, 0)).2
  let d ← open' (H (.opened d₁ coin))
  let places ← open' (picks a.2 t d₁ l coin 0 K)
  let two (g : Fin 2) (v : Fin 4 → Key) := (v (Pairs.seat g 0), v (Pairs.seat g 1))
  let ch ← each 2 fun g => open' (H (.begin d (S.group g) (two g fun p => (first p).1) (two (g + 1) fun p => (first p).2)))
  let bodies (ch : Fin 2 → Hash) (m : Fin 64) := each 4 fun p => open' do
    let pad ← H (.body (ch (Pairs.groupOf p)) (S p) (link p)); pure ((sent p).1 m + pad.1, (sent p).2.1 m + pad.2)
  let (ch, missed) ← ((List.finRange 64).take n).foldlM (fun (y : (Fin 2 → Hash) × Bool) m => do
    let b ← bodies y.1 m
    let ch ← each 2 fun g => let flag : Bool := (b (Pairs.seat g 0)).1 = 1
      open' (H (.chain (y.1 g) flag (if flag then two (g + 1) fun p => (b p).2 else 0)))
    pure (ch, y.2 && ∃ p, (b p).1 = 0)) (ch, true)
  let b ← bodies ch (Fin.ofNat 64 n)
  places[n]?.elim (pure nothing) fun y => do
    let z ← each 4 fun p => do
      let value ← open' (H (.shows (ch (Pairs.groupOf p)) (two (Pairs.groupOf p + 1) fun l => (b l).2)))
      Option.join <$> send (Pairs.Move.call (S p) d₁ y.1 value)
    if missed ∧ ∀ p, (b p).1 = 1 ∧ (c p).isSome ∧ (o p).isSome ∧ (took p).isSome ∧ (h p).isSome ∧ (x p).isSome ∧ (z p).isSome then
      open' (signature a.2 t [] d₁ coin y ((Form.pairs false).add fun p => (z p).getD 0)) else pure nothing
/-- The goal of an honest run: a valid signature on a message that an opened list holds. -/
def Signed : Goal f Γ := fun log msg => ¬ Unopened log msg
/-- **The games can be played.** Three signers sign on the second of three places, and list the third again. Two pairs sign on the second place, after a place at which
a pair missed. The runs show the order of the steps. Sends shows the values of Release and Call, and Replies those of List and Flags. -/
def Played : Prop := (∃ (Γ : Setting) (S : Three.Seats Γ), 0 < (Three.game Signed).chance (three S 3 1)) ∧
  ∃ (Γ : Setting) (S : Pairs.Seats false Γ), 0 < (Pairs.game Signed).chance (pairs S 2 1)
/-- A forger that bets on the key zero. -/
def forger (deal : Q) : Rho × Mat → Moves f Γ R Forgery := fun a => do
  let _ ← send deal
  open' do pure ([], ⟨take 48 (← fips ((← digest fips (.of a 0) []) ++ w1Encode 0)), 0, fun _ => false⟩)
/-- **The games can be won:** if the piece is always zero and passes the key check, the forger wins each run. -/
def Won : Prop := ∀ Γ : Setting, Γ.D.piece = pure (some 0) →
  (Γ.ρ.Passes 0 → (Three.game Unopened).chance (forger (Γ := Γ) (.deal 0)) = 1) ∧
  ∀ slots, Γ.ρ.Checked 0 → (Pairs.game Unopened).chance (forger (f := .pairs slots) (Γ := Γ) (.deal 0)) = 1

/-! ## Honest values decode -/
/-- Pads cancel in a sum. On a grid the parts add to the sum of all values. The coded halves add to the sum of the nonces plus c times the key. The two keys for a party
add to its seal. -/
def Decodes : Prop :=
  (∀ (f : Form) (ρ : Row) (x pad : Fin f.places → ρ.Half), f.add (x + pad) - f.add pad = f.add x) ∧
  (∀ (f : Form) (ρ : Row) (a : Fin f.groups → ρ.Value), ρ.L ≠ 0 →
    f.add (ρ.part f a) = (ρ.bracket (half 768 false (∑ g, a g)), ρ.bracket (half 768 true (∑ g, a g)))) ∧
  (∀ (Γ : Setting) (s : Γ.Party → Pair) (S : Three.Seats Γ) (y : Fin 3 → Vec 5 ℤ) c R, Seated .three S →
    join (Form.three.add fun p => Three.coded p (fun g => Three.response (y g) c (Three.triple s S g)) R) (m := 5 * 256) (by decide) =
      fun e => (((∑ g, y g + scale c (∑ v, s v).1) e : ℤ) : ZMod p')) ∧
  ∀ (Γ : Setting) g pid (S : Three.Seats Γ) lb l,
    Hop.eval g (Three.covered pid S (l + 1) lb) l + Hop.eval g (Three.covered pid S (l + 2) lb) l = Hop.eval g (Three.sealOf S l lb)

/-- Among two pairs, at each table and with the link strings x that the mates send: each place takes its link key, the replies to List add to the coin, the first values give the
first value of each chain, and the keys that a pair sends for a flag are those that the other pair hashes into its chain and into show. The parts add to the sum of both responses
modulo p'. -/
def Links : Prop := ∀ slots (Γ : Setting) g pid (S : Pairs.Seats slots Γ) d,
  let x (p : Fin 4) : Key := Hop.eval g (Pairs.link pid S p) + Hop.eval g (F (f := .pairs slots) (.link (S (Pairs.mateOf p)) (S p) pid))
  let held (p : Fin 4) : Key := Hop.eval g (Pairs.taken pid S p (x p))
  let two (G : Fin 2) (v : Fin 4 → Key) := (v (Pairs.seat G 0), v (Pairs.seat G 1))
  (∀ p, held p = Hop.eval g (Pairs.link pid S p)) ∧
  (∀ G, ∑ p, (if Pairs.groupOf p = G then Hop.eval g (halfOf pid S d G p) else g (.inr (.inl (.across (held p) d)))) = Hop.eval g (Pairs.coinOf pid S d G)) ∧
  (∀ G, Hop.eval g (Pairs.begin pid S G d) = g (.inr (.inl (.begin d (S.group G) (two G fun l => Hop.eval g (stream pid S (Pairs.groupOf l) (.mate d (S l))))
    (two (G + 1) fun l => g (.inr (.inl (.start (held l) d)))))))) ∧
  (∀ G n flag, Hop.eval g (Pairs.keys pid S G d n flag) = two (G + 1) fun l => g (.inr (.inl (.key (held l) d n flag)))) ∧
  ∀ z : Fin 2 → Vec 5 ℤ, join ((Form.pairs slots).add fun p => Pairs.partOf p (z (Pairs.groupOf p))) (m := 5 * 256) (by decide) =
    fun e => (((∑ G, z G) e : ℤ) : ZMod p')
/-- What Release and Call send, at each table and for each key. Let three signers hold one attempt x with one pick at the place n of their stages, and one digest after their Claims.
Then each replies, and the halves less their masks under the sums of the keys add to the nonces of x plus c times the key, modulo p'. A Call that replies in three rounds sends the part of
the nonce of the caller's pair plus c times its piece. -/
def Sends : Prop :=
  (∀ (Γ : Setting) g A s (S : Three.Seats Γ) (k : Fin 3 → Three.Keeper Γ) d₁ n (told : Fin 3 → Counts Γ) pid called x pk d', Seated .three S → 1 ≤ n →
    (∀ p, ∃ l P coin d₂ d done st, (k p).lists d₁ = some l ∧ l.pid = pid ∧ (k p).pools pid = some P ∧ P.S = S ∧ P.p = p ∧
      l.more.phase = .scored coin d₂ d done st ∧ st.places[n - 1]? = some (called, x, pk) ∧
      Hop.eval g (Three.claim pid P d st (told p) (fun e => if e.val + 1 = n then 1 else 0) n).run = some d') →
    ∃ z : Fin 3 → Resp × (Fin 3 → Key), (∀ p, (Hop.eval g (Three.release A s (S p) (k p) d₁ n (told p))).1 = some (z p)) ∧
      let mask (p : Fin 3) : Resp := Hop.eval g (do
        H (f := .three) (.mask (← H (.asked (((k p).lists d₁).elim 0 (·.more.pb)) (.release n (told p)))) (S p) (∑ l, (z l).2 p)))
      join (Form.three.add fun p => (z p).1 - mask p) (m := 5 * 256) (by decide) = fun e =>
        (((∑ G, ((Hop.eval g (nonce A x.pid S x.toss x.j G)).getD 0).1 + scale pk.c (∑ v, s v).1) e : ℤ) : ZMod p')) ∧
  ∀ (Γ : Setting) g A s (k : Pairs.Keeper false Γ) d₁ n value l P y z, k.lists d₁ = some l → k.pools l.pid = some P → l.more.chain.bind (·.kept n) = some y →
    (Hop.eval g (Pairs.call A s k d₁ n value)).1 = some z → let G := Pairs.groupOf P.p
    z = some (Pairs.partOf P.p (((Hop.eval g (nonce A y.x.pid P.S y.x.toss y.x.j G)).getD 0).1 + scale y.pick.c (s G).1))

/-- What List and Flags send among two pairs, at each table: the values that Links names, and in three rounds a body with the flag and its key under the pad of the chain value. -/
def Replies : Prop := ∀ slots (Γ : Setting) (g : (z : Ora (.pairs slots) Γ) → z.Ans),
  (∀ (k : Pairs.Keeper slots Γ) pk r y, Hop.eval g (Pairs.list k pk r).run = some y → ∃ P, k.pools r.pid = some P ∧
    y.1 = (Hop.eval g (halfOf r.pid P.S y.2.1 (Pairs.groupOf P.p) P.p),
      g (.inr (.inl (.across (Hop.eval g (Pairs.taken r.pid P.S P.p (P.more.string.getD 0))) y.2.1))))) ∧
  (∀ pid (S : Pairs.Seats slots Γ) p x d₁ coin y, Hop.eval g (Pairs.enter pid S p x d₁ none (some coin)).run = some y → let d := g (.inr (.inl (.opened d₁ coin)))
    y.1 = some (Hop.eval g (stream pid S (Pairs.groupOf p) (.mate d (S p))), g (.inr (.inl (.start (Hop.eval g (Pairs.taken pid S p x)) d)))) ∧
      y.2.d = d ∧ y.2.ch = Hop.eval g (Pairs.begin pid S (Pairs.groupOf p) d)) ∧
  ∀ pid (S : Pairs.Seats slots Γ) p x how y l (m : Fin 64) used out (c : Pairs.Chain),
    let flag := (Hop.eval g (how y)).1; let pad := g (.inr (.inl (.body c.ch (S p) x)))
    (Hop.eval g (Pairs.bodies pid S p x 0 how (y :: l) m used out c)).1.1 m = (if flag then 1 else 0) + pad.1 ∧
    (Hop.eval g (Pairs.bodies pid S p x 0 how (y :: l) m used out c)).1.2.1 m = g (.inr (.inl (.key (Hop.eval g (Pairs.taken pid S p x)) c.d y.1 flag))) + pad.2
/-- The link string among two pairs. At each table a Commit that replies sends the string that Links names for the mate, whatever the block, and leaves the taken string as it was.
Once y is taken, an Open on y runs the steps of a block and keeps the pool, and an Open on another string is refused and spends the block. At some table a new keeper of the form with no slots
that keeps a pool with no string replies to Commit, Open, a second Commit and a second Open on the same string. -/
def Relinks : Prop := (∀ slots (Γ : Setting) pid i (k : Pairs.Keeper slots Γ) P a K, k.pools pid = some P →
    (∀ g A r, let z := Hop.eval g (Pairs.commit pid A i k a K); z.1 = some r →
      r.2.2 = Hop.eval g (Pairs.link pid P.S (Pairs.mateOf P.p)) + Hop.eval g (F (f := .pairs slots) (.link i (P.S (Pairs.mateOf P.p)) pid)) ∧
      (z.2.pools pid).map (·.more.string) = some P.more.string) ∧
    ∀ cm sum x y, P.more.string = some y → Pairs.open pid i k a K cm sum x =
      if x = y then (fun r => (r.1, if r.1.isSome then r.2.setPool pid P else r.2)) <$> Ogive.open i k pid a K cm sum
      else pure (none, k.setBlock (pid, a) none)) ∧
  ∃ (Γ : Setting) (g : _) (A : Mat) (pid : Hash) (i : Γ.Party) (P : Pairs.Pool false Γ) (K : ℕ) (cm : _) (sum : _) (y : Key), P.more.string = none ∧
    let z₁ := Hop.eval g (Pairs.commit pid A i (Keeper.empty.keep pid P) 0 K); let z₂ := Hop.eval g (Pairs.open pid i z₁.2 0 K cm sum y)
    let z₃ := Hop.eval g (Pairs.commit pid A i z₂.2 K K); let z₄ := Hop.eval g (Pairs.open pid i z₃.2 K K cm sum y)
    z₁.1.isSome ∧ z₂.1.isSome ∧ z₃.1.isSome ∧ z₄.1.isSome

/-! ## Controls -/
section
variable (s : ℕ) (o : Fin 3 → Counts Γ) (b : Fin 3 → Fin 64 → Γ.ρ.Circle → ZMod 2) (x : Fin 3 → Masks Γ)
/-- The verdict bit of the place k at the value v, and what all places send for k at the values that give v, at the entry k. -/
def bitAt (k : Fin 64) (v : Γ.ρ.Circle) : ZMod 2 := ∑ g, b g k v
def rowsAt (k : Fin 64) (v : Γ.ρ.Circle) : ZMod 2 := ∑ p, (Three.tables s p o b x).1 k (v - o p k - o (p + 2) k - Γ.ρ.lo) k
end
/-- With no hiding bits the word shows each bit. With no cancelling masks the rows and pads of one place show its bit. With no pads on rows, the rows show the whole table of a
kit up to one bit. -/
def StageNeeds : Prop := ∀ (Γ : Setting) (s : ℕ) (o : Fin 3 → Counts Γ) b (x : Fin 3 → Masks Γ) (k : Fin 64), k.val < s → let v := ∑ g, o g k + Γ.ρ.lo
  ((∀ g, (x g).1 = 0) → (∑ p, Three.Front.share p o (Three.tables s p o b x)) k = bitAt b k v) ∧
  ((∀ g, (x g).2.1 = 0) → ∑ p, ((Three.tables s p o b x).1 k (o (p + 1) k) k + (Three.tables s p o b x).2 k k) = bitAt b k v) ∧
  ((∀ g, (x g).2.2.2 = 0) → ∀ v v', rowsAt s o b x k v + rowsAt s o b x k v' = bitAt b k v + bitAt b k v')
/-- Two responses on one nonce show (c - c') times the share, two values o under one mask show the difference of two counts, and with no spare row the pad shows
one word of ψ, which two stages on one digest share. -/
def OnceNeeds : Prop := (∀ y c c' X, 3 • (Three.response y c X - Three.response y c' X) = fun e => ((scale (c - c') X.1 e : ℤ) : ZMod p')) ∧
  (∀ (ρ : Row) (r : ρ.Circle) (n n' : ℤ), (r + n) - (r + n') = (n - n' : ℤ)) ∧
  ∀ (Γ : Setting) (s : ℕ) p o b (x : Fin 3 → Masks Γ) (k : Fin 64), k.val < s → (∀ g, (x g).2.2.1 k none = 0) →
    (Three.tables s p o b x).2 k = Three.clip s k ((x (p + 2)).2.2.2 k (o p k))
/-- The marks. Reclaim with a false value frees nothing, and with the seal it leaves the called place as it was. If it freed from the called place on, this place
would be free again. -/
def MarksNeed : Prop := ∀ (Γ : Setting) (k : Three.Keeper Γ) d₁ pid mu places pb sealed called x,
  k.lists d₁ = some ⟨pid, mu, places, pb, .released sealed called⟩ → places[called]? = some x → (places.map fun a => (a.pid, a.j)).Nodup →
  (∀ value ≠ sealed, (Three.reclaim k d₁ value).2.free = k.free) ∧ (Three.reclaim k d₁ sealed).2.free (x.pid, x.j) = k.free (x.pid, x.j) ∧
    (k.release (places.drop called)).free (x.pid, x.j) = some x
/-- The pieces in Claim. Two places hash the same three pieces exactly if the claimed bits are the sum of the true pieces. So with no pieces in the digest each claim
would fit. -/
def ClaimNeeds : Prop := ∀ (pc : Fin 3 → Word) (claimed : Word) (p p' : Fin 3), p ≠ p' →
  (update pc (p + 1) (pc p + pc (p + 2) + claimed) = update pc (p' + 1) (pc p' + pc (p' + 2) + claimed) ↔ claimed = ∑ g, pc g)
/-- (R1) and (R2). At each table of the oracles, a Call with a false value or at a place that missed sends nothing, frees nothing and closes the list. -/
def CallNeeds : Prop := ∀ slots (Γ : Setting) g A s (k : Pairs.Keeper slots Γ) d₁ n value l y, k.lists d₁ = some l → l.more.chain.bind (·.kept n) = some y →
  value ≠ y.shown ∨ ¬ y.flag → Hop.eval g (Pairs.call A s k d₁ n value) = (none, k.setList d₁ none)
/-- Single use. At each table, a second Take on a block is refused, and after a Commit that replies no Commit takes an index of its block. -/
def StepsOnce : Prop := ∀ f (Γ : Setting) (X Y : Type) g (k : Keeper f Γ X Y) pid a K,
  (∀ sd K' sd', (Hop.eval g (takeBlock (Hop.eval g (takeBlock k pid a K sd)).2 pid a K' sd')).1 = none) ∧
  ∀ A i a' K', let r := Hop.eval g (commit A i k pid a K); r.1.isSome → a' < a + K → Hop.eval g (commit A i r.2 pid a' K') = (none, r.2)
end Ogive.Witness

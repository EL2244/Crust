import LargeRobust.Statement.Wire.Game

/-! # Robust Frazil for large groups on messages: the translator and the theorems

The translator is the simulator of Lemma 4 in proofs/tables-large-robust.md, after Commit. It makes the messages of honest holders from what the game of Steps
shows, and runs the adversary once. It
draws blinds, keys and votes as honest holders do, since they read no secret. A padded message is uniform until its sum is complete, or until a dispute shows its pads.
Then the values that its terms read have shown, and the translator fixes the pads such that each message is its term plus its pads. Wraps, locks and tags are uniform,
and it sets Hash under a key when the points under this key have shown. A vote that was not sent does not count, and a key that has not shown fails its test. The game
of Steps has zero points on C⁺, so the translator takes the known polynomial through the named points off each told one.

Running time is not counted. Tables such as the pads of a view are read entry by entry. To fix pads reads up to T² (T - 1)/2 entries once for each use and view, 2^20.2
at 134 of 200. The map R.enc and equality on views are taken as cheap.

**Model.** As in Claims, over an ideal key, ideal batches and an ideal Commit, for one key with exact noise. Hash is an oracle apart from H and H₊. Shown pads stand for F as
an oracle that the proof sets after the fact, which is a classical step, and a pseudorandom function such as AES is not covered for them. The claims bound one event,
forgery. They leave out the event B₂ of proofs/tables-large-robust.md, in which a call guesses a subkey, an own key or a like secret (4 Q_h 2^-256, which is
2^-126 at 2^128 calls, above the price at 2^110 requests
with tests), (2 Q_h + N_b)/k, collisions of digests, the requests of sections 1, 2 and 5 there, which the game of Steps lacks, and the other terms that Claims
names. The claims on burns, votes and releases (Lemma 3 there) hold for the game of Steps. -/
noncomputable section
namespace LargeRobust.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped Polynomial
open MoulinCores (bits smoothFactor)
open MoulinTables (Name)
open LargeTables (Profile Listing loss)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} (C C' : Finset p.Party) {X : Type} {Y : X → Type}

/-- The polynomial of degree f with the points y on C⁺ and the value zero at a. -/
def through {A : Type} [CommRing A] (π : Points p.Party A) (a : A) (y : p.Party → A) : A[X] := ∑ i ∈ C', .C (y i * Ring.inverse (π.x i - a)) * (.X - .C a) *
  ∏ l ∈ C'.erase i, (.X - .C (π.x l)) * .C (Ring.inverse (π.x i - π.x l))
namespace Names
variable (N : Names W)
/-- A view, a polynomial for the bit and a vote as the game of Steps holds them, and a view as the holders do. -/
def down (v : View W) : View W := { v with poly := v.poly.map (· - through C' W.pts W.slot (N.at v).number) }
def downBit (v : View W) (P : W.E[X]) : W.E[X] := P - through C' W.ptsE W.slotE ((N.of (.kit v.kit)).bit · (cell v.number))
def downVote : Vote W → Vote W | .burn v => .burn (N.down C' v) | .pass v P => .pass (N.down C' v) (N.downBit C' v P) | .unlock v => .unlock (N.down C' v)
def up (v : View W) : View W := { v with poly := v.poly.map (· + through C' W.pts W.slot (N.at v).number) }
end Names

variable (W) in
/-- The book of the game, what the adversary has named, the values that have shown, padded messages, pads that are fixed, and values of Hash that are set. -/
structure Notes where
  (book : Book W := {}) (names : Names W := {}) (values : Listing p → Values W := fun _ => {})
  sent : Use → View W → p.Party → Option (p.Party → W.E) := fun _ _ _ => none
  pads : Use → View W → Option (Sym2 p.Party → p.Party → W.E) := fun _ _ => none
  set : (z : Hash W) → Option z.Val := fun _ => none
variable (R) in
/-- The translator calls H, the game of Steps and its own tables. -/
abbrev Relay := With R (Bytes ⊕ Call W) (Two (fun _ => Out) fun x : Call W => x.Reply × Book W)
namespace Notes
variable (M : Notes W)
/-- A call of the game. The values that it shows are noted for the list l. -/
def pass (x : Call W) : Relay R (x.Reply × Notes W) :=
  (fun r => (r.1, { M with book := r.2 })) <$> call (R := Two (Two (fun _ => Out) fun x : Call W => x.Reply × Book W) Table.Val) (.inl (.inr x))
def learn (l : Listing p) (s : Option (Shown W)) : Notes W := let s := s.getD {}; let x := M.values l
  { M with values := update M.values l { x with
      coin := (s.toss.map R.enc).getD x.coin, number := s.value.getD x.number, bit := s.bit ∨ x.bit, response := s.response.getD x.response } }
/-- The verdict, if it may be asked for. -/
def asking (l : Listing p) : Relay R (Notes W) := (fun r => r.2.learn (R := R) l r.1) <$> M.pass (.ask l.coin)
/-- The points of all holders, on the values that have shown. -/
def points (v : View W) : With R X Y (p.Party → Mine W) :=
  (fun b => Wire.points R C' M.names v { M.values v.list with blind := b.1, refusal := b.2 }) <$> look (.blinds v.attempt)
/-- The terms of all honest signers. -/
def terms (u : Use) (v : View W) : With R X Y (p.Party → p.Party → W.E) := do
  let m ← M.points C' v
  each p.N fun j => if j ∈ v.list.signers \ C ∧ (u = .number ∨ u = .release) then (term R u v (m j) · j) <$> look (.key v j) else pure (term R u v (m j) 0 j)
/-- The padded terms of j. With last, the sum is complete. -/
def say (u : Use) (v : View W) (j : p.Party) (last : Prop) : With R X Y ((p.Party → W.E) × Notes W) := do
  let H := v.list.signers \ C
  let y ← (M.pads u v).elim (if last then (fun t => ∑ i ∈ H, t i - ∑ i ∈ H.erase j, (M.sent u v i).getD 0) <$> M.terms C C' u v
    else (fun y l => if l ∈ u.owners v.list.signers then y l else 0) <$> sample (unif (p.Party → W.E))) fun π => (fun t => padded C u v π (t j) j) <$> M.terms C C' u v
  pure (y, { M with sent := update M.sent u (update (M.sent u) v (update (M.sent u v) j (some y))) })
/-- The pads are fixed. The pads toward one honest signer o, which has not sent if there is such a one, take what the messages leave. -/
def fix (u : Use) (v : View W) : With R X Y (Notes W) := if M.pads u v = none then do
    let t ← M.terms C C' u v; let π : Sym2 p.Party → p.Party → W.E ← look (.pads u v)
    let H := v.list.signers \ C; let S := {j ∈ H | M.sent u v j ≠ none}; let o := (H \ S).min.or H.min
    let left (j : p.Party) := (M.sent u v j).getD 0 - padded C u v π (t j) j
    pure { M with pads := update M.pads u (update (M.pads u) v (some fun z => π z + ∑ j ∈ S, ∑ i ∈ H.erase j, if o = i ∧ z = s(j, i) then signed j i (left j) else 0)) }
  else pure M
/-- Hash is set under the keys of all honest signers on v. -/
def reveal (v : View W) : With R X Y (Notes W) := do
  let m ← M.points C' v
  (v.list.signers \ C).toList.foldlM (fun M j => do
    let k : W.E ← look (.key v j); let tag : Tag ← look (.tagged v j); let a : W.F ← look (.wrapped v j); let b : Vec 5 Fq ← look (.locked v j)
    let set := update M.set (.tag v j k) (some tag)
    pure { M with set := if v.poly = none then update set (.wrap v j k) (some (a - (m j).number)) else update set (.lock v j k) (some (b - (m j).response)) }) M
/-- The senders whose vote holds at j and was sent. -/
def counted (w : Vote W) (j : p.Party) (G : Finset p.Party) (t : p.Party → W.E) : With R X Y (Finset p.Party) :=
  (fun G' : Finset p.Party => {i ∈ G' | i ∈ C ∨ i = j ∨ M.names.downVote C' w ∈ M.book.votes i}) <$> Wire.counted C w j G t
/-- The message of j in a step that shows bare points. -/
def baring (o : Opening) (v : View W) (j : p.Party) : With R X Y (Option (Sent W) × Notes W) := do
  let M ← (o.uses v).1.elim (pure M) fun u => M.fix C C' u.1 u.2
  let M ← (o.uses v).2.elim (pure M) fun u => do (← M.fix C C' u v).reveal C C' v
  let m := o.cut v ((← M.points C' v) j)
  if M.book.lists j v.list.coin = some (M.names.down C' v) then do
    let k : W.E ← (o.uses v).2.elim (pure 0) fun _ => look (.key v j)
    let π := ((o.uses v).1.bind fun u => M.pads u.1 u.2).getD 0; let π' := ((o.uses v).2.bind (M.pads · v)).getD 0
    pure (some { bare := m, key := k, pads := own C v π j, pads' := own C v π' j }, M)
  else pure (some { bare := m }, M)
/-- The reply, if the step r went on. -/
def onward (r : Option (Shown W) × Notes W) (u : Notes W → Relay R (Option (Sent W) × Notes W)) : Relay R (Option (Sent W) × Notes W) :=
  if r.1.isSome then u r.2 else pure (none, r.2)
def voting (w : Vote W) (j : p.Party) : Relay R (Option (Sent W) × Notes W) := (fun y => (some y, M)) <$> Wire.voting C w j

/-- The answer to one move. -/
def move : (x : Move W) → Relay R (x.Reply × Notes W)
  | .hash z => (·, M) <$> (M.set z).elim (look (.hash z)) pure
  | .hold j y named => (fun r => (r.1.map fun _ => {}, if r.1.isSome then
      { r.2 with names := { M.names with item := update M.names.item y (some ((M.names.item y).getD named)) } } else r.2)) <$> M.pass (.hold j y)
  | .list j l => do
    let r ← M.pass (.list j l)
    onward (r.1, r.2.learn (R := R) l r.1) fun M => (fun y => (some { terms := y.1 }, y.2)) <$> M.say C C' .list { list := l } j (M.book.Agreed C { list := l })
  | .number j n toss y => do
    let r ← M.pass (.number j n toss)
    onward r fun M => (M.book.lists j n).elim (pure (none, M)) fun v => let M := { M.learn (R := R) v.list r.1 with names := M.names.name v y }
      if v.chal = none then pure (some {}, M) else do
        let (t, M) ← M.say C C' .number v j (M.book.Agreed C v)
        let M ← if M.book.Agreed C v then M.reveal C C' v else pure M
        pure (some { terms := t, tag := ← look (.tagged v j), wrap := ← look (.wrapped v j) }, M)
  | .release j n P k => (M.book.lists j n).elim (pure (none, M)) fun v => if v.chal ≠ none ∧ v.poly = none ∧ M.book.Holds j v then do
      if k = (← look (.key v j)) then do
        let v := { v with poly := some P }; let v' := M.names.down C' v
        onward (← M.pass (.release j n (v'.poly.getD 0))) fun M => do
          let last := M.book.Agreed C v'
          let M ← if last then M.asking v.list else pure M
          let (t, M) ← M.say C C' .release v j last; let (t', M) ← M.say C C' .refusal v j last
          let M ← if last ∧ (M.values v.list).bit then M.reveal C C' v else pure M
          pure (some { terms := t, refusal := t', tag := ← look (.tagged v j), lock := ← look (.locked v j) }, M)
      else pure (none, M)
    else pure (none, M)
  | .burn j v G t y => do
    let M := { M with names := M.names.name v y }
    onward (← M.pass (.burn j (M.names.down C' v) (← M.counted C C' (.burn v) j G t))) (·.voting C (.burn v) j)
  | .dispute j v G t => do
    let r ← M.pass (.dispute j (M.names.down C' v) (← M.counted C C' (.burn v) j G t))
    onward (r.1, r.2.learn (R := R) v.list r.1) fun M => if v.poly = none then M.baring C C' .second v j else do (← M.asking v.list).baring C C' .third v j
  | .pass j v P => do onward (← M.pass (.pass j (M.names.down C' v) (M.names.downBit C' v P))) (·.voting C (.pass v P) j)
  | .finish j v P G t => do
    let r ← M.pass (.finish j (M.names.down C' v) (M.names.downBit C' v P) (← M.counted C C' (.pass v P) j G t))
    onward (r.1, r.2.learn (R := R) v.list r.1) (·.baring C C' .fourth v j)
  | .show j n k => (M.book.lists j n).elim (pure (none, M)) fun v => let v := M.names.up C' v
      if v.poly ≠ none then do if k = (← look (.key v j)) then do onward (← M.pass (.show j n)) (·.voting C (.unlock v) j) else pure (none, M) else pure (none, M)
  | .help j v G t => do
    let r ← M.pass (.help j (M.names.down C' v) (← M.counted C C' (.unlock v) j G t))
    onward (r.1, r.2.learn (R := R) v.list r.1) (·.baring C C' .long v j)
  | .call x => if Plain x then M.pass x else pure (x.refuse, M)
end Notes
variable (R) in
/-- The adversary on the game of Steps. -/
def translate {α : Type} (A : Player W α) : Adversary W α := Prod.fst <$> aside (Table.law (R := R)) (A.serve (σ := Notes W) (fun
  | .inl z, M => (·, M) <$> call (R := Two (Two (fun _ => Out) fun x : Call W => x.Reply × Book W) Table.Val) (.inl (.inl z))
  | .inr x, M => M.move C C' x) {})

/-! ## The theorems -/
/-- The adversary makes at most h calls of H, g calls of Hash and m other moves. At most u of these test a key or votes, and at most c are calls of H₊ or requests of Number. -/
def Player.Calls {α : Type} (A : Player W α) (h g m u c : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧
  Law.Calls (fun | .inr (.hash _) => true | _ => false) A g ∧ Law.Calls (fun | .inl _ | .inr (.hash _) => false | _ => true) A m ∧
  Law.Calls (fun | .inr (.release ..) | .inr (.burn ..) | .inr (.dispute ..) | .inr (.finish ..) | .inr (.show ..) | .inr (.help ..) => true | _ => false) A u ∧
  Law.Calls (fun | .inr (.call (.plus ..)) | .inr (.number ..) => true | _ => false) A c
variable (W) in
/-- A call of Hash or a test that holds a key which has not shown, and a vote that holds and was not sent. A request tests up to N votes. -/
def price (g u : ℕ) : ℝ := (2 * g + (p.N + 2) * u) / Fintype.card W.E
/-- **The messages after Commit add this error to the bound over the steps** (Lemma 4 of proofs/tables-large-robust.md after Commit, for a forgery, with ideal
subkeys and own keys, so without B₂), and the translator makes at most h
calls of H and m + u other calls. -/
def Translates : Prop := ∀ (p : Profile) (W : Wires p) [Fintype W.E] (R : Rings W) (C C' : Finset p.Party) (Q : ℕ) (A : Player W (Bytes × Sig)) (h g m u c : ℕ),
  Bounded W C C' → A.Calls h g m u c →
  Pr (game R C C' Q A) ≤ Pr (LargeRobust.game C C' Q (translate R C C' A)) + price W g u ∧ (translate R C C' A).Calls h (m + u) c
/-- **The bound on messages,** in both forms and down to the lattice problems. At 2^128 calls, 256 holders and a field of 2^256 elements, the price is
under 2^-126.9 for 2^110 requests with tests, and under 2^-119.9 for 2^128, since each one pays for N votes. Theorem 5 of proofs/tables-large-robust.md counts
single votes, and 2^128 of them are
about 2^120 such requests if each tries a vote of each holder, and 2^128 if each tries one vote. The floor is 2^-101 at 2^64 attempts. The count of the forger's calls of the hash is
2^137.1 at 2^128 calls and moves of which up to 2^120 test, and 2^138.1
if all test. Fine/Statement has a count by signing moves. -/
def OnMessages : Prop := (∀ (p : Profile) (W : Wires p) [Fintype W.E] (R : Rings W) (C C' : Finset p.Party) (Q : ℕ) (A : Player W (Bytes × Sig)) (h g m u c : ℕ) (a : ℝ),
    Bounded W C C' → Q ≤ 2 ^ 65 → A.Calls h g m u c → let B := translate R C C' A; let e := price W g u + p.floor Q h (m + u) c
    Pr (game R C C' Q A) ≤ e + smoothFactor ^ (3 * Q) * Real.exp (Q * loss) * endTerm C C' Q B h (m + u) ^ (1 - 1 / 256 : ℝ) ∧
    Pr (game R C C' Q A) ≤ e + 2 ^ (0.19 + a / 256) * max (endTerm C C' Q B h (m + u)) (bits a) ∧
    Pr (game R C C' Q A) ≤ e + 2 ^ (0.19 + a / 256) * max (MoulinTables.latticeTerm (forger C C' Q B) h (m + u)) (bits a) ∧
    ∀ k, Law.Calls (fun _ => true) (forger C C' Q B k) (h + 544 * (m + u))) ∧
  ∀ (p : Profile) (W : Wires p) [Fintype W.E] (g u : ℕ), p.N ≤ 256 → 2 ^ 256 ≤ Fintype.card W.E → g ≤ 2 ^ 128 →
    (u ≤ 2 ^ 110 → price W g u ≤ bits 126.9) ∧ (u ≤ 2 ^ 128 → price W g u ≤ bits 119.9)

end LargeRobust.Wire

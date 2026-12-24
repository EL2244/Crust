import LargeTables.Statement.Wire.Game

/-! # Frazil for large groups on messages: the translator and the claims

The translator turns an adversary on messages into an adversary on the ideal steps. It passes each call on, keeps a copy of the marks and lists, and makes
up the messages. It draws keys, MACs and the oracle Hash itself. A term is uniform, unless all other honest senders have sent under its label. Then it
completes the sum: to what the ideal step has shown, to the keys, or to a uniform value. Wraps and locks are uniform. When step 2 completes on the true coin,
it draws values with the traces D and sets the streams of all wraps. When the last honest signer sends bodies on one view, it asks for these positions in order,
and at a pass it sets the streams of the locks. A keeper goes on only on the points that were opened, and a showing counts only on a position that has passed.
It reads no secret and makes no search. It hands named wires on as shares, and neither tests them nor evaluates them on hidden values. A value with a
given trace D is drawn in one step, as D times a fixed element of trace 1 plus a uniform element of trace zero. Running time is not counted, so the claims have content only for rings whose operations and maps are cheap.

The claims bound one event, forgery, over ideal batches and for one key. The translator sets Hash after the fact, which is a classical step. -/
noncomputable section
namespace LargeTables.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Row Item Shares ChainsFit)
open MoulinCores (Chal bits smoothFactor)
variable {p : Profile} (R : Rings p)

/-- What the translator keeps. The points in its desk are those of C⁺, and are read for these parties only. -/
structure Notes where
  desk : Desk R := {}
  shared : Prop := False
  /-- What the first pass on an item named, with the items that were drawn by then. -/
  named : Item → Option (Named R × Set Item) := fun _ => none
  /-- Who has sent under a label, and the terms and shut points before the streams of bodies. -/
  (who : Label p → Finset p.Party := fun _ => ∅) (sent : (l : Label p) → p.Party → l.Msg R := fun _ _ => 0)
  shut : (l : Label p) → p.Party → l.Shut R := fun _ _ => 0
  /-- The sums of Commit, the coins, the points under wraps that were opened, and the positions that passed. -/
  (sums : Name → Vec 5 Fq × Vec 6 Fq := 0) (toss : Name → Option p.Toss := fun _ => none)
  (opened : View p → Option (p.Party → Numbers R) := fun _ => none) (passed : Set (Listing p × ℕ) := ∅)
  /-- The values that were set over Hash. -/
  set : (z : Hash R) → Option z.Val := fun _ => none
/-- Code that calls H, the game on ideal steps and oracles of its own. -/
abbrev Relay := With R (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply)

variable {R} (C : Finset p.Party) (Q : ℕ) (C' : Finset p.Party)
/-- Forwards a call to the game on ideal steps. -/
def pass (x : Call p) : Relay R x.Reply := call (R := Two (Two (fun _ => Out) Call.Reply) Table.Val) (.inl (.inr x))
/-- The result of code that asks the vault alone, on the fixed answers. -/
def quiet {α : Type} : Code p α → Option α
  | .ret a => some a | .ask (.inr z) k => quiet (k (blank z)) | _ => none
/-- The shares of an attempt, as functions of all nonces. They read the nonces that were drawn before its first pass. -/
def Named.split : Named R × Set Item → Option (Split p)
  | (.attempt a at' x₁ x₂ _ y, seen) =>
    let cut (X : Name → Pair) : Name → Pair := fun b => if .attempt b ∈ seen then X b else 0
    some
      { share₁ := fun X j i => share (p.wide a i) j Row.three.k₁ (at'.x₁ i) (R.short.fill univ C' (x₁ (cut X) i) (fun l => (y l).x₁ i) j)
        share₂ := fun X j i => share (p.narrow a i) j Row.three.k₂ (at'.x₂ i) (R.short.fill univ C' (x₂ (cut X) i) (fun l => (y l).x₂ i) j)
        base₁ := fun i => -∑ j ∈ p.wide a i ∩ C, share (p.wide a i) j Row.three.k₁ (at'.x₁ i) ((y j).x₁ i)
        base₂ := fun i => -∑ j ∈ p.narrow a i ∩ C, share (p.narrow a i) j Row.three.k₂ (at'.x₂ i) ((y j).x₂ i)
        move₁ := 0, move₂ := 0 }
  | _ => none
/-- The keys of the honest members of S for one use. -/
def keysOf (S : Finset p.Party) (u : Use) (v : View p) (i : ℕ) : Relay R (Terms R) :=
  each p.N fun l => if l ∈ S \ C then look (.key u v i l) else pure 0
/-- A uniform value of the terms under a label. -/
def Label.any (R : Rings p) : (l : Label p) → PMF (l.Msg R) | commit _ | list _ | number _ | release _ => unif _
/-- A uniform wrap, or uniform locks at the positions that are released. -/
def Label.noise (R : Rings p) : (l : Label p) → PMF (l.Shut R)
  | number _ => unif _ | commit _ | list _ => pure ()
  | release v => (fun w (i : Fin 16) => if Released v i then w i else 0) <$> unif (Fin 16 → Vec 5 Fq)

namespace Notes
variable (M : Notes R)
def onBook (B : Book p) : Notes R := { M with desk := { M.desk with book := B } }
/-- The copy of the book after a call that asks no hash. -/
def copy (x : Call p) : Notes R := M.onBook (((quiet (Book.step C Q x M.desk.book)).map (·.2)).getD M.desk.book)
/-- The message of j is the last honest one among O. -/
def Last (l : Label p) (O : Finset p.Party) (j : p.Party) : Prop := (O \ C).erase j ⊆ M.who l
/-- The message of j under the label l. If it is the last one, the terms of all senders sum to total. -/
def fake (chals : List Chal) (j : p.Party) (l : Label p) (total : l.Msg R) : Relay R (Message R × Notes R) := do
  let u ← sample (l.any R)
  let m := l.gather j fun O => if M.Last C l O j then
    total - ∑ i ∈ O ∩ C, (M.desk.mine i).term i M.desk.matrix 0 l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
  let z ← sample (l.noise R)
  pure (⟨l, (m, z) + (← bodies j l)⟩, { M with
    who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m), shut := update M.shut l (update (M.shut l) j z) })
/-- Step 2 is complete on the true coin, with the numbers D. The points under all honest wraps are those of values with these traces. -/
def unwrap (o : Open p) (D : List Long) : Relay R (Notes R) := do
  let v := o.view
  let value ← each 16 fun i => sample (given (unif R.long.P) fun y => ((R.long.tr y).val : Long) = D.getD i 0)
  let y (l : p.Party) : Numbers R := fun i => if i.val < v.list.positions.length then
    R.long.fill {R.base} C' (fun _ => value i) (fun c => (M.desk.mine c).numbers o.chals v i) l else 0
  (v.list.signers \ C).toList.foldlM (fun (M : Notes R) l => do
    let z := Hash.wrap v l (← look (.key .wrap v 0 l))
    pure { M with set := update M.set z (some (M.shut (.number v) l - (y l, ← macs C v l (y l)))) }) { M with opened := update M.opened v (some y) }
/-- Position i has passed with the response z. The points under all honest locks are those of z. -/
def unlock (o : Open p) (i : Fin 16) (z : Vec 5 Fq) : Relay R (Notes R) :=
  let v := o.view
  let y := bundled (R := R) C' z fun c => (M.desk.mine c).response (position v i).attempt (o.chals.getD i 0)
  (v.list.signers \ C).toList.foldlM (fun (M : Notes R) l => do
    let h := Hash.lock v i l (← look (.key .lock v i l))
    pure { M with set := update M.set h (some ((M.shut (.release v) l : Fin 16 → Vec 5 Fq) i - y l)) }) { M with passed := insert (v.list, i.val) M.passed }

/-- One move of the adversary on messages. -/
def move : (x : Move R) → Relay R (x.Reply × Notes R)
  | .hash z => (·, M) <$> (M.set z).elim (look (.hash z)) pure
  | .commit j a => if M.desk.Waits Q j a then do
      let e : Option (Vec 5 Fq × Vec 6 Fq) ← ((M.named (.attempt a)).bind (Named.split C C')).elim (pure none) fun s => pass (.commit a s)
      let M := { M with desk := M.desk.commits j a, sums := update M.sums a (e.getD (M.sums a)) }
      Prod.map some id <$> M.fake C [] j (.commit a) (M.sums a)
    else pure (none, M)
  | .release j n numbers count π => (M.desk.book.next j n numbers count).elim (pure (none, M)) fun o => do
      let v := o.view; let S := v.list.signers
      let ok ← if j ∈ keepers S ∧ v.counts.length = 1 then (M.opened (numbered v)).elim (pure False) fun y =>
          (· ∧ ∀ l ∈ (S \ C).erase j, π.at j (y j) (R.long.pts.x l) = y l) <$> π.holds C v j (y j)
        else pure True
      if ok then do
        let _ ← pass (.release j n numbers count)
        let z : Fin 16 → Option (Option (Vec 5 Fq)) ← each 16 fun i =>
          if Released v i ∧ M.Last C (.release v) S j then pass (.ask n) else pure none
        let u ← sample ((Label.release v).any R)
        let total : Fin 16 → Terms R × Terms R ← each 16 fun i => match z i with
          | some (some _) => (·, (u i).2) <$> keysOf C S .lock v i
          | some none => ((u i).1, ·) <$> keysOf C S .next v i
          | none => pure (u i)
        let (m, M) ← (M.copy C Q (.release j n numbers count)).fake C o.chals j (.release v) total
        (some m, ·) <$> (List.finRange 16).foldlM (fun (M : Notes R) i => (z i).join.elim (pure M) (M.unlock C C' o i)) M
      else pure (none, M)
  | .show j n i k => (M.desk.shown j n i).elim (pure (False, M)) fun v => do
      if k = (← look (.key .lock v i j)) ∧ (v.list, i) ∈ M.passed then
        (fun _ => (True, M.onBook (M.desk.book.free j n i))) <$> pass (.reclaim j n i)
      else pure (False, M)
  | .late (.plus κ l i) => (·, M) <$> pass (.plus κ l i)
  | .late (.list j l) => do
      let r : Option (Option p.Toss) ← pass (.list j l)
      r.elim (pure (none, M)) fun κ => Prod.map some id <$>
        { M.copy C Q (.list j l) with toss := update M.toss l.coin (κ.or (M.toss l.coin)) }.fake C [] j (.list l) ((κ.map R.enc).getD 0)
  | .late (.number j n toss) => do
      let r : Option (Open p × Option (List Long)) ← pass (.number j n toss)
      match r with
      | none => pure (none, if ∃ o ∈ M.desk.book.lists j n, o.view.toss = none then M.copy C Q (.close j n) else M)
      | some (o, D) => do
        let D := if M.toss n = some toss then D else none
        let total ← if D.isSome then keysOf C o.view.list.signers .wrap o.view 0 else sample (unif (Terms R))
        let (m, M) ← (M.onBook (M.desk.book.send j n o)).fake C o.chals j (.number o.view) total
        (some m, ·) <$> D.elim (pure M) (M.unwrap C C' o)
  | .late (.take j a w) => if (j, a) ∈ M.desk.committed then (fun _ => (none, M.copy C Q (.take j a w))) <$> pass (.take j a w) else pure (none, M)
  | .late (.close j n) => (fun _ => (none, M.copy C Q (.close j n))) <$> pass (.close j n)
  | .late (.spend j y) => (fun _ => (none, M.copy C Q (.spend j y))) <$> pass (.spend j y)
  | .late (.restart j) => (fun _ => (none, M.copy C Q (.restart j))) <$> pass (.restart j)
  | .late .key | .late (.nonce _) | .late (.kit _) | .late (.coin _) | .late (.commit ..) | .late (.hold ..) | .late (.release ..) | .late (.ask _)
  | .late (.reclaim ..) => pure (none, M)

/-- One turn of the adversary on messages. -/
def turn : (x : Turn R) → Relay R (x.Reply × Notes R)
  | .key => (fun k => (k, M.onBook { M.desk.book with key := k, keyed := True })) <$> pass .key
  | .share y => pure ((), if M.desk.book.key ≠ none ∧ ¬ M.shared then
      { M with shared := True, desk := { M.desk with mine := fun j => { M.desk.mine j with key := keyPoints C' 0 y j } } } else M)
  | .make y => (fun _ => ((), M.copy C Q (making y))) <$> pass (making y)
  | .hold j y => let y := y.fixed
    if Passing C M.desk.book M.shared j y then
      let M := if M.named y.item = none then { M with
        named := update M.named y.item (some (y, M.desk.book.made))
        desk := { M.desk with mine := fun c => y.learn C' 0 {} 0 c (M.desk.mine c) } } else M
      (fun _ => ((), M.copy C Q (.hold j y.item))) <$> pass (.hold j y.item)
    else pure ((), M)
  | .move x => M.move C Q C' x
end Notes
/-- The adversary on the ideal steps. It runs the adversary on messages once. -/
def translate {α : Type} (A : Player R α) : Adversary p α := Prod.fst <$> aside Table.law (A.serve (σ := Notes R) (fun
  | .inl z, M => (·, M) <$> call (R := Two (Two (fun _ => Out) Call.Reply) Table.Val) (.inl (.inl z)) | .inr x, M => M.turn C Q C' x) {})

/-! ## The claims -/
/-- The adversary makes at most h calls of H, h' calls of Hash and m other moves. -/
def Player.Calls {α : Type} (A : Player R α) (h h' m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧
  Law.Calls (fun | .inr (.move (.hash _)) => true | _ => false) A h' ∧ Law.Calls (fun | .inl _ | .inr (.move (.hash _)) => false | _ => true) A m
/-- **A forger on messages gives a forger on the ideal steps** (what Lemma 2 and Proposition 5 of proofs/frazil-large.md give for a forgery), for any sampler of the noise and any start.
The term pays for a call or a showing that holds a shut key, and for a sum of MACs that holds an unsent or shut one. The term 2 Q_h² 2^-512 of that file is not
priced. -/
def Translates : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (W : Type) (ν : Shares → PMF Pair) (start : PMF (Key × W))
  (A : W → Player R (Bytes × Sig)) (h h' m : ℕ), p.Ok → R.Ok → C ⊆ C' → #C' = p.f → (∀ w, (A w).Calls h h' m) →
  Pr (game C Q C' ν start A) ≤ Pr (gameShown ν C Q start fun w => translate C Q C' (A w)) + 2 * (h' + m) * p.luck
/-- The translator makes at most h calls of H and 17 m calls of the game, and at most m of these name a value of a coin. -/
def TranslatorCalls : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : Player R α) (h h' m : ℕ),
  A.Calls h h' m → (translate C Q C' A).Calls h (17 * m) m
/-- The key-only forger around the translator calls the hash at most h + 9,248 m times, for any moves of the centres. -/
def ForgerCallsOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (μ : PMF MoulinTables.Shift) (A : Player R (Bytes × Sig))
  (h h' m : ℕ) (k : Public), A.Calls h h' m → Law.Calls (fun _ => true) (forger C Q (moving μ (translate C Q C' A)) k) (h + 9248 * m)
/-- **The theorem on messages,** with exact noise, for one key and a set C⁺ of f holders. Key generation, batches, keys and digests are ideal. -/
def UnforgeableOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (A : Player R (Bytes × Sig)) (h h' m : ℕ),
  p.Ok → R.Ok → C ⊆ C' → #C' = p.f → Q ≤ 2 ^ 65 → A.Calls h h' m → let B := moving (pure 0) (translate C Q C' A)
  Pr (game C Q C' (exactNoise p.dev · 0) (beside (pure ())) fun _ => A) ≤ 2 * (h' + m) * p.luck + p.floor Q h (17 * m) m +
    smoothFactor ^ (3 * Q) * Real.exp (Q * loss) * endTerm C Q B h (17 * m) ^ (1 - 1 / 256 : ℝ)
/-- **In numbers, with the noise from chains** and a start within the factor F₀ of a stock key. The chains cost exp(Q N 2^-88.4). At h = h' = m = 2^128 and a coin
of 256 bits the terms for keys and coins come to 2^-125.7, so 2^-128 lies under the floor. Those for fresh points and for collisions are 2^-207.8 and 2^-211.8.
At 2^65 attempts the floor is 2^-100, where the loss is 0.58 bit. -/
def NumbersOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (d : Chains) (C C' : Finset p.Party) (Q : ℕ) (W : Type) (start : PMF (Key × W))
  (fake : PMF W) (F₀ : ℝ) (A : W → Player R (Bytes × Sig)) (h h' m : ℕ) (a : ℝ), p.Ok → R.Ok → ChainsFit d → p.dev = devs d → C ⊆ C' → #C' = p.f →
  Q ≤ 2 ^ 65 → RatioLe (.ofReal F₀) start (beside fake) → (∀ w, (A w).Calls h h' m) →
  let B := moving roundings (sample fake >>= fun w => translate C Q C' (A w))
  B.Calls h (17 * m) m ∧ Pr (game C Q C' (drawn d) start A) ≤ 2 * (h' + m) * p.luck + F₀ * Real.exp (Q * p.N * bits 88.4) *
    (p.floor Q h (17 * m) m + 2 ^ (0.19 + a / 256) * max (endTerm C Q B h (17 * m)) (bits a))

end LargeTables.Wire

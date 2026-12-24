import Refine.Glaze.Statement.Carried
/-! # The reasons of refusals

In the game of Statement/Carried the adversary sees that a call was refused. Here it also sees the reason that the text gives,
and that the host turned a move away. The claim says that this helps it no more than some calls of oracles do: mute A finds
each reason from the requests, the replies and at most 2^22 calls a move, and plays the game without reasons. The
adversary still sees no time and no count of tries. Muted is a step, with proofs in the form of the reduction. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Prog Two Dig Pad Pair fixed lawWith call)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

/-! ## The game with reasons -/

/-- The value none says that the host turned the move away, or that the call did not end. -/
abbrev Move.Told : Move Y → Type | .send .. => Option (Except Abort Bytes) | .coins _ x => Option x.1.Ans
abbrev Tells (Y : Setup) : Y.Point ⊕ Move Y → Type := Two (Streams.Hashes₅ Y.N) Move.Told
abbrev Listener (Y : Setup) := (Public × Pair) × (Party Y.ρ → Option Y.S.State) → Prog (Y.Point ⊕ Move Y) (Tells Y) (Bytes × Bytes)
variable (K : Funs Y) (g : Y.Tables) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G)
/-- runs, with the reason. -/
def runsTold (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (x : Request) (seed : B32) (B : ℕ) (σ : Signer) (s : Hosted Y) :
    PMF (Option (Except Abort Bytes) × Hosted Y) :=
  let X := K.X g B
  let step (f : Flow) := σ.step (programsFor X (dealt i) i S f) (Y.numbers X (dealt i).1) (keyFor X (dealt i) i S) (x.call (str seed))
  (if x matches .commit _ then overTail step else .pure (step fun _ => 0)).map fun
    | some (y, σ') => (some y, { s with
        signers := update s.signers i (update (s.signers i) S σ')
        answered := match x, y with | .answer m, .ok _ => (m.take 32, blockIn m) :: s.answered | _, _ => s.answered })
    | none => (none, { s with broke := true })
/-- host, with the reason. -/
def hostTold : (y : Y.Point ⊕ Move Y) → Hosted Y → PMF (Tells Y y × Hosted Y)
  | .inl z, s => host K g dealt (.inl z) s
  | .inr (.coins c x), s => host K g dealt (.inr (.coins c x)) s
  | .inr (.send i S x), s => if ¬ HasSigner i S then .pure (none, s) else (Common.unif B32).bind fun seed =>
    let σ := s.signers i S
    match x with
    | .start m => match opening₁ S m with
      | some (id, B) => if ∑ p ∈ insert (id, B) s.asked.toFinset, p.2 * Y.ρ.K ≤ Y.n.Qa ∧ s.asked.length < Y.Qr then
          (if B = 0 then .pure (none, s.ideal) else ideal₂ (Γ := Y.G) (· ∈ Y.C) (some i) (.take id S B) s.ideal).bind fun r =>
            runsTold K g dealt i S x seed B { σ with coins := r.1.map (delivered g dealt (K.X g B) i S id B) }
              { s with ideal := r.2, asked := (id, B) :: s.asked }
        else .pure (none, s)
      | none => runsTold K g dealt i S x seed 0 σ s
    | .reveal _ M => runsTold K g dealt i S x seed 0 σ { s with approved := M :: s.approved }
    | .answer m => if (insert (m.take 32, blockIn m) s.answered.toFinset).card ≤ Y.n.Qs then runsTold K g dealt i S x seed 0 σ s
        else .pure (none, s)
    | _ => runsTold K g dealt i S x seed 0 σ s
def winsTold (A : Listener Y) : ENNReal := ((fixed g Y.S.setup).bind fun d =>
  (lawWith (hostTold K g fun i => (d.2.1 i).1.1.1) (A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) {}).map fun z =>
    Wins g d.1.1 z.1 z.2) True
def chanceTold (A : Listener Y) : ℝ := (⨅ (u : Y.Tables → ENNReal) (_ : Measurable u) (_ : (winsTold K · A) ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => (Streams.oracles Y.N z).toMeasure).toReal

/-! ## The reasons, from public values -/

abbrev Above₅ (Y : Setup) := Prog (Y.Point ⊕ Move Y) (Replies Y)
def look (z : Y.Point) : Above₅ Y (Streams.Hashes₅ Y.N z) := call (R := Replies Y) (.inl z)
def hashed (x : Bytes) : Above₅ Y Common.Out := look (.inl (.inl x))
def look₁ (z : Ora Y.G) : Above₅ Y z.Ans := look (.inl (.inr (.inl (.inl z))))
def look₂ (z : Ora₂ Y.G) : Above₅ Y z.Ans := look (.inl (.inr (.inl (.inr z))))
/-- The first n bytes. -/
def cut (n : ℕ) (b : Bytes) (e : Fin n) : Fin 256 := b[e.val]!
def reasonOf {α : Type} (x : Except Abort α) : Abort := match x with | .error e => e | .ok _ => .nobody
/-- The numbers that the readers of requests use. -/
def Setup.sizes (Y : Setup) : Setting :=
  ⟨Y.ρ.T, Y.ρ.N, 6, 5, 10, Y.ρ.chain, Y.ρ.K, Y.ρ.start, Row.window, 0, 0, 0, [], [], [], [], [], 24, 0, false, (0, 0), none, 48, 1⟩
section
variable (φ : Form) (k : Public) (S : Finset (Party Y.ρ)) (p : Pool)
/-- The value at the place of member j. -/
def placeIn {α : Type} [Inhabited α] (x : List α) (j : Party Y.ρ) : α := x[p.set.idxOf j.val]!
/-- The first member whose value misses its commitment: the coordinator at the own place, and nobody if none misses. -/
def missed (made : Party Y.ρ → Above₅ Y Dig) (commits : List Bytes) : Above₅ Y Abort :=
  (fun v => reasonOf (p.opens (across (G := Y.G) S fun j => str (v j)) commits)) <$> forMembers (Γ := Y.G) S 0 made
/-- The reason for the reply of member j to Prove, if Answer refuses it. -/
def spoilt (t : Toss) (b a : ℕ) (ct : Bytes) (c : Fips204.R) (sent : F) (raw : Bytes) (j : Party Y.ρ) : Above₅ Y (Option Abort) :=
  if ¬ (72 ≤ raw.length ∧ raw.take 72 = Pool.view ct a sent) then pure (some .nobody) else
  (heard (Y := Y) φ p.blocks raw).elim (pure (some (.party j))) fun x => do
    let n := b * Y.ρ.K + a
    let w ← look₂ (.tossOut (cut 64 t.seed) j n)
    let s : FullClaim Y.G := ⟨n, x.1.1.1, fun e => c.toList[e.val]!, w, fun e => field.symm (t.lambda e), x.1.1.2.2, x.1.2⟩
    let ok ← (x.2.check (cut 32 p.id, j, cut 64 (placeIn p p.roots j)) p.blocks s.shown).via fun z => look (.inl (.inr (.inr z)))
    pure (if ok then none else some (.party j))
/-- The reason for a refusal by a signer whose pool has the public values of p. -/
def reason (i : Party Y.ρ) : Request → Above₅ Y Abort
  | .echo m => pure (reasonOf (p.echo m))
  | .link m => pure (reasonOf (p.openLinks m))
  | .settle m => pure (reasonOf (p.settle m))
  | .toss m => match p.link, (Parse.many 32 p.set.length).all m with
    | .echoed, .ok x => missed S p (fun j => look₂ (.tossCommit (cut 32 p.id) j (cut 32 (placeIn p x j)))) p.tossCommits
    | .echoed, _ => pure .malformed | _, _ => pure .coordinator
  | .check m => match p.link, (Parse.many 32 p.set.length).all m with
    | .opened _, .ok x => missed S p (fun j => look₂ (.checkCommit (cut 32 p.id) j (cut 32 (placeIn p x j)))) p.checkCommits
    | .opened _, _ => pure .malformed | _, _ => pure .coordinator
  | .ready m => match p.link, anyOf fun x : Party Y.ρ → Glaze.Game.Ext × B32 =>
      m = (across (G := Y.G) S fun j => putF3 (ext (x j).1) ++ str (x j).2).flatten with
    | .settling _ commits, some x => missed S p (fun j => look₂ (.shareCommit (cut 32 p.id) j (x j).1 (x j).2)) commits
    | .settling .., none => pure .malformed | _, _ => pure .coordinator
  | .commit m => pure (if m.length = 34 then .coordinator else .malformed)
  | .reveal m _ => pure (if 38 ≤ m.length ∧ m.length = 38 + number ((m.drop 34).take 4) + 64 * p.set.length + 1920 * Y.ρ.K then .coordinator
      else .malformed)
  | .score m => if m.length ≠ 34 + 32 * p.set.length then pure .malformed else
    match p.names (m.take 32) (blockIn m), p.state[blockIn m]! with
    | .ok _, .bound _ ⟨_, _, _, cms, [], _⟩ => missed S p (fun j =>
        look₁ (.padCommit (cut 32 p.id) j (blockIn m) (cut 32 (m.drop (34 + 32 * p.set.idxOf j.val))))) cms
    | _, _ => pure .coordinator
  | .prove m => pure (match p.called Y.sizes m with
    | .ok (_, a, sent, _, bd) => if bd.picks[a]! ≠ none ∧ sent[p.place]! = bd.scores[a]! ∧ InWindow Y.sizes sent then .nobody else .coordinator
    | .error e => e)
  | .answer m => if m.length < 34 then pure .malformed else
    match p.names (m.take 32) (blockIn m), p.state[blockIn m]!, p.toss, p.replies.all (m.drop 34) with
    | .ok _, .proved _ _ bd a sent, some t, .ok raw => (fun v => ((across (G := Y.G) S v).findSome? id).getD .nobody) <$>
        forMembers (Γ := Y.G) (S.erase i) none fun j =>
          spoilt φ p t (blockIn m) a bd.content (bd.picks[a]!.elim default (·.c)) (placeIn p sent j) (placeIn p raw j) j
    | .ok _, .proved .., _, _ => pure .malformed
    | _, _, _, _ => pure .coordinator
  | _ => pure .coordinator
/-- The public values of the pool after a call with the outcome y. -/
def watched : Request → Except Abort Bytes → Above₅ Y (Option Pool)
  | .retire b, .ok _ => pure (p.put b .used)
  | .echo m, .ok _ => pure ((p.echo m).toOption.map (·.2))
  | .link m, .ok _ => pure ((p.openLinks m).toOption.map (·.2))
  | .settle m, .ok _ => pure ((p.settle m).toOption.map (·.2))
  | .toss m, .ok _ => do
    let seed ← look₂ (.toss (Common.take 64 (← hashed k.pk.encode)) (cut 32 p.id) (onSet S fun j =>
      (cut 64 (placeIn p p.roots j), cut 64 (placeIn p p.tossCommits j), cut 32 (m.drop (32 * p.set.idxOf j.val)))))
    pure (some { p with link := .tossed ⟨str seed, four (← look₂ (.link seed)), .replicate (p.blocks * Y.ρ.K) 0⟩ })
  | .check _, .ok out => pure (match p.link with | .opened t => some { p with link := .committed t 0 [] out } | _ => none)
  | .ready _, .ok _ => pure (match p.link with | .settling t _ => some { p with link := .ready, toss := t } | _ => none)
  | .ready _, .error .nobody => pure none
  | .commit m, .ok out => pure (p.put (blockIn m) (.committed [] [] (out.take 64)))
  | .reveal m M, .ok _ => do
    let rest := m.drop (38 + M.length); let sums := rest.drop (64 * p.set.length)
    let cms (j : Party Y.ρ) : Dig := cut 64 (rest.drop (64 * p.set.idxOf j.val))
    let mu ← Common.digest hashed k.pk ([0, 0] ++ M)
    let ct ← look₁ (.content (cut 32 p.id) (cut 64 (p.toss.elim [] (·.seed))) (blockIn m) mu (onSet S cms) ((anyOf (padded · = sums)).getD 0))
    pure (p.put (blockIn m) (.bound [] ⟨str ct, mu, sums, across (G := Y.G) S fun j => str (cms j), [], []⟩))
  | .score m, .ok out => match p.state[blockIn m]! with
    | .bound _ bd => do
      let c ← Common.each Y.ρ.K fun a => do
        let pads ← forMembers (Γ := Y.G) S 0 fun j =>
          look₁ (.cellPad (cut 32 p.id) j (blockIn m) (cut 32 (m.drop (34 + 32 * p.set.idxOf j.val))) a)
        let w := ((anyOf (padded (G := Y.G) · = bd.sums)).getD 0) a - ∑ j ∈ S, pads j
        let y ← Common.each 64 fun n => hashed (bd.mu ++ Common.w1Encode (Y.rules.high k w n))
        (fun c => (Y.rules.pick k w c).map c) <$> JointTest.challenges (fun ct => hashed (.ofFn ct)) y
      pure (p.put (blockIn m) (.bound [] { bd with
        picks := .ofFn fun a => (c a).map fun c => ⟨(0, 0), [], [], chal c, none⟩
        scores := ((Parse.elements Y.ρ.K).all out).toOption.getD [] }))
    | _ => pure none
  | .prove m, y => pure (match p.called Y.sizes m, y with
    | .ok (b, a, sent, _, bd), .ok _ => p.put b (.proved [] 0 bd a sent)
    | .ok (b, _), .error _ => p.put b .used
    | _, _ => p)
  | .answer m, _ => pure (if 34 ≤ m.length ∧ m.take 32 = p.id ∧ (p.state[blockIn m]! matches .proved ..) then p.put (blockIn m) .used else p)
  | _, _ => pure p
end
/-- What mute notes: the public values of each signer's pool, the set, the blocks and the takers of each pool's coins, and the
lists for the caps. -/
structure Watch (Y : Setup) where
  pool : Party Y.ρ → Finset (Party Y.ρ) → Option Pool := fun _ _ => none
  coins : B32 → Option (Finset (Party Y.ρ) × ℕ × Finset (Party Y.ρ)) := fun _ => none
  (asked : List (B32 × ℕ) := []) (answered : List (Bytes × ℕ) := [])
def Watch.Serves (t : Watch Y) (i : Party Y.ρ) (id : B32) (S : Finset (Party Y.ρ)) (B : ℕ) : Prop :=
  ∃ x ∈ t.coins id, x.1 = S ∧ x.2.1 = B ∧ i ∈ S ∧ i ∉ x.2.2
def Watch.took (t : Watch Y) (i : Party Y.ρ) (id : B32) : Watch Y :=
  { t with coins := update t.coins id ((t.coins id).map fun x => (x.1, x.2.1, insert i x.2.2)) }
def Watch.put (t : Watch Y) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (p : Option Pool) : Watch Y :=
  { t with pool := update t.pool i (update (t.pool i) S p) }
/-- Each move but a request to no signer is passed on, and the reason is added to a refusal. -/
def listen (φ : Form) (k : Public) : (y : Y.Point ⊕ Move Y) → Watch Y → Above₅ Y (Tells Y y × Watch Y)
  | .inl z, t => (·, t) <$> look z
  | .inr (.coins c x), t => (fun r => (r, match c, x.1, r with
      | none, .make id S B last _, some _ => if t.coins id = none ∧ S.card = Y.ρ.T ∧ B * Y.ρ.K < 2 ^ 16 ∧ last ∈ S ∧ last ∉ Y.C then
          { t with coins := update t.coins id (some (S, B, ∅)) } else t
      | some i, .take id S B, some _ => if t.Serves i id S B then t.took i id else t
      | _, _, _ => t)) <$> call (R := Replies Y) (.inr (.coins c x))
  | .inr (.send i S x), t => if ¬ HasSigner i S then pure (none, t) else do
    let y ← call (R := Replies Y) (.inr (.send i S x))
    match x with
    | .start m => pure (match opening₁ S m with
      | some (id, B) => if ∑ p ∈ insert (id, B) t.asked.toFinset, p.2 * Y.ρ.K ≤ Y.n.Qa ∧ t.asked.length < Y.Qr then
          let t := { t with asked := (id, B) :: t.asked }
          if B ≠ 0 ∧ t.Serves i id S B then match y with
            | some out => let set := across (G := Y.G) S (·.val)
              (some (.ok out), (t.took i id).put i S (some ⟨str id, set, set.idxOf i.val, B, [], [], [], [], [], [[out.take 64]], [],
                (out.drop 64).take 64, [], out.drop 128, [], [], [], .started, none, .replicate B .fresh⟩))
            | none => (some (.error .nobody), t.took i id)
          else (some (.error .coordinator), t)
        else (none, t)
      | none => (some (.error (if ∃ S' : Finset (Party Y.ρ), S'.card = Y.ρ.T ∧ opening₁ S' m ≠ none then .coordinator else .malformed)), t))
    | x => if ∃ m, x = .answer m ∧ Y.n.Qs < (insert (m.take 32, blockIn m) t.answered.toFinset).card then pure (none, t) else
      (t.pool i S).elim (pure (some (.error .coordinator), t)) fun p => do
        let y ← y.elim (.error <$> reason φ S p i x) fun out => pure (.ok out)
        let t := t.put i S (← watched k S p x y)
        pure (some y, match x, y with | .answer m, .ok _ => { t with answered := (m.take 32, blockIn m) :: t.answered } | _, _ => t)
def mute (A : Listener Y) : Player Y := fun x => Prod.fst <$> (A x).serve (listen K.φ x.1.1) {}

/-- **Reasons cost only calls.** The chances agree on each drawn table, and mute A makes at most 2^22 more calls a move, on any
answers. -/
def Muted : Prop := ∀ (Y : Setup) (K : Calls Y) (A : Listener Y) R, Y.ρ ∈ rows → Y.Δ.Sound R →
  (∀ g, Y.Drawn g → winsTold K g A = wins K g (mute K A)) ∧ chanceTold K A ≤ chance K (mute K A) ∧
  ∀ q M, (∀ x, Common.Law.Calls Sum.isLeft (A x) q ∧ Common.Law.Calls Sum.isRight (A x) M) → Counted₅ (mute K A) (q + 2 ^ 22 * M) M

end Refine.Glaze.Play

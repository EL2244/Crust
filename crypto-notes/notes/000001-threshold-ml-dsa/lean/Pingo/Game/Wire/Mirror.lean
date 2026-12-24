import Pingo.Game.Plan

/-! # Pingo: the outer layer over the true game, with its values taken from the oracles

`mirror` is `wire` over `truth` as one program. Where these two draw the value of an oracle, it makes a call `mint` at the input that
the protocol hashes, as long as no guess was right. If `mint` draws afresh, it is `wire` over `truth`. If the oracles answer it, its
replies are those of the protocol. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {α : Type}

/-- FIPS 204's hash, a value of an oracle, the bytes of step 1, and a note of digests that an honest signer accepts. -/
inductive Cal (Γ : Family) | fips (y : Bytes) | mint (z : Ora Γ) | bytes | note (d : List Dig)
abbrev Cal.Ans : Cal Γ → Type | fips _ => Out | mint z => z.Ans | bytes => Salt | note _ => Unit
/-- The state: the book of the outer layer, the ledger, the flag for a foul, and the true game. -/
structure Mir (Γ : Family) where (book : Book Γ) (ledger : Ledger Γ) (foul : Prop) (truth : Truth Γ)
abbrev M (Γ : Family) := StateT (Mir Γ) (Common.Prog (Cal Γ) Cal.Ans)
def lawOf (z : Ora Γ) : PMF z.Ans := Folding.answers (unif Dig) (unif F) Other.law z
namespace M
def cal (x : Cal Γ) : M Γ x.Ans := liftM (call x : Common.Prog _ Cal.Ans _)
def draw {β : Type} (p : PMF β) : M Γ β := liftM (sample p : Common.Prog (Cal Γ) Cal.Ans _)
def mint (z : Ora Γ) : M Γ z.Ans := do if (← get).truth.bad then draw (lawOf z) else cal (.mint z)
def book : M Γ (Book Γ) := (·.book) <$> get
def change (f : Book Γ → Book Γ) : M Γ Unit := modify fun s => { s with book := f s.book }
def alter (f : Truth Γ → Truth Γ) : M Γ Unit := modify fun s => { s with truth := f s.truth }

section Inner
variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Party Γ → Finset (Party Γ) → Part)
def covering (L : Layout Γ) (ct : Dig) (j i : Place Γ) : M Γ Sd := do
  let s := (← get).truth
  (s.cover ct j i).elim (do
    let u : Sd ← mint (.other (.cover ct (L.S j) (L.S i) (s.tapes {L.S j, L.S i} (.gate ct (L.S j) (L.S i)))))
    alter fun s => { s with cover := fun c a b => if (c, a, b) = (ct, j, i) then some u else s.cover c a b }; pure u) pure
/-- The true game, with its five kinds of oracle values minted. -/
def truth (l : Ledger Γ) : (x : Inner Γ) → M Γ x.Ans
  | .toss pid b k _ => do
    let tr := ((← book).live pid).getD 0
    let v ← (List.finRange _).mapM fun i : Party Γ => if i ∈ C ∧ ∃ L ∈ l.layout pid, ∃ p, L.S p = i then
      mint (.other (.twist tr b k i)) else draw (unif Γ.tw.W)
    pure fun i => v.getD i (Classical.arbitrary _)
  | .cells pid b k j w => do
    let s := (← get).truth
    ((l.layout pid).bind fun L => (s.att pid b k j).map (L, ·)).elim (pure 0) fun (L, a) => do
      let (y, h) ← draw (Γ.draws.commit key.1.2 (part (L.S j) (L.team b)) w a.leaf a.held)
      let u : Pad 10 ← mint (.other (.pad pid b (L.S j) (s.sd pid b j) k))
      alter fun s => { s.put pid b k j { a with nonce := y, held := h } with
        pad := fun p b' j' k' => if (p, b', j', k') = (pid, b, j, k) then u else s.pad p b' j' k' }
      pure (JointTest.cells (image key.1.2 (JointTest.parts y)) + u)
  | .gate ct j i => (l.place ct).elim (pure 0) fun (_, _, L) => do
    let g := (← get).truth.tapes {L.S j, L.S i} (.gate ct (L.S j) (L.S i)); (g, ·) <$> covering L ct j i
  | .reply ct j known => (l.place ct).elim (pure 0) fun (pid, b, L) => do
    (List.finRange _).foldlM (fun r p => if j ∈ Γ.keepers b ∧ ¬ Γ.Active b p ∧ L.S p ∉ C then
      (r + ·) <$> covering L ct p j else pure r) ((← get).truth.sd pid b j + known)
  | .respond vw j => ((l.scene vw).bind fun x => (l.place x.ct).map (x, ·)).elim (pure 0) fun (x, pid, b, L) => do
    let s := (← get).truth
    let u : Vec 5 Fq ← if j ∈ Γ.keepers b then mint (.other (.lock vw (L.S j) (keyAt s.tapes L vw j))) else pure 0
    alter fun s => { s with lock := fun v j' => if (v, j') = (vw, j) then some u else s.lock v j' }
    pure (Seeds.response (Γ.actives b) (Γ.keepers b) (pairAt s.tapes L (.mask vw)) u
      (modq (JointTest.parts ((s.att pid b x.k j).elim 0 (·.nonce))).1 +
        scale ((l.scored pid b x.k j).elim 0 (·.1)) (part (L.S j) (L.team b)).share) j)
  | x => fun s => (fun r => (r.1, { s with truth := r.2 })) <$> (Game.truth C key part l x s.truth).via fun y => call (Cal.fips y)
def inner (x : Inner Γ) : M Γ x.Ans := do
  let s ← get
  if s.ledger.Allows C s.truth.tapes s.truth.pick x then
    let a ← truth C key part s.ledger x; modify fun s => { s with ledger := ⟨x, a⟩ :: s.ledger }; pure a
  else modify fun s => { s with foul := True }; pure (Classical.arbitrary _)
def program (z : Other Γ) (a : z.Ans) : M Γ Unit := change fun s => { s with table := update s.table (.other z) (some a) }
def guess : (z : Other Γ) → M Γ (Option z.Ans)
  | .digest (.leaf pid b k i salt _) => do inner C key part (.tryLeaf pid b k i salt); pure none
  | .digest (.commit pid b i sd) | .pad pid b i sd _ => do inner C key part (.trySd pid b i sd); pure none
  | .digest (.turn lst _ _ a) => do inner C key part (.tryTurn lst a); pure none
  | .cover ct j i g => do inner C key part (.tryGate ct j i g); pure none
  | .lock vw i x => inner C key part (.tryKey vw i x)
  | _ => pure none
def again (P : Other Γ → Prop) : M Γ Unit := do
  let l := (← book).calls
  change fun s => { s with calls := l.filter fun z => !decide (P z) }
  (l.filter fun z => decide (P z)).forM fun z => do let _ ← guess C key part z
def fresh : (z : Ora Γ) → M Γ z.Ans
  | .other y => do change fun s => { s with calls := y :: s.calls }; (← guess C key part y).elim (mint (.other y)) pure
  | z => mint z
def oracle : (z : Ora Γ) → M Γ z.Ans
  | .other (.fips y) => cal (.fips y)
  | z => do ((← book).table z).elim (do
      let a ← fresh C key part z; change fun s => { s with table := update s.table z (some a) }; pure a) pure
def other (z : Other Γ) : M Γ z.Ans := oracle C key part (.other z)
end Inner

section Acts
variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Party Γ → Finset (Party Γ) → Part) (L : Layout Γ) (j : Place Γ)
def opening (x : Pool Γ) (m : Place Γ → Roots Γ) (lst : Dig) (a : Fin (Γ.row.f + 1) → F) : M Γ Unit := do
  let z : Other Γ := .digest (.turn lst x.dig x.coins a)
  let tr : Dig ← ((← book).table (.other z)).elim (mint (.other z)) pure
  program z tr; change fun s => { s with live := update s.live x.pid (some tr) }
  (List.finRange _).forM fun b => (List.finRange _).forM fun k => if b < L.blocks ∧ k < L.size then do
    let s ← book
    let ω ← inner C key part (.toss x.pid b k fun p => do
      pure (← (m p).kappa (turnOf p b), ← s.descend x.pid b k (L.S p) (2 ^ L.depth + k) L.depth (← (m p).root b)))
    (List.finRange _).forM fun p => if L.S p ∈ C then program (.twist tr b k (L.S p)) (ω (L.S p)) else pure ()
  else pure ()
def enter (pid ct : Dig) (b : Serial) : M Γ Unit := do
  let s ← book
  if ¬ s.entered ct then
    inner C key part (.content ct pid b); again C key part fun | .cover c .. => c = ct | _ => False
  if ¬ s.bound ct j then inner C key part (.bind ct j)
  change fun s => { s with entered := fun c => s.entered c ∨ c = ct, bound := fun c p => s.bound c p ∨ (c, p) = (ct, j) }
def closing (pid ct : Dig) (b : Serial) (p : Place Γ) : M Γ (Option Cells) := do
  let s ← book
  let some (.content tr _ _ cm g) := s.source ct | pure none
  let some (.sum pid' b' sum) := s.source g | pure none
  let sd (a : Slot Γ) : Option Sd := match s.source (cm a) with
    | some (.commit pid' b' i sd) => if (pid', b', i) = (pid, b, L.S (Γ.seat p b a)) then some sd else none
    | _ => none
  if s.live pid = some tr ∧ (pid', b') = (pid, b) ∧ (∀ l, L.S l ∉ C → s.bound ct l ∧ (Γ.Active b l → l ≠ p → s.opened ct l)) ∧
      ∀ a, Γ.seat p b a ≠ p → (sd a).isSome then
    (fun l => some fun k => l.getD k 0) <$> (List.finRange L.size).mapM fun k => do
      let k : Serial := k.castLE L.size.2.le
      let v ← (List.finRange _).mapM fun a => if Γ.seat p b a = p then pure (s.padded pid b p k) else
        other C key part (.pad pid b (L.S (Γ.seat p b a)) ((sd a).getD 0) k)
      pure (sum k - v.sum)
  else pure none
def expose (pid ct : Dig) (b : Serial) (msg : Bytes) (p : Place Γ) : M Γ Unit := do
  let s ← book
  if s.replied ct p ∧ ¬ s.opened ct p ∧ (p ∈ Γ.keepers b → ∀ l, L.S l ∉ C → ¬ Γ.Active b l → s.gated ct l p) then
    let (sd, pad) ← inner C key part (.opens ct p ((← closing C key part L pid ct b p).map (msg, ·)))
    program (.digest (.commit pid b (L.S p) sd)) (s.cm pid b p)
    (List.finRange _).forM fun k => if k < L.size then program (.pad pid b (L.S p) sd k) (pad k) else pure ()
    change fun s => { s with opened := fun c l => s.opened c l ∨ (c, l) = (ct, p) }
def folding (ct : Dig) : (n l : ℕ) → Dig → F × F → M Γ (List (F × F) × F)
  | 0, _, _, _ => pure ([], 0)
  | n + 1, l, h, v => do
    let a : Dig × F ← oracle C key part (.level l h v)
    match ← inner C key part (.coin ct j a.2) with
    | .inl v' => (fun r => (v :: r.1, r.2)) <$> folding ct n (l + 1) a.1 v'
    | .inr x => pure ([v], x)
def vault (y : Option (In Γ)) (z : Stage Γ) (msg : Bytes) : (x : Act Γ) → M Γ x.Ans
  | .fresh => cal .bytes
  | .start pid => do
    if ¬ ∃ M i, (← book).started pid M i then inner C key part (.pool pid L)
    change fun s => { s with started := fun p M i => s.started p M i ∨ (p, M, i) = (pid, L, L.S j) }
  | .result pid => do ((← book).passed pid L (L.S j)).elim (pure none) fun g => (fun d => some (d, g)) <$> inner C key part (.coins pid)
  | .kappa pid n => inner C key part (.kappa pid n j)
  | .leaf pid b k => do
    inner C key part (.leaf pid b k j); again C key part fun | .digest (.leaf p b' k' i ..) => (p, b', k', i) = (pid, b, k, L.S j) | _ => False
    let s := (← get).truth
    let g : Dig ← (s.att pid b k j).elim (draw (unif Dig)) fun a => mint (.other (.digest (.leaf pid b k (L.S j) a.salt fun e =>
      a.leaf e - e.centre + value (without j (piecesAt s.tapes L (.leaf pid b (L.S j) e))))))
    change fun s => { s with leaf := fun p b' k' l => if (p, b', k', l) = (pid, b, k, j) then g else s.leaf p b' k' l }; pure g
  | .point lst => match y, z with
    | some (.toss m), .rooted x _ => do
      cal (.note ((List.finRange _).flatMap fun p => (List.finRange _).filterMap (m p).root))
      if ¬ (← book).listed lst then
        inner C key part (.list lst x.pid); again C key part fun | .digest (.turn c ..) => c = lst | _ => False
      change fun s => { s with listed := fun c => s.listed c ∨ c = lst }
      let (v, a) ← inner C key part (.point lst j)
      if let some a := a then
        if ¬ (← book).late x.pid then opening C key part L x m lst a
        change fun s => { s with late := fun p => s.late p ∨ p = x.pid }
      pure v
    | _, _ => pure 0
  | .commit pid b => do
    inner C key part (.commit pid b j)
    again C key part fun | .digest (.commit p b' i _) | .pad p b' i .. => (p, b', i) = (pid, b, L.S j) | _ => False
    let g : Dig ← mint (.other (.digest (.commit pid b (L.S j) ((← get).truth.sd pid b j))))
    change fun s => { s with cm := fun p b' l => if (p, b', l) = (pid, b, j) then g else s.cm p b' l }; pure g
  | .cells pid b k w => do
    let v ← inner C key part (.cells pid b k j w)
    change fun s => { s with padded := fun p b' l k' => if (p, b', l, k') = (pid, b, j, k) then v else s.padded p b' l k' }; pure v
  | .gate ct i => match y, z with
    | some (.reveal _ b ..), .ready x .. => do
      enter C key part j x.pid ct b
      if e : i ∉ C ∧ ∃ p, L.S p = i then
        let p := e.2.choose; let (g, u) ← inner C key part (.gate ct j p)
        program (.cover ct (L.S j) i g) u; change fun s => { s with gated := fun c l l' => s.gated c l l' ∨ (c, l, l') = (ct, j, p) }
        expose C key part L x.pid ct b msg p; pure g
      else inner C key part (.read {L.S j, i} (.gate ct (L.S j) i))
    | _, _ => pure 0
  | .reply ct b => match z with
    | .ready x .. => do
      enter C key part j x.pid ct b
      let u ← (List.finRange _).mapM fun p => if j ∈ Γ.keepers b ∧ ¬ Γ.Active b p ∧ L.S p ∈ C then do
        other C key part (.cover ct (L.S p) (L.S j) (← inner C key part (.read {L.S p, L.S j} (.gate ct (L.S p) (L.S j))))) else pure 0
      let v ← inner C key part (.reply ct j u.sum)
      change fun s => { s with replied := fun c l => s.replied c l ∨ (c, l) = (ct, j) }
      expose C key part L x.pid ct b msg j; pure v
    | _ => pure 0
  | .score pid b k c => inner C key part (.score pid b k j c)
  | .prove n y => do (← inner C key part (.prove n.ct n.k j)).elim (pure none) fun (salt, u, v) => do
    program (.digest (.leaf n.pid n.b n.k n.i salt u)) ((← book).leaf n.pid n.b n.k j)
    let h : Dig × (Fin 37 → F) ← oracle C key part (.first ⟨n, y.sent, u, v⟩)
    let r ← folding C key part j n.ct 9 0 h.1 (← inner C key part (.weights n.ct j h.2))
    pure (some ⟨salt, [], u, v, fun l => r.1.getD l 0, r.2⟩)
  | .answer vw ct b k _ γ x => do
    if ¬ (← book).viewed vw then
      inner C key part (.view vw ⟨ct, k, γ, x⟩)
      again C key part fun | .lock v .. => v = vw | _ => False
    change fun s => { s with viewed := fun c => s.viewed c ∨ c = vw }
    let r ← if Γ.Active b j then some <$> inner C key part (.respond vw j) else pure none
    let l ← (List.finRange _).mapM fun p => if Keeps p then some <$> inner C key part (.part vw j p) else pure none
    pure (fun p => l.getD p none, r)
end Acts

section Moves
variable (C : Finset (Party Γ)) (p : Public Γ.X) (part : Party Γ → Finset (Party Γ) → Part)
def stepping (i : Party Γ) (n : ℕ) (x : Command (types Γ) ⊕ In Γ) : M Γ (Option (Said Γ)) := do
  let d := (← book).desk i
  let (out, d') ← match d.step p i n x with
    | .inl d' => pure (none, d')
    | .inr (L, j, code) => do
      let z := (d.pool n).elim .ended (·.stage)
      let msg := match x with
        | .inr (.reveal m ..) => (d.approved m).elim [] fun r => format r.2
        | _ => []
      if let .inr (.reveal _ _ cm _) := x then cal (.note (List.ofFn cm))
      let r ← fun s => code.serve (fun | .inl c => oracle C p.key part c | .inr a => vault C p.key part L j x.getRight? z msg a) s
      if let .ready y .. := r.2 then change fun s => { s with late := fun q => s.late q ∨ q = y.pid }
      pure (r.1, d.after n L j r.2)
  change fun s => { s with desk := update s.desk i d', begun := fun l m => s.begun l m ∨ x.isLeft ∧ (l, m) = (i, n) }
  pure out
def resource (who : Option (Party Γ)) : (x : Ask Γ) → M Γ x.Ans
  | .read G c => if ∃ i ∈ who, i ∈ G then inner C p.key part (.read G c) else pure default
  | .start .. => pure ()
  | .result pid L => do
    let s ← book
    (who.bind (s.passed pid L)).elim (pure none) fun g => (fun d => some (d, g)) <$> inner C p.key part (.coins pid)
  | .peek pid L => do if ∃ i, (← book).started pid L i then some <$> inner C p.key part (.coins pid) else pure none
  | .pass pid L i g => change fun s => if who = none ∧ (∀ j, L.S j ∉ C → s.started pid L (L.S j)) ∧ s.passed pid L i = none then
      { s with passed := fun q M l => if q = pid ∧ M = L ∧ l = i then some g else s.passed q M l } else s
def move : (x : Move (scheme Γ)) → M Γ x.Reply
  | .oracle z => oracle C p.key part z
  | .step i n x => do
    if i ∉ C ∧ (x.isLeft → ¬ (← book).begun i n) then (fun o => some (o, [])) <$> stepping C p part i n x else pure none
  | .corrupt _ => pure none
  | .ideal who x => if ∀ i ∈ who, i ∈ C then some <$> resource C p part who x else pure none
end Moves

end M

/-- What the adversary sees at the start. -/
def opening (C : Finset (Party Γ)) (p : Public Γ.X) (part : Party Γ → Finset (Party Γ) → Part) (i : Party Γ) : Option (State Γ) :=
  if i ∈ C then some ⟨p, part i, ⟨fun _ => none, fun _ => none⟩, fun _ => ⟨fun _ _ => none, 0⟩⟩ else none
/-- The whole run: the forgery, whether the stock verifier accepts it, the public values and the last state. -/
def mirror (C : Finset (Party Γ)) (A : Adversary (scheme Γ) (Forgery (types Γ))) :
    Common.Prog (Cal Γ) Cal.Ans (Forgery (types Γ) × Prop × Public Γ.X × Mir Γ) := do
  let a ← sample (unif (Rho × Mat)); let d ← sample Γ.deal; let p : Public Γ.X := ⟨(a, image a.2 d.1), d.2.1⟩
  let T ← sample (unif (Tapes Γ)); let E ← sample (unif (Fair Γ))
  let (f, s) ← (A (p, opening C p d.2.2)).serve (M.move C p d.2.2) ⟨{}, [], False, { tapes := T, fair := E }⟩
  pure (f, ← accepts (fun y => call (Cal.fips y)) 55 p.key.pk (format f.msg) f.sig, p, s)
end Pingo.Game

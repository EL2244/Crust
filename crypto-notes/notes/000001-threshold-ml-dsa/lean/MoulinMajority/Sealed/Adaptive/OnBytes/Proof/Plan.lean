import MoulinMajority.Sealed.Adaptive.OnBytes.Claims
import MoulinMajority.Sessions.Proof.Sys
/-! # The games of the proof, and its steps

The outer layer forms the processes of a fallen machine, so below it a fall shows the store alone. The processes run over a service (`Svc`), whose host changes from game to game: keys and oracles (`keyed`), private tables
(`tables`), a log of hashes (`logged`), a guard on sets of taggers (`guarded`) and ideal seals (`shut`). Then the books of the
reduction run over the game with falls, with streams and dithers from run keys and seeds (`lazily false`), from private
tables (`lazily true`), and from the game's own draws. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type}

/-! ## Processes over a service -/
/-- Calls of the adversary (ora, ask), calls of H by the set-up and the verdict, the fall of a party, and what honest code asks. -/
inductive Svc (G : Setup)
  | ora (z : Ora) | ask (x : Point G) | side (z : Ora) | fall (i : Party G) | want (i : Party G) (x : Want G)
abbrev Svc.Ans : Svc G → Type | ora z => z.Ans | ask x => x.Ans | side z => z.Ans | fall _ => (Party G → Dig) × Dig | want _ x => x.Ans
def Svc.marked : Svc G → Bool | ora _ | ask _ => true | _ => false
abbrev Serving (G : Setup) := Prog (Svc G) Svc.Ans
def aside' (p : X α) : Serving G α := p.via fun z => .ask (.side z) .ret
structure Seats (D : Form G V) where (log : Log (layered D)) (recs : Shares G) (desk : Party G → Desk G V)
variable {D : Form G V}
def opening' (D : Form G V) : Serving G (Start D × Seats D) := do
  let ((v, keep), z) ← aside' (D.driver.serve Stand.answer .init)
  let shown ← z.falls.mapM fun i => .ask (.fall i) fun k => .ret (i, k)
  let l := z.s.stored.filter (keep ·.2.1); let pub := (l.map (·.2.1), v)
  pure ((pub, fun i => (shown.lookup i).map fun k => ((l.map fun y => (y.1, y.2.1, 0), k), {})), ⟨⟨pub, z.falls.map .corrupt⟩, l, fun _ => {}⟩)
def moving' : (x : Threshold.Move (layered D)) → Seats D → Serving G (x.Reply × Seats D)
  | .oracle (.inl z), s => .ask (.ora z) fun y => .ret (y, s)
  | .oracle (.inr x), s => .ask (.ask x) fun y => .ret (y, s)
  | .step i run x, s => if ¬ s.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ s.log.Started i run t) then
      (fun y => (some (y.1, []), ⟨s.log.add (.step i run x y.1 []), s.recs, update s.desk i y.2⟩)) <$>
        ((s.desk i).step i D (mine s.recs i) x).via fun w => .ask (.want i w) .ret
    else pure (none, s)
  | .corrupt i, s => if s.log.Corrupt i then pure (none, s) else
      .ask (.fall i) fun k => .ret (some ((mine s.recs i, k), {}), { s with log := s.log.add (.corrupt i) })
  | .ideal _ x, _ => x.elim
/-- A forgery, within the budget. -/
def judged' (f : Forgery (types G V)) (s : Seats D) : X Bool := do
  let w := s.log
  let ok ← KeyOnly.accepts hash 55 ⟨f.origin.key.1, ← call (Ora.a f.origin.key.1), f.origin.key.2⟩ f.msg f.sig
  pure (decide (ok ∧ Given D.level w.pub f.origin ∧ ¬ Excused w f ∧ (Budget w ∧ Fed w) ∧ ∃ y ∈ s.recs, ¬ w.Corrupt y.1 ∧ y.2.1.keyNo = f.origin.com.label))
/-- A right secret, within the budget. -/
def sighted : Guess → Seats D → X Bool
  | .key no x, s => s.recs[no]?.elim (pure false) fun y => .ask (Ora.a y.2.1.rho) fun A =>
      .ret (decide (Finds A y.2.1.t x ∧ ¬ s.log.Corrupt y.1 ∧ Budget s.log ∧ Fed s.log))
  | .modP no x, s => pure (decide ((∃ y ∈ s.recs[no]?, ¬ s.log.Corrupt y.1 ∧ x = both fun k => (y.2.2 k).1) ∧ Budget s.log ∧ Fed s.log))
  | .modQ no x, s => pure (decide ((∃ y ∈ s.recs[no]?, ¬ s.log.Corrupt y.1 ∧ ∀ k, x k = (y.2.2 k).2) ∧ Budget s.log ∧ Fed s.log))
def alone {Q : Type} {R : Q → Type} (p : Prog Q R α) : Prog (Q ⊕ Empty) (Two R Nothing) α := p.via fun x => call (Sum.inl x)
/-- The machines around an adversary whose output fin judges. -/
def worldBy (D : Form G V) (fin : α → Seats D → X Bool) : Common.Layer (Start D) (Threshold.Move.Reply (S := layered D)) α Unit (Svc.Ans (G := G)) Bool where
  σ := Seats D
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := alone (opening' D)
  host x s := alone (moving' x s)
  last f s := alone (aside' (fin f s))

/-! ## The hosts of the service -/
/-- The answer to a request that is refused. -/
def Want.junk : (x : Want G) → x.Ans
  | .ora z => (Ora.law z).support_nonempty.some | .pub x => x.law.support_nonempty.some | .close .. => ([], [], [])
  | .check .. | .due .. | .expects .. => false | .hash _ | .nonce _ | .seeds .. | .runKey .. | .tag .. => 0
/-- A fallen party asks nothing, and no party reads seeds on a source on which it has not drawn. -/
def Vault.Refuses (k : Vault G) (i : Party G) (x : Want G) : Prop := i ∈ k.fallen ∨ ∃ s th, x = .seeds s th ∧ (i, s) ∉ k.sources
/-- The vault notes each draw. -/
def Vault.noted (k : Vault G) (i : Party G) : Want G → Vault G | .nonce s => { k with sources := (i, s) :: k.sources } | _ => k
def withKeys : (x : Svc G) → Vault G → Prog (Oracle G) (Oracle.Ans G) (x.Ans × Vault G)
  | .ora z, K | .side z, K => .ask (.inl z) fun y => .ret (y, K)
  | .ask x, K => (·, K) <$> at' x
  | .fall i, K => pure (K.ring i, if i ∈ K.fallen then K else { K with fallen := K.fallen ++ [i] })
  | .want i x, K => if K.Refuses i x then pure (x.junk, K) else (·, K.noted i x) <$> x.real i (K.ring i).1 (K.ring i).2
def keyed (G : Setup) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (Oracle.law G) ((fun K => ((), { keys := K })) <$> sample (unif (Keys G))) withKeys fun b _ => pure b
abbrev Below (G : Setup) : Cell G ⊕ Ora → Type := Two Cell.Ans Ora.Ans
def belowLaw (G : Setup) : (z : Cell G ⊕ Ora) → PMF (Below G z) := laws Cell.law Ora.law
abbrev Low (G : Setup) := Prog (Cell G ⊕ Ora) (Below G)
def look (c : Cell G) : Low G c.Ans := .ask (.inl c) .ret
/-- The keys with the falls and draws, the tags made, the log of hashes and nonces, who sealed on which hash among whom, the hashes of
tags that were set anew, and for each seal whose key was not out at its first use the sum and the stream. -/
structure Mid (G : Setup) where
  (vault : Vault G) (made : List (Party G × Party G × Dig × Tagged) := []) (seen : List ((Hashed G ⊕ Party G × Source) × Dig) := [])
  (formed : List ((Label × Dig × Party G) × Finset (Party G)) := []) (fresh : List (Dig × Party G × Party G) := [])
  (held : List ((Label × Dig × Party G) × Mark × Stream) := [])
variable (s : Mid G)
def Mid.Gave (l : Label) (v : Dig) (j : Party G) : Prop := (s.formed.lookup (l, v, j)).isSome
def Mid.mark (_ : Mid G) (l : Label) (i j : Party G) (v : Dig) : Low G Mark := look (.mark l i j v)
def Mid.echo (_ : Mid G) (i j : Party G) (v : Dig) (e : Tagged) : Low G Mac := look (.echo i j v e)
/-- All who sealed on the hash v, under either label, did so under the label l among the parties S. -/
def Mid.Agrees (l : Label) (v : Dig) (S : Finset (Party G)) : Prop := ∀ y ∈ s.formed, y.1.2.1 = v → y.1.1 = l ∧ y.2 = S
section
variable [Bad]
def Mid.Whole (l : Label) (v : Dig) (S : Finset (Party G)) : Prop := ∀ j ∈ S \ G.corrupt, s.Gave l v j
/-- The oracle as calls meet it. With ideal seals a stream shows once its key is out, and the hash of a tag once the tag has left or an end has fallen. -/
def Mid.ask (ideal : Bool) : (x : Point G) → Low G x.Ans := s.vault.ask look fun
  | .cover l y v i => match s.held.lookup (l, v, i), s.formed.lookup (l, v, i) with
    | some z, some S => if ideal ∧ z.1 = y ∧ (i ∈ G.corrupt ∨ s.Whole l v S) then pure z.2 else look (.base (.cover l y v i))
    | _, _ => look (.base (.cover l y v i))
  | .markHash v j i y => match s.formed.find? fun z => z.1.2 = (v, i) with
    | some z => if ideal ∧ (v, j, i) ∈ s.fresh ∧ (s.Gave z.1.1 v j ∨ j ∈ G.corrupt ∨ i ∈ G.corrupt) then do
        if y = (← s.mark z.1.1 j i v) then look (.markHash v j i) else look (.base (.markHash v j i y))
      else look (.base (.markHash v j i y))
    | none => look (.base (.markHash v j i y))
  | x => look (.base x)
def Mid.close (ideal : Bool) (i : Party G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) : Low G (Closed × Mid G) := do
  let give ← (others S i).mapM fun j => s.mark l i j v
  let due ← (others S i).mapM fun j => s.mark l j i v
  let m := List.replicate 48 0 ++ m
  let s ← if s.Gave l v i then pure s else do
    let new := ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Gave l v j).map (v, ·, i)
    let held ← if ideal ∧ new ≠ [] then (fun c => [((l, v, i), total due, shifted c m)]) <$> look (.cover l v i) else pure []
    pure { s with formed := ((l, v, i), S) :: s.formed, fresh := new ++ s.fresh, held := held ++ s.held }
  let hashes ← if last then ((others S i).zip due).mapM fun y =>
      if ideal ∧ (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else look (.base (.markHash v y.1 i y.2)) else pure []
  let pad ← (s.held.lookup (l, v, i)).elim (look (.base (.cover l (total due) v i))) (pure ·.2)
  pure ((give, hashes, under pad m), s)
def Mid.want (guard ideal : Bool) (i : Party G) : (x : Want G) → Low G (x.Ans × Mid G)
  | .ora z => .ask (.inr z) fun y => .ret (y, s)
  | .hash x => (fun y => (y, { s with seen := (.inl x, y) :: s.seen })) <$> look (.base (.hash x.raw))
  | .pub x => (·, s) <$> s.ask ideal x
  | .nonce u => (fun y => (y, { s with seen := (.inr (i, u), y) :: s.seen, vault := s.vault.noted i (.nonce u) })) <$> look (.nonce i u)
  | .seeds u th => (·, s) <$> look (.seeds i u th)
  | .runKey j rid => (·, s) <$> look (.key rid (pairOf i j))
  | .tag j v e => (·, { s with made := (i, j, v, e) :: s.made }) <$> s.echo i j v e
  | .check j v e y => if j ∈ G.corrupt ∨ (j, i, v, e) ∈ s.made then (fun w => (decide (y = w), s)) <$> s.echo j i v e else pure (false, s)
  | .close l v S last m => if guard ∧ ¬ s.Agrees l v S then pure (([], [], []), s) else s.close ideal i l v S last m
  | .due v S y => if guard ∧ s.formed.lookup (.view, v, i) ≠ some S ∨ ideal ∧ ¬ s.Whole .view v (S.erase i) then pure (false, s) else
      (fun l => (decide (y = total l), s)) <$> (others S i).mapM fun j => s.mark .view j i v
  | .expects v j y => if guard ∧ ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.erase i) ∨ ideal ∧ j ∉ G.corrupt ∧ ¬ s.Gave .view v j then pure (false, s)
      else (fun w => (decide (y = w), s)) <$> s.mark .view j i v
end
def mid (guard ideal : Bool) : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)
  | .ora z, s | .side z, s => .ask (.inr z) fun y => .ret (y, s)
  | .ask x, s => letI := Bad.of s.vault.fallen.toFinset; (·, s) <$> s.ask ideal x
  | .fall i, s => if i ∈ s.vault.fallen then pure (s.vault.ring i, s) else (fun k => (k.ring i, { s with vault := k })) <$> s.vault.fell look i
  | .want i x, s => letI := Bad.of s.vault.fallen.toFinset; if s.vault.Refuses i x then pure (x.junk, s) else s.want guard ideal i x
/-- No two strings that honest calls read gave one value. -/
def RawApart (l : List ((Hashed G ⊕ Party G × Source) × Dig)) : Prop :=
  ∀ a ∈ l, ∀ b ∈ l, a.2 = b.2 → a.1.map Hashed.raw id = b.1.map Hashed.raw id
def Mid.Apart : Prop := RawApart s.seen
def staged (G : Setup) (guard ideal apart : Bool) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (belowLaw G) ((fun K => ((), { vault := { keys := K } })) <$> sample (unif (Keys G))) (mid guard ideal) fun b s => pure (b && decide (apart → s.Apart))
abbrev tables (G : Setup) := staged G false false false
abbrev logged (G : Setup) := staged G false false true
abbrev guarded (G : Setup) := staged G true false true
abbrev shut (G : Setup) := staged G true true true

/-! ## The books over the game -/
/-- How the last step forms its output, from that of the adversary, a look at the game and the books. -/
abbrev Pick (D : Form G V) (α β : Type) := α → (OnlineMove.look (G := G)).Reply → Books D → β
def lastBy (pick : Pick D α β) (f : α) (b : Books D) : Calls G β := do pure (pick f (← move (.online .look)) b)
def forged (D : Form G V) : Pick D (Forgery (types G V)) Win := fun f l b =>
  .forged (l.2.2.findIdx fun x => decide (x.2 ∈ b.log.pub.1 ∧ f.origin.com.label = x.2.keyNo ∧ x.1 ∉ b.vault.fallen)) f.msg f.sig
def naming (D : Form G V) : Pick D Guess Win := fun a l b => a.win (placeIn b.log.pub.1 l.2.2)
def bareBy (D : Form G V) (pick : Pick D α β) : Common.Layer (Start D) (Threshold.Move.Reply (S := layered D)) α Unit (Act.Reply (G := G)) β :=
  { bare D with last := fun f s => Prod.fst <$> (lastBy pick f s.1).serve route s.2 }
def booksBy (D : Form G V) (pick : Pick D α β) : Common.Layer (Start D) (Threshold.Move.Reply (S := layered D)) α Unit (Call.Ans (G := G)) β where
  σ := Books D
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := alone (first D)
  host x s := alone (front x s)
  last f s := alone (lastBy pick f s)
/-- Before names are hidden, values lie under the names in the oracle that the adversary reads. After it (late) they are private. -/
def Aid.under (late : Bool) : (x : Aid G) → Shelf G → Cells G (x.Ans × Shelf G)
  | .setStreams .., u | .setDither .., u => pure ((), u)
  | .ask x, u => if late then (Aid.ask x).serve u else (·, u) <$> read (.base x)
  | .bindKey rid p, u => if late ∨ ¬ u.Listed rid p then (Aid.bindKey rid p).serve u else do pure (← read (.base (.bindKey (← read (.key rid p)) rid p)), u)
  | .bindSeed x c, u => if late ∨ ¬ (u.Free x ∧ x.i ∉ u.fallen) then (Aid.bindSeed x c).serve u else do
      let y ← read (.seeds x.i x.s x.th); pure (← read (.base (.bindSeed (y c) x.nonce x.i c)), { u with sown := u.sown ++ [(x, y)] })
  | .dither x salt c, u => if late then (Aid.dither x salt c).serve u else
      (u.sown.lookup x).elim (pure (0, u)) fun y => (·, u) <$> read (.base (.dither (y c) x.rid salt x.i c))
  | x, u => x.serve u
def up (p : Cells G α) : Low G α := p.via fun c => .ask (.inl c) .ret
def down (p : X α) : Low G α := p.via fun z => .ask (.inr z) .ret
def lowHooks (G : Setup) : Hooks G (Low G) := ⟨down, fun _ => down drawWideMask, fun _ _ => pure⟩
/-- The game reads the streams of a session under the run keys of a listed identifier, and dithers under the seeds that the move names. -/
def fed [Bad] (late : Bool) (u : Shelf G) (o : Option (Sown G × Dig)) : Mode G (StateT (State G) (Low G)) :=
  let μ := mode (lowHooks G) fun _ _ _ => pure 0
  { μ with
    table := fun w z => (o.filter fun o => (u.listed.lookup o.1.rid).isSome).elim (μ.table w z) fun o => (·, z) <$> up (each G.n fun a => each G.n fun b =>
      if late ∨ ¬ u.Listed o.1.rid (pairOf a b) then read (.streams o.1.rid a b) else do read (.base (.streams (← read (.key o.1.rid (pairOf a b))) a b)))
    dither := fun w a z => (o.filter fun o => (u.sown.lookup o.1).isSome).elim (μ.dither w a z) fun o =>
      (fun v => (nth v, z)) <$> up (each 64 fun c => (ditherAt o.1.i ·.1) <$> (Aid.dither o.1 o.2 c).under late u) }
def lazyHost (late : Bool) : (x : Call G) → Stand G × Shelf G → Low G (x.Ans × Stand G × Shelf G)
  | .inl (.move x, o), s => letI := Bad.of s.1.fallen; (fun r => (r.1, r.2, s.2)) <$> s.1.move (lowHooks G) (fed late s.2 o) x
  | .inl (.fall j, _), s => (fun r => (r.1, r.2, s.2)) <$> down (s.1.answer (.fall j))
  | .inr x, s => (fun r => (r.1, s.1, r.2)) <$> up (x.under late s.2)
def lazily (G : Setup) (ver : β → Stand G → X Bool) (late : Bool) : Game Unit (Call.Ans (G := G)) β :=
  .on (belowLaw G) (pure ((), Stand.init, {})) (lazyHost late) fun o s => down (ver o s.1)
def Call.marked : Call G → Bool
  | .inl (x, _) => x.isOra | .inr (.ask _) | .inr (.cell _) | .inr (.runKey ..) | .inr (.seedsOf ..) => true | _ => false

/-! ## Premises on callers -/
/-- The gains for hiding, reprogramming and collisions grow with the calls of honest code, those for hiding also grow with the mass of a point, and those for
hiding and reprogramming are at least 0. -/
structure Mono (v : Gains) : Prop where
  hide : ∀ n n' μ μ', n ≤ n' → 0 ≤ μ → μ ≤ μ' → v.hideX 1 n μ ≤ v.hideX 1 n' μ' ∧ v.hideE 1 n μ ≤ v.hideE 1 n' μ' ∧ 0 ≤ v.hideX 1 n μ ∧ 0 ≤ v.hideE 1 n μ
  fresh : ∀ n n' m μ, n ≤ n' → 0 ≤ μ → v.freshX 1 n m μ ≤ v.freshX 1 n' m μ ∧ v.freshE 1 n m μ ≤ v.freshE 1 n' m μ ∧ 0 ≤ v.freshX 1 n m μ ∧ 0 ≤ v.freshE 1 n m μ
  collide : ∀ n n' μ, n ≤ n' → 0 ≤ μ → v.collide 1 n μ ≤ v.collide 1 n' μ
/-- A bound on the calls of honest code. It is half of `own`, whose other half pays for the calls of the outer layer. -/
def inside (G : Setup) (M : ℕ) : ℕ := (2 ^ 9 * G.n + 2 ^ 18) * (M + 2)
/-- The counts of a caller of the service that takes M steps. -/
structure Tame (B : Caller (Svc.Ans (G := G))) (M : ℕ) : Prop where
  wants : Law.Calls (fun | .want _ (.ora _) => false | .want .. => true | _ => false) (B ()) ((6 * G.n + 2 ^ 10) * M)
  checks : Law.Calls (· matches .want _ (.check ..)) (B ()) (M * G.n)
  closes : Law.Calls (· matches .want _ (.close ..)) (B ()) M
  dues : Law.Calls (· matches .want _ (.due ..)) (B ()) M
  expects : Law.Calls (· matches .want _ (.expects ..)) (B ()) (128 * M)
  draws : Law.Calls (fun | .want _ (.nonce _) | .want _ (.seeds ..) => true | _ => false) (B ()) (2 * M)
  narrow : Law.Calls (fun | .want _ (.close _ _ S ..) | .want _ (.due _ S _) => 128 < #S | _ => false) (B ()) 0
  short : Law.Calls (fun | .want _ (.close _ _ _ _ m) => 2 ^ 25 < 48 + m.length | _ => false) (B ()) 0
/-- On each path the calls name at most n values. -/
def Few {Q β : Type} {R : Q → Type} (f : Q → Option β) : Prog Q R α → Finset β → ℕ → Prop
  | .ret _, S, n => #S ≤ n
  | .draw p k, S, n => ∀ b ∈ p.support, Few f (k b) S n
  | .ask x k, S, n => ∀ r, Few f (k r) ((f x).elim S (insert · S)) n
/-- The caller reads no private table of names, and reads the oracle under run keys and seeds through the shelf alone. -/
structure Blind (B : Unit → Calls G α) (M : ℕ) : Prop where
  cells : Law.Calls (fun
    | .inr (.cell (.key ..)) | .inr (.cell (.bindKey ..)) | .inr (.cell (.streams ..)) | .inr (.cell (.seeds ..)) | .inr (.cell (.bindSeed ..))
    | .inr (.cell (.dither ..)) | .inr (.cell (.base (.bindSeed ..))) | .inr (.cell (.base (.dither ..)))
    | .inr (.cell (.base (.streams ..))) | .inr (.cell (.base (.bindKey ..))) => true | _ => false) (B ()) 0
  rids : Few (fun | .inr (.list rid _) => some rid | _ => none) (B ()) ∅ M
  sown : Few (fun | .inr (.bindSeed x _) => some x | _ => none) (B ()) ∅ M

/-! ## The steps of the proof -/
/-- The scheme's game is the machines over keys and oracles, around the outer layer. -/
def Opens : Prop := ∀ (G : Setup) (V : Type) (D : Form G V),
  (∀ A, forgery D A ≤ (keyed G).chance ((worldBy D judged').run ((replayer D _).run A))) ∧
  ∀ A, exposure D A ≤ (keyed G).chance ((worldBy D sighted).run ((replayer D _).run A))
/-- Pair keys and hedges, draws and secrets are hidden until a fall, and a tag of a standing party passes only if it was made. -/
def ToTables : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) (v : Gains) M, Mono v → v.Bounds Svc.marked B → Tame B M →
  Near ((keyed G).chance B) ((tables G).chance B) (3 * v.hideX 1 (inside G M) (secrets G M / 2 ^ 512))
    (3 * v.hideE 1 (inside G M) (secrets G M / 2 ^ 512) + 3 * secrets G M ^ 2 / 2 ^ 513 + M * G.n / 2 ^ 256)
/-- Honest calls of hashes and nonces do not collide. -/
def ToLogged : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) (v : Gains) M, Mono v → v.Bounds Svc.marked B → Tame B M →
  (tables G).chance B ≤ (logged G).chance B + v.collide 1 (inside G M) (1 / 2 ^ 512)
/-- With no collision the guard never acts on the machines. -/
def ToGuarded : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (fin : α → Seats D → X Bool) A,
  (logged G).chance ((worldBy D fin).run A) ≤ (guarded G).chance ((worldBy D fin).run A)
/-- Seals are ideal. -/
def ToShut : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) (v : Gains) M, Mono v → v.Bounds Svc.marked B → Tame B M →
  Near ((guarded G).chance B) ((shut G).chance B) (v.freshX 1 (inside G M) M (1 / 2 ^ 384) + v.hideX 1 (inside G M) (1 / 2 ^ 384))
    (v.freshE 1 (inside G M) M (1 / 2 ^ 384) + v.hideE 1 (inside G M) (1 / 2 ^ 384))
/-- The books over the game give the words of the machines, and a win carries over. -/
def ToBooks : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ M, G.Fit → Room D.driver n₀ M₀ S₀ M →
  (∀ A, Sends Threshold.Move.isOracle A M →
    (shut G).chance ((worldBy D judged').run A) ≤ (lazily G (stock false false) false).chance ((booksBy D (forged D)).run A)) ∧
  ∀ A, Sends Threshold.Move.isOracle A M →
    (shut G).chance ((worldBy D sighted).run A) ≤ (lazily G (stock true false) false).chance ((booksBy D (naming D)).run A)
/-- Listed run keys and seeds are hidden until their release. -/
def ToNames : Prop := ∀ (G : Setup) (β : Type) (ver : β → Stand G → X Bool) (B : Unit → Calls G β) (v : Gains) M, Mono v → v.Bounds Call.marked B → Blind B M →
  Near ((lazily G ver false).chance B) ((lazily G ver true).chance B) (2 * v.hideX 1 0 (secrets G M / 2 ^ 512))
    (2 * v.hideE 1 0 (secrets G M / 2 ^ 512) + 2 * secrets G M ^ 2 / 2 ^ 513)
/-- Private tables that are read once are the game's own draws. -/
def ToGame : Prop := ∀ (G : Setup) (V α β : Type) (D : Form G V) (ver : β → Stand G → X Bool) (pick : Pick D α β) A, G.Fit →
  (lazily G ver true).chance ((booksBy D pick).run A) ≤ (gameFalls ver).chance ((bareBy D pick).run A)
/-- The eight steps. -/
structure AllSteps : Prop where
  (opens : Opens) (toTables : ToTables) (toLogged : ToLogged) (toGuarded : ToGuarded) (toShut : ToShut) (toBooks : ToBooks) (toNames : ToNames) (toGame : ToGame)
end MoulinMajority.Adaptive.Sealed.OnBytes

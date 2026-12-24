import MoulinMajority.Sealed.Adaptive.Moves.Claims
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Plan
import MoulinMajority.Adaptive.OnBytes.Proof.SharpPlan
/-! # The games of the proof for key runs, and its steps

As in `Sealed/Adaptive/Keys/Proof/Plan`, for points that read numbers. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

def Svc.marked : Svc G → Bool | .ora _ | .ask _ | .more _ => true | _ => false
variable {W : Gear G}

/-! ## The hosts of the service -/
def withKeys (W : Gear G) : (x : Svc G) → Vault G × (Party G → Purse G) → Prog (Oracle G) (Oracle.Ans G) (x.Ans × Vault G × (Party G → Purse G))
  | .ora z, s | .side z, s => .ask (.inl (.inl z)) fun y => .ret (y, s)
  | .ask x, s => .ask (.inl (.inr x)) fun y => .ret (y, s)
  | .more x, s => .ask (.inr x) fun y => .ret (y, s)
  | .pk j, s => pure ((s.2 j).pk j, s)
  | .fall i, s => pure ((s.1.ring i, { s.2 i with made := [] }), if i ∈ s.1.fallen then s.1 else { s.1 with fallen := s.1.fallen ++ [i] }, s.2)
  | .wish i x, s => if Refused s.1 i x then pure (x.junk, s) else
      (fun y => (y.1, match x with | .old _ x => s.1.noted i x | _ => s.1, update s.2 i y.2)) <$>
        (x.real i (s.1.ring i).1 (s.1.ring i).2).serve (Purse.use W i) (s.2 i)
def keyed (W : Gear G) : Game Unit (Svc.Ans (G := G)) Bool := .on (Oracle.law G) (do
  let k ← sample (unif (Keys G)); let x ← sample (unif (Party G → Dig))
  pure ((), { keys := k }, fun i => { seed := x i, pk := publicKeys W x })) (withKeys W) fun b _ => pure b
abbrev Low (G : Setup) := Prog ((Cell G ⊕ Extra G) ⊕ Ora) (Below G)
def look (c : Cell G) : Low G c.Ans := .ask (.inl (.inl c)) .ret
def peek (c : Extra G) : Low G c.Ans := .ask (.inl (.inr c)) .ret
/-- Beside the chest: the tags made, who sealed on which hash among which parties and under which names, the tags that were expected before they left, the streams of
seals, and the identifiers and hashes that served batches (false) or key runs (true). -/
structure Mid (G : Setup) extends Chest G where
  (made : List (Option (Handle G) × Party G × Party G × Dig × Tagged) := [])
  (formed : List ((Label × Dig × Party G) × Finset (Party G) × Ring G) := []) (fresh : List (Dig × Party G × Party G) := [])
  (held : List ((Label × Dig × Party G) × Mark × Stream) := []) (kinds : List (Dig × Bool) := [])
  /-- Run keys of batches that were read, and of key runs that were read in the open or that falls have shown, with their identifiers; and whether a fall has shown a key that
  was in use in the open. -/
  (rks : List (Dig × Dig) := []) (clashed : Bool := false)
variable (W) (s : Mid G)
/-- The value under the key of i toward j with the name o. -/
def Mid.using (hid : Bool) (i j : Party G) (o : Option (Handle G)) (R : Finset (Party G)) (u : Keyed G) : Low G u.Ans :=
  s.toChest.under W look peek hid (s.toChest.ask look peek hid fun x => look (.base x)) i j o R u
def Mid.Gave (l : Label) (v : Dig) (j : Party G) : Prop := (s.formed.lookup (l, v, j)).isSome
def Mid.Met (l : Label) (v : Dig) (j i : Party G) (h : Option (Handle G)) : Prop := ∃ x ∈ s.formed.lookup (l, v, j), x.2 i = h
def Mid.mark (i : Party G) (κ : Ring G) (l : Label) (j : Party G) (out : Bool) (v : Dig) : Low G Mark :=
  let x := if out then (i, j) else (j, i); s.using W true i j (κ j) κ.new (.mark l x.1 x.2 v)
def Mid.echo (i : Party G) (κ : Ring G) (j : Party G) (out : Bool) (v : Dig) (e : Tagged) : Low G Mac :=
  let x := if out then (i, j) else (j, i); s.using W true i j (κ j) κ.new (.echo x.1 x.2 v e)
/-- All who sealed on the hash v did so under the label l among the parties S, and party i with the names κ. All have the same new parties, and the numbers in S differ. -/
def Mid.Agrees (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : Prop :=
  (∀ y ∈ s.formed, y.1.2.1 = v → y.1.1 = l ∧ y.2.1 = S ∧ (y.1.2.2 = i → y.2.2 = κ) ∧ y.2.2.new = κ.new) ∧ i ∈ S ∧ Set.InjOn (number κ.new) S
/-- The party with the number n among those that seal on the hash v. -/
def Mid.who (v : Dig) (n : ℕ) : Option (Party G) := (s.formed.find? (·.1.2.1 = v)).bind fun z => (z.2.1.filter (number z.2.2.new · = n)).min
section
variable [Bad]
def Mid.Out (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : Prop := ∀ j ∈ S.erase i \ G.corrupt, s.Met l v j i (κ j)
def Mid.answer (hid ideal : Bool) : (x : Spot G) → Low G x.Ans := s.toChest.ask look peek hid fun
  | .cover l y v n => match (s.who v n).bind fun i => s.held.lookup (l, v, i), (s.who v n).bind fun i => (s.formed.lookup (l, v, i)).map (i, ·) with
    | some z, some (i, S) => if ideal ∧ z.1 = y ∧ (i ∈ G.corrupt ∨ s.Out l v S.1 i S.2) then pure z.2 else look (.base (.cover l y v n))
    | _, _ => look (.base (.cover l y v n))
  | .markHash v m n y => match s.who v m, (s.who v n).bind fun i => s.formed.find? fun z => z.1.2 = (v, i) with
    | some j, some z => let i := z.1.2.2
      if ideal ∧ (v, j, i) ∈ s.fresh ∧ (s.Met z.1.1 v j i (z.2.2 j) ∨ j ∈ G.corrupt ∨ i ∈ G.corrupt) then do
        if y = (← s.mark W i z.2.2 z.1.1 j false v) then look (.markHash v j i) else look (.base (.markHash v m n y))
      else look (.base (.markHash v m n y))
    | _, _ => look (.base (.markHash v m n y))
  | x => look (.base x)
def Mid.close (ideal : Bool) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) : Low G (Closed × Mid G) := do
  let give ← (others S i).mapM fun j => s.mark W i κ l j true v
  let due ← (others S i).mapM fun j => s.mark W i κ l j false v
  let m := List.replicate 48 0 ++ m
  let s ← if s.Gave l v i then pure s else do
    let new := ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Met l v j i (κ j)).map (v, ·, i)
    let held ← if ideal ∧ new ≠ [] then (fun c => [((l, v, i), total due, shifted c m)]) <$> look (.cover l v i) else pure []
    pure { s with formed := ((l, v, i), S, κ) :: s.formed, fresh := new ++ s.fresh, held := held ++ s.held }
  let hashes ← if last then ((others S i).zip due).mapM fun y =>
      if ideal ∧ (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else look (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)) else pure []
  let pad ← (s.held.lookup (l, v, i)).elim (look (.base (.cover l (total due) v (number κ.new i)))) (pure ·.2)
  pure ((give, hashes, under pad m), s)
/-- The value x has served the other kind of run. -/
def Mid.Crossed (x : Dig) (keyRun : Bool) : Prop := (x, !keyRun) ∈ s.kinds
def Mid.note (x : Dig) (keyRun : Bool) : Mid G := { s with kinds := (x, keyRun) :: s.kinds }
def Mid.want (guard hid ideal : Bool) (i : Party G) (κ : Ring G) : (x : Want G) → Low G (x.Ans × Mid G)
  | .ora z => .ask (.inr z) fun y => .ret (y, s)
  | .hash x => (fun y => (y, { s with seen := (.inl x, y) :: s.seen })) <$> look (.base (.hash x.raw))
  | .pub x => (unspot i κ x ·, s) <$> s.answer W hid ideal (spot i κ x)
  | .nonce u => (fun y => (y, { s with seen := (.inr (.inl (i, u)), y) :: s.seen, vault := { s.vault with sources := (i, u) :: s.vault.sources } })) <$> look (.nonce i u)
  | .seeds u th => if guard ∧ s.Crossed th false then pure (0, s) else (·, s.note th false) <$> look (.seeds i u th)
  | .runKey j rid => if guard ∧ (s.Crossed rid false ∨ κ.new ≠ ∅) then pure (0, s) else
      let s := s.note rid false; let s := if j ∈ G.corrupt then s else { s with names := s.names ++ [((rid, pairOf i j), κ j)] }
      (fun y => (y, { s with rks := (rid, y) :: s.rks })) <$> s.using W hid i j (κ j) κ.new (.run rid (pairOf i j))
  | .tag j v e => (·, { s with made := (κ j, i, j, v, e) :: s.made }) <$> s.echo W i κ j true v e
  | .check j v e y => if j ∈ G.corrupt ∨ (κ j, j, i, v, e) ∈ s.made then (fun w => (decide (y = w), s)) <$> s.echo W i κ j false v e else pure (false, s)
  | .close l v S last m => if guard ∧ ¬ s.Agrees l v S i κ then pure (([], [], []), s) else s.close W ideal i κ l v S last m
  | .due v S y => if guard ∧ s.formed.lookup (.view, v, i) ≠ some (S, κ) ∨ ideal ∧ ¬ s.Out .view v S i κ then pure (false, s) else
      (fun l => (decide (y = total l), s)) <$> (others S i).mapM fun j => s.mark W i κ .view j false v
  | .expects v j y => if guard ∧ ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.1.erase i ∧ S.2 = κ) ∨ ideal ∧ j ∉ G.corrupt ∧ ¬ s.Met .view v j i (κ j)
      then pure (false, s) else (fun w => (decide (y = w), s)) <$> s.mark W i κ .view j false v
def Mid.wish (guard hid ideal : Bool) (i : Party G) : (x : Wish G) → Low G (x.Ans × Mid G)
  | .old κ x => s.want W guard hid ideal i κ x
  | .cts c => (fun y => (y, { s with seen := (.inr (.inr c), y) :: s.seen })) <$> look (.base (.hash (.part c.bytes)))
  | .send u t j => (fun y => (y.1, { s with toChest := y.2 })) <$> s.toChest.send W peek i u t j
  | .flow j h rid out R => if guard ∧ (s.Crossed rid true ∨ ∃ y ∈ s.roles, y.1 = rid ∧ y.2 ≠ R) then pure (0, { s with toChest := s.toChest.enter W i j h }) else
      let x := if out then (i, j) else (j, i); let s : Mid G := { s.note rid true with toChest := (s.toChest.enter W i j h).cast rid R }
      if hid ∧ (j ∉ G.corrupt ∨ s.toChest.Noted i j h rid) then let y := s.toChest.judge i j h rid; let s := { s with toChest := y.2 }
        if y.1 then (·, s) <$> peek (.flow rid x.1 x.2) else do pure ((← peek (.flow rid x.1 x.2)) + (← peek (.off h rid x.1 x.2)), s)
      else do
        let y ← s.using W hid i j h R (.run rid (pairOf i j))
        pure (update (← s.answer W hid ideal (.streams y (nums h R x.1 x.2))) .online (← s.toChest.padded W peek i j h R rid x), { s with rks := (rid, y) :: s.rks })
  | .wide u th => if guard ∧ s.Crossed th true then pure (0, s) else (fun y => (wideOf y, { s.note th true with asked := (i, u, th) :: s.asked })) <$>
      if hid then peek (.wide i u th) else do peek (.base (.wide (← peek (.base (.source ((← look (.seeds i u th)) 0))))))
  | .context parts ρ ρ' => (·, s) <$> peek (.base (.context parts ρ ρ'))
end
def mid (guard hid ideal : Bool) : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)
  | .ora z, s | .side z, s => .ask (.inr z) fun y => .ret (y, s)
  | .ask x, s => letI := Bad.of s.vault.fallen.toFinset; (·, s) <$> s.answer W hid ideal x
  | .more x, s => (·, s) <$> s.toChest.more peek x
  | .pk j, s => pure (publicKeys W s.ring.seeds j, s)
  | .fall i, s => if i ∈ s.vault.fallen then pure (s.toChest.store W i, s) else do
    let known ← (s.named.filter (¬ ·.hidden)).mapM (Chest.value peek)
    let l ← (s.toChest.flowing i).mapM fun x => (x.1, ·) <$> peek (.run x.2.2.1 x.1 (pairOf i x.2.1) (rising x.2.2.1 (s.toChest.role x.1) (pairOf i x.2.1)))
    (fun k => (k.store W i, { s with toChest := k, rks := l ++ s.rks, clashed := s.clashed || known.any fun y => k.route y ≠ s.toChest.route y })) <$>
      s.toChest.fell look peek hid i (fun rid k => do pure (← peek (.flow rid i k), ← peek (.flow rid k i))) fun u th => peek (.wide i u th)
  | .wish i x, s => letI := Bad.of s.vault.fallen.toFinset; if Refused s.vault i x then pure (x.junk, s) else s.wish W guard hid ideal i x
/-- No two ciphertexts between standing parties are equal, none was taken before it was made, and no fall has shown a key that was in use in the open. -/
def Mid.Sound : Prop := (s.ring.made.map (·.ct)).Nodup ∧ (∀ c ∈ s.ring.made, (c.host, c.ct) ∉ s.ring.tried) ∧ s.clashed = false
/-- What an entry of the log read. -/
def rawOf : Hashed G ⊕ (Party G × Source) ⊕ Handed G → Raw ⊕ Party G × Source
  | .inl x => .inl x.raw | .inr (.inl y) => .inr y | .inr (.inr c) => .inl (.part c.bytes)
def RawApart (l : Seen G) : Prop := ∀ a ∈ l, ∀ b ∈ l, a.2 = b.2 → rawOf a.1 = rawOf b.1
/-- No two strings that honest calls read gave one value, and the ciphertexts and keys are sound. -/
def Mid.Apart : Prop := RawApart s.seen ∧ s.Sound
/-- Equal run keys in the log have one identifier. -/
def Mid.Clean : Prop := ∀ a ∈ s.rks, ∀ b ∈ s.rks, a.2 = b.2 → a.1 = b.1
def staged (guard hid ideal apart : Bool) (clean : Bool := false) : Game Unit (Svc.Ans (G := G)) Bool := .on (belowLaw G) (do
  let k ← sample (unif (Keys G)); let x ← sample (unif (Party G → Dig))
  pure ((), { vault := { keys := k }, ring := { seeds := x } })) (mid W guard hid ideal) fun b s => pure (b && decide ((if apart then s.Apart else s.Sound) ∧ (clean → s.Clean)))
abbrev tables := staged W false false false false
abbrev logged := staged W false false false true
abbrev guarded := staged W true false false true
abbrev flowing := staged W true true false true
abbrev cleaned := staged W true true false true true
abbrev shut := staged W true true true true true
variable {W}

/-! ## The books over the game -/
def booksBy (W : Gear G) (pick : Pick G α) : Common.Layer (Start W) (Threshold.Move.Reply (S := layered W)) α Unit (Call.Ans (G := G)) Win where
  σ := Books W × Dict G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := alone (first W)
  host x s := alone (front x s)
  last f s := alone (last pick f s)
/-- Before names are hidden, values lie under the names in the oracle that the adversary reads. After it (late) they are private. -/
def Aid.under (late : Bool) : (x : Aid G) → Shelf G → Cells G (x.Ans × Shelf G)
  | .setStreams .., u | .setDither .., u => pure ((), u)
  | .ask x, u => if late then (Aid.ask x).serve u else (·, u) <$> read (.base x)
  | .bindKey rid p, u => if late ∨ ¬ u.Listed rid p then (Aid.bindKey rid p).serve u else do pure (← read (.base (.bindKey (← read (.key rid p)) rid (nums none ∅ p.1 p.2))), u)
  | .bindSeed x c, u => if late ∨ ¬ (u.Free x ∧ x.i ∉ u.fallen) then (Aid.bindSeed x c).serve u else do
      let y ← read (.seeds x.i x.s x.th); pure (← read (.base (.bindSeed (y c) x.nonce (G.point x.i) c)), { u with sown := u.sown ++ [(x, y)] })
  | .dither x salt c, u => if late then (Aid.dither x salt c).serve u else
      (u.sown.lookup x).elim (pure (0, u)) fun y => (·, u) <$> read (.base (.dither (y c) x.rid salt (G.point x.i) c))
  | x, u => x.serve u
def up (p : Cells G α) : Low G α := p.via look
def down (p : X α) : Low G α := p.via fun z => .ask (.inr z) .ret
/-- The draws and hashes under which a move of a key run was made. -/
abbrev Used (G : Setup) := List (Party G × Source × Dig)
/-- The game reads streams, dithers and wide integers as the move names them. -/
def fed [Bad] (late : Bool) (u : Shelf G × Used G) (o : Context G) : Mode G (StateT (State G) (Low G)) :=
  let wide : Low G Vals := (o.filter fun o => o.2.2 ∧ (o.1.i, o.1.s, o.2.1) ∉ u.2).elim (down drawWideMask) fun o => wideOf <$> peek (.wide o.1.i o.1.s o.2.1)
  let μ := mode ⟨down, fun _ => wide, fun _ _ => pure⟩ fun _ _ _ => pure 0
  { μ with
    table := fun w z => (o.filter fun o => (u.1.listed.lookup o.1.rid).isSome).elim (μ.table w z) fun o => (·, z) <$> each G.n fun a => each G.n fun b =>
      if o.2.2 then (if u.1.Listed o.1.rid (pairOf a b) ∧ ¬ Opened u.1.fallen (pairOf a b) then peek (.flow o.1.rid a b) else peek (.idle o.1.rid a b)) else up <|
      if late ∨ ¬ u.1.Listed o.1.rid (pairOf a b) then read (.streams o.1.rid a b) else do read (.base (.streams (← read (.key o.1.rid (pairOf a b))) (nums none ∅ a b)))
    dither := fun w a z => (o.filter fun o => ¬ o.2.2 ∧ (u.1.sown.lookup o.1).isSome).elim (μ.dither w a z) fun o =>
      (fun v => (nth v, z)) <$> up (each 64 fun c => (ditherAt o.1.i ·.1) <$> (Aid.dither o.1 o.2.1 c).under late u.1) }
def lazyHost (late : Bool) : (x : Call G) → Stand G × Shelf G × Used G → Low G (x.Ans × Stand G × Shelf G × Used G)
  | .inl (.move x, o), s => letI := Bad.of s.1.fallen
    (fun r => (r.1, r.2, s.2.1, if x.isOra then s.2.2 else ((o.filter (·.2.2)).map fun o => (o.1.i, o.1.s, o.2.1)).toList ++ s.2.2)) <$>
      (s.1.late (.move x)).move ⟨down, fun _ => down drawWideMask, fun _ _ => pure⟩ (fed late s.2 o) x
  | .inl (.fall j, _), s => (fun r => (r.1, r.2, s.2)) <$> down (s.1.answer (.fall j))
  | .inr (.inl x), s => (fun r => (r.1, s.1, r.2, s.2.2)) <$> up (x.under late s.2.1)
  | .inr (.inr (.given i u th _)), s => (·, s) <$> peek (.wide i u th)
  | .inr (.inr c), s => (·, s) <$> peek c
def lazily (G : Setup) (ver : α → Stand G → X Bool) (late : Bool) : Game Unit (Call.Ans (G := G)) α :=
  .on (belowLaw G) (pure ((), Stand.init, {}, [])) (lazyHost late) fun o s => down (ver o s.1)
def Call.marked : Call G → Bool
  | .inl (x, _) => x.isOra | .inr (.inl (.ask _)) | .inr (.inl (.cell _)) | .inr (.inl (.runKey ..)) | .inr (.inl (.seedsOf ..)) | .inr (.inr _) => true | _ => false

/-! ## Premises on callers -/
/-- A bound on the calls of honest code. It is half of `own`, whose other half pays for the calls of the outer layer. -/
def inside (G : Setup) (M : ℕ) : ℕ := (2 ^ 13 * G.n + 2 ^ 22) * (M + 2)
/-- The counts of a caller of the service that takes M steps. -/
structure Tame (B : Caller (Svc.Ans (G := G))) (M : ℕ) : Prop where
  wishes : Law.Calls (fun | .wish _ (.old _ (.ora _)) => false | .wish .. => true | _ => false) (B ()) ((6 * G.n + 2 ^ 10) * M)
  checks : Law.Calls (· matches .wish _ (.old _ (.check ..))) (B ()) (M * G.n)
  closes : Law.Calls (· matches .wish _ (.old _ (.close ..))) (B ()) M
  dues : Law.Calls (· matches .wish _ (.old _ (.due ..))) (B ()) M
  expects : Law.Calls (· matches .wish _ (.old _ (.expects ..))) (B ()) (128 * M)
  draws : Law.Calls (fun | .wish _ (.old _ (.nonce _)) | .wish _ (.old _ (.seeds ..)) | .wish _ (.wide ..) => true | _ => false) (B ()) (2 * M)
  sends : Law.Calls (· matches .wish _ (.send ..)) (B ()) (256 * M)
  cts : Law.Calls (· matches .wish _ (.cts _)) (B ()) M
  flows : Law.Calls (· matches .wish _ (.flow ..)) (B ()) (2 * G.n * M)
  pairs : ∀ p, Law.Calls (fun | .wish i (.flow j ..) => pairOf i j = p | _ => false) (B ()) (2 * M)
  narrow : Law.Calls (fun | .wish _ (.old _ (.close _ _ S ..)) | .wish _ (.old _ (.due _ S _)) => 256 < #S | _ => false) (B ()) 0
  short : Law.Calls (fun | .wish _ (.old _ (.close _ _ _ _ m)) => 2 ^ 25 < 48 + m.length | _ => false) (B ()) 0
/-- On each path, a name that party i uses toward another party j holds a ciphertext that i was given by a call of send, and its first use is a call of flow. -/
def Owned : Served G α → List (Party G × Party G × Ct) → List (Party G × Party G × Handle G) → Prop
  | .ret _, _, _ => True
  | .draw p k, l, n => ∀ b ∈ p.support, Owned (k b) l n
  | .ask (.wish i (.send _ _ j)) k, l, n => j ≠ i ∧ ∀ c, Owned (k c) ((i, j, c) :: l) n
  | .ask (.wish i (.old κ x)) k, l, n => (∀ j ∈ peers i x, ∀ h ∈ κ j, (i, j, h) ∈ n) ∧ ∀ r, Owned (k r) l n
  | .ask (.wish i (.flow j h ..)) k, l, n => (∀ h' ∈ h, j ≠ i ∧ (i, j, h'.from i j) ∈ l) ∧ ∀ r, Owned (k r) l (h.toList.map (i, j, ·) ++ n)
  | .ask _ k, l, n => ∀ r, Owned (k r) l n
def Owns (B : Caller (Svc.Ans (G := G))) : Prop := Owned (B ()) [] []
/-- On each path, a party sends ciphertexts on sources on which it has drawn. -/
def Drew : Served G α → List (Party G × Source) → Prop
  | .ret _, _ => True
  | .draw p k, l => ∀ b ∈ p.support, Drew (k b) l
  | .ask (.wish i (.old _ (.nonce s))) k, l => ∀ r, Drew (k r) ((i, s) :: l)
  | .ask (.wish i (.send s _ _)) k, l => (i, s) ∈ l ∧ ∀ r, Drew (k r) l
  | .ask _ k, l => ∀ r, Drew (k r) l
/-- The hash of a task or of a committee that the call gave to a party. -/
def hashed : (x : Svc G) → x.Ans → List (Party G × Made)
  | .wish i (.context _ ρ ρ'), r => [(i, ⟨r, ρ, ρ'⟩)]
  | .wish i (.old _ (.hash x)), r => if h : ∃ ρ, x = cohort ρ then [(i, ⟨r, h.choose, h.choose⟩)] else []
  | _, _ => []
/-- A name in a call of flow holds a hash that the party was given for its two committees, and both parties are members of these. -/
def Binds (l : List (Party G × Made)) : Svc G → Prop
  | .wish i (.flow j h ..) => ∀ h' ∈ h, (i, h'.1) ∈ l ∧ {i, j} ⊆ G.members h'.1.old ∪ G.members h'.1.new
  | _ => True
/-- The same on each path. -/
def Bound : Served G α → List (Party G × Made) → Prop
  | .ret _, _ => True
  | .draw p k, l => ∀ b ∈ p.support, Bound (k b) l
  | .ask x k, l => Binds l x ∧ ∀ r, Bound (k r) (hashed x r ++ l)
/-- Ciphertexts go to partners in P, at most r new ones for each pair. -/
def Paired (B : Caller (Svc.Ans (G := G))) (P : Finset (Party G × Party G)) (r : ℕ) : Prop := ∀ i j,
  Law.Calls (fun | .wish a (.send _ _ b) => a = i ∧ b = j | _ => false) (B ()) (if (i, j) ∈ P then r else 0)
structure Blind (B : Unit → Calls G Win) (M : ℕ) : Prop where
  cells : Law.Calls (fun
    | .inr (.inl (.cell (.key ..))) | .inr (.inl (.cell (.bindKey ..))) | .inr (.inl (.cell (.streams ..))) | .inr (.inl (.cell (.seeds ..)))
    | .inr (.inl (.cell (.bindSeed ..))) | .inr (.inl (.cell (.dither ..))) | .inr (.inl (.cell (.base (.bindSeed ..))))
    | .inr (.inl (.cell (.base (.dither ..)))) | .inr (.inl (.cell (.base (.streams ..)))) | .inr (.inl (.cell (.base (.bindKey ..)))) => true | _ => false) (B ()) 0
  rids : Few (fun | .inr (.inl (.list rid _)) => some rid | _ => none) (B ()) ∅ M
  sown : Few (fun | .inr (.inl (.bindSeed x _)) => some x | _ => none) (B ()) ∅ M

/-! ## The steps of the proof -/
/-- The ciphertexts of all starts, each with the machine, the draw, the task and the receiver. -/
def posts (w : Log (layered W)) : List ((Party G × Source × Deal G × Party G) × Ct) := w.events.flatMap fun
  | .step i _ (.inr (.start _ t s parts)) y _ => ((placed t (mates i t)).zip y.cts).map fun z => ((i, s, ⟨bare t, parts⟩, z.1), z.2)
  | _ => []
/-- A machine sent one ciphertext to one receiver on two draws or tasks. -/
def Repeated (w : Log (layered W)) : Prop := ∃ x ∈ posts w, ∃ y ∈ posts w, x.1 ≠ y.1 ∧ x.1.1 = y.1.1 ∧ x.1.2.2.2 = y.1.2.2.2 ∧ x.2 = y.2
def orRepeated (fin : α → Seats W → X Bool) : α → Seats W → X Bool := fun a s => (· || decide (Repeated s.log)) <$> fin a s
/-- The scheme's game is the machines over keys, purses and oracles, around the outer layer. -/
def Opens : Prop := ∀ (G : Setup) (W : Gear G), (∀ A, chance W forged A ≤ (keyed W).chance ((worldBy W (orRepeated judged)).run ((replayer W _).run A))) ∧
  ∀ A, chance W exposed A ≤ (keyed W).chance ((worldBy W (orRepeated sighted)).run ((replayer W _).run A))
/-- Fresh coins seldom give one ciphertext twice. -/
def Rare : Prop := ∀ (G : Setup) (α : Type) (W : Gear G) P r (fin : α → Seats W → X Bool) A M, G.Fit → Paced A M P r → (∀ y m, (W.K.enc y m).1.length = 1568) →
  (Adaptive.OnBytes.ring (kit W P r) false).chance ((upper W (orRepeated fin)).run A) ≤ (Adaptive.OnBytes.ring (kit W P r) false).chance ((upper W fin).run A) + #P * r ^ 2 * W.K.clash
/-- Spare keys and hedges, draws and secrets are hidden until a fall, and the KEM below draws the coins of ciphertexts between standing parties. -/
def ToRing : Prop := ∀ (G : Setup) (W : Gear G) P r (B : Caller (Svc.Ans (G := G))) (v : Gains) M, Mono v → v.Bounds Svc.marked B → Tame B M → Owns B → Drew (B ()) [] → Paired B P r →
  (∀ y m, (W.K.enc y m).1.length = 1568) → Near ((keyed W).chance B) ((Adaptive.OnBytes.ring (kit W P r) false).chance ((ringing W).run B))
    (3 * v.hideX 1 (inside G M) (secrets G M / 2 ^ 512)) (3 * v.hideE 1 (inside G M) (secrets G M / 2 ^ 512) + 3 * secrets G M ^ 2 / 2 ^ 513)
/-- The service is a fair caller of the KEM, with one read for a call of the adversary and two for each new name. -/
def RingIsFair : Prop := ∀ (G : Setup) (W : Gear G) (B : Caller (Svc.Ans (G := G))) M, Tame B M → Owns B → (∀ y m, (W.K.enc y m).1.length = 1568) →
  (∀ pk, Adaptive.OnBytes.Linking.RingFair [] ((ringing W).run B pk)) ∧
  ∀ n, Law.Calls Svc.marked (B ()) n → ∀ pk, Law.Calls Adaptive.OnBytes.Linking.Rg.reads ((ringing W).run B pk) (n + 4 * G.n * M)
/-- Pair keys of standing parties are hidden until a fall, a fall shows no key that was in use in the open, and a tag of a standing party passes only if it was made. -/
def ToTables : Prop := ∀ (G : Setup) (W : Gear G) P r (B : Caller (Svc.Ans (G := G))) (v : Gains) M, G.Fit → Mono v → v.Bounds Svc.marked B → Tame B M → Owns B → Drew (B ()) [] → Bound (B ()) [] →
  Paired B P r → (∀ y m, (W.K.enc y m).1.length = 1568) → Near ((Adaptive.OnBytes.ring (kit W P r) true).chance ((ringing W).run B)) ((tables W).chance B)
    (v.hideX 1 (inside G M) (secrets G M / 2 ^ 512))
    (v.hideE 1 (inside G M) (secrets G M / 2 ^ 512) + 2 * secrets G M ^ 2 / 2 ^ 513 + v.collide 1 (inside G M) (1 / 2 ^ 512) + M * G.n / 2 ^ 256)
def ToLogged : Prop := ∀ (G : Setup) (W : Gear G) (B : Caller (Svc.Ans (G := G))) (v : Gains) M, Mono v → v.Bounds Svc.marked B → Tame B M →
  (tables W).chance B ≤ (logged W).chance B + v.collide 1 (inside G M) (1 / 2 ^ 512)
def ToGuarded : Prop := ∀ (G : Setup) (α : Type) (W : Gear G) (fin : α → Seats W → X Bool) A, G.Fit →
  (logged W).chance ((worldBy W fin).run A) ≤ (guarded W).chance ((worldBy W fin).run A)
/-- Run keys of key runs and the seeds and keys of wide integers are hidden until a fall, and tables are named anew. -/
def ToFlowing : Prop := ∀ (G : Setup) (W : Gear G) (B : Caller (Svc.Ans (G := G))) (v : Gains) M, Mono v → v.Bounds Svc.marked B → Tame B M → Owns B →
  Near ((guarded W).chance B) ((flowing W).chance B) (3 * v.hideX 1 (inside G M) (secrets G M / 2 ^ 512))
    (3 * v.hideE 1 (inside G M) (secrets G M / 2 ^ 512) + 3 * secrets G M ^ 2 / 2 ^ 513)
/-- Run keys under two identifiers do not collide. -/
def ToCleaned : Prop := ∀ (G : Setup) (W : Gear G) (B : Caller (Svc.Ans (G := G))) (v : Gains) M, Mono v → v.Bounds Svc.marked B → Tame B M →
  (flowing W).chance B ≤ (cleaned W).chance B + v.collide 1 (inside G M) (1 / 2 ^ 512)
def ToShut : Prop := ∀ (G : Setup) (W : Gear G) (B : Caller (Svc.Ans (G := G))) (v : Gains) M, Mono v → v.Bounds Svc.marked B → Tame B M → Owns B →
  Near ((cleaned W).chance B) ((shut W).chance B) (v.freshX 1 (inside G M) M (1 / 2 ^ 384) + v.hideX 1 (inside G M) (1 / 2 ^ 384))
    (v.freshE 1 (inside G M) M (1 / 2 ^ 384) + v.hideE 1 (inside G M) (1 / 2 ^ 384))
def ToBooks : Prop := ∀ (G : Setup) (W : Gear G) M, Room G M →
  (∀ A, Sends Threshold.Move.isOracle A M →
    (shut W).chance ((worldBy W judged).run A) ≤ (lazily G (stock false false) false).chance ((booksBy W (forging G)).run A)) ∧
  ∀ A, Sends Threshold.Move.isOracle A M →
    (shut W).chance ((worldBy W sighted).run A) ≤ (lazily G (stock true false) false).chance ((booksBy W (naming G)).run A)
def ToNames : Prop := ∀ (G : Setup) (ver : Win → Stand G → X Bool) (B : Unit → Calls G Win) (v : Gains) M, Mono v → v.Bounds Call.marked B → Blind B M →
  Near ((lazily G ver false).chance B) ((lazily G ver true).chance B) (2 * v.hideX 1 0 (secrets G M / 2 ^ 512))
    (2 * v.hideE 1 0 (secrets G M / 2 ^ 512) + 2 * secrets G M ^ 2 / 2 ^ 513)
def ToGame : Prop := ∀ (G : Setup) (α : Type) (W : Gear G) (ver : Win → Stand G → X Bool) (pick : Pick G α) A, G.Fit →
  (lazily G ver true).chance ((booksBy W pick).run A) ≤ (gameFallsLate ver).chance ((direct W pick).run A)
/-- The steps. -/
structure AllSteps : Prop where
  (opens : Opens) (rare : Rare) (toRing : ToRing) (fair : RingIsFair) (toTables : ToTables) (toLogged : ToLogged) (toGuarded : ToGuarded) (toFlowing : ToFlowing)
  (toCleaned : ToCleaned)
  (toShut : ToShut) (toBooks : ToBooks) (toNames : ToNames) (toGame : ToGame)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves

import Refine.FrazilLarge.Statement.Party
/-! # The rules on items

The rules of sections 5 to 7 of specs/frazil-large.md on the order of steps and on the use of items, along all calls on the memory of a
holder from its start. They speak of the specification at one holder, and Lives carries them to the calls of the code. They leave loads free. One use
across holders rests on Overlaps and on pads, and no claim shows it. -/
noncomputable section
namespace Refine.FrazilLarge.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer)
open frazil_large.party (Party Approval)
open frazil_large.batch (Batch)
open Common (Bytes)
open Refine.Frazil (Ident)

/-- What an entry that passes has done. shown is a showing with the true key. -/
inductive Event
  | listed (coin : Ident) (S : List ℕ) (μ : Bytes) (attempts kits : List Ident)
  | numbered (coin : Ident)
  | sent (coin : Ident) (i : ℕ) (attempt : Ident)
  | shown (coin : Ident) (i : ℕ)
/-- The true showings among at most n entries. -/
def showings (p : Profile) : ℕ → Memory → Bytes → List Event
  | 0, _, _ => []
  | n + 1, m, b => if byteAt b 0 < 4 then [] else (m.entry p b).elim [] fun x =>
    ((m.list (b.drop 1)).filter fun y => byteAt b 0 = 7 ∧ y.2.keys[byteAt b 11]? = some ((b.drop 12).take 32)).toList.map
      (fun y => .shown y.2.label (byteAt b 11)) ++ showings p n x.2 (b.drop x.1)
/-- The events of a request that passes. -/
def answered (s : Signer) (m : Memory) (A : Option Approval) (kind : ℕ) (b : Bytes) : List Event :=
  let s := { s with loads := m.loads }
  match m.list b with
  | none => if kind ≠ 0 then [] else (A.bind fun A => (m.start s A b).toOption.bind (·.2.lists.getLast?)).toList.map fun o =>
      .listed o.label o.signers o.mu (o.positions.map attemptName) (o.positions.map kitName)
  | some (_, o) => if kind = 0 then [] else
    match (if kind = 1 then o.number s (b.drop 10) else if kind = 2 then o.release s (b.drop 10) else o.next s (b.drop 10)).run with
    | some (.ok y) => if kind = 1 then [.numbered o.label] else ((o.positions.zipIdx.take y.1.keys.length).drop o.keys.length).map fun x =>
        .sent o.label x.2 (attemptName x.1)
    | _ => []
def events (s : Signer) (m : Memory) (A : Option Approval) (b : Bytes) : List Event :=
  showings s.share.group.profile 1024 m b ++ match m.settle s.share.group.profile 1024 b with
    | (some (kind :: b), m) => if b.length < 10 then [] else answered s m A kind.val b
    | _ => []

/-- One call on the memory, as Statement.Party gives it, with the last digest of a batch that it brings and its events. -/
inductive Call (s : Signer) (m : Memory) : Option Bytes → List Event → Memory → Prop
  | salt b : Call s m none (showings s.share.group.profile 1024 m b) (m.settle s.share.group.profile 1024 b).2
  | pass made m' : Holding m made m' → Call s m (some (bytes made.digest.val)) [] m'
  | take i h b h' : m.store[i]? = some h → Took h b h' → Call s m none [] { m with store := m.store.set i h' }
  | sign A b x : m.sign s A b = some x → Call s m none (events s m A b) x.2
  | withdraw : Call s m none [] { m with lists := [] }.sweep
  | discard loads : Call s m none [] ⟨[], [], loads⟩
/-- The memory after all calls so far, the last digests of all batches and the events. Each batch brings a new digest, and each memory fits. -/
inductive Lived (s : Signer) : Memory → List Bytes → List Event → Prop
  | new loads : Lived s ⟨[], [], loads⟩ [] []
  | more {m seen log γ t m'} : Lived s m seen log → Call s m γ t m' → (∀ x ∈ γ, x ∉ seen) →
      FitMemory s.share.group.profile s.share.me.val m' → Lived s m' (seen ++ γ.toList) (log ++ t)

/-- **One use.** A coin and a kit serve one list. A list takes one Number, and then sends each body once, in the order of its positions. An
attempt is listed again only after a true showing at an earlier position of its earlier list, also if its body there has left under the chain. No
step follows a true showing. -/
def OneUse : Prop := ∀ s m seen log, Lived s m seen log →
  (log.filterMap fun | .listed n .. => some n | _ => none).Nodup ∧ (log.flatMap fun | .listed _ _ _ _ k => k | _ => []).Nodup ∧
  (log.filterMap fun | .sent n i _ => some (n, i) | _ => none).Nodup ∧ (log.filterMap fun | .numbered n => some n | _ => none).Nodup ∧
  ∀ before e after, log = before ++ e :: after → let Open (n : Ident) := ∀ j, Event.shown n j ∉ before
    match e with
    | .listed _ _ _ l _ => l.Nodup ∧ ∀ early n S μ l' k late, before = early ++ .listed n S μ l' k :: late →
        ∀ i, ∀ a ∈ l'[i]?, a ∈ l → ∃ j < i, .shown n j ∈ late
    | .numbered n => Open n ∧ ∃ S μ l k, .listed n S μ l k ∈ before
    | .sent n i a => Open n ∧ .numbered n ∈ before ∧ (∃ S μ l k, .listed n S μ l k ∈ before ∧ l[i]? = some a) ∧ (i = 0 ∨ ∃ a', .sent n (i - 1) a' ∈ before)
    | .shown n i => Open n ∧ ∃ a, .sent n i a ∈ before
/-- **Listed items stay spent.** No held batch offers a coin or a kit that was listed, and it offers a listed attempt only after a true showing at
an earlier position. -/
def Final : Prop := ∀ s m seen log, Lived s m seen log → ∀ h ∈ m.store, ∀ i : ℕ, let x : Ident := (bytes h.digest.val, i)
  ∀ n S μ l k, .listed n S μ l k ∈ log → (n = x → h.coins.val[i]?.join = none) ∧ (x ∈ k → h.kits.val[i]?.join = none) ∧
    ∀ j, l[j]? = some x → (∀ j' < j, .shown n j' ∉ log) → h.attempts.val[i]?.join = none
/-- The stock offers the item x among those that f reads. -/
def Offers {α : Type} (f : stock.Held → alloc.vec.Vec (Option α)) (m : Memory) (x : Ident) : Prop :=
  ∃ h ∈ m.store, bytes h.digest.val = x.1 ∧ (f h).val[x.2]?.join ≠ none
/-- An open list holds the attempt x after a position that is shown among t. -/
def Freed (m : Memory) (t : List Event) (x : Ident) : Prop := ∃ o ∈ m.lists, ∃ i j, i < j ∧ .shown o.label i ∈ t ∧ (o.positions.map attemptName)[j]? = some x
/-- **An empty place stays empty.** A call brings back no coin and no kit, and an attempt only with a true showing at an earlier position of its
open list. A message reads loads in the memory alone, and not in the copy of those
that the signer held at its start. -/
def Erased : Prop := (∀ s m seen log γ t m', Lived s m seen log → Call s m γ t m' → ∀ x : Ident, γ ≠ some x.1 →
    (Offers (·.coins) m' x → Offers (·.coins) m x) ∧ (Offers (·.kits) m' x → Offers (·.kits) m x) ∧
    (Offers (·.attempts) m' x → Offers (·.attempts) m x ∨ Freed m t x)) ∧
  ∀ (s : Signer) loads (m : Memory) A b, m.sign { s with loads } A b = m.sign s A b ∧ events { s with loads } m A b = events s m A b
/-- The list of an event. -/
def Event.coin : Event → Ident | .listed n .. | .numbered n | .sent n .. | .shown n _ => n
/-- **A closed list stays closed.** Spend and Drop close each list that names their bytes. Close, Show and a refused step close their list, and open
lists have distinct names. A list that has left the memory takes no step and does not open again. -/
def Closes : Prop := (∀ p (m : Memory) b all, ∀ o ∈ (m.spend p b all).lists, ¬ Names (b.take (if all then 8 else 10)) o) ∧
  (∀ p (m : Memory) b x i o, m.entry p b = some x → byteAt b 0 = 4 ∨ byteAt b 0 = 7 → m.list (b.drop 1) = some (i, o) → x.2.lists = m.lists.eraseIdx i) ∧
  (∀ s (m : Memory) A kind b e m' i o, m.answer s A kind b = some (.error e, m') → m.list b = some (i, o) → m' = m.close i) ∧
  ∀ s m seen log, Lived s m seen log → (m.lists.map (·.label)).Nodup ∧ ∀ n S μ l k, .listed n S μ l k ∈ log → (∀ o ∈ m.lists, o.label ≠ n) →
    ∀ γ t m', Call s m γ t m' → (∀ e ∈ t, e.coin ≠ n) ∧ ∀ o ∈ m'.lists, o.label ≠ n
/-- **Two sets of T signers share more than f holders,** on rows without few signers. -/
def Overlaps : Prop := ∀ p, Listed p → p.few = false → p.terms.n.val + p.terms.f.val < 2 * p.t.val
/-- **An approval serves one List of the call that takes it,** on its key, its signers and its message. That it serves one call rests on the move
of a value with no Clone, which the translation drops, and on the caller. -/
def Approves : Prop := ∀ s m A b, let g := s.share.group; Listed g.profile →
  let l := (events s m A b).filterMap fun | .listed _ S μ _ _ => some (setBytes g.profile S, μ) | _ => none
  l = [] ∨ ∃ a ∈ A, a.key = (g.kid, g.tr) ∧ l = [(bytes a.set.val, bytes a.mu.val)]
/-- **The tests before a body.** A Release that passes at a keeper has met its test, and with absent holders each signer has tested the key and its
points. Other signers test nothing here. Next passes only on a list that holds numbers, and List and Number write none. -/
def Tested : Prop := ∀ (s : Signer) (o : Opened) b y, let p := s.share.group.profile; let rest := b.drop p.chain.toNat; let n := o.positions.length
  ((o.release s b).run = some (.ok y) → o.picks ≠ [] ∧ o.told = [] ∧ if p.absent then o.Meets s (rest.take 32) (rest.drop 32)
    else o.rank ≤ p.terms.f.val → o.Agrees s (rest.take (8 * n)) (rest.drop (8 * n))) ∧ ((o.next s b).run = some (.ok y) → o.told ≠ []) ∧
  ((o.number s b).run = some (.ok y) → y.1.told = o.told) ∧ ∀ S μ n κ l, (starts s S μ n κ l).1.told = []

/-- **The calls of the code are steps of Lived,** from new on, where the calls of a batch return and no batch ends with a digest that has left the
memory or stays only as the load of an attempt. At a known digest the life takes no step, and Rounds gives the refusal, which ends the batch and
keeps the memory. -/
def Lives [X : frazil.Ext] : Prop := Real X →
  (∀ sh k P, FitShare sh → LargeEngine.Fit k → Party.new sh k = .ok (.Ok P) → Lived P.signer (memory P) [] []) ∧
  ∀ (s : Signer) P seen log, FitParty P → P.signer = { s with loads := P.signer.loads } → Lived s (memory P) seen log →
    let On (P' : Party) (γ : Option Bytes) (t : List Event) :=
      FitParty P' ∧ P'.signer = { s with loads := P'.signer.loads } ∧ Lived s (memory P') (seen ++ γ.toList) (log ++ t)
    (∀ A (b : Slice U8), ((memory P).sign s A (bytes b.val)).isSome → Party.sign P A b ⦃ _ P' => On P' none (events s (memory P) A (bytes b.val)) ⦄) ∧
    (∀ fresh (b : Slice U8), Party.impl.salt P fresh b ⦃ _ P' => On P' none (showings s.share.group.profile 1024 (memory P) (bytes b.val)) ⦄) ∧
    (∀ b, Party.take P b ⦃ _ P' => On P' none [] ⦄) ∧ Party.withdraw P ⦃ P' => On P' none [] ⦄ ∧ Party.discard P ⦃ P' => On P' none [] ⦄ ∧
    Party.abandon P ⦃ P' => On P' none [] ⦄ ∧
    (∀ fresh (b : Slice U8), P.used.val + 144 < 2 ^ 64 → (∀ q o seat salt ring, admitted P (bytes b.val) = .ok (q, o, seat, salt) →
        wiresOf P.signer o seat = .ok ring → ∃ x, Batch.start (P.signer.share, P.signer.keys, ring) salt q (o, seat) fresh = .ok x) →
      Party.join P fresh b ⦃ _ P' => On P' none [] ⦄) ∧
    ∀ (fresh : Array U8 48#usize) b, (P.work = none → Party.step P fresh b ⦃ _ P' => On P' none [] ⦄) ∧
      ∀ B ∈ P.work, ∀ x B', Batch.step B b (arr 32#usize (fixed _ fresh.val)) = .ok (x, B') →
        (x ≠ .Ok none → Party.step P fresh b ⦃ _ P' => On P' none [] ⦄) ∧ ∀ made, x = .Ok none → Batch.made B' = .ok (.Ok made) →
          if Knows (memory P) ((bytes made.digest.val).take 8) then Party.step P fresh b ⦃ _ P' => On P' none [] ⦄ else
          FitMade s.share.group.profile made → (committed P.signer made (bytes fresh.val)).isSome → bytes made.digest.val ∉ seen →
          Party.step P fresh b ⦃ _ P' => On P' (some (bytes made.digest.val)) [] ⦄

end Refine.FrazilLarge.Holder

import Refine.FrazilRobust.Statement.Party
import Refine.FrazilRobust.Statement.Coordinator
/-! # Rules that the steps keep, and states that meet the premises

Rules in bold print of section 6 of specs/frazil-robust.md, on the specification alone. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
variable [X : Ext]

/-- **The last letter gets the same end again** and changes nothing, and another letter under this number or a lower one gets Order. -/
def Repeats : Prop := ∀ aes (M N : Memory) n b x, M.last.1 < n → (answers aes n b).run M = .ok (x, N) →
  (answers aes n b).run N = .ok (x, N) ∧ ∀ k c, k ≤ n → (k = n → digest "frazil-robust/letter" c ≠ digest "frazil-robust/letter" b) →
    (answers aes k c).run N = .ok (.error .Order, N)

/-- **After a withdrawal or a timer for a list that the last letter began or that a step of it names, this letter gets Used,** also if a later part has
closed the list. A list that begins takes the number M.begun + 1. -/
def Withdrawn : Prop := ∀ aes (M N : Memory) n b x k, M.last.1 < n → (answers aes n b).run M = .ok (x, N) →
  (M.begun < N.begun ∧ M.begun + 1 ≤ k ∨ ∃ l ∈ openUp b, ∃ y ∈ l, y.1 = 9 ∧ 10 ≤ y.2.length ∧ ∃ i ∈ M.find y.2, ∃ o ∈ M.lists[i]?, o.born ≤ k) →
    ∀ K ∈ [N.withdraw k, N.forget k], (answers aes n b).run K = .ok (.error .Used, K)

/-- **A List that begins** takes an approval under this key for its μ, finds its coin and all items free, with signers among the preparers of each, and
marks them. A refused one leaves the approval. -/
def Begins : Prop := ∀ aes (M N : Memory) b x, FitMemory M → (listing aes b).run M = .ok (x, N) → match x with
  | .ok _ => N.word = none ∧ ∃ o, N.lists = M.lists ++ [o] ∧ (∃ A ∈ M.word, A.key = (M.holder.share.group.kid, M.holder.share.group.tr) ∧ o.mu = bytes A.mu.val) ∧
      M.shelf.FreeCoin o.coin ∧ ¬ N.shelf.FreeCoin o.coin ∧ (∀ y ∈ o.positions, M.shelf.attemptMark y.1 = some .Free ∧ M.shelf.kitMark y.2 = some .Free ∧
        N.shelf.attemptMark y.1 = some .Listed ∧ N.shelf.kitMark y.2 = some .Listed) ∧
      ∀ s ∈ o.tale.sources, o.tale.signers &&& crew s = o.tale.signers
  | .error _ => N.word = M.word

/-- **One letter begins one list at most,** and then its approval is gone. The caller lets it stand until the pass is shown, by calling withdraw no sooner. -/
def Approves : Prop := ∀ aes (M N : Memory) n b x, (answers aes n b).run M = .ok (x, N) →
  N.begun = M.begun ∧ N.word = M.word ∨ N.begun = M.begun + 1 ∧ M.word.isSome ∧ N.word = none

/-- **A part of the kinds 9 to 16 on a held list** changes no mark and adds no body and no term, and a Step is refused. -/
def StaysHeld : Prop := ∀ aes (M N : Memory) i o kind b x, FitMemory M → M.lists[i]? = some o → o.held → (onList aes i kind b).run M = .ok (x, N) →
  (N.shelf = M.shelf.sweep ∨ N.shelf = M.shelf) ∧ (kind = 9 → x = .error .Malformed) ∧
    ∀ o' ∈ N.lists[i]?, kind ≠ 12 → o'.bodies.map (·.terms) = o.bodies.map (·.terms) ∧ o'.sent = o.sent

/-- **(Z1) and (Z2) run only on a true showing** for a position whose body was sent. -/
def Shown' : Prop := ∀ aes (M N : Memory) i o kind b v, M.lists[i]? = some o → kind = 13 ∨ kind = 14 → (onList aes i kind b).run M = .ok (.ok v, N) →
  ∃ a ∈ o.bodies[byteIn b 0]?, a.accept = (b.drop 1).take 32

omit X in
/-- **A masked kit is never freed,** when a list closes in any way. -/
def MaskedStays : Prop := ∀ (M : Memory) i keep x, FitMemory M → x.1.length = 64 → M.shelf.kitMark x = some .Masked → (M.close i keep).shelf.kitMark x ≠ some .Free

/-! ## Along all parts -/
/-- What a part has done: a list begins, a kit is masked, a body is formed (it goes out unless a later part of its letter is refused), the accept key of a
position is shown, or a batch enters under the last digest of an earlier one. -/
inductive Event
  | listed (coin : Ident) (items : List (Ident × Ident))
  | masked (kit : Ident)
  | released (coin : Ident) (i : ℕ)
  | shown (coin : Ident) (i : ℕ)
  | clash
omit X in
def events (M N : Memory) (x : Part) : List Event :=
  if N.begun ≠ M.begun then N.lists.getLast?.toList.map fun o => .listed o.coin o.positions else
  (M.find x.2).toList.flatMap fun i => (M.lists[i]?.toList.zip N.lists[i]?.toList).flatMap fun (o, o') => let n := byteIn x.2 10
    if x.1 = 9 then ((o.positions.take o'.tale.masked).drop o.tale.masked).map (.masked ·.2) ++
      (List.range' o.bodies.length (o'.bodies.length - o.bodies.length)).map (.released o.coin)
    else if x.1 ∈ [10, 13, 14] ∧ ∃ a ∈ o.bodies[n]?, a.accept = (x.2.drop 11).take 32 then [.shown o.coin n] else []
omit X in
def wholes (m : Shelf) : List Bytes := m.map (bytes ·.digest.val)
omit X in
/-- The events of a part, after these last digests. -/
def told (M N : Memory) (x : Part) (seen : List Bytes) : List Event :=
  events M N x ++ if ∀ d ∈ wholes N.shelf, d ∈ seen → d ∈ wholes M.shelf then [] else [.clash]
/-- The memory after any parts under any approvals and any calls of timers, the last digests of all batches so far, and the events. -/
inductive Lived (aes : Cipher) : Memory → List Bytes → List Event → Prop
  | new h : FitHolder h → Lived aes ⟨h, none, none, [], [], 0, 0, 0, 0, (0, zeros 64, .error .Order, none), none⟩ [] []
  | part {M seen log} A a x y N : Lived aes M seen log → (takesPart aes a x).run { M with word := A } = .ok (y, N) →
      Lived aes N (wholes N.shelf ++ seen) (log ++ told M N x seen)
  | last {M seen log} l A : Lived aes M seen log → Lived aes { M with last := l, word := A } seen log
  | abandon {M seen log} : Lived aes M seen log → Lived aes M.abandon seen log
  | withdraw {M seen log} n : Lived aes M seen log → Lived aes (M.withdraw n) seen log
  | forget {M seen log} n : Lived aes M seen log → Lived aes (M.forget n) seen log
  | discard {M seen log} : Lived aes M seen log → Lived aes M.discard seen log
/-- The digests, the events and the memory after the parts of a letter, in order, up to the refusal that stops it. -/
inductive Trail (aes : Cipher) : List Part → List Bytes × Option Abort → Memory → List Bytes → List Bytes → List Event → Memory → Prop
  | nil {a M seen} : Trail aes [] a M seen seen [] M
  | stop {x l a M seen e N} : (takesPart aes a x).run M = .ok (.error e, N) → Trail aes (x :: l) a M seen (wholes N.shelf ++ seen) (told M N x seen) N
  | go {x l a M seen c N s more K} : (takesPart aes a x).run M = .ok (.ok c, N) → Trail aes l c N (wholes N.shelf ++ seen) s more K →
      Trail aes (x :: l) a M seen s (told M N x seen ++ more) K
/-- **One use,** while no last digest comes twice. A coin serves one list, a kit is masked once and a position sends one body. An item is listed again only after a
showing, on its earlier list, of a position before its own. A showing follows the body of its position. An attempt whose body went out may be listed again,
so that the secrecy of its accept key and chain, which is not claimed, keeps its nonce from a second challenge. Items count by the last digest of their batch,
and two batches on one source or a restart lie outside. -/
def OneUse : Prop := ∀ aes, Sound aes → ∀ M seen log, Lived aes M seen log → .clash ∉ log →
  (log.filterMap fun | .listed c _ => some c | _ => none).Nodup ∧ (log.filterMap fun | .masked k => some k | _ => none).Nodup ∧
  (log.filterMap fun | .released c i => some (c, i) | _ => none).Nodup ∧
  ∀ before e after, log = before ++ e :: after → match e with
    | .listed _ items => ∀ early c l late, before = early ++ .listed c l :: late → ∀ x ∈ items, ∀ y ∈ l.zipIdx,
        x.1 = y.1.1 ∨ x.2 = y.1.2 → ∃ i < y.2, .shown c i ∈ late
    | .masked k => ∃ c l, .listed c l ∈ before ∧ k ∈ l.map (·.2)
    | .released c i => ∃ l, .listed c l ∈ before ∧ ∃ x ∈ l[i]?, .masked x.2 ∈ before
    | .shown c i => .released c i ∈ before
    | .clash => True

/-! ## The coordinator -/
omit X in
/-- All lists of the job in work are on the message in work. -/
def Office.Tasked (O : Office) : Prop := ∀ c ∈ O.beside.toList.map (·.1) ++ (match O.work with
    | .list c | .lanes c _ | .places c _ | .dispute c _ | .signs c .. | .pair c .. | .trial _ _ _ (.lanes c _) | .trial _ _ _ (.dispute c) => [c]
    | _ => []), O.task = some c.mu
/-- **A signature that a round gives passes Verify** on the message in work. Names stay, and at most f holders are named. -/
def Verifies : Prop := ∀ g t B R (O : Office), FitOffice g t B O → O.Tasked →
  (∀ x, O.resume g = .ok x → x.1.Tasked) ∧ (∀ n short x, O.prepare g n short = .ok x → x.1.Tasked) ∧
  ∀ l x N, (rounds g t B R l).run O = .ok (x, N) → (¬ N.broken → N.Tasked) ∧ O.named &&& N.named = O.named ∧ card N.named ≤ g.profile.f.val ∧
    ∀ σ n u, x = .ok (.signed σ n u) → ∃ μ ∈ O.task, Fips204.verifyMu Fips204.ml65 Fips204.real Mldsa.used (bytes g.pk.val) μ σ = some true

omit X in
/-- Each row has a profile, and a holder and a coordinator on it that fit. -/
def Met : Prop := (∀ f, 1 ≤ f → f ≤ 8 → ∃ p, Robust p ∧ p.f.val = f) ∧
  (Words64 → ∀ p, Robust p → (∃ h, FitHolder h ∧ h.share.group.profile = p) ∧ ∃ g t B O, g.profile = p ∧ FitOffice g t B O ∧ Room O)

omit X in
/-- So do a party with an open list that has sent a body, a held list in a dispute and a batch in its audit, and a coordinator in a list. -/
def Staged : Prop := Words64 → ∀ p, Robust p →
  (∃ M, FitMemory M ∧ M.holder.share.group.profile = p ∧ (∃ o ∈ M.lists, ¬ o.held ∧ o.bodies ≠ []) ∧ (∃ o ∈ M.lists, o.quarrel.isSome) ∧
    ∃ A ∈ M.work, A.stage = .Passed ∧ A.audited.val ≠ []) ∧
  ∃ g t B O c, g.profile = p ∧ FitOffice g t B O ∧ Room O ∧ O.work = .list c ∧ 0 < c.opened

end Refine.FrazilRobust

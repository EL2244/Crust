import MoulinCores.Statement.Engine.First.Game
import MoulinCores.Statement.Engine.Deployed

/-! # Serac on the engine, first kind: two translators and the joined bound

`through` puts the engine's simulator around an adversary on messages. `translate` turns an adversary of the functionality into one of
`Wire/First`. For salts, starts, passes of signers and the calls of the engine it runs the code of `Engine/Translator`, on a copy with zero tag keys.
In `Wire/First` the signers hold points of the whole tags of `W` and `x`, and beside the engine points of their masks. The two differ by the values
that the functionality shows at the tags, and by the tag of the public term `16 Γ J = x - ξ'`. The translator takes these shifts off the messages
and adds them to the reply of Check. For a signer outside `C⁺` it does not know the tag of this term, and a shift of the pads toward this signer
absorbs it.

The cost and the limits are those at the head of `Engine/Translator`, with these changes: `T ≥ f + 1` signers, a panel of `2f + 1` or more preparers
that holds them, tag keys and each `σ_v` from the dealer, and ideal own keys, hand pads, blinds, screens and factors. No weights are hashed.
Tags leave in the round after the carries, before the check or beside its first level. In proofs/seed-engine.md they may ride on any round after their wires stand.
Other schedules are not covered, nor elements of tag keys whose bits change with the slots of an attempt. The adversary names the tag keys and
points of `C⁺` before `ρ` and `t` show. One written run signs, on the functionality, at zero tag keys and with tags before the check. `Witness/Engine/First` shows apart that Check accepts
true values under all keys, and that a batch with tags passes on messages. No witness has several slots with `T < 2f + 1`. The claims have content only if the panels and the maps for tag keys are cheap too. `Wire/First` lists what it
does not cover. -/
noncomputable section
namespace MoulinCores.Run.First
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire.First Frame
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts)
  (X : F.Rules C C') {α : Type}

/-! ## From messages to the functionality -/
/-- The adversary of the functionality. -/
def through (P : MailPlayer F C C' α) : RunPlayer F C C' α :=
  let ask := call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C'))))
  let sim (c : (F.setting C C').Bare) (s : (F.setting C C').Sim) := (simulator X.profile X.matching c s).via fun z => ask (.inr (.engine z))
  Prod.fst <$> P.serve (σ := (F.setting C C').Sim) (fun
    | .inl z, s => (·, s) <$> ask (.inl z)
    | .inr (.hash z), s => (·, s) <$> ask (.inr (.hash z))
    | .inr (.key d), s => (·, s) <$> ask (.inr (.key d))
    | .inr (.draw j), s => (·, s) <$> ask (.inr (.draw j))
    | .inr (.collect j n y), s => (·, s) <$> ask (.inr (.collect j n y))
    | .inr (.fail j n), s => (·, s) <$> ask (.inr (.fail j n))
    | .inr (.late x y), s => (·, s) <$> ask (.inr (.late x y))
    | .inr (.deposit j y m), s => (·, s) <$> ask (.inr (.deposit j y m))
    | .inr (.answer a j e), s => (·, s) <$> ask (.inr (.answer a j e))
    | .inr (.start j x), s => do
      match (← ask (.inr (.start j x)) : Option (F.Dg × ℕ)) with
      | none => pure (none, s)
      | some (rid, n) => (fun o => (some (rid, o.1), o.2)) <$> sim (.started j n x rid) s
    | .inr (.engine (.plain (.hash z))), s => (·, s) <$> ask (.inr (.engine (.hash z)))
    | .inr (.engine (.plain (.fix k))), s => sim (.fix k) s
    | .inr (.engine (.plain (.join j n y))), s => sim (.join j n y) s
    | .inr (.engine (.plain (.reply j n e))), s => sim (.reply j n e) s
    | .inr (.engine (.plain (.verdict j n y))), s => sim (.verdict j n y) s
    | .inr (.engine (.aside j n x y)), s => sim (.aside j n x y) s)
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩

/-! ## From the functionality to ideal batches -/
variable (F C C') in
/-- The copy of `Engine/Translator`, the public memory of the first kind, and the values that a signer got at its pass. -/
structure Copy where (base : F.Copy C C') (more : More F := {}) (shown : p.Party → ℕ → F.Values := 0)
variable (F C C') in
/-- Code that calls `H`, the game of `Wire/First` and an oracle of its own for the engine's hash. -/
abbrev Relay := Prog ((Bytes ⊕ Wire.First.Move F.rings) ⊕ (F.setting C C').Hash) (Two (Two (fun _ => Out) Wire.First.Move.Reply) (Hash.Ans _))
def relay (x : Bytes ⊕ Wire.First.Move F.rings) : First.Relay F C C' (Two (fun _ => Out) Wire.First.Move.Reply x) := call (R := Two (Two _ Wire.First.Move.Reply) (Hash.Ans _)) (.inl x)

namespace Copy
variable (s : Copy F C C')
/-- The record of batch `n` in the copy, with its name. -/
def record (n : ℕ) : Option (F.Dg × (F.setting C C').Record) := (s.base.name n).bind fun rid => (s.base.func.records rid).map (rid, ·)
/-- The tag of the term `16 Γ J` of attempt `a` under the key of `v`, if `v` lies in `C⁺`. -/
def moveTag (a : Name) (v : p.Party) : Tag F.rings := if v ∈ C'.1 then
  tagOf (s.more.key.tagKey v) 0 fun i => F.embQ (moved ((s.record a.1).elim 0 (·.2.named)) a.2 i) else 0
/-- The known part of the whole tag for `v` less its mask: the values that the functionality shows, and the tag of the term `16 Γ J`. It is fixed from
the first pass on, so it can be computed once. -/
def shift (a : Name) (v : p.Party) : Tag F.rings := s.moveTag a v + (s.record a.1).elim 0 fun y => let t := s.base.func.streams y.2.req.prog y.1
  replies (y.2.req.prog.truth (y.2.hand t) 0 (y.2.run t 0)) a.2 v
/-- The same, times the weights of `j` among the signers of the request `r`. -/
def weighed (r : MoulinCores.Request p) (a : Name) (j v : p.Party) : Tag F.rings :=
  (F.F.pts.weight (F.F.slot default) (p.signers r.crew) j, F.K.pts.weight (F.K.slot default) (p.signers r.crew) j) * s.shift a v
/-- All that `Wire/First` asks to be named for batch `n`, where `extra` holds blinds, screens and factors. -/
def naming (n : ℕ) (extra : ℕ → Named F.rings) (a : ℕ) : Named F.rings :=
  let y : (F.setting C C').Outs := ((s.record n).bind fun y => y.2.first.map (·.2)).getD 0
  { s.more.key with
    holds := s.base.orders[n]?.elim s.base.named fun o => holds o s.base.named y a
    tag v := if h : a < F.most then ((default, fun l => y .low (⟨a, h⟩, v) l + (s.shift (n, a) v).1),
      (default, fun l => y .high (⟨a, h⟩, v) l + (s.shift (n, a) v).2)) else s.more.key.tag v
    blind := (extra a).blind, screen := (extra a).screen, factor := (extra a).factor }
/-- A move of `Engine/Translator`. Its calls go to `Wire/First`, with the points `named` and the pool `n`. -/
def common (x : F.Turn (F.setting C C').Adv) (named : ℕ → Named F.rings := fun _ => {}) (n : ℕ := 0) :
    First.Relay F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × Copy F C C') :=
  (fun r => (r.1, { s with base := r.2 })) <$> (Frame.Copy.move N X x s.base).via fun
    | .inl (.inl z) => relay (.inl z)
    | .inl (.inr (.call c ..)) => (fun r => (r.1, none)) <$> relay (.inr (.call c named n 0))
    | .inl (.inr (.hash _)) => pure none
    | .inr z => call (R := Two (Two _ Wire.First.Move.Reply) (Hash.Ans _)) (.inr z)

/-- One move of the adversary of the functionality. -/
def move : (x : Turn F (F.setting C C').Adv) → Copy F C C' → First.Relay F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × Copy F C C')
  | .hash z, s => (·, s) <$> relay (.inr (.hash z))
  | .key d, s => if s.base.desk.book.keyed then pure (s.base.desk.book.key, s) else do
      let (k, s) ← s.common N X (.key d.named.holds d.short)
      let t := univ.toList.foldl (fun t (i : F.Las .low) => t.put .low i 0 (F.F.pts.fill (F.F.slot default) C'.1 0 (d.low i))) s.base.func.store
      let store := univ.toList.foldl (fun t (i : F.Las .high) => t.put .high i 0 (F.K.pts.fill (F.K.slot i.1) C'.1 0 (d.high i))) t
      pure (k, { s with
        base := if Option.isSome k then { s.base with func := { s.base.func with store } } else s.base, more := { s.more with key := d.named } })
  | .draw j, s => s.common N X (.draw j)
  | .fail j n, s => s.common N X (.fail j n)
  | .engine z, s => s.common N X (.engine z)
  | .start j x, s => if ∀ o, x = .inl o → Pooled s.base.toFront j o then
      (fun r => (r.1, if Option.isSome r.1 then { r.2 with more := s.more.start s.base.toFront j x } else r.2)) <$>
        s.common N X (.start j x) (n := x.elim (fun o => (poolOf s.base.toFront o).getD (s.base.number o)) 0)
    else pure (none, s)
  | .collect j m named, s => match s.more.helping s.base.toFront j m, s.base.func.stand j m, s.base.runs j m with
    | some n, .passed _, _ => pure (True, { s with more := { s.more with taken := insert (j, n) s.more.taken } })
    | none, .passed out, some n => (fun r => (r.1, if r.1 then
        { r.2 with more := s.more.name n named, shown := update s.shown j (update (s.shown j) n out.shown) } else r.2)) <$>
        s.common N X (.collect j m) (s.naming n named)
    | _, _, _ => pure (False, s)
  | .deposit j y named, s => if ∃ c, Deposits panel C s.base.toFront s.more j y c then
      (·, { s with more := { s.more.name y.batch named with deposited := insert (j, y) s.more.deposited } }) <$>
        relay (.inr (.deposit j y (s.naming y.batch named)))
    else pure (none, s)
  | .answer a j e, s => (fun m => (m, if Option.isSome m then { s with more := { s.more with answered := insert (a, j) s.more.answered } } else s)) <$>
      relay (.inr (.answer a j e))
  | .late x reply, s => let W := desk s.base.toFront s.more
    if Late x ∧ W.Admits N x then do
      let (r, Bk) ← (Book.step C N x W.book).via fun | .inl z => relay (.inl z) | .inr z => pure z.refuse
      let at' (a : Name) := Bk.requests[a.1]?.elim 0 fun req => s.weighed req a
      let test := testing Bk x r
      let (r', m, ok) : x.Reply × Option ((l : Label F.rings) × l.Msg) × Prop ← relay (.inr (.call x (fun _ => {}) 0
        (test.elim 0 fun (a, j, _) => reply + replies (s.shown j a.1) a.2 j - at' a j j + s.moveTag a j)))
      let (W', sends) := W.note (fun _ => {}) 0 Bk x r
      let m : Option ((l : Label F.rings) × l.Msg) := match sends, m with
        | some (j, _), some ⟨.stage a t v, m⟩ => some ⟨.stage a t v, m.1, m.2.1, fun i =>
          if t = p.last ∧ i ≠ j ∧ ∃ req, Bk.requests[a.1]? = some req ∧ i ∈ p.signers req.crew then m.2.2 i - at' a j i else m.2.2 i⟩
        | _, m => m
      pure ((r', m, ok), { s with
        base := { s.base with desk := { s.base.desk with book := Bk, tested := W'.tested } }
        more := { s.more with checked := test.elim s.more.checked fun (a, j, _) => if ok then insert (a, j) s.more.checked else s.more.checked } })
    else pure ((Wire.Call.refuse x, none, False), s)
end Copy
/-- The adversary of `Wire/First`. It runs the adversary of the functionality once. -/
def translate (P : RunPlayer F C C' α) : Wire.First.Player F.rings α := Prod.fst <$> aside (Setting.Hash.law _)
  (P.serve (σ := Copy F C C') (fun | .inl z, s => (·, s) <$> relay (.inl z) | .inr x, s => Copy.move panel N X x s)
    { base.func := ⟨fun _ => (default, 0), none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
        fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩ })

/-! ## Counts and claims -/
/-- At most `h` calls of `H`, `h'` of `Hash`, `h''` of the engine's hash and `m` other moves. -/
def MailCalls (P : MailPlayer F C C' α) (h h' h'' m : ℕ) : Prop :=
  P.Calls Sum.isLeft h ∧ P.Calls (fun | .inr (.hash _) => true | _ => false) h' ∧
  P.Calls (fun | .inr (.engine (.plain (.hash _))) => true | _ => false) h'' ∧
  P.Calls (fun | .inl _ | .inr (.hash _) | .inr (.engine (.plain (.hash _))) => false | _ => true) m
/-- The request of a start that a party takes. -/
def taken : (c : Bytes ⊕ Turn F (Mail F C C')) →
    Two (fun _ => Out) (Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call) c → Option (F.Order ⊕ Bytes)
  | .inr (.start _ x), some _ => some x
  | _, _ => none
/-- Parties take at most `b` distinct requests. -/
def Names (P : MailPlayer F C C' α) (b : ℕ) : Prop := Few taken b P ∅
/-- The premises `Joined`, which ask `T ≥ f + 1` alone, for a frame with tags and panels of preparers. -/
def Tagged (k : ℕ) : Prop := Run.Joined X k ∧ F.tagged ∧ ∀ c, panel c ⊆ F.preparers c
/-- `ε_run` for `h''` calls of the engine's hash, `m` other moves, `b` requests and residue fields of `k` elements or more. -/
def engineError (h'' m b k : ℕ) : ℝ := bound X.profile { hashes := h'', steps := m, salts := m, tests := m, names := b } k 1

/-- **From messages to the functionality,** for each sampler and each value shown at the start. -/
def ToRuns : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C')
  (N : Counts) (ν : Vec 5 Short → PMF Pair) (Y : Type) (show' : Vec 5 ℤ → PMF Y) (P : Y → MailPlayer F C C' (Bytes × Sig)) (k h h' h'' m b : ℕ),
  Tagged panel X k → (∀ w, MailCalls (P w) h h' h'' m ∧ Names (P w) b) →
  onMessages panel N ν X show' P ≤ onRuns panel N ν X show' (fun w => through X (P w)) + engineError X h'' m b k
/-- **A forger beside the functionality gives a forger on ideal batches,** with no added term: with exact noise, and with a sampler and the opened values. -/
def OverRuns : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C')
  (N : Counts) (k : ℕ) (ε : ℝ), Tagged panel X k → Ok F.rings panel ε →
  (∀ P, onRuns panel N (p.noise · 0) X (fun _ => pure ()) (fun _ => P) ≤ Pr (Wire.First.game panel C C'.1 N (translate panel N X P))) ∧
  ∀ ν P, onRuns panel N ν X opened P ≤ Pr (Wire.First.gameShown panel ν C C'.1 N fun w => translate panel N X (P w))
/-- The two translators together make at most four calls of `H` and `perMove` calls of the game for each move beside the hashes. -/
def JoinedCalls : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f)
  (X : F.Rules C C') (N : Counts) (α : Type) (P : MailPlayer F C C' α) (h h' h'' m : ℕ), MailCalls P h h' h'' m →
  (translate panel N X (through X P)).Calls (h + 4 * m) h' (F.perMove * m)
/-- **The joined bound for the first kind,** with exact noise, from messages of batches and of signing to key-only forgery. Against Theorem 3 of
proofs/serac-keys.md, it holds `ε_eng` with three of the six rings in `ε_call`, and of `ε_open` the tags, blinds, wraps and locks, at four terms for each of `perMove * m` calls. It
leaves out `ε_keys`, digests, `n_key`, `κ` and `exp Λ_n`. -/
def UnforgeableOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f)
  (X : F.Rules C C') (N : Counts) (P : MailPlayer F C C' (Bytes × Sig)) (k h h' h'' m b : ℕ) (ε α : ℝ), Tagged panel X k → Ok F.rings panel ε →
  N.tries ≤ 2 ^ 67 → 2 ≤ α → α ≤ 1024 → MailCalls P h h' h'' m → Names P b → let m' := F.perMove * m
  onMessages panel N (p.noise · 0) X (fun _ => pure ()) (fun _ => P) ≤ engineError X h'' m b k + (h' + 4 * m') * ε + bits 217 + 2 * N.tests * bits 167 +
    smoothFactor ^ (3 * N.tries) * Real.exp (N.tests * loss p.k α) *
      endTerm C N (Wire.First.translate panel C C'.1 N (translate panel N X (through X P))) (h + 4 * m + 4 * m') m' ^ (1 - 1 / α)
/-- **With the chains and the opened values of key generation.** The bound is the engine's error plus `joinedBound`. At the sizes and caps of
`NumbersOnEngine`, with `h' + 4m' ≤ 2^128`, the engine's error is at most `3 · 2^-124` beside `2^-124` under the factors. The floor of `2^-101` at `2^65` tests
stays. The forger calls the hash at most `h + 4m + 8m'` times. The key, the tag keys and each `σ_v` still come from the dealer. What the head of
`Engine/Joined` leaves out is left out here. -/
def JoinedOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f)
  (X : F.Rules C C') (N : Counts) (d : Chains) (P : Opened → MailPlayer F C C' (Bytes × Sig)) (h h' h'' m : ℕ) (a : ℝ), d.Serve p N →
  (∀ w, MailCalls (P w) h h' h'' m) → let m' := F.perMove * m
  let A := Wire.First.translate panel C C'.1 N (Wire.First.moving roundings (feigning fun w => translate panel N X (through X (P w))))
  let y := endTerm C N A (h + 4 * m + 4 * m') m'
  (∀ (k b : ℕ) (ε : ℝ), Tagged panel X k → Ok F.rings panel ε → (∀ w, Names (P w) b) →
    onMessages panel N d.draw X opened P ≤ engineError X h'' m b k + joinedBound p N a ((h' + 4 * m') * ε) y) ∧
  (∀ l, Tagged panel X (Common.q ^ 11) → (F.setting C C').Sized l → l = 256 ∨ l = 260 → 2 ^ 256 ≤ residues F.short.check.Λ →
    2 ^ 256 ≤ residues F.long.check.Λ → Ok F.rings panel (bits 252) → (∀ w, Names (P w) (2 ^ 62)) → Capped X h'' m → h' + 4 * m' ≤ 2 ^ 128 →
    onMessages panel N d.draw X opened P ≤ 3 * bits 124 + joinedBound p N a (bits 124) y) ∧
  ∀ k, Law.Calls (fun _ => true) (forger N C A k) (h + 4 * m + 8 * m')
/-- **The bound for one deployment,** whose rules name no corrupt set. It holds for each corrupt set of at most `f` holders, with `C⁺` from `widen`. -/
def DeployedBound : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (D : F.Deployment) (N : Counts) (d : Chains) (k : ℕ) (ε a : ℝ),
  D.Ok k → F.tagged → (∀ c, panel c ⊆ F.preparers c) → d.Serve p N → Ok F.rings panel ε →
  ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), #C ≤ p.f → C'.1 = widen p C →
  ∀ (P : Opened → MailPlayer F C C' (Bytes × Sig)) (h h' h'' m b : ℕ), (∀ w, MailCalls (P w) h h' h'' m) → (∀ w, Names (P w) b) →
    let m' := F.perMove * m; let X := D.rules C C'
    onMessages panel N d.draw X opened P ≤ F.error k h'' m b + joinedBound p N a ((h' + 4 * m') * ε) (endTerm C N (Wire.First.translate panel C C'.1 N
      (Wire.First.moving roundings (feigning fun w => translate panel N X (through X (P w))))) (h + 4 * m + 4 * m') m')

end MoulinCores.Run.First

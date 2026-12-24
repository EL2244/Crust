import Refine.RimeOpen.Statement.Bound
import Refine.RimeOpen.Statement.Numbers
import Refine.Rime.Statement.Host
/-! # The forgery game of the open form, played with the public calls of the signer

The host of this game serves Recover, Offer, Commit, Reveal, Sign and the request for two signers by the public calls of OpenSigner. The
adversary names the request of each Offer, and gets each reply with its head. The host passes on no Reveal request and no request for
two signers that leaves no room (its length is within 2^22 of the largest word, which no slice of Rust reaches), and such a request uses
no state up. All else is as in Statement/Game, with the limits of that file and of Statement/Bound. So the acknowledgement is still made
by the private call identity_sign, on any name that the adversary picks, and acknowledge, group and party of OpenSigner do not run. The claims
say that heads add no term: they are hashes of public values, so a player of the game without heads forms them by calls of
SHAKE256, three at most for a message, which the bounds count. No honest coordinator plays, so OpenCoordinator has no part. -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
open Classical Function MeasureTheory Aeneas Aeneas.Std Rust rime Rime.Encoding Rime.Open Rime.Bound Rime.Keygen
open Common hiding fixed
open rime.open_link (OpenSigner)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α : Type}

/-! ## The game -/
/-- A call of Game with the request of Offer beside it, which no other call reads. -/
abbrev Sent (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) := (face φ κ).O ⊕ Call φ κ × Slice U8
abbrev Heard (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) : Sent φ κ → Type := Two (face φ κ).Rep fun _ => Option Bytes
abbrev Framed (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) (α : Type) := Outer.Keys ℓ (φ.world κ) → Prog (Sent φ κ) (Heard φ κ) α
/-- One call on the fresh bytes r and f. The state keeps the signer that an OpenSigner holds. -/
def serveFramed [X : rime.Ext] (O : Oracles φ κ) (r : Key) (f : Seed) : Call φ κ × Slice U8 → State φ κ → Result (Option Bytes × State φ κ)
  | (.recover i b, _), s => s.description.elim (.ok (none, s)) fun p => if i ∈ κ.C then .ok (none, s) else
      let data := decode (IsRecord p (bytes b.val))
      if ∃ z ∈ data.bind fun y => run O () (recover p (s.seed i) i y), ¬ φ.made z.2.ks then .ok (none, { s with void := true }) else do
      let d ← slice (paramsBytes (wire φ κ) p)
      let y ← OpenSigner.recover (arr _ (s.seed i)) d b
      match y with
      | .Ok x =>
        (data.bind fun y => run O () (check p y)).elim (.fail .panic) fun g =>
          .ok (some [], { s with processes := s.processes ++ [(x.x, i, g)] })
      | .Err _ => .ok (none, s)
  | (.offer m, q), s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) => do
      let y ← OpenSigner.offer ⟨x⟩ q (arr _ f)
      let k := s.kept m
      match y with
      | .Ok (o, out) => .ok (bytes out.val, s.note m { k with offered := update k.offered (fixed 64 (out.val.drop 64)) o } g.gid i [.offer])
      | .Err _ => .ok (none, s)
  | (.commit m b, _), s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.offered (handle b)).elim (.ok (none, s)) fun o => do
      let k' := { k with offered := update k.offered (handle b) none }
      let y ← OpenSigner.commit ⟨x⟩ o b (arr _ f)
      match y, decode (ReadsCommit (φ := φ) (κ := κ) (handle b) i (bytes b.val)) with
      | .Ok (c, o', out), some w => .ok (bytes out.val, s.note m { k' with
          offered := update k'.offered (fixed 64 (out.val.drop (out.length - 64))) o'
          committed := update k.committed (handle b) (some (c, w.2)) } g.gid i [.offer, .commit])
      | .Ok _, none => .fail .panic
      | .Err _, w => .ok (none, s.note m k' g.gid i (w.elim [] fun _ => [.commit]))
  | (.reveal m b u c e, _), s => if ¬ Room b.length then .ok (none, s) else (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.committed (handle b)).elim (.ok (none, s)) fun (w, S) => do
      let k' := { k with committed := update k.committed (handle b) none }
      let y ← OpenSigner.read_reveal ⟨x⟩ w b
      match y, decode (ReadsAsk (handle b) S (bytes b.val)) with
      | .Ok q, some a => do
        let y ← OpenSigner.reveal ⟨x⟩ q (arr _ g.gid) u c e
        match y with
        | .Ok (next, out) => if u.val ≠ setNo S.1 then .fail .panic else .ok (bytes out.val, s.note m { k' with revealed := update k.revealed (handle b) (some (next, S, named O g S a)) }
            g.gid i [.bind S (named O g S a).ct (format (bytes c.val) (bytes e.val))])
        | .Err _ => .ok (none, s.note m k' g.gid i [])
      | .Ok _, none => .fail .panic
      | .Err _, _ => .ok (none, s.note m k' g.gid i [])
  | (.sign m b, _), s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.revealed (handle b)).elim (.ok (none, s)) fun (z, S, c) => do
      let k' := { k with revealed := update k.revealed (handle b) none }
      let y ← OpenSigner.sign ⟨x⟩ z b
      match y, decode (ReadsSign (handle b) S i (bytes b.val)) with
      | .Ok out, some w => .ok (bytes out.val, s.note m k' g.gid i (given O g i S c w))
      | .Ok _, none => .fail .panic
      | .Err _, w => .ok (none, s.note m k' g.gid i (w.elim [] (given O g i S c)))
  -- As in Game, the log reads the Reveal inside the call from a call of Reveal alone, whose value nobody is shown.
  | (.pair m b u c e, _), s => if ¬ Room b.length then .ok (none, s) else (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.committed (handle b)).elim (.ok (none, s)) fun (w, S) => do
      let k' := { k with committed := update k.committed (handle b) none }
      let y ← OpenSigner.read_pair ⟨x⟩ w b
      match y, decode (ReadsAsk (handle b) S ((bytes b.val).take (b.length - 4675))) with
      | .Ok q, some a => do
        let inner ← open.Signer.open_reveal x q.r.q (arr _ g.gid) u c e
        let y ← OpenSigner.reveal_and_sign ⟨x⟩ q (arr _ g.gid) u c e
        if (y matches .Ok _) ∧ u.val ≠ setNo S.1 then .fail .panic else
        .ok (match y with | .Ok out => some (bytes out.val) | .Err _ => none, match inner with
          | .Ok (_, own) => s.note m { k' with revealed := update k.revealed (handle b) none } g.gid i
              (given O g i S (named O g S a) (paired i (fixed 48 own.val) q.other.val) ++
                [.bind S (named O g S a).ct (format (bytes c.val) (bytes e.val))])
          | .Err _ => s.note m k' g.gid i [])
      | .Ok _, none => .fail .panic
      | .Err _, _ => .ok (none, s.note m k' g.gid i [])
  | (y, _), s => serve O r f y s
section
variable (code : Tables φ κ → rime.Ext) (k : Model.Counts) (least : Prop) (win : Win)
def hostFramed (g : Tables φ κ) : (y : Sent φ κ) → State φ κ → PMF (Heard φ κ y × State φ κ)
  | .inl o, s => (·, s) <$> Common.fixed g ((face φ κ).shown o)
  | .inr y, s => if s.void then .pure (none, s) else (fun τ : Key × Seed => (returned (serveFramed (X := code g) g.oracles τ.1 τ.2 y s)).getD
      (none, { s with crashed := true })) <$> unif _
variable (A : Framed φ κ (Forgery (G φ κ)))
/-- The chance of a win on the tables g, as wins gives it in the game without heads, and its mean from above. -/
def winsFramed (g : Tables φ κ) : ENNReal := ((unif (Fin ℓ.n → Key)).bind fun seed =>
  (returned (identities (κ := κ) (X := code g) seed)).elim (.pure true) fun vk => if ∃ j ∉ κ.C, vk j = none then .pure false else
    (lawWith (hostFramed code g) (A vk) ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩, [], false, false⟩).map
      fun z => z.2.crashed || !z.2.void && value (oracle g.oracles) () (Outer.final k least win z.1 z.2.judged)) true
def chanceFramed : ℝ := (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : winsFramed code k least win A ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure).toReal
end

/-! ## The player of the game without heads -/
/-- What the player notes: the description, and the party and the key's name of each process. -/
structure Noted (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) where (description : Option (Description (G φ κ))) (processes : List (Fin ℓ.n × Dig))
abbrev Bare (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) := Prog ((face φ κ).O ⊕ Call φ κ) (Replies φ κ)
def send (y : Call φ κ) : Bare φ κ (Option Bytes) := call (R := Replies φ κ) (.inr y)
/-- One call of SHAKE256, of which the player reads 64 bytes. -/
def hashed (y : Bytes) : Bare φ κ Dig := (fun o => (Whole.stream o).cut 0 64) <$> call (R := Replies φ κ) (.inl (.inr y))
/-- The name of the key on the description p and the recovery data y. -/
def keyName (p : Description (G φ κ)) (y : RecoveryData (G φ κ)) : Bare φ κ Dig :=
  hashed (input (wire φ κ) (.description p)) >>= fun pid => hashed (input (wire φ κ) (.publicValues y.publicValues)) >>= fun pub =>
    hashed (input (wire φ κ) (.group pid y.view pub))
/-- The call y to process m, whose reply gets the head of the step and the request q. -/
def headed (t : Noted φ κ) (m : ℕ) (step : host.Step) (q : Slice U8) (y : Call φ κ) : Bare φ κ (Option Bytes × Noted φ κ) :=
  send y >>= fun out => match out, t.processes[m]? with
    | some v, some (i, gid) => (fun h => (some (h.bytes ++ v), t)) <$> hashed (Host.named gid (i.val + 1) step (bytes q.val))
    | _, _ => pure (none, t)
/-- The player passes each call of a hash on, and each message as one message at most. -/
def unframe (vk : Outer.Keys ℓ (φ.world κ)) : (y : Sent φ κ) → Noted φ κ → Bare φ κ (Heard φ κ y × Noted φ κ)
  | .inl o, t => (·, t) <$> call (R := Replies φ κ) (.inl o)
  | .inr (.name p, _), t => (·, if t.description = none ∧ Names p ∧ ∀ j ∉ κ.C, vk j = some (p.keys j)
      then { t with description := p } else t) <$> send (.name p)
  | .inr (.recover i b, _), t => send (.recover i b) >>= fun out =>
      match out, t.description.bind fun p => (p, ·) <$> decode (IsRecord p (bytes b.val)) with
      | some v, some (p, y) => (fun gid => (some v, { t with processes := t.processes ++ [(i, gid)] })) <$> keyName p y
      | _, _ => pure (none, t)
  | .inr (.offer m, q), t => if q.length ≠ 32 then pure (none, t) else headed t m .Offer q (.offer m)
  | .inr (.commit m b, _), t => headed t m .Commit b (.commit m b)
  | .inr (.reveal m b u c e, _), t => if ¬ Room b.length then pure (none, t) else headed t m .Reveal b (.reveal m b u c e)
  | .inr (.sign m b, _), t => headed t m .Sign b (.sign m b)
  | .inr (.pair m b u c e, _), t => if ¬ Room b.length then pure (none, t) else headed t m .Pair b (.pair m b u c e)
  | .inr (y, _), t => (·, t) <$> send y
def Framed.bare (A : Framed φ κ α) : Player φ κ α := fun vk => Prod.fst <$> (A vk).serve (unframe vk) ⟨none, []⟩
/-- A quantum adversary of the game with heads, and the one with its registers and first vector whose tree runs under the player. -/
abbrev FramedFoe (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) :=
  Quantum.Attacker (Outer.Keys ℓ (φ.world κ)) (Sent φ κ) (Heard φ κ) (Forgery (G φ κ))
def FramedFoe.bare (F : FramedFoe φ κ) : Foe φ κ :=
  ⟨F.S, F.start, fun vk => Model.Hosted.tree (unframe vk) (fun a _ => .ret a) (F.tree vk) ⟨none, []⟩⟩

/-! ## The claims -/
/-- **Heads add no term.** The chances agree on each table and in the mean. The player sends no more messages and adds at most
three calls of a hash a message, in counts, in gains and in the tree of a quantum adversary, which stays in the usual model. The host
answers a call of a hash as that of Game does. -/
def Unframed : Prop := ∀ (φ : Fns), ∀ ℓ ∈ lines, ∀ (κ : Caps (rowOf ℓ).n),
  (∀ code : Tables φ κ → rime.Ext, (∀ g, Computes (X := code g) φ g.oracles) → ∀ k least win (A : Framed φ κ (Forgery (G φ κ))),
    winsFramed code k least win A = wins code k least win A.bare ∧ chanceFramed code k least win A = chance code k least win A.bare) ∧
  (∀ (α : Type) (A : Framed φ κ α) N, Sends Sum.isLeft A N → Sends Sum.isLeft A.bare N ∧
    (∀ q, (∀ vk, Law.Calls Sum.isLeft (A vk) q) → ∀ vk, Law.Calls Sum.isLeft (A.bare vk) (q + 3 * N)) ∧
    ∀ v : Gains, v.Bounds Sum.isLeft A → (v.under id (3 * N)).Bounds Sum.isLeft A.bare) ∧
  (∀ vk, Law.Pointwise Sum.isLeft Sum.isLeft 1 (unframe (φ := φ) (κ := κ) vk)) ∧
  (∀ (code : Tables φ κ → rime.Ext) g o s, hostFramed code g (.inl o) s = host code g (.inl o) s) ∧
  ∀ (F : FramedFoe φ κ) q d h N, F.bare.shadow = Framed.bare F.shadow ∧ (F.Meets (!·.isLeft) (fun _ => True) q d N →
    (F.Caps Sum.isLeft 1 q d h → F.bare.Caps Sum.isLeft 1 q d (h + 3 * N)) ∧ ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) →
      F.Usual Sum.isLeft enc q d h → F.bare.Usual Sum.isLeft enc' q d (h + 3 * N))
/-- **The bound of Bounded holds with heads**, under its premises and limits, at gains v' that count three more calls a message.
The tree of a quantum adversary sends at most N messages on each branch. -/
def BoundedFramed : Prop := ∀ (φ : Fns), ∀ ℓ ∈ lines, ∀ (κ : Caps (rowOf ℓ).n) (code : Tables φ κ → rime.Ext),
  (∀ g, Computes (X := code g) φ g.oracles) → ∀ (U : PieceSet (G φ κ)) i (y : Choice), Fit U i → y.Ok → ∀ k, Outer.Covers (φ.world κ) k →
  ∀ win N (A : Framed φ κ (Forgery (G φ κ))) (v' : Gains), Sends Sum.isLeft A N →
    ((∃ v, v' = v.under id (3 * N) ∧ Pos v ∧ v.Bounds Sum.isLeft A) ∨ (∃ q, v' = .counted (q + 3 * N) ∧ ∀ vk, Law.Calls Sum.isLeft (A vk) q) ∨
      ∃ (F : FramedFoe φ κ) (q d h : ℕ), v' = .quantum q d (h + 3 * N) ∧ A = F.shadow ∧ F.Caps Sum.isLeft 1 q d h ∧
        F.Meets (!·.isLeft) (fun _ => True) q d N) →
    chanceFramed code k False win A ≤ Outer.atParty (w := wire φ κ) U i y win (toModel A.bare) v' (2 * N) ∧
      chanceFramed code k True win A ≤ Outer.atFewest (w := wire φ κ) U i y win (toModel A.bare) v' (2 * N)
/-- **The bound of Numbers holds with heads**, at three more calls a message. -/
def NumbersFramed : Prop := ∀ (φ : Fns), ∀ ℓ ∈ lines, ∀ (κ : Caps (rowOf ℓ).n) (code : Tables φ κ → rime.Ext),
  (∀ g, Computes (X := code g) φ g.oracles) → ∀ U i k, Outer.Premises (W := φ.world κ) U i (wire φ κ) k → Outer.Capped (φ.world κ) →
  ∀ win (A : Framed φ κ (Forgery (G φ κ))) qH N, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A N →
    chanceFramed code k True win A ≤ Outer.fewestTerms (w := wire φ κ) win U i (toModel A.bare) (Outer.unit ℓ (qH + 3 * N) (2 * N)) ∧
    chanceFramed code k False win A ≤
      Outer.partyTerms win U i (Outer.direct (w := wire φ κ) (toModel A.bare)) (Outer.unit ℓ (qH + 3 * N) (2 * N))
end Rime.Tie.OpenTie.Code

import Nunatak.Witness.Protocol
import Nunatak.Proof.Protocol.Reduces
import Nunatak.Proof.Completes
import Common.Tools.RingRot
/-! # Broken signers fail the claim

`Protocol.Reduces` is stated here for any host in place of the honest parties. It holds for the parties, and it is false for
three hosts that each leave out one rule: a first signer that forgets its marks on a nonce before step 1, a second signer that
does not test the tag of step 3, and a second signer that does not test the tag on `η_A`. Against the first, a written forger
reads `8 s₁` off two answers on one nonce. The simulator is left as it is, the matrix is zero, and each forger has no bound on its work and
forges only if the host answered. So a control shows that the claim fails for this simulator, and not that the key is lost. -/
noncomputable section
namespace Nunatak.Protocol.Witness
open Classical Function Common
open Finset hiding image
set_option maxRecDepth 8000

/-! ## Results on every path that can occur -/
section Sure
variable {Q α β σ : Type} {R : Q → Type}
/-- Each result of the program, on any answers and on draws inside their supports, meets `P`. -/
def Sure (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Sure P (k b)
  | .ask _ k => ∀ v, Sure P (k v)
theorem Sure.bind {P : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (h : Sure (fun a => Sure P (k a)) p) :
    Sure P (p >>= k) := by
  induction p with
  | ret a => exact h
  | draw l j ih => exact fun b hb => ih b (h b hb)
  | ask x j ih => exact fun v => ih v (h v)
theorem Sure.mono {P P' : α → Prop} {p : Prog Q R α} (h : Sure P p) (i : ∀ a, P a → P' a) : Sure P' p := by
  induction p with
  | ret a => exact i a h
  | draw l j ih => exact fun b hb => ih b (h b hb)
  | ask x j ih => exact fun v => ih v (h v)
theorem Sure.all {P : α → Prop} (p : Prog Q R α) (i : ∀ a, P a) : Sure P p := by
  induction p with
  | ret a => exact i a
  | draw l j ih => exact fun b _ => ih b
  | ask x j ih => exact fun v => ih v
theorem Sure.serve {Q' : Type} {R' : Q' → Type} {P : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {p : Prog Q R α}
    (hp : Sure P p) (s : σ) : Sure (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l j ih => exact fun b hb => ih b (hp b hb) s
  | ask x j ih => exact Sure.bind (Sure.all _ fun r => ih r.1 (hp _) _)
theorem Sure.support {P : α → Prop} (h : (x : Q) → σ → PMF (R x × σ)) {p : Prog Q R α} (hp : Sure P p) (s : σ) :
    ∀ r ∈ (lawWith h p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [(PMF.mem_support_pure_iff _ _).1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, hl, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b hl) s r hb
  | ask x k ih => intro r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (hp _) _ r hb
theorem Sure.law {P : α → Prop} (E : Env Q R) {p : Prog Q R α} (hp : Sure P p) : ∀ a ∈ (E.law p).support, P a := by
  intro a ha
  obtain ⟨s, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  exact hp.support _ s r hr
theorem Sure.zero (E : Env Q R) {p : Prog Q R Prop} (hp : Sure Not p) : E.Pr p = 0 := by
  have : E.law p True = 0 := by
    by_contra n
    exact hp.law E True n trivial
  rw [Env.Pr, this, ENNReal.toReal_zero]
theorem Sure.one (E : Env Q R) {p : Prog Q R Prop} (hp : Sure id p) : E.Pr p = 1 := by
  have : E.law p True = 1 := (PMF.apply_eq_one_iff _ _).2 (by
    obtain ⟨a, ha⟩ := (E.law p).support_nonempty
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun b hb => eq_true (hp.law E b hb)⟩
    rwa [← eq_true (hp.law E a ha)])
  rw [Env.Pr, this, ENNReal.toReal_one]
end Sure

/-! ## The game and the claim over any host -/
/-- What answers the forger in place of the honest parties. -/
abbrev Host := ∀ [EarlyRule] (M : EtaMac) (W : World), Corruption → Rho × Mat → Pair → (Party → ModPair) →
  (x : W.Q ⊕ Ask M) → State M → W.Prog (Two W.R Ask.Reply x × State M)
/-- `Protocol.game` over a host. -/
def gameOn (h : Host) [EarlyRule] (W : World) (M : EtaMac) (strong : Bool) (c : Corruption) (B : Forger W M) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let (named, x) ← B.first (a, image a.2 s)
  let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
  let ((m, σ), st) ← (B.rest x).serve (h M W c a s piece) ⟨[], [], [], []⟩
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧
    if strong then (m, some σ) ∉ st.log else m ∉ st.log.map Prod.fst)
/-- `Protocol.Reduces` over a host. -/
def ReducesOn (h : Host) : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (strong : Bool)
    (c : Corruption) (N : ℕ) (B : Forger (.plain H expandA) M), B.Requests N →
  let W : World := .plain H expandA
  W.Pr (gameOn h W M strong c B) ≤ W.Pr (Nunatak.game W strong (toOnline W c B)) + N * M.forgery
/-- The honest parties. -/
def honest : Host := fun _ W c a s piece => parties W c a s piece
/-- `E₁` forgets its marks on all nonces before each step 1, as a restored copy or a second process does. -/
def forgetful : Host := fun _ W c a s piece x st => match x with
  | .inr (.step1 j m) => parties W c a s piece (.inr (.step1 j m))
      { st with nonces := st.nonces.map fun n => { n with live := update n.live 0 none, spent := update n.spent 0 false } }
  | x => parties W c a s piece x st
/-- `E₂` does not test the tag of a corrupt `E₁` at step 4: the tag that it expects stands in for the one received. -/
def untagged : Host := fun _ W c a s piece x st => match x with
  | .inr (.step4 j m) => parties W c a s piece (.inr (.step4 j (m.1,
      ((st.attempts[j]?.bind fun t => (t.challenge 1).map fun ch => expectedTag t ch.2.2 0 m.1).getD 0)))) st
  | x => parties W c a s piece x st
/-- `E₂` does not test the tag of a corrupt `E₁` on `η_A` at step 2. -/
def untaggedEta : Host := fun M W c a s piece x st => match x with
  | .inr (.step2 j msg m) => parties W c a s piece (.inr (.step2 j msg (m.1,
      ((st.attempts[j]?.map fun t => M.tag (t.key 0).2.2 m.1).getD 0)))) st
  | x => parties W c a s piece x st

/-- **The twin**: over the honest parties the claim is `Protocol.Reduces`, which holds. -/
theorem reduces_honest : ReducesOn honest := reduces

/-- A signature that sets every hint. -/
def junk : Sig := ⟨[], 0, fun _ => true⟩
theorem junk_refused (H : Bytes → Out) (E : Rho → Mat) (k : PK) (m : Bytes) :
    Sure Not (accepts (World.plain H E).hash 55 k m junk) := by
  change ¬ (_ ∧ weight (fun _ => true) ≤ 55)
  simp [weight]
theorem forgery_taken (H : Bytes → Out) (E : Rho → Mat) (a : Rho × Mat) {s : Pair} (hs : s ∈ Stock.key.support) :
    accepts (World.plain H E).hash 55 (PK.of a (image a.2 s)) [] (Nunatak.Witness.forgery H (a, image a.2 s)) = pure True :=
  epsilon_spec (p := fun σ => accepts (LowerBounds.Exact.fixedHash H) 55 (PK.of a (image a.2 s)) [] σ = pure True)
    (Nunatak.Witness.valid_exists H a (Stock.key_short hs) [])
/-- A forger of the online game that always ends on `junk` never wins. -/
theorem online_zero (H : Bytes → Out) (E : Rho → Mat) (B : Nunatak.Forger (.plain H E))
    (h : ∀ pk, Sure (fun o => o.2 = junk) (B pk)) : (World.plain H E).Pr (Nunatak.game _ false B) = 0 := by
  refine Sure.zero _ (Sure.bind (Sure.all _ fun a => Sure.bind (Sure.all _ fun s => Sure.bind ?_)))
  refine ((h _).serve _ _).mono fun ⟨⟨m, σ⟩, st⟩ e => ?_
  obtain rfl : σ = junk := e
  exact Sure.bind ((junk_refused H E _ m).mono fun v hv hw => hv hw.1)
/-- The claim fails for a host on which a forger with two requests wins for sure, while it ends on `junk` under the simulator. -/
theorem fails {h : Host} (R : EarlyRule) (H : Bytes → Out) (c : Corruption) (B : ∀ M, Forger (.plain H 0) M)
    (n : ∀ M, (B M).Requests 2) (win : ∀ M, Sure id (gameOn h _ M false c (B M)))
    (lose : ∀ M pk, Sure (fun o => o.2 = junk) (toOnline _ c (B M) pk)) : ¬ ReducesOn h := fun r => by
  obtain ⟨M, -, -, hM⟩ := designMac
  have := @r R H 0 M false c 2 (B M) (n M)
  dsimp only at this
  rw [online_zero H 0 _ (lose M), World.Pr, Sure.one _ (win M)] at this
  have : (1 : ℝ) / 2 ^ 206 ≤ 1 / 4 := by norm_num
  push_cast at *
  linarith

/-- The programs of the forgers. -/
abbrev Run (H : Bytes → Out) (M : EtaMac) :=
  Prog ((World.plain H 0).Q ⊕ Ask M) (Two (World.plain H 0).R Ask.Reply)
/-- One ask. -/
def say {H : Bytes → Out} {M : EtaMac} (x : Ask M) : Run H M x.Reply :=
  call (R := Two (World.plain H 0).R Ask.Reply) (Sum.inr x)
/-- Zero pieces of an attempt. -/
def none0 : Piece → AttemptPiece := fun _ => (0, 0, 0)

/-! ## The forgers -/
/-- A corrupt `E₁` whose pieces are zero, so that its true `ψ_A` is zero, sends ones with no tag, and forges only if `E₂` takes them. -/
def liar (H : Bytes → Out) (M : EtaMac) : Forger (.plain H 0) M := ⟨Key, fun pk => pure (0, pk), fun pk => do
  let _ ← say (.batch (.refl _) 0 0)
  let _ ← say (.nonce 0 0)
  let T ← say (.prepare 0 0 none0 0 0 0)
  let _ ← say (.step2 0 [0] (0, (T.map (·.2.2.2)).getD 0))
  let r ← say (.step4 0 ((1, 0), 0))
  pure ([], if r.isSome then Nunatak.Witness.forgery H pk else junk)⟩
/-- A corrupt `E₁` whose true `η_A` is zero sends ones with no tag, and forges only if `E₂` answers. -/
def shifter (H : Bytes → Out) (M : EtaMac) : Forger (.plain H 0) M := ⟨Key, fun pk => pure (0, pk), fun pk => do
  let _ ← say (.batch (.refl _) 0 0)
  let _ ← say (.nonce 0 0)
  let _ ← say (.prepare 0 0 none0 0 0 0)
  let r ← say (.step2 0 [0] (1, 0))
  pure ([], if r.isSome then Nunatak.Witness.forgery H pk else junk)⟩
/-- `d` is `8 s₁` for a short key with the image `t`. At the zero matrix of these games each short `s₁` has such a key, so the test does not
single out the true key. That the value read is the true key's is shown inside `reader_wins`. -/
def Holds (pk : Key) (d : Vec 5 Fq) : Prop := ∃ s : Pair, s ∈ Stock.key.support ∧ image pk.1.2 s = pk.2 ∧ d = 8 • modq s.1
/-- The found signature if the two answers of step 3 show `8 s₁`, and else `junk`. -/
def readerEnd (H : Bytes → Out) (pk : Key) (r r' : Option (Option Msg3)) : Sig :=
  if ∃ m m', r = some (some m) ∧ r' = some (some m') ∧ Holds pk (m.1.1 - m'.1.1) then Nunatak.Witness.forgery H pk else junk
/-- A corrupt `E₂` whose pieces are zero brings two attempts on one nonce to step 3, on two messages, and forges only if the
difference of the two values `ψ_A` meets `Holds`. -/
def reader (H : Bytes → Out) (M : EtaMac) : Forger (.plain H 0) M := ⟨Key, fun pk => pure (0, pk), fun pk => do
  let _ ← say (.batch (.refl _) 0 0)
  let _ ← say (.nonce 0 0)
  let T ← say (.prepare 0 0 none0 0 0 0)
  let T' ← say (.prepare 0 0 none0 0 0 0)
  let _ ← say (.step1 0 [0])
  let r ← say (.step3 0 (0, (T.map (·.2.2.2)).getD 0, 0))
  let _ ← say (.step1 1 [1])
  let r' ← say (.step3 1 (0, (T'.map (·.2.2.2)).getD 0, 0))
  pure ([], readerEnd H pk r r')⟩
/-- The rule at step 3 that always goes on. -/
@[reducible] def eager : EarlyRule := ⟨fun _ _ _ _ _ => True, fun _ => False⟩
/-- A hash under which the message `[0]` has the challenge 1 and the message `[1]` the challenge 0. -/
def twoWay (x : Bytes) : Out :=
  if x.length = 48 then fun k => if x.head? = some 0 ∧ k.val ≤ 8 then 0 else 255
  else fun _ => if x.length = 65 then x.getLastD 0 else x.headD 0

/-! ## Steps -/
theorem Sure.draw {Q α β : Type} {R : Q → Type} {P : β → Prop} {p : PMF α} {k : α → Prog Q R β} (h : ∀ b, Sure P (k b)) :
    Sure P (sample p >>= k) := fun b _ => h b
theorem Sure.any {Q α β : Type} {R : Q → Type} {P : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (h : ∀ b, Sure P (k b)) :
    Sure P (p >>= k) := Sure.bind (Sure.all _ h)
theorem Sure.say {H : Bytes → Out} {M : EtaMac} {Q α σ : Type} {R : Q → Type} {P : α × σ → Prop} {x : Ask M}
    {h : (x : (World.plain H 0).Q ⊕ Ask M) → σ → Prog Q R (Two (World.plain H 0).R Ask.Reply x × σ)} {k : x.Reply → Run H M α} {s : σ}
    {I : x.Reply × σ → Prop} (one : Sure I (h (.inr x) s)) (rest : ∀ r s', I (r, s') → Sure P ((k r).serve h s')) :
    Sure P ((say x >>= k).serve h s) := Sure.bind (one.mono fun r hr => rest r.1 r.2 hr)
/-- A forger that names zero pieces wins if it ends on the found signature and the empty message is not logged. -/
theorem wins {h : Host} [EarlyRule] {H : Bytes → Out} {M : EtaMac} {c : Corruption} (p : Key → Run H M (Bytes × Sig))
    (hp : ∀ a, ∀ s ∈ Stock.key.support, ∀ piece : Party → ModPair, piece c.party = (modq s.1, modq s.2) → Sure (fun r => r.1 = ([], Nunatak.Witness.forgery H (a, image a.2 s)) ∧ ∀ e ∈ r.2.log, e.1 ≠ [])
      ((p (a, image a.2 s)).serve (h M (.plain H 0) c a s piece) ⟨[], [], [], []⟩)) :
    Sure id (gameOn h (.plain H 0) M false c ⟨Key, fun pk => pure (0, pk), p⟩) := by
  refine Sure.any fun a => fun s hs => ?_
  refine Sure.bind (p := (p _).serve _ _) ((hp a s hs _ (by simp)).mono fun ⟨⟨m, σ⟩, st⟩ ⟨e, l⟩ => ?_)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  dsimp only
  rw [forgery_taken H 0 a hs]
  exact ⟨trivial, fun hm => by obtain ⟨e, he, e'⟩ := List.mem_map.1 hm; exact l e he e'⟩
/-- Such a forger ends on `junk` under the simulator if its second stage does. -/
theorem loses [EarlyRule] {H : Bytes → Out} {M : EtaMac} {c : Corruption} (p : Key → Run H M (Bytes × Sig)) (pk : Key)
    (hp : Sure (fun r => r.1.2 = junk) ((p pk).serve (simulator (.plain H 0) c pk.1 pk.2 0)
      ⟨⟨[], [], [], []⟩, fun _ => none, fun _ => none, 0⟩)) :
    Sure (fun o => o.2 = junk) (toOnline (.plain H 0) c ⟨Key, fun pk => pure (0, pk), p⟩ pk) :=
  Sure.bind (p := (p _).serve _ _) hp

section Steps
variable [EarlyRule] {H : Bytes → Out} {M : EtaMac} 
/-- The state after one batch and one nonce with the pieces `X`, and the attempts `ts`. -/
def Ready (X : Piece → NoncePiece) (ts : List (AttemptRec M)) (st : State M) : Prop :=
  ∃ b g, st = ⟨[b], [⟨.refl _, X, g, fun _ => none, fun _ => false⟩], ts, []⟩ ∧ b.roles = .refl _
/-- A new attempt on nonce 0, where signer `i` is corrupt, has the value `η = 0` and got the true tag. -/
def Fresh (i : Signer) (t : AttemptRec M) : Prop :=
  t.nonce = 0 ∧ t.message = (fun _ => none) ∧ t.eta i = 0 ∧ (t.tag i).2.2 = M.tag (t.key i).2.2 0
omit [EarlyRule] in
theorem fresh (i : Signer) (A b n P e w k) (hn : n.roles = .refl _) :
    Fresh i (newAttempt (M := M) ⟨roleOf i, true⟩ A b 0 n P (etaValues (roleOf i) 0 e) w 0 k 0) := by
  have : pieceOf i ≠ lackedBy (roleOf i) := by revert i; decide
  have h0 : roleOf i ≠ 0 := Fin.succ_ne_zero i
  simp [Fresh, newAttempt, etaValues, Corruption.At, Corruption.role, attemptTags, this, hn, h0]
theorem batch_step (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) : Sure (fun r => ∃ b, r.2 = ⟨[b], [], [], []⟩ ∧ b.roles = .refl _)
    (parties (M := M) (.plain H 0) ⟨p, true⟩ a s piece (.inr (.batch (.refl _) 0 0)) ⟨[], [], [], []⟩) :=
  Sure.draw fun _ => ⟨_, rfl, rfl⟩
theorem nonce_step (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) {b : BatchRec} (hb : b.roles = .refl _) :
    Sure (fun r => ∃ X, Ready X [] r.2)
      (parties (M := M) (.plain H 0) ⟨p, true⟩ a s piece (.inr (.nonce 0 0)) ⟨[b], [], [], []⟩) :=
  Sure.draw fun _ => ⟨_, b, _, by rw [hb]; rfl, hb⟩
theorem prepare_step (i : Signer) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) {X} {ts : List (AttemptRec M)} {st : State M} (h : Ready X ts st) :
    Sure (fun r => ∃ t, Fresh i t ∧ Ready X (ts ++ [t]) r.2 ∧ r.1.map (·.2.2.2) = some (t.tag i).2.2)
      (parties (.plain H 0) ⟨roleOf i, true⟩ a s piece (.inr (.prepare 0 0 none0 0 0 0)) st) := by
  obtain ⟨b, g, rfl, hb⟩ := h
  simp only [parties, List.getElem?_cons_zero, hb, if_true]
  refine Sure.draw fun u => Sure.draw fun e => Sure.draw fun k => ⟨_, fresh i _ _ _ _ _ _ _ rfl, ⟨b, g, rfl, hb⟩, ?_⟩
  fin_cases i <;> simp [Corruption.entry, Corruption.At, Corruption.role]
/-- The simulator's first two steps. -/
theorem sim_batch (p : Party) (pk : Key) (z : SimState M) (hz : z.st = ⟨[], [], [], []⟩) :
    Sure (fun r => ∃ b, r.2.st = ⟨[b], [], [], []⟩ ∧ b.roles = .refl _)
      (simulator (.plain H 0) ⟨p, true⟩ pk.1 pk.2 0 (.inr (.batch (.refl _) 0 0)) z) :=
  Sure.draw fun _ => ⟨_, by simp only [hz]; rfl, rfl⟩
theorem sim_nonce (p : Party) (pk : Key) {z : SimState M} {b : BatchRec} (hz : z.st = ⟨[b], [], [], []⟩) (hb : b.roles = .refl _) :
    Sure (fun r => Ready 0 [] r.2.st) (simulator (.plain H 0) ⟨p, true⟩ pk.1 pk.2 0 (.inr (.nonce 0 0)) z) := by
  simp only [simulator, hz, List.getElem?_cons_zero]
  exact Sure.any fun g => ⟨b, g, by rw [hb]; rfl, hb⟩
theorem sim_prepare (i : Signer) (pk : Key) {ts : List (AttemptRec M)} {z : SimState M} (h : Ready 0 ts z.st) :
    Sure (fun r => ∃ t, Fresh i t ∧ Ready 0 (ts ++ [t]) r.2.st)
      (simulator (.plain H 0) ⟨roleOf i, true⟩ pk.1 pk.2 0 (.inr (.prepare 0 0 none0 0 0 0)) z) := by
  obtain ⟨b, g, e, hb⟩ := h
  simp only [simulator, e, List.getElem?_cons_zero, hb, if_true]
  exact Sure.draw fun u => Sure.draw fun e => Sure.draw fun k => ⟨_, fresh i _ _ _ _ _ _ _ rfl, b, g, rfl, hb⟩
omit [EarlyRule] in
theorem entry_on (c : Corruption) (a : Rho × Mat) (s : Pair) (n : NonceRec) (t : AttemptRec M) (msg : Bytes) :
    Sure (fun l => ∀ e ∈ l, e.1 = msg) (logEntry (.plain H 0) c a s n t msg) :=
  Sure.any fun _ => Sure.any fun r => by
    rcases r with ⟨_, _ | σ⟩ <;> simp [Sure, pure]
end Steps

/-! ## The tag on `η_A` -/
theorem shifter_wins [EarlyRule] (H : Bytes → Out) (M : EtaMac) :
    Sure id (gameOn untaggedEta _ M false ⟨1, true⟩ (shifter H M)) := by
  refine wins _ fun a s hs piece hp => ?_
  refine Sure.say (batch_step 1 a s piece) ?_; rintro - _ ⟨b, rfl, hb⟩
  refine Sure.say (nonce_step 1 a s piece hb) fun _ _ ⟨X, h⟩ => ?_
  refine Sure.say (prepare_step 0 a s piece h) ?_; rintro - _ ⟨t, ⟨h0, hm, -, -⟩, ⟨b, g, rfl, hb⟩, -⟩
  refine Sure.say (I := fun r => r.1.isSome ∧ r.2.log = [([0], none)]) ?_ ?_
  · simp only [untaggedEta, parties, State.find, received, Corruption.At, Corruption.role, h0, hm, List.nil_append,
      List.getElem?_cons_zero, Option.bind_some, Option.map_some, Option.getD_some]
    simp only [Equiv.refl_symm, Equiv.refl_apply, true_and, true_or, and_true, if_true]
    rw [if_pos (by decide)]
    exact Sure.any fun _ => Sure.any fun _ => ⟨rfl, rfl⟩
  · rintro r st ⟨e, l⟩
    exact ⟨by rw [if_pos e], by rw [show st.log = _ from l]; simp⟩
theorem shifter_loses [EarlyRule] (H : Bytes → Out) (M : EtaMac) (pk : Key) :
    Sure (fun o => o.2 = junk) (toOnline _ ⟨1, true⟩ (shifter H M) pk) := by
  refine loses _ pk ?_
  refine Sure.say (sim_batch 1 pk _ rfl) fun _ _ ⟨b, e, hb⟩ => ?_
  refine Sure.say (sim_nonce 1 pk e hb) fun _ _ h => ?_
  refine Sure.say (sim_prepare 0 pk h) fun _ z ⟨t, ⟨h0, hm, he, _⟩, b, g, e, hb⟩ => ?_
  refine Sure.say (I := fun r => r.1 = none) ?_ ?_
  · have : (1 : Eta) ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
    have e : z.st = _ := e
    simp [simulator, e, State.find, received, Corruption.At, Corruption.role, h0, hm, he, this, Sure, pure]
  · rintro _ st (rfl : _ = none)
    rfl

/-! ## The tag at step 4 -/
theorem liar_wins [EarlyRule] (H : Bytes → Out) (M : EtaMac) : Sure id (gameOn untagged _ M false ⟨1, true⟩ (liar H M)) := by
  refine wins _ fun a s hs piece hp => ?_
  refine Sure.say (batch_step 1 a s piece) ?_; rintro - _ ⟨b, rfl, hb⟩
  refine Sure.say (nonce_step 1 a s piece hb) fun _ _ ⟨X, h⟩ => ?_
  refine Sure.say (prepare_step 0 a s piece h) ?_; rintro T _ ⟨t, ⟨h0, hm, -, ht⟩, ⟨b, g, rfl, hb⟩, hT⟩
  refine Sure.say (I := fun r => ∃ t n ch, r.2 = ⟨[b], [n], [t], [([0], none)]⟩ ∧ t.nonce = 0 ∧ t.message 1 = some [0] ∧
    t.challenge 1 = some ch ∧ n.roles = .refl _ ∧ n.live 1 = some 0 ∧ n.spent 1 = false) ?_ ?_
  · have hT : Option.map (·.2.2.2) T = _ := hT
    simp only [untagged, hT, ht, parties, State.find, received, Corruption.At, Corruption.role, h0, hm, List.nil_append,
      List.getElem?_cons_zero, Option.bind_some, Option.map_some, Option.getD_some]
    simp only [Equiv.refl_symm, Equiv.refl_apply, true_and, true_or, and_true, if_true]
    rw [if_pos (by decide)]
    exact Sure.any fun _ => Sure.any fun _ => ⟨_, _, _, by simp only [State.put]; rfl, rfl, by simp, by simp; rfl, rfl,
      by simp [NonceRec.serve], rfl⟩
  rintro - _ ⟨t, n, ch, rfl, h0, hm, hc, hr, hl, hs⟩
  refine Sure.say (I := fun r => r.1.isSome ∧ ∀ e ∈ r.2.log, e.1 = [0]) ?_ ?_
  · simp only [untagged, parties, State.find, received, Corruption.At, Corruption.role, h0, hm, hc, hr, hl, hs,
      List.getElem?_cons_zero, Option.bind_some, Option.map_some, Option.getD_some]
    simp only [Equiv.refl_symm, Equiv.refl_apply, true_and, and_true, if_true]
    rw [if_pos (by decide)]
    refine Sure.bind ((entry_on _ _ _ _ _ _).mono fun l hl => ?_)
    split <;> exact ⟨rfl, fun e he => (List.mem_append.1 he).elim (hl e) fun h => by rw [List.mem_singleton.1 h]⟩
  · rintro r st ⟨e, l⟩
    exact ⟨by rw [if_pos e], fun e he h => by rw [l e he] at h; cases h⟩
theorem liar_loses [EarlyRule] (H : Bytes → Out) (M : EtaMac) (pk : Key) :
    Sure (fun o => o.2 = junk) (toOnline _ ⟨1, true⟩ (liar H M) pk) := by
  refine loses _ pk ?_
  refine Sure.say (sim_batch 1 pk _ rfl) fun _ _ ⟨b, e, hb⟩ => ?_
  refine Sure.say (sim_nonce 1 pk e hb) fun _ _ h => ?_
  refine Sure.say (sim_prepare 0 pk h) fun T z ⟨t, ⟨h0, hm, he, _⟩, b, g, e, hb⟩ => ?_
  refine Sure.say (I := fun r => ∃ n, r.2.st.nonces = [n] ∧ n.X = 0 ∧ n.roles = .refl _) ?_ ?_
  · have e : z.st = _ := e
    simp only [simulator, e, State.find, received, Corruption.At, Corruption.role, h0, hm, List.nil_append,
      List.getElem?_cons_zero, Option.bind_some, Option.map_some]
    simp only [Equiv.refl_symm, Equiv.refl_apply, true_and, true_or, and_true, if_true]
    rw [if_pos (by decide)]
    split
    · refine Sure.any fun o => ?_
      rcases o with _ | ⟨w, p⟩
      · exact ⟨_, by rw [e], rfl, rfl⟩
      · exact Sure.any fun _ => ⟨_, by simp only [State.put]; rfl, rfl, rfl⟩
    · exact ⟨_, by simp [State.abort, State.put, State.endSession, Corruption.At, Corruption.role]; rfl, rfl, rfl⟩
  rintro _ z ⟨n, (hn : z.st.nonces = [n]), hX, hr⟩
  refine Sure.say (I := fun r => r.1 = none) ?_ ?_
  · simp only [simulator]
    split
    · rfl
    rename_i t' n' hf
    obtain rfl : n' = n := by
      simp only [State.find, hn, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hf
      obtain ⟨_, -, _, h, -, rfl⟩ := hf
      exact List.mem_singleton.1 (List.mem_of_getElem? h)
    split
    · rename_i m ch k _ p hm _ _
      split
      · rw [if_neg]
        · rfl
        rintro ⟨-, h⟩
        have c1 : Corruption.At ⟨1, true⟩ n'.roles 1 := ⟨rfl, by rw [hr]; rfl⟩
        simp only [received, c1, if_true, Option.some.injEq] at hm
        have := congrFun (congrArg Prod.fst (h c1)) 0
        simp [← hm, responseAt, responsePiece, keyPart, keyPieceAt, xi, hX, scale_zero] at this
      · rfl
    · rfl
  · rintro _ st (rfl : _ = none)
    rfl

/-! ## The marks on a nonce -/
theorem ball_one : sampleInBall (fun k => if k.val ≤ 8 then 0 else 255) = fun k => if k.val = 0 then 1 else 0 := by
  funext k; revert k; decide +kernel
theorem ball_none : sampleInBall (fun _ => 255) = 0 := by funext k; revert k; decide +kernel
theorem take_const (m : ℕ) (h : m ≤ 256) (b : Fin 256) : take m (fun _ => b) = List.replicate m b := by
  rw [take, List.ofFn_const, List.take_replicate, min_eq_left h]
/-- The challenge of the message `[b]`. -/
def chal (b : Fin 256) : Fin 256 → ℤ := if b = 0 then fun k => if k.val = 0 then 1 else 0 else 0
theorem challenge_twoWay (k : PK) (b : Fin 256) (w1 : Vec 6 (ZMod 16)) {β : Type} (f : Bytes × (Fin 256 → ℤ) → (World.plain twoWay 0).Prog β) :
    (digest (World.plain twoWay 0).hash k [b] >>= fun mu => challengeOf (World.plain twoWay 0).hash mu w1 >>= f) =
      f (List.replicate 48 b, chal b) := by
  have l (x : Bytes) : (take 64 (twoWay x)).length = 64 := by rw [take, List.length_take, List.length_ofFn]; rfl
  have e1 : twoWay (take 64 (twoWay k.encode) ++ [b]) = fun _ => b := by
    have : (take 64 (twoWay k.encode) ++ [b]).length = 65 := by rw [List.length_append, l]; rfl
    rw [twoWay.eq_1 (_ ++ [b]), this, if_neg (by decide), if_pos rfl, List.getLastD_concat]
  have e2 : twoWay (List.replicate 64 b ++ w1Encode w1) = fun _ => b := by
    have : (List.replicate 64 b ++ w1Encode w1).length = 832 := by
      rw [List.length_append, List.length_replicate, w1Encode_form, bitPack, List.length_ofFn]
    rw [twoWay, this, if_neg (by decide)]
    rfl
  have e3 : sampleInBall (twoWay (List.replicate 48 b)) = chal b := by
    rw [chal, twoWay, if_pos (List.length_replicate ..), show (List.replicate 48 b).head? = some b from rfl]
    split_ifs with h
    · simp only [h, true_and]; exact ball_one
    · simp only [Option.some.injEq, h, false_and, if_false]; exact ball_none
  change f (take 48 (twoWay (take 64 (twoWay (take 64 (twoWay k.encode) ++ [b])) ++ w1Encode w1)),
    sampleInBall (twoWay (take 48 (twoWay (take 64 (twoWay (take 64 (twoWay k.encode) ++ [b])) ++ w1Encode w1))))) = _
  rw [e1, take_const 64 (by decide), e2, take_const 48 (by decide), e3]
theorem scale_unit (v : Vec 5 Fq) : scale (fun k => if k.val = 0 then 1 else 0) v = v := by
  refine Eq.trans (congrArg (scale · v) (funext fun k => ?_)) (rot_zero v)
  simp [eq_comm]
section Reader
variable {M : EtaMac} (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
/-- Step 1 on attempt `j` after `E₁` forgot its marks. -/
theorem forgets_step1 (j : ℕ) (m : Fin 256) {bs n ts log} {t : AttemptRec M} (ht : ts[j]? = some t) (h0 : t.nonce = 0)
    (hm : t.message 0 = none) (hr : n.roles = .refl _) :
    Sure (fun r => ∃ n' t', r.2 = ⟨bs, [n'], ts.set j t', ([m], none) :: log⟩ ∧ n'.roles = .refl _ ∧ n'.X = n.X ∧ n'.live 0 = some j ∧
      n'.spent 0 = false ∧ t'.nonce = 0 ∧ t'.message 0 = some [m] ∧ t'.key = t.key)
      (@forgetful eager M (.plain twoWay 0) ⟨2, true⟩ a s piece (.inr (.step1 j [m])) ⟨bs, [n], ts, log⟩) := by
  simp only [forgetful, parties, State.find, ht, h0, hm, hr, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.bind_some,
    Option.map_some, Corruption.At, Corruption.role, update_self, Equiv.refl_symm, Equiv.refl_apply, and_self, if_true]
  rw [if_pos (by decide)]
  exact ⟨_, _, rfl, rfl, rfl, by simp [NonceRec.serve], by simp [NonceRec.serve], rfl, by simp, rfl⟩
/-- Step 3 then shows `ξ_A + 8 c s₁` of piece `A`. -/
theorem shows_step3 (j : ℕ) (m : Fin 256) {bs n ts log} {t : AttemptRec M} (ht : ts[j]? = some t) (h0 : t.nonce = 0)
    (hm : t.message 0 = some [m]) (hr : n.roles = .refl _) (hl : n.live 0 = some j) (hs : n.spent 0 = false) :
    Sure (fun r => ∃ o n' t' l, r = (some (some o), ⟨bs, [n'], ts.set j t', l ++ log⟩) ∧ n'.roles = .refl _ ∧ n'.X = n.X ∧
      (∀ e ∈ l, e.1 = [m]) ∧ o.1.1 = xi (n.X 0) + if m = 0 then 8 • (piece 2).1 else 0)
      (@forgetful eager M (.plain twoWay 0) ⟨2, true⟩ a s piece (.inr (.step3 j (0, M.tag (t.key 1).2.2 0, 0))) ⟨bs, [n], ts, log⟩) := by
  simp only [forgetful, parties, State.find, ht, h0, hm, hr, hl, hs, List.getElem?_cons_zero, Option.bind_some,
    Option.map_some, Corruption.At, Corruption.role, received, Equiv.refl_symm, Equiv.refl_apply, and_self, if_true]
  rw [if_pos (show ¬ (True ∧ (2 : Role) = 1) ∧ True by decide), challenge_twoWay, if_pos (show eager.opens _ _ _ _ _ from trivial)]
  refine Sure.bind ((entry_on _ _ _ _ _ _).mono fun l hl => ⟨_, _, _, l, rfl, hr, rfl, hl, ?_⟩)
  simp only [responseAt, responsePiece, keyPart, keyPieceAt, hr, Prod.fst_add, chal]
  split_ifs
  · rw [scale_unit]; rfl
  · rw [zero_scale, smul_zero]
theorem reader_wins (M : EtaMac) : Sure id (@gameOn forgetful eager _ M false ⟨2, true⟩ (reader twoWay M)) := by
  let _ := eager
  refine wins _ fun a s hs piece hp => ?_
  refine Sure.say (batch_step 2 a s piece) ?_; rintro - _ ⟨b, rfl, hb⟩
  refine Sure.say (nonce_step 2 a s piece hb) fun _ _ ⟨X, h⟩ => ?_
  refine Sure.say (prepare_step 1 a s piece h) fun T _ ⟨t, ⟨h0, hm, _, ht⟩, h, (hT : Option.map _ T = _)⟩ => ?_
  refine Sure.say (prepare_step 1 a s piece h) ?_
  rintro T' _ ⟨t', ⟨h0', hm', -, ht'⟩, ⟨b, g, rfl, hb⟩, (hT' : Option.map _ T' = _)⟩
  rw [hT, hT', ht, ht', Option.getD_some, Option.getD_some]
  refine Sure.say (forgets_step1 a s piece 0 0 (t := t) rfl h0 (congrFun hm 0) rfl) ?_
  rintro - _ ⟨n₁, t₁, rfl, r₁, x₁, l₁, s₁, z₁, m₁, k₁⟩
  rw [← k₁]
  refine Sure.say (shows_step3 a s piece 0 0 (t := t₁) rfl z₁ m₁ r₁ l₁ s₁) ?_
  rintro _ _ ⟨o, n₂, t₂, l, ⟨⟩, r₂, x₂, hl, ho⟩
  refine Sure.say (forgets_step1 a s piece 1 1 (t := t') rfl h0' (congrFun hm' 0) r₂) ?_
  rintro - _ ⟨n₃, t₃, rfl, r₃, x₃, l₃, s₃, z₃, m₃, k₃⟩
  rw [← k₃]
  refine Sure.say (shows_step3 a s piece 1 1 (t := t₃) rfl z₃ m₃ r₃ l₃ s₃) ?_
  rintro _ _ ⟨o', n₄, t₄, l', ⟨⟩, -, -, hl', ho'⟩
  have hd : o.1.1 - o'.1.1 = 8 • modq s.1 := by
    rw [ho, ho', x₃, x₂, if_pos rfl, if_neg (by decide), show piece 2 = _ from hp]
    abel
  refine ⟨congrArg (Prod.mk []) (if_pos ⟨o, o', rfl, rfl, s, hs, rfl, hd⟩ : readerEnd _ _ _ _ = _), fun e he h => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | rfl | he | rfl
    · rw [hl' e he] at h; cases h
    · cases h
    · rw [hl e he] at h; cases h
    · cases h
theorem one_nonce {st : State M} {n n' t j} (hn : st.nonces = [n]) (hf : st.find j = some (t, n')) : n' = n ∧ t.nonce = 0 := by
  simp only [State.find, hn, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hf
  obtain ⟨_, -, _, h, rfl, rfl⟩ := hf
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨List.mem_singleton.1 (List.mem_of_getElem? h), by simpa using l⟩
variable [EarlyRule] (H : Bytes → Out) (pk : Key) {z : SimState M} {n : NonceRec}
/-- Under the simulator, step 1 keeps the one nonce, and keeps it spent. -/
theorem sim_step1 (j : ℕ) (m : Bytes) (hn : z.st.nonces = [n]) : Sure (fun r => ∃ n', r.2.st.nonces = [n'] ∧ n'.spent 0 = n.spent 0)
    (simulator (.plain H 0) ⟨2, true⟩ pk.1 pk.2 0 (.inr (.step1 j m)) z) := by
  simp only [simulator]
  split
  · exact ⟨n, hn, rfl⟩
  rename_i t n' hf
  obtain ⟨rfl, h0⟩ := one_nonce hn hf
  split_ifs
  · refine Sure.any fun o => ?_
    rcases o with _ | ⟨w, p⟩
    · exact ⟨_, hn, rfl⟩
    · exact ⟨n'.serve 0 (some j), by simp only [State.put, hn, h0]; rfl, rfl⟩
  · exact ⟨n'.serve 0 (some j), by simp only [State.put, hn, h0]; rfl, rfl⟩
  · exact ⟨_, hn, rfl⟩
/-- Step 3 shows values only on a nonce that is not spent, and leaves it spent. -/
theorem sim_step3 (j : ℕ) (m : Msg2 M) (hn : z.st.nonces = [n]) :
    Sure (fun r => ∃ n', r.2.st.nonces = [n'] ∧ ∀ o, r.1 = some (some o) → n.spent 0 = false ∧ n'.spent 0 = true)
      (simulator (.plain H 0) ⟨2, true⟩ pk.1 pk.2 0 (.inr (.step3 j m)) z) := by
  have ab (ρ) : ∃ n', (z.st.abort ⟨2, true⟩ ρ 0).nonces = [n'] := by
    unfold State.abort
    split
    · exact ⟨_, hn⟩
    · exact ⟨_, by simp only [State.endSession, hn]; rfl⟩
  simp only [simulator]
  split
  · exact ⟨n, hn, nofun⟩
  rename_i t n' hf
  obtain ⟨rfl, h0⟩ := one_nonce hn hf
  obtain ⟨u, hu⟩ := ab n'.roles
  split
  · split
    · rename_i hs
      split
      · refine Sure.any fun ch => ?_
        split
        · split
          · exact ⟨_, by simp only [State.put, hn, h0]; rfl, fun _ _ => ⟨hs.2.2, by simp [NonceRec.spend]⟩⟩
          · refine Sure.any fun o => ?_
            rcases o with _ | o
            · exact ⟨_, hn, nofun⟩
            · exact ⟨_, by simp only [State.put, hn, h0]; rfl, fun _ _ => ⟨hs.2.2, by simp [NonceRec.spend]⟩⟩
        · split
          · exact ⟨u, hu, nofun⟩
          · exact ⟨_, by simp only [State.put, hn, h0]; rfl, nofun⟩
      · exact ⟨u, hu, nofun⟩
    · exact ⟨u, hu, nofun⟩
  · exact ⟨u, hu, nofun⟩
theorem reader_loses (M : EtaMac) : Sure (fun o => o.2 = junk) (toOnline _ ⟨2, true⟩ (reader H M) pk) := by
  refine loses _ pk ?_
  refine Sure.say (sim_batch 2 pk _ rfl) fun _ _ ⟨b, e, hb⟩ => ?_
  refine Sure.say (sim_nonce 2 pk e hb) fun _ _ h => ?_
  refine Sure.say (sim_prepare 1 pk h) fun _ _ ⟨_, _, h⟩ => ?_
  refine Sure.say (sim_prepare 1 pk h) fun _ z ⟨_, _, b, g, (e : z.st = _), _⟩ => ?_
  refine Sure.say (sim_step1 H pk 0 _ (congrArg State.nonces e)) fun _ _ ⟨n₁, h₁, _⟩ => ?_
  refine Sure.say (sim_step3 H pk 0 _ h₁) fun r _ ⟨n₂, h₂, s₂⟩ => ?_
  refine Sure.say (sim_step1 H pk 1 _ h₂) fun _ _ ⟨n₃, h₃, s₃⟩ => ?_
  refine Sure.say (sim_step3 H pk 1 _ h₃) fun r' _ ⟨n₄, _, s₄⟩ => ?_
  suffices key : readerEnd H pk r r' = junk by rw [key]; rfl
  unfold readerEnd
  refine if_neg ?_
  rintro ⟨o, o', e, e', -⟩
  have := (s₄ o' e').1
  rw [s₃, (s₂ o e).2] at this
  cases this
end Reader

/-! ## The controls -/
theorem say_calls {H : Bytes → Out} {M : EtaMac} {α : Type} (x : Ask M) {k : x.Reply → Run H M α} {n : ℕ} (h : x.isRequest.toNat ≤ n)
    (hk : ∀ r, (k r).Calls (Sum.elim (fun _ => false) Ask.isRequest) (n - x.isRequest.toNat)) :
    (say x >>= k).Calls (Sum.elim (fun _ => false) Ask.isRequest) n := ⟨h, hk⟩
/-- **The marks on a nonce are needed.** If `E₁` forgets them before step 1, then under one hash, the zero matrix and the rule that always
goes on at step 3, a corrupt `E₂` with two requests gets two answers on one nonce and wins for sure, and the claim is false. -/
theorem marks_needed : (∀ M, (World.plain twoWay 0).Pr (@gameOn forgetful eager _ M false ⟨2, true⟩ (reader twoWay M)) = 1) ∧
    ¬ ReducesOn forgetful :=
  ⟨fun M => Sure.one _ (reader_wins M), fails eager twoWay ⟨2, true⟩ (reader twoWay)
    (fun _ _ => by repeat first | exact trivial | refine say_calls _ (by simp [Ask.isRequest]) fun _ => ?_) reader_wins
    fun M pk => @reader_loses eager _ pk M⟩
/-- **The tag of step 3 is needed.** If `E₂` does not test it, it runs the test on a false `ψ_A`, and the claim is false. -/
theorem tag_needed : ¬ ReducesOn untagged :=
  fails .specified (fun _ _ => 0) ⟨1, true⟩ (liar _)
    (fun _ _ => by repeat first | exact trivial | refine say_calls _ (by simp [Ask.isRequest]) fun _ => ?_)
    (@liar_wins .specified _) (@liar_loses .specified _)
/-- **The tag on `η_A` is needed.** If `E₂` does not test it, it answers on a false `w₁`, and the claim is false. -/
theorem eta_tag_needed : ¬ ReducesOn untaggedEta :=
  fails .specified (fun _ _ => 0) ⟨1, true⟩ (shifter _)
    (fun _ _ => by repeat first | exact trivial | refine say_calls _ (by simp [Ask.isRequest]) fun _ => ?_)
    (@shifter_wins .specified _) (@shifter_loses .specified _)
end Nunatak.Protocol.Witness

import Nunatak.Engine.Proof.Links.Statement
import Nunatak.Engine.Proof.Links.Frame
import Nunatak.Engine.Proof.Toward.EagerProof
import Nunatak.Engine.Proof.Facts.Lanes
/-! # The seeds that a request reads, and the dealer's tables

What a read of the seeds gives at the request's own name, with and without the secret fields; and the dealer's tables in the
forms that the hosts use. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

section Fetched
variable {c : Corruption} (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey) (Θ Θ' : SeedTable F M) (rq : Request)
  (sd : Sid)
/-- The table with the secret fields of each seed set to zero. -/
abbrev stayed (Θ : SeedTable F M) : SeedTable F M := fun n => (Θ n).stay
theorem fetched_self (K : Piece) : fetched c Fpr keys Θ rq sd K sd = tableView c Fpr keys Θ (rq.plan.roles (lacking K)) sd := by
  simp [fetched, cutAt, namesOf, SeedView.of]
theorem fetched_hidden {K : Piece} (h : hiddenKey c (rq.plan.roles (lacking K))) :
    fetched c Fpr keys Θ rq sd K sd = Θ (rq.plan.roles (lacking K), sd) := by
  rw [fetched_self, tableView, if_pos h]
theorem fetched_known {K : Piece} (h : ¬ hiddenKey c (rq.plan.roles (lacking K))) :
    fetched c Fpr keys Θ rq sd K = fetched c Fpr keys Θ' rq sd K := by
  funext s
  simp only [fetched, cutAt, SeedView.of, tableView, if_neg h]
theorem stay_fetched (K : Piece) (s : Sid) :
    (fetched c Fpr keys (stayed Θ) rq sd K s).stay = (fetched c Fpr keys Θ rq sd K s).stay := by
  simp only [fetched, cutAt, SeedView.of, tableView]
  split_ifs <;> rfl
/-- A value that reads no secret field is the same on the seeds with and without them. -/
theorem of_stay {α : Sort _} (f : Seed F M → α) (hf : ∀ v, f v.stay = f v) (K : Piece) (s : Sid) :
    f (fetched c Fpr keys (stayed Θ) rq sd K s) = f (fetched c Fpr keys Θ rq sd K s) := by
  rw [← hf, stay_fetched, hf]
theorem known_stayed (z : RState F M) :
    z.known c rq sd (fetched c Fpr keys (stayed Θ) rq sd) = z.known c rq sd (fetched c Fpr keys Θ rq sd) := by
  simp only [RState.known, of_stay Fpr keys Θ rq sd (keysOf _) fun _ => rfl]
theorem fetch_stayed (st : EagerState F M) : st.fetch c (stayed Θ) rq sd = st.fetch c Θ rq sd := rfl
variable {rq}
theorem party_of_at {roles : Roles} {x : Role} (h : c.At roles x) : roles x = c.party := by
  rw [← h.2, Corruption.role, Equiv.apply_symm_apply]
/-- With the party in role `x` corrupt, the seed of the piece that it lacks is the table's. -/
theorem fetched_at {x : Role} (h : c.At rq.plan.roles x) {K : Piece} (e : lacking K = x) :
    fetched c Fpr keys Θ rq sd K sd = Θ (c.party, sd) := by
  rw [fetched_hidden Fpr keys Θ rq sd ((hiddenKey_of_at h _).2 e), e, party_of_at h]
/-- With the party in role `x` corrupt, the seeds of the pieces that it holds do not read the table. -/
theorem fetched_off {x : Role} (h : c.At rq.plan.roles x) {K : Piece} (e : lacking K ≠ x) :
    fetched c Fpr keys Θ rq sd K = fetched c Fpr keys Θ' rq sd K :=
  fetched_known Fpr keys Θ Θ' rq sd fun h' => e ((hiddenKey_of_at h _).1 h')
end Fetched

section Tables
variable (A : Mat) (rq : Request) (sd : Sid) (seed raw : Piece → Sid → Seed F M) (h : Dealt)
theorem localWith_zero (sA sB sB' : Sid → Seed F M) :
    Facts.localWith A rq sd sA sB h 0 = localAtDealer A rq sd sA sB' 0 := by
  funext side k i
  cases side <;> simp only [Facts.localWith, localAtDealer, localOf, dealerCoord, if_true]
theorem localWith_one (sA sA' sB : Sid → Seed F M) : Facts.localWith A rq sd sA sB h 1 = Facts.localWith A rq sd sA' sB h 1 := by
  funext side k i
  cases side <;> simp only [Facts.localWith, localOf, dealerCoord, if_neg (show ¬ (1 : Signer) = 0 by decide)]
theorem localWith_dealt (sA sB : Sid → Seed F M) (j : Signer) (side : Side) (k : Fin cap) (hk : k.val < rq.plan.items side) :
    Facts.localWith A rq sd sA sB (dealtHalves A rq sd sA sB) j side k = localAtDealer A rq sd sA sB j side k := by
  funext i
  have e : dealtHalves A rq sd sA sB side k i = _ := if_pos hk
  simp only [Facts.localWith, localAtDealer, e]
variable {seed raw}
theorem dealerTabs_zero (e : seed 0 = raw 0) : dealerTabs A rq sd seed h 0 = tabOne A rq sd raw := by
  simp only [dealerTabs, tabOne, if_true, e, localWith_zero A rq sd h _ _ (raw 1)]
theorem dealerTabs_one (e : seed 1 = raw 1) :
    dealerTabs A rq sd seed (dealtHalves A rq sd (raw 0) (raw 1)) 1 = tabTwo A rq sd raw := by
  refine Facts.lanes.2.2.2 rq _ _ fun side k hk => funext fun i => ?_
  rw [if_neg (by decide), e, localWith_one A rq sd _ _ (raw 0), localWith_dealt A rq sd _ _ _ side k hk]
theorem ownTabs_zero (e : seed 0 = raw 0) : ownTabs A rq sd seed h 0 = tabOwn A rq sd raw 0 := by
  simp only [ownTabs, tabOwn, e, localWith_zero A rq sd h _ _ (raw 1)]
theorem ownTabs_one (e : seed 1 = raw 1) :
    ownTabs A rq sd seed (dealtHalves A rq sd (raw 0) (raw 1)) 1 = tabOwn A rq sd raw 1 := by
  refine Facts.lanes.2.2.2 rq _ _ fun side k hk => funext fun i => ?_
  rw [e, localWith_one A rq sd _ _ (raw 0), localWith_dealt A rq sd _ _ _ side k hk]
theorem rawOwn_eq (raw : Piece → Sid → Seed F M) (me : Signer) : rawOwn A rq sd raw me = tabOwn A rq sd raw me := by
  unfold rawOwn ownTabs tabOwn
  refine Facts.lanes.2.2.2 rq _ _ fun side k hk => funext fun i => ?_
  rw [localWith_dealt A rq sd _ _ _ side k hk]
end Tables

section Ops
variable {W : World} {Q : Type} {R : Q → Type} {σ : Type} (X : Plug F M Q R σ) (A : Mat) (base : Ops F M W Q R σ)
  (c : Corruption) (pc : Party → ModPair)
theorem stage_eq : Ops.stage X A base c pc = opsWith X A base c pc (X.dealFirst A c pc) := rfl
/-- The operations toward a corrupt signer read neither the base's dealer nor, but for the first answer, the pieces. -/
theorem opsWith_base {base base' : Ops F M W Q R σ} {pc pc' : Party → ModPair}
    {first : Request → Sid → (Piece → Sid → Seed F M) → Prog Q R (Stored F M)} (h1 : base.ora = base'.ora)
    (h2 : base.sid = base'.sid) (h3 : base.seeds = base'.seeds) (h4 : base.part = base'.part) (h5 : base.take = base'.take)
    (h6 : base.sign = base'.sign) : opsWith X A base c pc first = opsWith X A base' c pc' first := by
  obtain ⟨_, _, _, _, _, _, _⟩ := base
  obtain ⟨_, _, _, _, _, _, _⟩ := base'
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rfl
/-- The call is the dealer's step. -/
def Deals : (W.Q ⊕ Call F M) ⊕ RAsk F M → Prop
  | .inr (.deal ..) => True
  | _ => False
/-- Every step but the dealer's ignores how the first answer is formed. -/
theorem opsWith_other (first first' : Request → Sid → (Piece → Sid → Seed F M) → Prog Q R (Stored F M))
    (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (hx : ¬ Deals x) (u : RState F M × σ × Store F M) :
    engineWith c (opsWith X A base c pc first) x u = engineWith c (opsWith X A base c pc first') x u := by
  obtain ⟨z, s⟩ := u
  rcases x with y | x
  · rfl
  cases x with
  | deal rq t₁ t₂ => exact absurd trivial hx
  | sign x => cases x <;> rfl
  | _ => rfl
/-- A property of the host's state that each operation keeps is kept by each step of the engine. -/
theorem engineWith_keeps (o : Ops F M W Q R σ) {B : σ → Prop} (ora : ∀ y u, B u.2 → Leaves (fun r => B r.2.2) (o.ora y u))
    (sid : ∀ rq u, B u.2 → Leaves (fun r => B r.2) (o.sid rq u))
    (seeds : ∀ rq sd u, B u.2 → Leaves (fun r => B r.2.2) (o.seeds rq sd u))
    (deal : ∀ rq t₁ t₂ u, B u.2 → Leaves (fun r => B r.2.2) (o.deal rq t₁ t₂ u))
    (part : ∀ i r rq sd x mac u, B u.2 → Leaves (fun r => B r.2.2) (o.part i r rq sd x mac u))
    (take : ∀ i r b u, B u.2 → Leaves (fun r => B r.2.2) (o.take i r b u))
    (sign : ∀ x u, B u.2 → Leaves (fun r => B r.2) (o.sign x u)) (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M) (s : σ)
    (hs : B s) : Leaves (fun r => B r.2.2) (engineWith c o x (z, s)) := by
  rcases x with y | x
  · exact ora y _ hs
  cases x with
  | sign x => cases x <;> first | exact leaves_pure hs | exact leaves_map _ (sign _ _ hs)
  | view i => exact leaves_pure hs
  | _ =>
    simp only [engineWith]
    repeat' first
      | exact leaves_pure hs
      | exact deal _ _ _ _ hs
      | exact part _ _ _ _ _ _ _ hs
      | exact take _ _ _ _ hs
      | exact leaves_bind_of (seeds _ _ _ hs) fun _ h => leaves_pure h
      | exact leaves_bind_of (sid _ _ hs) fun _ h => leaves_bind_of (seeds _ _ _ h) fun _ h => leaves_pure h
      | refine leaves_bind_all (sample _) fun _ => ?_
      | split
end Ops

/-- The records from the seeds read their signing fields at the name alone. -/
theorem ideal_fields {c : Corruption} (A : Mat) (piece : Party → ModPair) {seedP seedP' : Piece → Sid → Seed F M}
    (rq : Request) (sd : Sid) (z : RState F M) (st : Protocol.State M) (h : ∀ K, (seedP K sd).fields = (seedP' K sd).fields) :
    ideal c A piece seedP rq sd z st = ideal c A piece seedP' rq sd z st := by
  have e (seedP : Piece → Sid → Seed F M) : ideal c A piece seedP rq sd z st =
      ideal c A piece (fun K _ => (Classical.arbitrary (Seed F M)).withFields (seedP K sd).fields) rq sd z st := rfl
  rw [e seedP, e seedP']
  simp only [h]

section Base
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat)
  (s : Pair) (named : Party → ModPair) (keys : Party → PairKey) (κ : FieldKernel F M) (Θ : SeedTable F M)
/-- The engine's notes at a read of the seeds of a request over the table. -/
def noted (rq : Request) (sd : Sid) (z : RState F M) (st : EagerState F M) : RState F M :=
  (z.known c rq sd (fetched c Fpr keys Θ rq sd)).keyCheck (st.fetch c Θ rq sd).hiddenKeys
theorem seedsZ_raw (rq : Request) (sd : Sid) (z : RState F M) (st : EagerState F M) :
    (hookEager H E Fpr c a s named keys κ Θ).seedsZ c rq sd z st =
      pure (fetched c Fpr keys Θ rq sd, noted Fpr c keys Θ rq sd z st, st.fetch c Θ rq sd) :=
  seedsZ_eager _ _ _ _ _ rq sd z st
theorem seedsZ_stay (rq : Request) (sd : Sid) (z : RState F M) (st : EagerState F M) :
    (hookStay H E Fpr c a s named keys κ Θ).seedsZ c rq sd z st =
      pure (fetched c Fpr keys (stayed Θ) rq sd, noted Fpr c keys Θ rq sd z st, st.fetch c Θ rq sd) := by
  rw [noted, ← known_stayed]
  exact Hook.seedsZ_table (hookStay H E Fpr c a s named keys κ Θ) (fun _ _ _ _ => rfl) (fun _ => rfl) rq sd z st
end Base

theorem pieceUnread : PieceUnread := by
  intro _ H E F M Fpr c a s named keys κ Θ pc pc' h X
  have e : X.dealFirst a.2 c pc = X.dealFirst a.2 c pc' := by
    funext rq sd seed
    unfold Plug.dealFirst keyPieceAt
    split_ifs with h1 h2
    · rw [h _ fun e => absurd ((hiddenKey_of_at h1 _).1 fun _ => e) (by decide)]
    · rw [h _ fun e => absurd ((hiddenKey_of_at h2 _).1 fun _ => e) (by decide)]
    · rfl
  unfold hostStage
  rw [stage_eq, stage_eq, e]
  have e' : ∀ first, opsWith X a.2 (baseStay H E Fpr c a s named keys κ Θ pc) c pc first =
      opsWith X a.2 (baseStay H E Fpr c a s named keys κ Θ pc') c pc' first := fun first => by
    refine opsWith_base X a.2 c ?_ ?_ ?_ ?_ ?_ ?_ <;> dsimp only [baseStay, Ops.honest, Ops.play, Ops.ofHook]
  rw [e']
end Nunatak.Engine.Links

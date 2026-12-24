import Nunatak.Engine.Keygen.Proof.Coupling.HopRules
/-! # The code of an honest party, function by function

Each function of `Statement.Party` from the dealing on is matched with the function of the same name over named keys. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} {α β : Type}

/-! ## The party's code in parts -/
section Parts
variable (st : PState G κ)
/-- The heads of a message of round `r` from role `a` to role `b`, as the party makes or expects them. -/
def pHeads (r : ℕ) (a b : Role) : PProg G κ Heads := do
  let δ ← if a = 0 then pure none else some <$> st.delta a
  let g ← match finalOf r a b with
    | some p => some <$> st.myDigests p
    | none => pure none
  pure (δ, g)
theorem take_eq (r : ℕ) (j : Party) (inbox : Outbox G κ) : st.take r j inbox = match inbox j with
    | some (.body hd b) => do
      need (∀ lv, b.levels = some lv → LevelsFit lv.1 lv.2)
      need (hd = (← pHeads (st.keep r j b) r (st.roles.symm j) st.role))
      pure (b, st.keep r j b)
    | _ => failure := by
  unfold PState.take pHeads
  rcases inbox j with _ | (_ | _ | _) <;> try rfl
  dsimp only; congr 1; funext _
  split_ifs <;> cases finalOf r (st.roles.symm j) st.role <;> simp only [bind_assoc, pure_bind]
/-- The opening of `ρ` that party `j` sent. -/
def pRhoSent (j : Party) : PProg G κ Rho := do
  match ← st.body (if st.roles.symm j = 0 then 6 else 5) j with
  | .rho x => pure x
  | .rhoT x _ => pure x
  | _ => failure
/-- The opening of `t` that party `j` sent. -/
def pTSent (j : Party) : PProg G κ (Vec 6 Fq ⊕ Str32) := do
  match ← st.body (if st.roles.symm j = 0 then 6 else 7) j with
  | .t y => pure y
  | .rhoT _ y => pure y
  | _ => failure
/-- The echo and the piece hash that party `j` sent. -/
def pSeen (j : Party) : PProg G κ (Str64 × Str64) := do
  let .echo e s ← st.body 8 j | failure
  pure (e, s)
end Parts

variable [Fintype Yb] [Nonempty Yb] {X : Site G κ Yb} {st : PState G κ} {ext : Over}

namespace Site.Pure
theorem dealtTwoAtE₂ : X.Pure st.dealtTwoAtE₂ (A.dealtTwoAtE₂ st) := by
  unfold PState.dealtTwoAtE₂ A.dealtTwoAtE₂; rw [body_bind]
  rcases st.got 2 (st.roles 0) with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | exact fail | exact ret _
theorem dOneAtE₂ : X.Pure st.dOneAtE₂ (A.dOneAtE₂ st) := by
  unfold PState.dOneAtE₂ A.dOneAtE₂; rw [body_bind]
  rcases st.got 2 (st.roles 1) with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | exact fail | exact ret _
theorem dTwoAtE₁ : X.Pure st.dTwoAtE₁ (A.dTwoAtE₁ st) := by
  unfold PState.dTwoAtE₁ A.dTwoAtE₁; rw [body_bind]
  rcases st.got 3 (st.roles 2) with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | exact fail | exact ret _
theorem rhoSent (j : Party) : X.Pure (pRhoSent st j) (A.rhoSent st j) := by
  unfold pRhoSent A.rhoSent; rw [body_bind]
  rcases st.got _ j with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | exact fail | exact ret _
theorem tSent (j : Party) : X.Pure (pTSent st j) (A.tSent st j) := by
  unfold pTSent A.tSent; rw [body_bind]
  rcases st.got _ j with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | exact fail | exact ret _
theorem seen (j : Party) : X.Pure (pSeen st j) (A.echoSeen st j) := by
  unfold pSeen A.echoSeen; rw [body_bind]
  rcases st.got 8 j with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | exact fail | exact ret _
theorem mapTo {p : PProg G κ α} {f : α → PProg G κ β} {o : Option α} {g : α → β} (h : X.Pure p o)
    (h' : ∀ a, X.Pure (f a) (some (g a))) : X.Pure (p >>= f) (o.map g) := by
  cases o; exacts [h.bind h', h.next (h' _)]

variable (h : X.Has st)
include h
theorem values (K : Piece) : X.Pure (st.values K) (some (X.recs (st.lacker K))) := valuesAt h _
theorem digits (K : Piece) : X.Pure (st.digits K) (some (A.at' st X.val K).digit) := (values h K).next (ret _)
theorem dealtOne : X.Pure st.dealtOne (some (A.at' st X.val 0).dealt) := (values h 0).next (ret _)
theorem seedPiece (K : Piece) : X.Pure (st.seedPiece K) (some (A.at' st X.val K).piece) := (values h K).next (ret _)
theorem dealtTwoAtD : X.Pure st.dealtTwoAtD (some (A.dealtTwoAtD st X.val)) :=
  (digits h 0).next ((digits h 1).next ((dealtOne h).next (ret _)))
theorem dOneAtE₁ : X.Pure st.dOneAtE₁ (some (A.dOneAtE₁ st X.val)) :=
  (dealtOne h).next ((digits h 2).next ((seedPiece h 0).next (ret _)))
theorem dTwoAtE₂ : X.Pure st.dTwoAtE₂
    ((A.dealtTwoAtE₂ st).map fun o => dOf o (A.at' st X.val 2).digit (A.at' st X.val 1).piece) :=
  dealtTwoAtE₂.mapTo fun _ => (digits h 2).next ((seedPiece h 1).next (ret _))
theorem pieceCAt : X.Pure st.pieceCAt (A.pieceCAt st X.val) := by
  unfold PState.pieceCAt A.pieceCAt
  split_ifs
  · exact (dOneAtE₁ h).next (dTwoAtE₁.mapTo fun _ => (digits h 2).next (ret _))
  · refine dOneAtE₂.bind fun d => ?_
    have := (dTwoAtE₂ h).mapTo (g := fun d₂ => pieceC d d₂ (A.at' st X.val 2).digit)
      (f := fun d₂ => st.digits 2 >>= fun x => pure (pieceC d d₂ x)) fun _ => (digits h 2).next (ret _)
    rwa [Option.map_map] at this
theorem piece (p : Party) : X.Pure (st.piece p) (A.piece st X.val p) := by
  unfold PState.piece A.piece; split_ifs; exacts [pieceCAt h, seedPiece h _]
theorem streamOf (q : Fin 3) : X.Pure (st.streamOf q) (some (A.streamOf st X.val q)) := (values h _).next (ret _)
theorem pvOf (q : Fin 3) : X.Pure (st.pvOf q) (some (A.pvOf st X.val q)) := (values h _).next (ret _)
theorem rhoPiece (p : Party) : X.Pure (st.rhoPiece ext p) (some (A.rhoPiece X.val ext p)) := by
  unfold PState.rhoPiece A.rhoPiece; cases ext p; exacts [(valuesAt h p).next (ret _), ret _]
theorem tPiece (M : Mat) (p : Party) : X.Pure (st.tPiece ext M p) (A.tPiece st X.val ext M p) := by
  unfold PState.tPiece A.tPiece; cases ext p; exacts [(piece h p).map, ret _]
end Site.Pure

namespace Site.Sim
theorem coinsOf (g : Fin 6 → Str64) : X.Sim (lift (A.coinsOf st g)) (st.coinsOf g) :=
  (chain _ _).lbind fun ⟨_, _, _⟩ => (chain _ _).lbind fun _ => (chain _ _).lbind fun _ => (chain _ _).lbind fun _ =>
    (chain _ _).lbind fun _ => (chain _ _).lbind fun _ => ret _

variable (h : X.Has st)
include h
theorem held (K : Piece) (o : Dealt) : X.Sim (lift (A.held st K o)) (st.held K o) :=
  skip (.values h K) (digest _ .held _)
theorem prove (q : Fin 3) (u l₁ v l₂ : ℕ → Fq) (δ : Str64) (stmt : Dealt ⊕ ModPair) :
    X.Sim (lift (A.prove st X.val q u l₁ v l₂ δ stmt)) (st.prove q u l₁ v l₂ δ stmt) :=
  salt h q δ fun _ _ _ hs => skip (.streamOf h q) <| skip (.pvOf h q) <|
    (salted hs _).lbind fun _ => (chain _ _).lbind fun ⟨_, _, _⟩ =>
    (salted hs _).lbind fun _ => (chain _ _).lbind fun _ => (salted hs _).lbind fun _ => (chain _ _).lbind fun _ =>
    (salted hs _).lbind fun _ => (chain _ _).lbind fun _ => (salted hs _).lbind fun _ => (chain _ _).lbind fun _ =>
    (salted hs _).lbind fun _ => ret _
theorem final₁ (q : Fin 3) (u l₁ : ℕ → Fq) (g : Fin 6 → Str64) :
    X.Sim (lift (A.final₁ st X.val q u l₁ g)) (st.final₁ q u l₁ g) :=
  (coinsOf g).lbind fun ⟨_, _⟩ => skip (.streamOf h q) (ret _)
theorem digestsOf (q : Fin 3) (δ : Str64) (stmt : Dealt ⊕ ModPair) (lv : Levels G) :
    X.Sim (lift (A.digestsOf st q δ stmt lv)) (st.digestsOf q δ stmt lv) :=
  salt h q δ fun _ _ _ hs => (salted hs _).lbind fun _ => (salted hs _).lbind fun _ => (salted hs _).lbind fun _ =>
    (salted hs _).lbind fun _ => (salted hs _).lbind fun _ => (salted hs _).lbind fun _ => ret _
theorem final₂ (q : Fin 3) (v l₂ : ℕ → Fq) (δ : Str64) (stmt : Dealt ⊕ ModPair) (lv : Levels G) :
    X.Sim (lift (A.final₂ st X.val q v l₂ δ stmt lv)) (st.final₂ q v l₂ δ stmt lv) :=
  (digestsOf h q δ stmt lv).lbind fun g => (coinsOf g).lbind fun ⟨_, _⟩ => skip (.pvOf h q) (ret _)

theorem delta (r : Role) : X.Sim (A.delta st X.val r) (st.delta r) := by
  unfold A.delta PState.delta
  refine ite (fun _ => ite (fun _ => skip (.dealtOne h) (held h _ _)) fun _ => ?_) fun _ => opt ?_
  · dsimp only
    split_ifs
    · exact (opt (.dealtTwoAtD h)).bind fun _ => held h _ _
    · exact (opt .dealtTwoAtE₂).bind fun _ => held h _ _
  · rw [body_bind]
    rcases st.got _ (st.roles r) with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | exact .fail | exact .ret _
theorem dealerFinal₁ : X.Sim (A.dealerFinal₁ st X.val) st.dealerFinal₁ := by
  unfold A.dealerFinal₁ PState.dealerFinal₁; rw [body_bind]
  rcases st.got 2 (st.roles 1) with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;>
    first | exact fail | exact skip (.dealtOne h) (skip (.seedPiece h 0) (final₁ h _ _ _ _))
theorem dealerFinal₂ : X.Sim (A.dealerFinal₂ st X.val) st.dealerFinal₂ := by
  unfold A.dealerFinal₂ PState.dealerFinal₂; rw [body_bind]
  rcases st.got 3 (st.roles 2) with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;>
    first | exact fail | exact skip (.dealtTwoAtD h) (skip (.seedPiece h 1) (final₁ h _ _ _ _))
theorem firstFinal₀ : X.Sim (A.firstFinal₀ st X.val) st.firstFinal₀ := by
  unfold A.firstFinal₀ PState.firstFinal₀; rw [body_bind]
  rcases st.got 2 (st.roles 0) with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;>
    first | exact fail | exact skip (.digits h 0) (skip (.dealtOne h) (final₁ h _ _ _ _))
theorem firstFinal₂ : X.Sim (A.firstFinal₂ st X.val) st.firstFinal₂ := by
  unfold A.firstFinal₂ PState.firstFinal₂; rw [body_bind]
  rcases st.got 3 (st.roles 2) with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;>
    first | exact fail | exact skip (.digits h 2) (final₂ h _ _ _ _ _ _)
theorem secondFinal₀ : X.Sim (A.secondFinal₀ st X.val) st.secondFinal₀ := by
  unfold A.secondFinal₀ PState.secondFinal₀; rw [body_bind]
  rcases st.got 2 (st.roles 0) with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;>
    first | exact fail | exact skip (.digits h 1) (final₂ h _ _ _ _ _ _)
theorem secondFinal₁ : X.Sim (A.secondFinal₁ st X.val) st.secondFinal₁ := by
  unfold A.secondFinal₁ PState.secondFinal₁; rw [body_bind]
  rcases st.got 2 (st.roles 1) with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;>
    first | exact fail | exact skip (.digits h 2) (final₂ h _ _ _ _ _ _)

theorem myDigests (q : Fin 3) : X.Sim (A.myDigests st q) (st.myDigests q) := by
  have sent (r j) : X.Sim (Couple.opt (A.sentDigests st r j)) (do
      match ← st.body r j with
      | .digests g => pure g
      | .digestsFinal g _ => pure g
      | _ => failure) := by
    unfold A.sentDigests; rw [body_bind]
    rcases st.got r j with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | exact fail | exact ret _
  have made (r j) : X.Sim (A.madeDigests st r j) (do
      match ← st.body r j with
      | .dealt o lv => st.digestsOf 0 0 (.inl o) lv
      | .signer δ d lv => st.digestsOf 1 δ (.inr d) lv
      | .signerFinal δ d lv _ => st.digestsOf 2 δ (.inr d) lv
      | _ => failure) := by
    unfold A.madeDigests; rw [body_bind]
    rcases st.got r j with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | exact fail | exact digestsOf h _ _ _ _
  match q with
  | 0 => exact ite (fun _ => sent _ _) fun _ => made _ _
  | 1 => exact ite (fun _ => sent _ _) fun _ => made _ _
  | 2 => exact ite (fun _ => sent _ _) fun _ => made _ _
theorem heads (r : ℕ) (a b : Role) : X.Sim (A.heads st X.val r a b) (pHeads st r a b) := by
  unfold A.heads pHeads
  dsimp only
  cases finalOf r a b
  · exact ite (fun _ => (ret _).bind fun _ => (ret _).bind fun _ => ret _)
      fun _ => ((delta h a).map _).bind fun _ => (ret _).bind fun _ => ret _
  · exact ite (fun _ => (ret _).bind fun _ => ((myDigests h _).map _).bind fun _ => ret _)
      fun _ => ((delta h a).map _).bind fun _ => ((myDigests h _).map _).bind fun _ => ret _
theorem take (r : ℕ) (j : Party) (inbox : Outbox G κ) : X.Sim (A.take st X.val r j inbox) (st.take r j inbox) := by
  rw [take_eq]; unfold A.take
  rcases inbox j with _ | (_ | _ | ⟨hd, b⟩) <;> try exact fail
  exact (check _).bind fun _ => (heads (st := st.keep r j b) h _ _ _).bind fun _ => (check _).bind fun _ => ret _
theorem took (r : ℕ) (j : Party) (inbox : Outbox G κ) {g : Body G × PState G κ → AProg G α}
    {f : Body G × PState G κ → PProg G κ α} (h' : ∀ b st', X.Has st' → X.Sim (g (b, st')) (f (b, st'))) :
    X.Sim (A.take st X.val r j inbox >>= g) (st.take r j inbox >>= f) :=
  (take h r j inbox).bind' (ends_take st X.val r j inbox) fun ⟨b, _⟩ ⟨_, e⟩ => by
    dsimp only at e; rw [e]; exact h' b _ h
theorem sendWith (r : ℕ) (ms : List (Party × Body G)) : X.Sim (A.sendWith st X.val r ms) (st.sendWith r ms) :=
  (mapM (fun _ => (heads h _ _ _).bind fun _ => ret _) ms).bind fun _ => ret _

theorem rhoOpening (j : Party) : X.Sim (lift (A.rhoOpening st X.val ext j)) (st.rhoOpening ext j) := by
  unfold A.rhoOpening PState.rhoOpening
  refine skip (.rhoPiece h j) ?_
  split_ifs
  · exact ret _
  · exact skip (.valuesAt h _) (macRho _ _ _)
theorem tOpening (M : Mat) (j : Party) : X.Sim (A.tOpening st X.val ext M j) (st.tOpening ext M j) :=
  (opt (.tPiece h M j)).bind fun _ => ite (fun _ => ret _) fun _ => skip (.valuesAt h _) ((macT _ _ _).map _)
theorem rhoNow : X.Sim (A.rhoNow st X.val ext) (st.rhoNow ext) := by
  have : st.rhoNow ext = pRhoSent st (st.me + 1) >>= fun v => pRhoSent st (st.me + 2) >>= fun u => st.takeRho ext v u := by
    simp only [PState.rhoNow, PState.rhoReceived, pRhoSent, bind_assoc, pure_bind]; rfl
  rw [this]
  exact (opt (.rhoSent _)).bind fun _ => (opt (.rhoSent _)).bind fun _ => skip (.valuesAt h _) <|
    (macRho _ _ _).bind fun _ => (check _).bind fun _ => skip (.rhoPiece h _) <| skip (.rhoPiece h _) <| ret _
theorem tNow (M : Mat) {g : Vec 6 Fq → AProg G α} {f : Vec 6 Fq → PProg G κ α} (h' : ∀ t, X.Sim (g t) (f t)) :
    X.Sim (A.tNow st X.val ext M >>= g) (st.tReceived >>= fun x => st.takeT ext M x.1 x.2 >>= f) := by
  have : (st.tReceived >>= fun x => st.takeT ext M x.1 x.2 >>= f) =
      (pTSent st (st.me + 1) >>= fun v => pTSent st (st.me + 2) >>= fun u => st.takeT ext M v u) >>= f := by
    simp only [PState.tReceived, pTSent, bind_assoc, pure_bind]; rfl
  rw [this]
  refine bind ((opt (.tSent _)).bind fun v => (opt (.tSent _)).bind fun u => ?_) h'
  rcases v with v | v
  · rcases u with u | u
    · exact fail
    · exact skip (.valuesAt h _) <| (macT _ _ _).bind fun _ => (check _).bind fun _ => (opt (.tPiece h _ _)).bind fun _ =>
        (opt (.tPiece h _ _)).bind fun _ => ret _
  · exact fail
theorem echoTo (ρ : Rho) (t : Vec 6 Fq) (i j : Party) : X.Sim (A.echoTo st X.val ρ t i j) (st.echoTo ρ t i j) :=
  skip (.valuesAt h _) ((opt (.piece h _)).bind fun _ => digest _ (.echo i) _)
theorem pieceHashOf (j : Party) : X.Sim (A.pieceHashOf st X.val j) (st.pieceHashOf j) :=
  skip (.valuesAt h _) ((opt (.piece h _)).bind fun _ => digest _ .hashSalt _)
theorem takeAll (r : ℕ) (inbox : Outbox G κ) (js : List Party) {g : PState G κ → AProg G α} {f : PState G κ → PProg G κ α}
    (h' : ∀ st', X.Has st' → X.Sim (g st') (f st')) :
    X.Sim (A.takeAll st X.val r inbox js >>= g) (js.foldlM (fun st j => do pure (← st.take r j inbox).2) st >>= f) := by
  induction js generalizing st with
  | nil => exact (ret _).bind' (Ends.pure (P := (· = st)) rfl) fun _ e => e ▸ h' st h
  | cons j js ih =>
    simp only [A.takeAll, List.foldlM_cons, bind_assoc, pure_bind]
    exact took h r j inbox fun _ _ h => ih h

/-! ## The rounds -/
theorem round₃ (inbox : Outbox G κ) : X.Sim (A.round₃ st X.val inbox) (st.round₃ inbox) := by
  unfold A.round₃ PState.round₃
  refine ite (fun _ => ?_) fun _ => ite (fun _ => ?_) fun _ => ?_
  · exact (check _).bind fun _ => took h _ _ _ fun _ _ h => (dealerFinal₁ h).bind fun _ => (sendWith h _ _).bind fun _ => ret _
  · exact (check _).bind fun _ => took h _ _ _ fun _ _ h => (firstFinal₀ h).bind fun _ => (sendWith h _ _).bind fun _ => ret _
  · exact (check _).bind fun _ => took h _ _ _ fun _ _ h => took h _ _ _ fun _ _ h => (secondFinal₀ h).bind fun _ =>
      (secondFinal₁ h).bind fun _ => (opt .dealtTwoAtE₂).bind fun _ => skip (.digits h 2) <| skip (.seedPiece h 1) <|
      (held h _ _).bind fun _ => (prove h _ _ _ _ _ _ _).bind fun ⟨_, _⟩ => (sendWith h _ _).bind fun _ => ret _
theorem round₄ (inbox : Outbox G κ) : X.Sim (A.round₄ st X.val inbox) (st.round₄ inbox) := by
  unfold A.round₄ PState.round₄
  refine ite (fun _ => ?_) fun _ => ite (fun _ => ?_) fun _ => ?_
  · refine (check _).bind fun _ => took h _ _ _ fun b _ h => ?_
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact fail
    exact (dealerFinal₁ h).bind fun _ => (check _).bind fun _ => (dealerFinal₂ h).bind fun _ =>
      (sendWith h _ _).bind fun _ => ret _
  · refine (check _).bind fun _ => took h _ _ _ fun b _ h => ?_
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact fail
    exact (firstFinal₀ h).bind fun _ => (check _).bind fun _ => (firstFinal₂ h).bind fun _ =>
      (sendWith h _ _).bind fun _ => ret _
  · refine (check _).bind fun _ => took h _ _ _ fun b _ h => took h _ _ _ fun b' _ h => ?_
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact fail
    rcases b' with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact fail
    exact (secondFinal₀ h).bind fun _ => (check _).bind fun _ => (secondFinal₁ h).bind fun _ => (check _).bind fun _ => ret _
theorem openRho : X.Sim (A.openRho st X.val ext) (do
    let ms ← st.others.mapM fun j => do pure (j, Body.rho (← st.rhoOpening ext j))
    pure (← st.sendWith 5 ms, { st with stage := 6 })) :=
  (mapM (fun _ => (rhoOpening h _).bind fun _ => ret _) _).bind fun _ => (sendWith h _ _).bind fun _ => ret _
theorem round₅ (inbox : Outbox G κ) : X.Sim (A.round₅ st X.val ext inbox) (st.round₅ ext inbox) := by
  unfold A.round₅ PState.round₅
  refine ite (fun _ => ?_) fun _ => ite (fun _ => ?_) fun _ => ?_
  · refine (check _).bind fun _ => took h _ _ _ fun b _ h => ?_
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact fail
    exact (dealerFinal₂ h).bind fun _ => (check _).bind fun _ => ret _
  · refine (check _).bind fun _ => took h _ _ _ fun b _ h => ?_
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact fail
    exact (firstFinal₂ h).bind fun _ => (check _).bind fun _ => openRho h
  · exact (check _).bind fun _ => openRho h
variable (expandA : Rho → Mat)
theorem round₆ (inbox : Outbox G κ) : X.Sim (A.round₆ st X.val ext expandA inbox) (st.round₆ ext expandA inbox) := by
  unfold A.round₆ PState.round₆
  refine ite (fun _ => ?_) fun _ => ?_
  · exact (check _).bind fun _ => took h _ _ _ fun _ _ h => took h _ _ _ fun _ _ h => (rhoNow h).bind fun _ =>
      (mapM (fun _ => (rhoOpening h _).bind fun _ => (tOpening h _ _).bind fun _ => ret _) _).bind fun _ =>
      (sendWith h _ _).bind fun _ => ret _
  · exact (check _).bind fun _ => took h _ _ _ fun _ _ h => ret _
theorem round₇ (inbox : Outbox G κ) : X.Sim (A.round₇ st X.val ext expandA inbox) (st.round₇ ext expandA inbox) := by
  unfold A.round₇ PState.round₇
  refine ite (fun _ => ?_) fun _ => ?_
  · exact (check _).bind fun _ => ret _
  · exact (check _).bind fun _ => took h _ _ _ fun _ _ h => (rhoNow h).bind fun _ =>
      (mapM (fun _ => (tOpening h _ _).bind fun _ => ret _) _).bind fun _ => (sendWith h _ _).bind fun _ => ret _
theorem round₈ (inbox : Outbox G κ) : X.Sim (A.round₈ st X.val ext expandA inbox) (st.round₈ ext expandA inbox) :=
  (check _).bind fun _ => takeAll h _ _ _ fun _ h => (rhoNow h).bind fun _ => tNow h _ fun _ =>
    (mapM (fun _ => (echoTo h _ _ _ _).bind fun _ => (pieceHashOf h _).bind fun _ => ret _) _).bind fun _ =>
    (sendWith h _ _).bind fun _ => ret _
theorem last (inbox : Outbox G κ) : X.Sim (A.last st X.val ext expandA inbox) (st.last ext expandA inbox) :=
  (check _).bind fun _ => takeAll h _ _ _ fun _ h => (rhoNow h).bind fun _ => tNow h _ fun _ =>
    (opt (.seen _)).bind fun ⟨_, _⟩ => (opt (.seen _)).bind fun ⟨_, _⟩ => (echoTo h _ _ _ _).bind fun _ =>
    (check _).bind fun _ => (echoTo h _ _ _ _).bind fun _ => (check _).bind fun _ => (check _).bind fun _ =>
    (opt (.piece h _)).bind fun _ => (opt (.piece h _)).bind fun _ => ret _
/-- A step from round 3 on. -/
theorem step (h3 : 3 ≤ st.stage) (inbox : Outbox G κ) :
    X.Sim (A.step st X.val ext expandA inbox) (st.step ext expandA inbox) := by
  unfold A.step PState.step
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h3
  rw [hn]
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  exacts [round₃ h _, round₄ h _, round₅ h _, round₆ h _ _, round₇ h _ _, round₈ h _ _, last h _ _, fail]
end Site.Sim

end Nunatak.Engine.Keygen.Couple

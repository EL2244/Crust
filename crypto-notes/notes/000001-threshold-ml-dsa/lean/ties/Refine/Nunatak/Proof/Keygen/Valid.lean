import Refine.Nunatak.Proof.Keygen.Bodies
/-! # The calls that a party asks, and their bytes

A party whose kept bodies fit asks only valid calls, on any answers, and on valid calls the bytes that the crate hashes name
the call. -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Function Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen

section Calls
variable {G : FieldQ} {κ : Kem} {α β : Type}

/-! ## Valid calls -/

/-- Pairs of a point and a digest. -/
def Pairs : List (ChainItem G) → Prop
  | [] => True
  | .pt _ :: .dg _ :: r => Pairs r
  | _ => False
/-- The first digest alone, or the first digest, the first bytes of its stream and the second digest, then pairs. -/
def ChainShape : List (ChainItem G) → Prop
  | [.dg _] => True
  | .dg _ :: .pre _ :: .dg _ :: r => Pairs r
  | _ => False
/-- Valid, over any field. -/
def Proper : Call G κ → Prop
  | .sha _ b₀ b₁ => ∀ j : Party, (b₀ j).2.length = 2 - j.val ∧ (b₁ j).length = j.val
  | .digest _ (.statement _ p x) => x.isLeft = decide (p = 0)
  | .digest _ (.level _ p i v) => i ≠ 0 ∧ ∀ k : Fin 128, levelCount p (i.val - 1) ≤ k.val → v k = 0
  | .chain _ h => ChainShape h
  | _ => True
def Allowed : PCall G κ → Prop
  | .oracle x => Proper x
  | _ => True
/-- On all answers the program draws nothing, asks calls that meet V alone, and its result meets P. -/
def Asks {Q : Type} {R : Q → Type} (V : Q → Prop) (P : α → Prop) : Prog Q R (Option α) → Prop
  | .ret a => ∀ x ∈ a, P x
  | .draw .. => False
  | .ask x k => V x ∧ ∀ r, Asks V P (k r)
theorem Asks.agree {Q : Type} {R : Q → Type} {V : Q → Prop} {P : α → Prop} {p : Prog Q R (Option α)} (h : Asks V P p)
    {A A' : (x : Q) → R x} (e : ∀ x, V x → A x = A' x) : answered A p = answered A' p ∧ ∀ a ∈ answered A p, P a := by
  induction p with
  | ret a => exact ⟨rfl, h⟩
  | draw l k ih => exact h.elim
  | ask x k ih => simpa only [answered, ← e x h.1] using ih _ (h.2 (A x))
theorem Asks.bind {Q : Type} {R : Q → Type} {V : Q → Prop} {P : α → Prop} {P' : β → Prop} {p : Prog Q R (Option α)}
    {f : Option α → Prog Q R (Option β)} (h : Asks V P p) (hf : ∀ o, (∀ a ∈ o, P a) → Asks V P' (f o)) : Asks V P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact h.elim
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Asks.noDraw {Q : Type} {R : Q → Type} {V : Q → Prop} {P : α → Prop} {p : Prog Q R (Option α)} (h : Asks V P p) :
    NoDraw p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact h
  | ask x k ih => exact fun r => ih r (h.2 r)
/-- The party's program asks valid calls alone, and its result meets P. -/
def Only (prog : PProg G κ α) (P : α → Prop) : Prop := Asks Allowed P prog.run
def Safe (prog : PProg G κ α) : Prop := Only prog fun _ => True
/-- **Answers that agree on the allowed calls give one result.** -/
theorem Only.agree {prog : PProg G κ α} {P} (h : Only prog P) {A A' : (x : PCall G κ) → x.Reply}
    (e : ∀ x, Allowed x → A x = A' x) : answered A prog.run = answered A' prog.run ∧ ∀ a ∈ answered A prog.run, P a :=
  Asks.agree h e
theorem Safe.agree {prog : PProg G κ α} (h : Safe prog) {A A' : (x : PCall G κ) → x.Reply}
    (e : ∀ x, Allowed x → A x = A' x) : answered A prog.run = answered A' prog.run := (Only.agree h e).1
theorem Only.pure {a : α} {P : α → Prop} (h : P a) : Only (pure a : PProg G κ α) P := fun _ e => Option.some.inj e ▸ h
theorem Only.failure {P : α → Prop} : Only (failure : PProg G κ α) P := fun _ e => by cases e
theorem Only.bind {x : PProg G κ α} {f : α → PProg G κ β} {P Q} (h : Only x P) (hf : ∀ a, P a → Only (f a) Q) :
    Only (x >>= f) Q := Asks.bind h fun o ho => by
  cases o with
  | none => exact Only.failure (κ := κ)
  | some a => exact hf a (ho a rfl)
theorem Only.mono {x : PProg G κ α} {P Q : α → Prop} (h : Only x P) (i : ∀ a, P a → Q a) : Only x Q := by
  simpa only [bind_pure] using h.bind fun a p => .pure (i a p)
theorem Only.safe {x : PProg G κ α} {P} (h : Only x P) : Safe x := h.mono fun _ _ => trivial
theorem Safe.then {x : PProg G κ α} {f : α → PProg G κ β} {Q} (h : Safe x) (hf : ∀ a, Only (f a) Q) : Only (x >>= f) Q :=
  Only.bind h fun a _ => hf a
theorem Safe.pure {a : α} : Safe (pure a : PProg G κ α) := Only.pure trivial
theorem Safe.failure : Safe (failure : PProg G κ α) := Only.failure
theorem Safe.bind {x : PProg G κ α} {f : α → PProg G κ β} (h : Safe x) (hf : ∀ a, Safe (f a)) : Safe (x >>= f) := h.then hf
theorem Safe.map {x : PProg G κ α} (f : α → β) (h : Safe x) : Safe (f <$> x) := by
  rw [← bind_pure_comp]; exact h.bind fun _ => .pure
theorem Safe.mapM {γ : Type} {f : γ → PProg G κ β} (l : List γ) (h : ∀ c, Safe (f c)) : Safe (l.mapM f) := by
  induction l with
  | nil => exact .pure
  | cons c l ih => rw [List.mapM_cons]; exact (h c).bind fun _ => ih.bind fun _ => .pure
theorem safe_kem {x : PCall G κ} (h : Allowed x) : Safe (Nunatak.Engine.Keygen.kem x) := ⟨h, fun _ _ _ => trivial⟩
theorem safe_ask {x : Call G κ} (h : Proper x) : Safe (ask x) := ⟨h, fun _ _ _ => trivial⟩
theorem only_need (b : Prop) : Only (need b : PProg G κ Unit) fun _ => b := by
  unfold need
  split
  exacts [.pure ‹_›, .failure]
theorem safe_need (b : Prop) : Safe (need b : PProg G κ Unit) := (only_need b).safe

/-! ## The programs of a party -/

/-- The levels of the body are zero past their counts. -/
def BodyFits (b : Body G) : Prop := ∀ lv, b.levels = some lv → LevelsFit lv.1 lv.2
theorem BodyFits.dealt {o} {lv : Levels G} (b : BodyFits (.dealt o lv)) : LevelsFit 0 lv := b (0, lv) rfl
theorem BodyFits.signer {δ d} {lv : Levels G} (b : BodyFits (.signer δ d lv)) : LevelsFit 1 lv := b (1, lv) rfl
theorem BodyFits.signerFinal {δ d f} {lv : Levels G} (b : BodyFits (.signerFinal δ d lv f)) : LevelsFit 2 lv := b (2, lv) rfl
/-- The bodies that the party kept fit. -/
def KeptFit (st : PState G κ) : Prop := ∀ r j, ∀ b ∈ st.got r j, BodyFits b
/-- The kept bodies fit, and before round 2 the broadcasts of round 0 have their counts of keys. -/
def Fit (st : PState G κ) : Prop := KeptFit st ∧ (st.stage = 2 → ∀ j : Party, ∃ h ∈ st.heard₀ j, h.2.length = 2 - j.val)
theorem fit_init (me roles fresh) : Fit (PState.init me roles fresh : PState G κ) :=
  ⟨fun _ _ _ e => (by cases e), fun e => by cases e⟩
theorem KeptFit.keep {st : PState G κ} (h : KeptFit st) (r j) {b : Body G} (hb : BodyFits b) : KeptFit (st.keep r j b) := by
  intro r' j' b' e
  simp only [PState.keep, update_apply, Option.mem_def] at e
  split at e
  · rw [update_apply] at e
    split at e
    exacts [Option.some.inj e ▸ hb, h _ _ _ e]
  · exact h _ _ _ e
variable (st : PState G κ) (ext : Over)
theorem safe_valuesAt (p) : Safe (st.valuesAt p) := safe_kem (by exact True.intro)
theorem safe_values (K) : Safe (st.values K) := safe_kem (by exact True.intro)
theorem safe_expect (box l) : Safe (st.expect box l) := safe_need _
variable {st} in
theorem only_body (h : KeptFit st) (r j) : Only (st.body r j) BodyFits := by
  unfold PState.body
  split
  exacts [.pure (h r j _ ‹_›), .failure]
theorem safe_body (r j) : Safe (st.body r j) := by
  unfold PState.body
  split
  exacts [.pure, .failure]
theorem safe_digits (K) : Safe (st.digits K) := (safe_values ..).bind fun _ => .pure
theorem safe_dealtOne : Safe st.dealtOne := (safe_values ..).bind fun _ => .pure
theorem safe_seedPiece (K) : Safe (st.seedPiece K) := (safe_values ..).bind fun _ => .pure
theorem safe_dealtTwoAtD : Safe st.dealtTwoAtD :=
  (safe_digits ..).bind fun _ => (safe_digits ..).bind fun _ => (safe_dealtOne _).bind fun _ => .pure
theorem safe_dealtTwoAtE₂ : Safe st.dealtTwoAtE₂ := (safe_body ..).bind fun _ => by split; exacts [.pure, .failure]
theorem safe_held (K o) : Safe (st.held K o) := (safe_values ..).bind fun _ => safe_ask (by exact True.intro)
theorem safe_dOneAtE₂ : Safe st.dOneAtE₂ := (safe_body ..).bind fun _ => by split; exacts [.pure, .failure]
theorem safe_dTwoAtE₁ : Safe st.dTwoAtE₁ := (safe_body ..).bind fun _ => by split; exacts [.pure, .failure]
theorem safe_dOneAtE₁ : Safe st.dOneAtE₁ :=
  (safe_dealtOne _).bind fun _ => (safe_digits ..).bind fun _ => (safe_seedPiece ..).bind fun _ => .pure
theorem safe_dTwoAtE₂ : Safe st.dTwoAtE₂ :=
  (safe_dealtTwoAtE₂ _).bind fun _ => (safe_digits ..).bind fun _ => (safe_seedPiece ..).bind fun _ => .pure
theorem safe_pieceCAt : Safe st.pieceCAt := by
  unfold PState.pieceCAt
  split
  exacts [(safe_dOneAtE₁ _).bind fun _ => (safe_dTwoAtE₁ _).bind fun _ => (safe_digits ..).bind fun _ => .pure,
    (safe_dOneAtE₂ _).bind fun _ => (safe_dTwoAtE₂ _).bind fun _ => (safe_digits ..).bind fun _ => .pure]
theorem safe_piece (p) : Safe (st.piece p) := by
  unfold PState.piece
  split
  exacts [safe_pieceCAt _, safe_seedPiece ..]
theorem safe_saltOf (p δ) : Safe (st.saltOf p δ) := (safe_values ..).bind fun _ => by
  dsimp only
  split
  exacts [.pure, safe_ask (by exact True.intro)]
theorem safe_streamOf (p) : Safe (st.streamOf p) := (safe_values ..).bind fun _ => .pure
theorem safe_pvOf (p) : Safe (st.pvOf p) := (safe_values ..).bind fun _ => .pure
theorem safe_coinsOf (g) : Safe (st.coinsOf g) := by
  unfold PState.coinsOf
  refine Safe.bind (safe_ask True.intro) fun (_, _, _) => ?_
  iterate 5 refine Safe.bind (safe_ask True.intro) fun _ => ?_
  exact .pure
theorem safe_prove (p u l₁ v l₂ δ) {stmt : Dealt ⊕ ModPair} (k : stmt.isLeft = decide (p = 0)) :
    Safe (st.prove p u l₁ v l₂ δ stmt) := by
  unfold PState.prove
  refine (safe_saltOf ..).bind fun _ => (safe_streamOf ..).bind fun _ => (safe_pvOf ..).bind fun _ =>
    (safe_ask (by exact k)).bind fun _ => (safe_ask (by exact True.intro)).bind fun (_, _, _) => ?_
  iterate 4 refine (safe_ask (by exact ⟨by decide, fun _ h => if_neg (not_lt.2 h)⟩)).bind fun _ => (safe_ask (by exact True.intro)).bind fun _ => ?_
  exact (safe_ask (by exact ⟨by decide, fun _ h => if_neg (not_lt.2 h)⟩)).bind fun _ => .pure
theorem safe_final₁ (p u l g) : Safe (st.final₁ p u l g) :=
  (safe_coinsOf ..).bind fun (_, _) => (safe_streamOf ..).bind fun _ => .pure
theorem safe_digestsOf (p δ) {stmt : Dealt ⊕ ModPair} (k : stmt.isLeft = decide (p = 0)) {lv : Levels G} (h : LevelsFit p lv) :
    Safe (st.digestsOf p δ stmt lv) :=
  (safe_saltOf ..).bind fun _ => (safe_ask (by exact k)).bind fun _ => (safe_ask (by exact ⟨by decide, h 0⟩)).bind fun _ =>
    (safe_ask (by exact ⟨by decide, h 1⟩)).bind fun _ => (safe_ask (by exact ⟨by decide, h 2⟩)).bind fun _ => (safe_ask (by exact ⟨by decide, h 3⟩)).bind fun _ =>
    (safe_ask (by exact ⟨by decide, h 4⟩)).bind fun _ => .pure
theorem safe_final₂ (p v l δ) {stmt : Dealt ⊕ ModPair} (k : stmt.isLeft = decide (p = 0)) {lv : Levels G}
    (h : LevelsFit p lv) : Safe (st.final₂ p v l δ stmt lv) :=
  (safe_digestsOf _ _ _ k h).bind fun _ => (safe_coinsOf ..).bind fun (_, _) => (safe_pvOf ..).bind fun _ => .pure
theorem safe_delta (r) : Safe (st.delta r) := by
  unfold PState.delta
  repeat' first
    | with_reducible exact Safe.pure
    | with_reducible exact Safe.failure
    | with_reducible exact safe_dealtOne _
    | with_reducible exact safe_dealtTwoAtD _
    | with_reducible exact safe_dealtTwoAtE₂ _
    | with_reducible exact safe_held ..
    | with_reducible exact safe_body ..
    | with_reducible refine Safe.bind ?_ fun _ => ?_
    | split
theorem safe_dealerFinal₁ : Safe st.dealerFinal₁ := (safe_body ..).bind fun _ => by
  split; exacts [(safe_dealtOne _).bind fun _ => (safe_seedPiece ..).bind fun _ => safe_final₁ .., .failure]
theorem safe_dealerFinal₂ : Safe st.dealerFinal₂ := (safe_body ..).bind fun _ => by
  split; exacts [(safe_dealtTwoAtD _).bind fun _ => (safe_seedPiece ..).bind fun _ => safe_final₁ .., .failure]
theorem safe_firstFinal₀ : Safe st.firstFinal₀ := (safe_body ..).bind fun _ => by
  split; exacts [(safe_digits ..).bind fun _ => (safe_dealtOne _).bind fun _ => safe_final₁ .., .failure]
theorem safe_rhoPiece (p) : Safe (st.rhoPiece ext p) := by
  unfold PState.rhoPiece
  split
  exacts [.pure, (safe_valuesAt ..).bind fun _ => .pure]
theorem safe_tPiece (A p) : Safe (st.tPiece ext A p) := by
  unfold PState.tPiece
  split
  exacts [.pure, (safe_piece ..).bind fun _ => .pure]
theorem safe_rhoOpening (j) : Safe (st.rhoOpening ext j) := (safe_rhoPiece ..).bind fun _ => by
  split; exacts [.pure, (safe_valuesAt ..).bind fun _ => safe_ask (by exact True.intro)]
theorem safe_tOpening (A j) : Safe (st.tOpening ext A j) := (safe_tPiece ..).bind fun _ => by
  split; exacts [.pure, (safe_valuesAt ..).bind fun _ => (safe_ask (by exact True.intro)).map _]
theorem safe_takeRho (v h) : Safe (st.takeRho ext v h) :=
  (safe_valuesAt ..).bind fun _ => (safe_ask (by exact True.intro)).bind fun _ => (safe_need _).bind fun _ =>
    (safe_rhoPiece ..).bind fun _ => (safe_rhoPiece ..).bind fun _ => .pure
theorem safe_takeT (A v h) : Safe (st.takeT ext A v h) := by
  unfold PState.takeT
  split
  · split
    · exact (safe_valuesAt ..).bind fun _ => (safe_ask (by exact True.intro)).bind fun _ => (safe_need _).bind fun _ =>
        (safe_tPiece ..).bind fun _ => (safe_tPiece ..).bind fun _ => .pure
    · exact .failure
  · exact .failure
theorem safe_rhoReceived : Safe st.rhoReceived := by
  unfold PState.rhoReceived
  dsimp only
  repeat' first
    | with_reducible exact Safe.pure
    | with_reducible exact Safe.failure
    | with_reducible exact safe_body ..
    | with_reducible refine Safe.bind ?_ fun _ => ?_
    | split
theorem safe_tReceived : Safe st.tReceived := by
  unfold PState.tReceived
  dsimp only
  repeat' first
    | with_reducible exact Safe.pure
    | with_reducible exact Safe.failure
    | with_reducible exact safe_body ..
    | with_reducible refine Safe.bind ?_ fun _ => ?_
    | split
theorem safe_rhoNow : Safe (st.rhoNow ext) := (safe_rhoReceived _).bind fun (_, _) => safe_takeRho ..
theorem safe_echoTo (ρ t i j) : Safe (st.echoTo ρ t i j) :=
  (safe_valuesAt ..).bind fun _ => (safe_piece ..).bind fun _ => safe_ask (by exact True.intro)
theorem safe_pieceHashOf (j) : Safe (st.pieceHashOf j) :=
  (safe_valuesAt ..).bind fun _ => (safe_piece ..).bind fun _ => safe_ask (by exact True.intro)
theorem safe_shared (cs j) : Safe (st.shared cs j) := by
  unfold PState.shared
  repeat' first
    | with_reducible exact Safe.pure
    | with_reducible exact Safe.failure
    | (with_reducible refine safe_kem ?_); exact True.intro
    | with_reducible refine Safe.bind ?_ fun _ => ?_
    | split
variable {st} (h : KeptFit st)
include h
theorem safe_firstFinal₂ : Safe st.firstFinal₂ := (only_body h ..).bind fun _ b => by
  split; exacts [(safe_digits ..).bind fun _ => safe_final₂ _ _ _ _ _ rfl b.signerFinal, Safe.failure]
theorem safe_secondFinal₀ : Safe st.secondFinal₀ := (only_body h ..).bind fun _ b => by
  split; exacts [(safe_digits ..).bind fun _ => safe_final₂ _ _ _ _ _ rfl b.dealt, Safe.failure]
theorem safe_secondFinal₁ : Safe st.secondFinal₁ := (only_body h ..).bind fun _ b => by
  split; exacts [(safe_digits ..).bind fun _ => safe_final₂ _ _ _ _ _ rfl b.signer, Safe.failure]
theorem safe_myDigests (p) : Safe (st.myDigests p) := by
  unfold PState.myDigests
  dsimp only
  split <;> split <;> refine (only_body h ..).bind fun _ b => ?_ <;> split <;> refine (?_ : Safe _) <;> first
    | with_reducible exact Safe.pure
    | with_reducible exact Safe.failure
    | (with_reducible refine safe_digestsOf _ _ _ ?_ b.dealt); rfl
    | (with_reducible refine safe_digestsOf _ _ _ ?_ b.signer); rfl
    | (with_reducible refine safe_digestsOf _ _ _ ?_ b.signerFinal); rfl
theorem safe_headsTo (r j) : Safe (st.headsTo r j) := by
  unfold PState.headsTo
  dsimp only
  repeat' first
    | with_reducible exact Safe.pure
    | with_reducible exact Safe.failure
    | with_reducible exact (safe_delta ..).map _
    | with_reducible exact (safe_myDigests h _).map _
    | with_reducible refine Safe.bind ?_ fun _ => ?_
    | split
theorem only_take (r j box) : Only (st.take r j box) fun y => KeptFit y.2 := by
  unfold PState.take
  split
  swap; exact .failure
  refine (only_need _).bind fun _ b => ?_
  have k := h.keep r j b
  dsimp only
  split <;> refine Safe.then (by first | exact .pure | exact (safe_delta ..).map _) fun _ => ?_ <;> split <;>
    exact Safe.then (by first | exact .pure | exact (safe_myDigests k _).map _) fun _ => (safe_need _).then fun _ => .pure k
theorem safe_sendWith (r ms) : Safe (st.sendWith r ms) :=
  (Safe.mapM _ fun _ => (safe_headsTo h ..).bind fun _ => .pure).bind fun _ => .pure
theorem only_takes (r box) (l : List Party) :
    Only (l.foldlM (fun st j => do pure (← st.take r j box).2) st) KeptFit := by
  induction l generalizing st with
  | nil => exact .pure h
  | cons j l ih =>
    rw [List.foldlM_cons]
    exact Only.bind ((only_take h ..).bind fun _ y => .pure y) fun _ y => ih y

/-! ## The rounds -/

theorem fit_later (box : Outbox G κ) {n : ℕ} (e : n ≠ 2) : Fit (box, { st with stage := n }).2 := ⟨h, fun x => absurd x e⟩
theorem only_round₀ : Only st.round₀ fun o => Fit o.2 := by
  unfold PState.round₀
  exact Safe.then (Safe.mapM _ fun _ => safe_kem True.intro) fun _ => .pure ⟨h, fun x => by cases x⟩
theorem only_round₁ (box) : Only (st.round₁ box) fun o => Fit o.2 := by
  unfold PState.round₁
  refine (safe_expect ..).then fun _ => (only_need _).bind fun _ b => Safe.then (Safe.mapM _ fun _ => ?_) fun _ =>
    .pure ⟨h, fun _ => b⟩
  split
  exacts [(safe_kem (by exact True.intro)).bind fun _ => .pure, .failure]
theorem only_round₂ (heard : ∀ j : Party, ∃ h ∈ st.heard₀ j, h.2.length = 2 - j.val) (box) :
    Only (st.round₂ box) fun o => Fit o.2 := by
  unfold PState.round₂
  refine (safe_expect ..).then fun _ => (only_need _).bind fun _ b => (safe_shared ..).then fun _ => (safe_shared ..).then
    fun _ => Safe.then ?_ fun _ => (safe_kem (by exact True.intro)).then fun _ => (safe_kem (by exact True.intro)).then fun _ => ?_
  · refine safe_ask fun j => ?_
    obtain ⟨x, ex, lx⟩ := heard j
    obtain ⟨c, ec, lc⟩ := b j
    dsimp only at ec ⊢
    rw [ec, Option.mem_def.1 ex]
    exact ⟨lx, lc⟩
  dsimp only
  split
  · exact (safe_digits ..).then fun _ => (safe_digits ..).then fun _ => (safe_dealtOne _).then fun _ =>
      (safe_prove _ _ _ _ _ _ _ (by rfl)).then fun (_, _) => (safe_sendWith (by exact h) ..).then fun _ => .pure ⟨h, fun x => by cases x⟩
  split
  · exact (safe_dealtOne _).then fun _ => (safe_digits ..).then fun _ => (safe_seedPiece ..).then fun _ =>
      (safe_held ..).then fun _ => (safe_prove _ _ _ _ _ _ _ (by rfl)).then fun (_, _) => (safe_sendWith (by exact h) ..).then fun _ =>
      .pure ⟨h, fun x => by cases x⟩
  · exact .pure ⟨h, fun x => by cases x⟩
theorem only_round₃ (box) : Only (st.round₃ box) fun o => Fit o.2 := by
  unfold PState.round₃
  dsimp only
  split
  · exact (safe_expect ..).then fun _ => (only_take h ..).bind fun (_, _) k => (safe_dealerFinal₁ _).then fun _ =>
      (safe_sendWith k ..).then fun _ => .pure (fit_later k _ (by decide))
  split
  · exact (safe_expect ..).then fun _ => (only_take h ..).bind fun (_, _) k => (safe_firstFinal₀ _).then fun _ =>
      (safe_sendWith k ..).then fun _ => .pure (fit_later k _ (by decide))
  · exact (safe_expect ..).then fun _ => (only_take h ..).bind fun (_, _) k => (only_take k ..).bind fun (_, _) k =>
      (safe_secondFinal₀ k).then fun _ => (safe_secondFinal₁ k).then fun _ => (safe_dealtTwoAtE₂ _).then fun _ =>
      (safe_digits ..).then fun _ => (safe_seedPiece ..).then fun _ => (safe_held ..).then fun _ =>
      (safe_prove _ _ _ _ _ _ _ (by rfl)).then fun (_, _) => (safe_sendWith k ..).then fun _ => .pure (fit_later k _ (by decide))
theorem only_round₄ (box) : Only (st.round₄ box) fun o => Fit o.2 := by
  unfold PState.round₄
  dsimp only
  split
  · refine (safe_expect ..).then fun _ => (only_take h ..).bind fun (_, _) k => Safe.pure.then fun _ => ?_
    split
    exacts [(safe_dealerFinal₁ _).then fun _ => (safe_need _).then fun _ => (safe_dealerFinal₂ _).then fun _ =>
      (safe_sendWith k ..).then fun _ => .pure (fit_later k _ (by decide)), .failure]
  split
  · refine (safe_expect ..).then fun _ => (only_take h ..).bind fun (_, _) k => Safe.pure.then fun _ => ?_
    split
    exacts [(safe_firstFinal₀ _).then fun _ => (safe_need _).then fun _ => (safe_firstFinal₂ k).then fun _ =>
      (safe_sendWith k ..).then fun _ => .pure (fit_later k _ (by decide)), .failure]
  · refine (safe_expect ..).then fun _ => (only_take h ..).bind fun (_, _) k => (only_take k ..).bind fun (_, _) k =>
      Safe.pure.then fun _ => ?_
    split
    swap; exact .failure
    refine Safe.pure.then fun _ => ?_
    split
    exacts [(safe_secondFinal₀ k).then fun _ => (safe_need _).then fun _ => (safe_secondFinal₁ k).then fun _ =>
      (safe_need _).then fun _ => .pure (fit_later k _ (by decide)), .failure]
theorem only_rho : Only (do
    let ms ← st.others.mapM fun j => do pure (j, Body.rho (← st.rhoOpening ext j))
    pure (← st.sendWith 5 ms, { st with stage := 6 })) fun o => Fit o.2 :=
  (Safe.mapM _ fun _ => (safe_rhoOpening ..).bind fun _ => .pure).then fun _ => (safe_sendWith h ..).then fun _ =>
    .pure (fit_later h _ (by decide))
theorem only_round₅ (box) : Only (st.round₅ ext box) fun o => Fit o.2 := by
  unfold PState.round₅
  dsimp only
  split
  · refine (safe_expect ..).then fun _ => (only_take h ..).bind fun (_, _) k => Safe.pure.then fun _ => ?_
    split
    exacts [(safe_dealerFinal₂ _).then fun _ => (safe_need _).then fun _ => .pure (fit_later k _ (by decide)), .failure]
  split
  · refine (safe_expect ..).then fun _ => (only_take h ..).bind fun (_, _) k => Safe.pure.then fun _ => ?_
    split
    exacts [(safe_firstFinal₂ k).then fun _ => (safe_need _).then fun _ => (Only.pure k).bind fun _ k => only_rho ext k,
      (Only.failure (P := KeptFit)).bind fun _ k => only_rho ext k]
  · exact (safe_expect ..).then fun _ => (Only.pure h).bind fun _ k => only_rho ext k
variable (expand : Rho → Mat)
theorem only_round₆ (box) : Only (st.round₆ ext expand box) fun o => Fit o.2 := by
  unfold PState.round₆
  dsimp only
  split
  · exact (safe_expect ..).then fun _ => (only_take h ..).bind fun (_, _) k => (only_take k ..).bind fun (_, _) k =>
      (safe_rhoNow ..).then fun _ => (Safe.mapM _ fun _ => (safe_rhoOpening ..).bind fun _ => (safe_tOpening ..).bind
        fun _ => .pure).then fun _ => (safe_sendWith k ..).then fun _ => .pure (fit_later k _ (by decide))
  · exact (safe_expect ..).then fun _ => (only_take h ..).bind fun (_, _) k => .pure (fit_later k _ (by decide))
theorem only_round₇ (box) : Only (st.round₇ ext expand box) fun o => Fit o.2 := by
  unfold PState.round₇
  split
  · exact (safe_expect ..).then fun _ => .pure (fit_later h _ (by decide))
  · exact (safe_expect ..).then fun _ => (only_take h ..).bind fun (_, _) k => (safe_rhoNow ..).then fun _ =>
      (Safe.mapM _ fun _ => (safe_tOpening ..).bind fun _ => .pure).then fun _ => (safe_sendWith k ..).then fun _ =>
      .pure (fit_later k _ (by decide))
theorem only_round₈ (box) : Only (st.round₈ ext expand box) fun o => Fit o.2 :=
  (safe_expect ..).then fun _ => (only_takes h ..).bind fun _ k => (safe_rhoNow ..).then fun _ =>
    (safe_tReceived _).then fun (_, _) => (safe_takeT ..).then fun _ => (Safe.mapM _ fun _ => (safe_echoTo ..).bind fun _ =>
      (safe_pieceHashOf ..).bind fun _ => .pure).then fun _ => (safe_sendWith k ..).then fun _ =>
      .pure (fit_later k _ (by decide))
theorem only_last (box) : Only (st.last ext expand box) fun o => Fit o.2 := by
  unfold PState.last
  refine (safe_expect ..).then fun _ => (only_takes h ..).bind fun s k => (safe_rhoNow ..).then fun _ =>
    (safe_tReceived _).then fun (_, _) => (safe_takeT ..).then fun _ => ?_
  have seen (j : Party) : Safe (do
      let .echo e s ← s.body 8 j | failure
      pure (e, s) : PProg G κ (Str64 × Str64)) := (safe_body ..).bind fun _ => by split; exacts [.pure, .failure]
  exact (seen _).then fun (_, _) => (seen _).then fun (_, _) => (safe_echoTo ..).then fun _ => (safe_need _).then fun _ =>
    (safe_echoTo ..).then fun _ => (safe_need _).then fun _ => (safe_need _).then fun _ => (safe_piece ..).then fun _ =>
    (safe_piece ..).then fun _ => .pure ⟨k, fun x => by cases x⟩
omit h in
/-- **A step asks valid calls alone, and the state fits after it.** -/
theorem only_step (h : Fit st) (box) : Only (st.step ext expand box) fun o => Fit o.2 := by
  unfold PState.step
  split
  exacts [only_round₀ h.1, only_round₁ h.1 _, only_round₂ h.1 (h.2 ‹_›) _, only_round₃ h.1 _, only_round₄ h.1 _,
    only_round₅ ext h.1 _, only_round₆ ext h.1 expand _, only_round₇ ext h.1 expand _, only_round₈ ext h.1 expand _,
    only_last ext h.1 expand _, .failure]
end Calls

variable {H : Hashes} {st : State H}
theorem pairs_cases {l : List (ChainItem field)} (h : Pairs l) :
    l = [] ∨ ∃ (x : FqE) (g : Str64) (r : List (ChainItem field)), l = .pt x :: .dg g :: r ∧ Pairs r := by
  unfold Pairs at h
  split at h
  exacts [.inl rfl, .inr ⟨_, _, _, rfl, h⟩, h.elim]
theorem shape_cases {l : List (ChainItem field)} (h : ChainShape l) :
    (∃ g, l = [.dg g]) ∨ ∃ g w g' r, l = .dg g :: .pre w :: .dg g' :: r ∧ Pairs r := by
  unfold ChainShape at h
  split at h
  exacts [.inl ⟨_, rfl⟩, .inr ⟨_, _, _, _, rfl, h⟩, h.elim]
theorem pairs_more (n : ℕ) {r : List (ChainItem field)} (l : r.length ≤ n) (h : Pairs r) :
    (∀ x g, Pairs (r ++ [.pt x, .dg g])) ∧ ∀ c, Shaped c → 1 < c.length → Shaped (c ++ r) := by
  induction n generalizing r with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 l)
    exact ⟨fun _ _ => True.intro, fun c s _ => by simpa using s⟩
  | succ n ih =>
    rcases pairs_cases h with rfl | ⟨x, g, r, rfl, pr⟩
    · exact ⟨fun _ _ => True.intro, fun c s _ => by simpa using s⟩
    · obtain ⟨a, b⟩ := ih (by simp at l; omega) pr
      exact ⟨a, fun c s k => by simpa using b _ (s.more x g k) (by simp)⟩
theorem shape_iff {l : List (ChainItem field)} : ChainShape l ↔ Shaped l := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases shape_cases h with ⟨g, rfl⟩ | ⟨g, w, g', r, rfl, pr⟩
    exacts [.first g, (pairs_more _ le_rfl pr).2 _ (.second g w g') (by simp)]
  · induction h with
    | first g => exact True.intro
    | second g w g' => exact True.intro
    | more x g _ k ih =>
      rcases shape_cases ih with ⟨_, rfl⟩ | ⟨_, _, _, r, rfl, pr⟩
      exacts [absurd k (by simp), (pairs_more _ le_rfl pr).1 x g]
theorem proper_iff {x : Call field (kem H)} : Proper x ↔ Valid x := by
  rcases x with _ | ⟨_, _ | _ | _ | _ | _⟩ | _ | _ | _ | _
  all_goals first | exact shape_iff | exact Iff.rfl
/-- **Answers that agree on the valid calls of the oracles and on all other calls give one result.** -/
theorem Only.valid {α : Type} {prog : Program H α} {P} (h : Only prog P) {A A' : (x : PCall field (kem H)) → x.Reply}
    (o : ∀ x, Valid x → A (.oracle x) = A' (.oracle x)) (e : ∀ x, (∀ y, x ≠ .oracle y) → A x = A' x) :
    answered A prog.run = answered A' prog.run ∧ ∀ a ∈ answered A prog.run, P a := h.agree fun x a => by
  cases x with
  | oracle y => exact o y (proper_iff.1 a)
  | _ => exact e _ fun _ n => by cases n
theorem safe_headsFrom (h : KeptFit st) (r j) : Safe (headsFrom st r j) := by
  unfold headsFrom
  dsimp only
  repeat' first
    | with_reducible exact Safe.pure
    | with_reducible exact Safe.failure
    | with_reducible exact (safe_delta ..).map _
    | with_reducible exact (safe_myDigests h _).map _
    | with_reducible refine Safe.bind ?_ fun _ => ?_
    | split
theorem safe_finalAt (h : KeptFit st) (p) : Safe (finalAt st p) := by
  unfold finalAt
  split
  exacts [safe_dealerFinal₁ _, safe_dealerFinal₂ _, safe_firstFinal₀ _, safe_firstFinal₂ h, safe_secondFinal₀ h,
    safe_secondFinal₁ h, .failure]
theorem safe_ownT (ρ) : Safe (ownT H st ρ) := (safe_tPiece ..).bind fun _ => (safe_tPiece ..).bind fun _ => .pure
theorem safe_wholeT (ρ) : Safe (wholeT H st ρ) := (safe_tReceived _).bind fun (_, _) => safe_takeT ..
/-- A body that is read from bytes fits. -/
theorem readBody_fits {ρ r i j x b} (h : readBody ρ r i j x = some b) : BodyFits b := by
  unfold readBody at h
  intro lv e
  split at h <;> (try split_ifs at h) <;>
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_map, Option.map_eq_some_iff,
      Option.some.injEq] at h
  all_goals first
    | (subst h; cases e)
    | (obtain ⟨_, -, rfl⟩ := h; cases e)
    | (obtain ⟨_, -, _, z, rfl⟩ := h; cases e; exact readLevels_trimmed z)
    | (obtain ⟨_, -, _, z, _, -, rfl⟩ := h; cases e; exact readLevels_trimmed z)
theorem inbox_fits {ρ r i j x} : BodyFits ((readBody ρ r i j x).getD (.rho 0)) := by
  cases e : readBody ρ r i j x with
  | none => exact fun _ x => by cases x
  | some b => exact readBody_fits e

end Refine.Nunatak.Keygen

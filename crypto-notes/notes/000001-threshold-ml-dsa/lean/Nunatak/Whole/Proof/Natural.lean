import Nunatak.Whole.Proof.Bytes
import Nunatak.Whole.Proof.Tools
import Nunatak.Engine.Proof.Wire.Top
/-! # The second stage under a host of the outer calls

The batches and the stage with no batch pass the outer calls on, so a host of these calls may stand above or below them.
The byte game with random bytes is a draw of the key, the first stage, and the batches. -/
noncomputable section
namespace Nunatak.Whole
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {F : Field₂} {M : EtaMac} {L : ℕ} {O O' σ α : Type} {RO : O → Type} {RO' : O' → Type}

/-- The verdict of the stock verifier under a fixed hash. -/
def verdict (H : Bytes → Out) (k : PK) (m : Bytes) (s : Sig) : Prop :=
  fixed (fun e : Empty => (e.elim : Unit)) (accepts (fun x => pure (H x)) 55 k m s) = PMF.pure True
theorem accepts_pure {Q : Type} {R : Q → Type} (H : Bytes → Out) (k : PK) (m : Bytes) (s : Sig) :
    (accepts (fun x => pure (H x)) 55 k m s : Prog Q R Prop) = pure (verdict H k m s) := by
  obtain ⟨P, hP⟩ : ∃ P : Prop, ∀ (Q : Type) (R : Q → Type), (accepts (fun x => pure (H x)) 55 k m s : Prog Q R Prop) = pure P :=
    ⟨_, fun _ _ => rfl⟩
  rw [verdict, hP, hP]
  congr 1
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · rw [eq_true h]; rfl
  · by_contra n
    have e : PMF.pure P True = PMF.pure True True := congrFun (congrArg DFunLike.coe h) True
    rw [eq_false n] at e
    simp at e

section Batches
variable [EarlyRule] (c : Party) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out)
  (expandA : Rho → Mat) (C : Wire.Code F M L)
/-- The answers below the batches. -/
abbrev Below (RO : O → Type) (F : Field₂) (M : EtaMac) (L : ℕ) :=
  Two (Two (Two RO (Read.Reply F M L)) (Call.Reply F M)) Wire.Hash.Reply
/-- The call for a read under the honest pair's key. -/
def readAt (x : Read) : Prog _ (Below RO F M L) (Read.Reply F M L x) := call (R := Below RO F M L) (.inl (.inl (.inr x)))
/-- The calls of the engine's oracles. -/
def liftOn : (y : (World.plain H expandA).Q ⊕ Call F M) →
    Prog _ (Below RO F M L) (Two (World.plain H expandA).R (Call.Reply F M) y)
  | .inl e => Empty.elim e
  | .inr y => call (R := Below RO F M L) (.inl (.inr y))
/-- The host of the batches. -/
def hostOn (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey) :=
  Wire.host C (Wire.hook (.plain H expandA) (corrupt c) Fw (liftOn (RO := RO) (L := L) H expandA)
      (fun _ s => readAt (.inl s)) a s piece keys) (fun y => call (R := Below RO F M L) (.inr y))
    (fun p name i j => if p = c then readAt (.inr (name, i, j)) else pure ((Fw (keys p) name).2 i j)) a.2 (corrupt c) piece
/-- The same with the outer calls passed on. -/
def bothOn (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey) :
    (x : O ⊕ BatchCall F M (.plain H expandA)) → (RState F M × RandState F M) × Prop →
      Prog _ (Below RO F M L) (Two RO (BatchReply F M (.plain H expandA)) x × (RState F M × RandState F M) × Prop)
  | .inl y, u => (·, u) <$> call (R := Below RO F M L) (.inl (.inl (.inl y)))
  | .inr y, u => hostOn c Fw H expandA C a s piece keys y u
/-- What the batches give of their last state. -/
def ends (r : α × (RState F M × RandState F M) × Prop) : α × List (Bytes × Option Sig) × Prop :=
  (r.1, r.2.1.2.proto.log, Bad r.2.1.1 ∨ r.2.2)
/-- The win of the byte game, or a fault of a read. -/
def won (strong : Bool) (k : PK) (r : ((Bytes × Sig) × List (Bytes × Option Sig) × Prop) × Prop) : Prop :=
  (verdict H k r.1.1.1 r.1.1.2 ∧ if strong then (r.1.1.1, some r.1.1.2) ∉ r.1.2.1 else r.1.1.1 ∉ r.1.2.1.map Prod.fst) ∨
    r.1.2.2 ∨ r.2
theorem batches_eq (a s piece keys) (p : Prog (O ⊕ BatchCall F M (.plain H expandA)) (Two RO (BatchReply F M _)) α) :
    batches c Fw H expandA C a s piece keys p = aside (ν F M) (aside Wire.Hash.ν
      (ends <$> p.serve (bothOn c Fw H expandA C a s piece keys) ((RState.init F M, RandState.init), False))) := by
  unfold batches
  dsimp only
  refine congrArg _ (congrArg _ ?_)
  rw [← bind_pure_comp]
  congr 2
  funext x u
  rcases x with y | y
  · rfl
  · simp only [bothOn, hostOn]
    congr 2
theorem hook_still {W : World} {Q₁ Q τ : Type} {R₁ : Q₁ → Type} {R : Q → Type} {K : (x : Q₁) → τ → Prog Q R (R₁ x × τ)}
    (cr : Corruption) (Fw : PairKey → Sid → Wire.Record F M L) {lift₁ lift seed₁ seed}
    (hl : ∀ y t, (lift₁ y).serve K t = (·, t) <$> lift y) (hs : ∀ p s t, (seed₁ p s).serve K t = (·, t) <$> seed p s)
    (a s piece keys) (t : τ) :
    Follows (Wire.hook W cr Fw lift₁ seed₁ a s piece keys) (Wire.hook W cr Fw lift seed a s piece keys) K fun st => (st, t) where
  ora y st := by simp only [Wire.hook, serve_map, hl, Functor.map_map, up]
  hiddenKeys _ := rfl
  src p rq sd st := by
    simp only [Wire.hook]; split
    · simp only [serve_map, hs, Functor.map_map, up]
    · rfl
  sign x st := by
    simp only [Wire.hook, serve_map, Wire.via_still (fun y t => hl (.inl y) t), Functor.map_map, up]
  settle _ _ _ _ _ := rfl
theorem hostOn_serve (K : (x : O) → σ → Prog O' RO' (RO x × σ)) (a s piece keys x u) (t : σ) :
    (hostOn (RO := RO) c Fw H expandA C a s piece keys x u).serve (beside (beside (beside K))) t =
      (·, t) <$> hostOn (RO := RO') c Fw H expandA C a s piece keys x u := by
  obtain ⟨⟨z, st⟩, f⟩ := u
  refine Wire.host_serve C (abs := fun st => (st, t)) (fun _ _ => rfl) (fun p nm i j t => ?_)
    (hook_still _ _ (fun y t => ?_) (fun p s t => rfl) a s piece keys t) a.2 (corrupt c) piece x z st f
  · split <;> rfl
  · rcases y with e | y
    · exact Empty.elim e
    · rfl
/-- A host of the outer calls may stand below the batches or above them. -/
theorem batches_serve (K : (x : O) → σ → Prog O' RO' (RO x × σ)) (a s piece keys)
    (p : Prog (O ⊕ BatchCall F M (.plain H expandA)) (Two RO (BatchReply F M _)) α) (t : σ) :
    Prod.fst <$> (batches c Fw H expandA C a s piece keys p).serve (beside K) t =
      batches c Fw H expandA C a s piece keys (Prod.fst <$> p.serve (beside K) t) := by
  rw [batches_eq, batches_eq, aside_serve, aside_serve, ← aside_map, ← aside_map]
  congr 2
  rw [serve_map, serve_map, serve_serve_pair, serve_serve_pair]
  have e := serve_abs (h := fun x (u : ((RState F M × RandState F M) × Prop) × σ) => (fun r => (r.1.1, r.1.2, r.2)) <$>
      (bothOn (RO := RO) c Fw H expandA C a s piece keys x u.1).serve (beside (beside (beside K))) u.2)
    (h' := fun x (u : σ × (RState F M × RandState F M) × Prop) => (fun r => (r.1.1, r.1.2, r.2)) <$>
      (beside K x u.1).serve (bothOn (RO := RO') c Fw H expandA C a s piece keys) u.2) Prod.swap ?_ p
    (((RState.init F M, RandState.init), False), t)
  · simp only [Prod.swap_prod_mk] at e
    rw [← e]
    simp only [Functor.map_map]
    rfl
  · rintro (y | y) ⟨u, t⟩
    · simp only [bothOn, beside, serve_map, serve_call, serve_via, serve_still, via_via, via_call, Functor.map_map]
      rfl
    · simp only [bothOn, beside, serve_map, serve_call, hostOn_serve, Functor.map_map]
      rfl
omit [EarlyRule] in
/-- The same for the stage with no batch. -/
theorem alone_serve (K : (x : O) → σ → Prog O' RO' (RO x × σ))
    (p : Prog (O ⊕ BatchCall F M (.plain H expandA)) (Two RO (BatchReply F M _)) α) (t : σ) :
    (alone H expandA p).serve K t = alone H expandA (p.serve (beside K) t) := by
  unfold alone
  dsimp only
  rw [aside_serve, aside_serve, serve_via, via_serve]
  congr 3
  funext x t
  rcases x with y | (e | y) | y | ⟨x, hx⟩ | _ | _
  · simp only [beside, serve_call, via_via, via_call]
  · exact Empty.elim e
  all_goals rfl
/-- A second stage with no call leaves the batches at their start. -/
theorem batches_shut (a s piece keys) {U : Empty → Type} (q : Prog Empty U α) :
    batches (RO := RO) c Fw H expandA C a s piece keys (shut q) = (·, [], False) <$> shut q := by
  rw [batches_eq, shut_serve, Functor.map_map, ← bind_pure_comp, aside_shut, aside_shut, ← bind_pure_comp]
  congr 1; funext r
  rw [aside_pure, aside_pure]
  congr 1
  simp [ends, Bad, RState.init, RandState.init]

variable (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
/-- Reads under the honest pair's key from calls for all bytes at a name. -/
def readOne : (x : O ⊕ Read) → Prop → Prog (O ⊕ Sid) (Two RO fun _ => Raw L) (Two RO (Read.Reply F M L) x × Prop)
  | .inl y, f => (·, f) <$> call (R := Two RO fun _ => Raw L) (.inl y)
  | .inr (.inl s), f => (fun v => readSeed e e' f v.1) <$> call (R := Two RO fun _ => Raw L) (.inr s)
  | .inr (.inr x), f => (fun v => (v.2 x.2.1 x.2.2, f)) <$> call (R := Two RO fun _ => Raw L) (.inr x.1)
/-- The batches on a program with no outer call, with the honest pair's bytes random. -/
def second (strong : Bool) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey)
    (q : Prog (BatchCall F M (.plain H expandA)) (BatchReply F M _) (Bytes × Sig)) : Prog Empty (fun _ => Unit) Prop :=
  aside (fun _ => unif (Raw L)) (won H strong (.of a (image a.2 s)) <$> (batches c Fw H expandA C a s piece keys
    (q.via fun y => call (R := Two (fun _ : Empty => Unit) (BatchReply F M _)) (.inr y))).serve (readOne e e') False)
/-- A record of the honest pair, as a call of the byte game for the key that `c` lacks. -/
def rename {Y : Type} : (y : Empty ⊕ Sid) →
    Prog (Empty ⊕ Party × Sid) (Two (fun _ => Unit) fun _ => Y) (Two (fun _ => Unit) (fun _ => Y) y)
  | .inl e => e.elim
  | .inr s => call (R := Two (fun _ : Empty => Unit) fun _ : Party × Sid => Y) (.inr (c, s))
/-- A read under the honest pair's key, as a call for a seed or a pad of the key that `c` lacks. -/
def toSplit : (y : Empty ⊕ Read) → Prog ((Empty ⊕ Labels.PadAt) ⊕ Party × Sid)
    (Two (Two (fun _ => Unit) fun _ => Fin L → Fin 256) fun _ => Seed F M) (Two (fun _ => Unit) (Read.Reply F M L) y)
  | .inl e => e.elim
  | .inr (.inl s) => call (R := Two (Two (fun _ => Unit) fun _ => Fin L → Fin 256) fun _ => Seed F M) (.inr (c, s))
  | .inr (.inr x) => call (R := Two (Two (fun _ => Unit) fun _ => Fin L → Fin 256) fun _ => Seed F M) (.inl (.inr (c, x)))
omit [EarlyRule] in
theorem aside_rename {Y : Type} [Fintype Y] [Nonempty Y] (P : Prog (Empty ⊕ Sid) (Two (fun _ => Unit) fun _ => Y) α) :
    aside (fun _ => unif Y) (P.via (rename c)) = aside (fun _ => unif Y) P := by
  unfold aside
  rw [serve_via]
  have e := serve_abs (h := fun y (T : Party × Sid → Option Y) => (rename c y).serve (keeps fun _ => unif Y) T)
    (h' := keeps fun _ : Sid => unif Y) (fun T s => T (c, s)) ?_ P fun _ => none
  · rw [← e, Functor.map_map]
  · rintro (e | s) T
    · exact e.elim
    · rcases h : T (c, s) with _ | v
      · simp only [rename, serve_call, keeps, h, Functor.map_map]
        congr 1; funext v; congr 1; funext s'
        by_cases e : s' = s
        · subst e; simp
        · simp [update_apply, e]
      · simp only [rename, serve_call, keeps, h, map_pure]
theorem play_congr {W : World} {Q : Type} {R : Q → Type} (cr : Corruption) (C : Wire.Code F M L) (Fw) {lift lift' hash hash'}
    {seed seed' : Party → Sid → Prog Q R (Seed F M)} {pad pad'} (hl : lift = lift') (hh : hash = hash')
    (hs : ∀ p, hiddenKey cr p → seed p = seed' p) (hp : ∀ p, hiddenKey cr p → pad p = pad' p) (strong : Bool) (B) :
    Wire.play W cr C Fw lift hash seed pad strong B = Wire.play W cr C Fw lift' hash' seed' pad' strong B := by
  subst hl hh
  have e1 : Wire.hook W cr Fw lift seed = Wire.hook W cr Fw lift seed' := by
    funext a s piece keys
    unfold Wire.hook
    congr 1
    funext p rq sd st
    split
    · rw [hs p ‹_›]
    · rfl
  have e2 : ∀ p name i j x, (if hiddenKey cr p then pad p name i j else x) = if hiddenKey cr p then pad' p name i j else x := by
    intro p name i j x
    split
    · rw [hp p ‹_›]
    · rfl
  simp only [Wire.play, e1, e2]
/-- **The byte game with random bytes**: the key, the first stage, and the batches. -/
theorem open_eq (strong : Bool) (B : Wire.Forger F M (.plain H expandA)) :
    rawGame e e' (.plain H expandA) (corrupt c) C Fw strong B = (do
      let a ← (World.plain H expandA).matrix; let s ← sample Stock.key
      let (named, keys, x) ← B.first (a, image a.2 s)
      second c Fw H expandA C e e' strong a s (Keygen.idealPieces c s named) keys (B.rest x)) := by
  have hid : ∀ p, hiddenKey (corrupt c) p ↔ p = c := fun p => ⟨fun h => h rfl, fun h _ => h⟩
  let P := aside (ν F M) (aside Wire.Hash.ν (Wire.play (.plain H expandA) (corrupt c) C Fw
    (liftOn (RO := fun _ : Empty => Unit) (L := L) H expandA) (fun y => call (Sum.inr y))
    (fun _ s => readAt (.inl s)) (fun _ name i j => readAt (.inr (name, i, j))) strong B))
  have e1 : Labels.splitProg (.plain H expandA) (corrupt c) C Fw strong B = P.via (toSplit c) := by
    simp only [P, Wire.via_aside, Wire.play_via, Labels.splitProg]
    congr 2
    refine play_congr _ _ _ (funext fun y => ?_) rfl (fun p hp => ?_) (fun p hp => ?_) strong B
    · rcases y with e | y
      · exact Empty.elim e
      · rfl
    · rw [(hid p).1 hp]; rfl
    · rw [(hid p).1 hp]; rfl
  have e2 : (P.via (toSplit c)).serve (fromRaw e e') False = (P.serve (readOne e e') False).via (rename c) := by
    rw [serve_via, via_serve]
    congr 1; funext y f
    rcases y with y | y | y
    · exact y.elim
    all_goals rfl
  rw [rawGame, e1]
  refine (congrArg (fun p => aside _ (_ <$> p)) e2).trans ?_
  rw [← via_map, aside_rename]
  have sh : ∀ {α : Type} (p : Prog Empty (fun _ => Unit) α) (g) (f : α → Prog _ (Below (fun _ : Empty => Unit) F M L) Prop),
      aside (fun _ => unif (Raw L)) ((fun r => r.1 ∨ r.2) <$>
        (aside (ν F M) (aside Wire.Hash.ν (p.via g >>= f))).serve (readOne e e') False) =
        p >>= fun a => aside (fun _ => unif (Raw L)) ((fun r => r.1 ∨ r.2) <$>
          (aside (ν F M) (aside Wire.Hash.ν (f a))).serve (readOne e e') False) := fun p g f => by
    rw [via_eq_shut p g, aside_shut, aside_shut, serve_seq, shut_serve, bind_map_left, map_bind, aside_shut, shut_self]
  simp only [P]
  unfold Wire.play
  refine (sh _ _ _).trans (congrArg _ (funext fun a => ?_))
  refine (sh (sample Stock.key) (fun e => Empty.elim e) _).trans (congrArg _ (funext fun s => ?_))
  refine (sh _ _ _).trans (congrArg _ (funext fun ⟨named, keys, x⟩ => ?_))
  have ea : ∀ k m σ, (accepts (World.plain H expandA).hash 55 k m σ).via
      (fun y => liftOn (RO := fun _ : Empty => Unit) (F := F) (M := M) (L := L) H expandA (.inl y)) = pure (verdict H k m σ) :=
    fun k m σ => congrArg (Prog.via _) (accepts_pure H k m σ)
  have fin : ∀ {β : Type} (p : Prog _ (Below (fun _ : Empty => Unit) F M L) β) (f : β → Prop) (g : β → _) (h : _ → Prop),
      (∀ b (x : Prop), (f b ∨ x) = h (g b, x)) → aside (fun _ => unif (Raw L)) ((fun r => r.1 ∨ r.2) <$>
        (aside (ν F M) (aside Wire.Hash.ν (p >>= fun b => pure (f b)))).serve (readOne e e') False) =
      aside (fun _ => unif (Raw L)) (h <$> (aside (ν F M) (aside Wire.Hash.ν
        ((g : β → (Bytes × Sig) × List (Bytes × Option Sig) × Prop) <$> p))).serve (readOne e e') False) := fun p f g h i => by
    simp only [bind_pure_comp, aside_map, serve_map, Functor.map_map, i]
  simp only [second, batches_eq, serve_via, serve_call, bothOn, ea, pure_bind, hid]
  exact fin _ _ _ _ fun b x => by simp only [won, ends, or_assoc]
end Batches
end Nunatak.Whole

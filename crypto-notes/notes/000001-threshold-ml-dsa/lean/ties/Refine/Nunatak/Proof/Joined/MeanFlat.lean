import Refine.Nunatak.Proof.Joined.MeanRuns
/-! # The model's run with the three families of oracles as calls -/
noncomputable section
namespace Refine.Nunatak.Joined
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (B32 PairKey Sid ν RState RandState)
open _root_.Nunatak.Whole (Raw Agree BatchCall BatchReply corrupt piecesOf keyOf refusal beside bothOn ends won verdict pairRead
  Below aside_serve aside_map keeps_inl batches_eq alone_serve accepts_pure handed pairKeys after outer)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
open Refine.Nunatak.Code (Output sigOf)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

theorem aside_up {O Z α β : Type} {RO : O → Type} {RZ : Z → Type} (ν : (z : Z) → PMF (RZ z)) (p : Prog O RO α)
    (f : α → Prog (O ⊕ Z) (Two RO RZ) β) :
    aside ν ((p.via fun z => call (R := Two RO RZ) (.inl z)) >>= f) = p >>= fun a => aside ν (f a) := by
  simp only [aside, serve_seq, keeps_inl, bind_map_left, _root_.map_bind]
theorem then_pure {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} {K : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} {s s' a}
    (e : p.serve K s = pure (a, s')) (f : α → Prog Q R β) : (p >>= f).serve K s = (f a).serve K s' := by rw [serve_seq, e, pure_bind]
variable {B : Keygen.Hashes}
abbrev KCall (B : Keygen.Hashes) := Nunatak.Engine.Keygen.Call field (kem B)
abbrev Mid (B : Keygen.Hashes) := Two (Nunatak.Engine.Keygen.Call.Reply (G := field) (κ := kem B))
  (Nunatak.Engine.Call.Reply gfField etaMac)
abbrev Low (B : Keygen.Hashes) := Prog ((KCall B ⊕ Nunatak.Engine.Call gfField etaMac) ⊕ Whole.Hash)
  (Two (Mid B) Nunatak.Engine.Wire.Hash.Reply)
def twice {α : Type} (p : Low B α) : Prog (KCall B) Nunatak.Engine.Keygen.Call.Reply α :=
  aside (ν gfField etaMac) (aside Nunatak.Engine.Wire.Hash.ν p)
def up {α : Type} (p : Prog (KCall B) Nunatak.Engine.Keygen.Call.Reply α) : Low B α :=
  (p.via fun z => call (R := Mid B) (.inl z)).via fun z => call (R := Two (Mid B) Nunatak.Engine.Wire.Hash.Reply) (.inl z)
theorem twice_up {α β : Type} (p : Prog (KCall B) _ α) (f : α → Low B β) : twice (up p >>= f) = p >>= fun a => twice (f a) := by
  unfold twice up; rw [aside_up, aside_up]
theorem twice_map {α β : Type} (f : α → β) (p : Low B α) : twice (f <$> p) = f <$> twice p := by
  unfold twice; rw [aside_map, aside_map]

variable (D : Whole.Outside) (F : Prf B) (c : Party) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F)
  (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
def keysAt (rs : Held B) (k : ℕ) : Party → PairKey := fun p => (if p = c + 1 then linkAt c rs k (c + 2) else linkAt c rs k (c + 1)).getD 0
def probe (rs : Held B) (k : ℕ) : Prop := (recAt F c rs k (c + 1) c 0).map Prod.fst ≠ (recAt F c rs k (c + 2) c 0).map Prod.fst
/-- The batches on the shares u and v, above the reads. -/
def inner {α : Type} (rs : Held B) (k : ℕ) (u v : Nunatak.Engine.Keygen.Share) (p : Batches B α) :=
  letI := EarlyRule.specified
  ends <$> p.serve (bothOn c D.Fw H expandA (crateCode h) u.key.1 (keyOf (piecesOf c u v)) (piecesOf c u v) (keysAt c rs k))
    ((RState.init gfField etaMac, RandState.init), False)
def below {α : Type} (rs : Held B) (k : ℕ) (u v : Nunatak.Engine.Keygen.Share) (p : Batches B α) :
    Low B (((α × List (Bytes × Option Sig) × Prop) × Prop) × Held B) :=
  ((inner D c h rs k u v p).serve (beside (beside (pairRead (X := Runs B) c e e' k))) (probe F c rs k)).serve
    (beside (beside (real F c g))) rs
theorem serve_handed {α : Type} (rs k u v) (p : Batches B α) :
    (@handed _ _ _ (Runs B) c e e' D.Fw EarlyRule.specified H expandA (crateCode h) _ k u v p).serve (real F c g) rs =
      twice (below D F c e e' h g rs k u v p) := by
  letI := EarlyRule.specified
  unfold handed
  refine (then_pure (a := keysAt c rs k) (s' := rs) rfl _).trans ((then_pure (serve_bytes F c g ..) _).trans
    ((then_pure (serve_bytes F c g ..) _).trans ?_))
  rw [batches_eq, aside_serve, aside_serve, aside_serve, aside_serve]
  rfl
/-- The answers with no batch, as calls. -/
def refusing : (x : KCall B ⊕ BatchCall gfField etaMac (.plain H expandA)) →
    Low B (Two Nunatak.Engine.Keygen.Call.Reply (BatchReply gfField etaMac (.plain H expandA)) x)
  | .inl y => call (R := Two (Mid B) Nunatak.Engine.Wire.Hash.Reply) (.inl (.inl y))
  | .inr (.inl (.inl e)) => Empty.elim e
  | .inr (.inl (.inr y)) => call (R := Two (Mid B) Nunatak.Engine.Wire.Hash.Reply) (.inl (.inr y))
  | .inr (.inr (.hash y)) => call (R := Two (Mid B) Nunatak.Engine.Wire.Hash.Reply) (.inr y)
  | .inr (.inr (.pass x _)) => pure (refusal x)
  | .inr (.inr (.part ..)) | .inr (.inr (.bytes ..)) => pure none
theorem serve_alone {α : Type} (rs) (p : Batches B α) : (_root_.Nunatak.Whole.alone H expandA p).serve (real F c g) rs =
    twice ((p.serve (beside (real F c g)) rs).via refusing) := by
  rw [alone_serve]
  unfold _root_.Nunatak.Whole.alone twice
  dsimp only
  congr 3
  funext x
  rcases x with y | (e | y) | y | ⟨x, hx⟩ | _ | _
  · rfl
  · exact Empty.elim e
  all_goals rfl
def said (r : Output × List Keygen.Game.Note × Batch.Books) : Bytes × Sig := (bytes r.1.msg.val, sigOf (bytes r.1.sig.val))
abbrev staged (A : Adversary B) (k : ℕ) (x : (toJoined c D.O.mac A).σ) (key : Key) (both : Bool) :=
  shut k (second c D.O.mac (A.rest x.1 key both) x.2 key both)
/-- What follows the first stage: whether the forger won, and whether a MAC of signing was forged with no slip, forged body or fault. -/
def tail (strong : Bool) (A : Adversary B) (k : ℕ) (x : (toJoined c D.O.mac A).σ) (rs : Held B) : Low B (Prop × Prop) :=
  match keptAt rs k (c + 1), keptAt rs k (c + 2) with
  | some u, some v => if Agree c expandA u v then
      (fun r => (won H strong (.of u.key.1 u.key.2) ((said r.1.1.1, r.1.1.2), r.1.2),
        r.1.1.1.2.2.notes.forged = true ∧ ¬ r.1.1.2.2 ∧ ¬ r.1.2)) <$> below D F c e e' h g rs k u v (staged D c A k x u.key true)
    else pure (True, False)
  | some u, none | none, some u => (fun r => (verdict H (.of u.key.1 u.key.2) (said r.1).1 (said r.1).2, False)) <$>
      ((staged D c A k x u.key false).serve (beside (real F c g)) rs).via refusing
  | none, none => pure (False, False)
def flat (strong : Bool) (A : Adversary B) : Low B (Prop × Prop) := do
  let r ← up ((toJoined c D.O.mac A).one.serve (real F c g) [])
  if r.1.1.1 ∈ r.1.2 then pure (False, False) else tail D F c e e' h g strong A r.1.1.1 r.1.1.2 r.2
theorem one_ne : c + 1 ≠ c := by revert c; decide
theorem two_ne : c + 2 ≠ c := by revert c; decide
theorem two_eq (A : Adversary B) (k x key both) : (toJoined c D.O.mac A).two k x key both = said <$> staged D c A k x key both := by
  unfold Nunatak.Whole.Forger.two staged shut
  rw [← via_map]
  exact congrArg₂ Prog.via (funext fun y => by cases y <;> rfl) rfl
theorem below_map {α β : Type} (f : α → β) (rs k u v) (p : Batches B α) : below D F c e e' h g rs k u v (f <$> p) =
    (fun r => (((f r.1.1.1, r.1.1.2), r.1.2), r.2)) <$> below D F c e e' h g rs k u v p := by
  simp only [below, inner, serve_map, Functor.map_map]; rfl
theorem outer_eq (strong) (A : Adversary B) : Prod.fst <$> (@outer _ _ _ (Runs B) c e e' D.Fw EarlyRule.specified H expandA (crateCode h)
    strong Set.univ (toJoined c D.O.mac A)).serve (real F c g) [] = twice (Prod.fst <$> flat D F c e e' h g strong A) := by
  unfold outer flat
  rw [serve_seq, _root_.map_bind, _root_.map_bind, twice_up]
  congr 1; funext r
  obtain ⟨⟨⟨k, x⟩, opened⟩, rs⟩ := r
  dsimp only
  by_cases o : k ∈ opened
  · rw [if_neg (by simp [o]), if_pos o]; rfl
  rw [if_pos ⟨trivial, o⟩, if_neg o]
  unfold after tail
  refine (congrArg (Prod.fst <$> ·) ((then_pure (serve_share F c g (one_ne c) ..) _).trans
    (then_pure (serve_share F c g (two_ne c) ..) _))).trans ?_
  rcases keptAt rs k (c + 1) with _ | u <;> rcases keptAt rs k (c + 2) with _ | v <;> dsimp only
  · rfl
  · simp only [serve_seq, serve_alone, accepts_pure, serve_pure, two_eq, serve_map, via_map, twice_map, _root_.map_bind, map_pure,
      bind_map_left, Functor.map_map, bind_pure_comp]
    erw [serve_alone, serve_map, via_map, twice_map, Functor.map_map]
  · simp only [serve_seq, serve_alone, accepts_pure, serve_pure, two_eq, serve_map, via_map, twice_map, _root_.map_bind, map_pure,
      bind_map_left, Functor.map_map, bind_pure_comp]
    erw [serve_alone, serve_map, via_map, twice_map, Functor.map_map]
  · split
    · simp only [serve_seq, serve_handed, accepts_pure, serve_pure, two_eq, below_map, twice_map, _root_.map_bind, map_pure,
        bind_map_left, Functor.map_map, bind_pure_comp, pure_bind]
      erw [serve_map, serve_handed, below_map, twice_map]
      simp only [Functor.map_map]
      rfl
    · rfl
/-- The same for the forgery alone. -/
def tail' (A : Adversary B) (k : ℕ) (x : (toJoined c D.O.mac A).σ) (opened : List ℕ) (rs : Held B) : Low B Prop :=
  match keptAt rs k (c + 1), keptAt rs k (c + 2) with
  | some u, some v => if k ∉ opened ∧ Agree c expandA u v then
      (fun r => r.1.1.1.2.2.notes.forged = true ∧ ¬ r.1.1.2.2 ∧ ¬ r.1.2) <$> below D F c e e' h g rs k u v (staged D c A k x u.key true)
    else pure False
  | _, _ => pure False
def flat' (A : Adversary B) : Low B Prop := do
  let r ← up ((toJoined c D.O.mac A).one.serve (real F c g) [])
  tail' D F c e e' h g A r.1.1.1 r.1.1.2 r.1.2 r.2
theorem forged_eq (A : Adversary B) : Prod.fst <$> (forged D c e e' h A).serve (real F c g) [] = twice (flat' D F c e e' h g A) := by
  unfold forged flat'
  dsimp only
  rw [serve_seq, _root_.map_bind, twice_up]
  congr 1; funext r
  obtain ⟨⟨⟨k, x⟩, opened⟩, rs⟩ := r
  unfold tail'
  refine (congrArg (Prod.fst <$> ·) ((then_pure (serve_share F c g (one_ne c) ..) _).trans
    (then_pure (serve_share F c g (two_ne c) ..) _))).trans ?_
  rcases keptAt rs k (c + 1) with _ | u <;> rcases keptAt rs k (c + 2) with _ | v <;> dsimp only
  · rfl
  · rfl
  · rfl
  · split
    · rw [serve_seq]
      erw [serve_handed]
      simp only [serve_pure, twice_map, _root_.map_bind, map_pure, bind_pure_comp, Functor.map_map]
      refine congrArg (fun p => _ <$> twice (below D F c e e' h g rs k u v p)) ?_
      exact congrArg₂ Prog.via (funext fun y => by cases y <;> rfl) rfl
    · rfl

end Refine.Nunatak.Joined

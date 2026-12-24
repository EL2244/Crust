import Nunatak.Whole.Proof.Natural
/-! # The hand-over under a host of the calls on runs

A host that answers the three reads of run `j` by those of run `k` of another family, and keeps its state, may stand above what
follows the first stage or below it. -/
noncomputable section
namespace Nunatak.Whole
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {L : ℕ} {X X' : Runs L} {σ α : Type}

/-- The host `K` passes the reads of run `j` on as reads of run `k`. -/
structure Passes (X X' : Runs L) (K : (x : X.O) → σ → Prog X'.O X'.RO (X.RO x × σ)) (j k : ℕ) : Prop where
  share : ∀ i s, (X.share j i).serve K s = (·, s) <$> X'.share k i
  bytes : ∀ i p x s, (X.bytes j i p x).serve K s = (·, s) <$> X'.bytes k i p x
  link : ∀ i s, (X.link j i).serve K s = (·, s) <$> X'.link k i

variable {K : (x : X.O) → σ → Prog X'.O X'.RO (X.RO x × σ)} {j k : ℕ} (h : Passes X X' K j k) (c : Party)
  (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out) (expandA : Rho → Mat)
  (C : Wire.Code F M L)
include h
theorem Passes.pairKeys (s : σ) : (pairKeys c j).serve K s = (·, s) <$> Whole.pairKeys (X := X') c k := by
  simp only [Whole.pairKeys, serve_seq, h.link, bind_map_left, serve_pure, map_bind, map_pure]
theorem Passes.pairRead (P : Prog (X.O ⊕ Read) (Two X.RO (Read.Reply F M L)) α) (f : Prop) (s : σ) :
    Prod.fst <$> (P.serve (pairRead c e e' j) f).serve K s =
      (Prod.fst <$> P.serve (beside K) s).serve (Whole.pairRead (X := X') c e e' k) f := by
  rw [serve_map, serve_serve_pair, serve_serve_pair]
  have := serve_abs (h := fun x (u : Prop × σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (Whole.pairRead c e e' j x u.1).serve K u.2)
    (h' := fun x (u : σ × Prop) => (fun r => (r.1.1, r.1.2, r.2)) <$>
      (beside K x u.1).serve (Whole.pairRead (X := X') c e e' k) u.2) Prod.swap ?_ P (f, s)
  · simp only [Prod.swap_prod_mk] at this
    rw [← this]
    simp only [Functor.map_map]
    rfl
  · rintro (y | y | ⟨y, i, n⟩) ⟨u, t⟩
    · simp only [Whole.pairRead, beside, serve_map, serve_call, serve_via, serve_still, via_self, Functor.map_map]
      rfl
    all_goals
      simp only [Whole.pairRead, beside, serve_map, serve_call, serve_seq, h.bytes, bind_map_left, serve_pure, map_bind, map_pure,
        Functor.map_map]
      rfl
variable [EarlyRule]
theorem Passes.handed (u v : Keygen.Share) (p : BothProg X F M (.plain H expandA) α) (s : σ) :
    Prod.fst <$> (handed c e e' Fw H expandA C j u v p).serve K s =
      Whole.handed (X := X') c e e' Fw H expandA C k u v (Prod.fst <$> p.serve (beside K) s) := by
  simp only [Whole.handed, serve_seq, h.pairKeys, h.bytes, bind_map_left, map_bind, h.pairRead, batches_serve]
omit h in
theorem after_eq (strong : Bool) (p : Nunatak.Key → Bool → BothProg X F M (.plain H expandA) (Bytes × Sig)) :
    after c e e' Fw H expandA C strong j p = (do
      let u ← X.share j (c + 1)
      let v ← X.share j (c + 2)
      match u, v with
      | some u, some v => if Agree c expandA u v then
          won H strong (.of u.key.1 u.key.2) <$> handed c e e' Fw H expandA C j u v (p u.key true) else pure True
      | some u, none | none, some u => (fun r => verdict H (.of u.key.1 u.key.2) r.1 r.2) <$> alone H expandA (p u.key false)
      | none, none => pure False) := by
  unfold after
  simp only [accepts_pure, pure_bind, ← bind_pure_comp]
  rfl
theorem Passes.after (strong : Bool) (p : Nunatak.Key → Bool → BothProg X F M (.plain H expandA) (Bytes × Sig)) (s : σ) :
    Prod.fst <$> (after c e e' Fw H expandA C strong j p).serve K s =
      Whole.after (X := X') c e e' Fw H expandA C strong k fun pk b => Prod.fst <$> (p pk b).serve (beside K) s := by
  simp only [after_eq, serve_seq, h.share, bind_map_left, map_bind]
  congr 1; funext u; congr 1; funext v
  have lone : ∀ u : Keygen.Share, Prod.fst <$> ((fun r => verdict H (.of u.key.1 u.key.2) r.1 r.2) <$>
      alone H expandA (p u.key false)).serve K s = (fun r => verdict H (.of u.key.1 u.key.2) r.1 r.2) <$>
      alone H expandA (Prod.fst <$> (p u.key false).serve (beside K) s) := fun u => by
    rw [serve_map, alone_serve]
    simp only [alone, via_map, aside_map, Functor.map_map]
  rcases u with _ | u <;> rcases v with _ | v
  · rfl
  · exact lone v
  · exact lone u
  · dsimp only
    split
    · rw [← h.handed, serve_map, Functor.map_map, Functor.map_map]
    · rfl
end Nunatak.Whole

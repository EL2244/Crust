import Nunatak.Whole.Signed.Witness.Opened
import Nunatak.Whole.Bound.Witness.Ended
/-! # The reads of the hand-over, in the game with signed broadcasts

A program that calls the oracles and reads shares, records and pair keys meets here the answers of the game with the binding. -/
noncomputable section
namespace Nunatak.Whole.Signed.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Signed (Scheme Said keyed hostBy)
open Nunatak.Whole.Bytes (Both)
open Nunatak.Whole.Bound (pairAt paired BindCall BindReply)
open Nunatak.Whole.Bound.Witness (real)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : FieldQ} {κ : Keygen.Kem} {Γ : Scheme} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (code : Party → Said κ → Bytes) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Engine.Wire.Record F M L)
  (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Name → Both L L' × KRec G) (expandA : Rho → Mat) (dg : Keygen.Signed.Digest G κ Γ) (dg' : Bind.Digest G κ)
  (H : Bytes → Out) (C : Engine.Wire.Code F M L)

/-- The calls of the oracles and the reads of the game with the binding, as calls of this game. The other asks are refused. -/
def up : (x : BindCall G κ L) → Prog (SignCall G κ Γ L) (SignReply G κ Γ L) (BindReply G κ L x)
  | .inl x => call (R := SignReply G κ Γ L) (.inl x)
  | .inr (.share k i) => ask (.share k i)
  | .inr (.batch k i p x) => ask (.batch k i p x)
  | .inr (.link k i) => ask (.link k i)
  | .inr (.start _) => pure ()
  | .inr (.deliver ..) | .inr (.opens ..) => pure none
/-- The asks that change a run. -/
def isActive : BindCall G κ L → Bool | .inr (.start _) | .inr (.deliver ..) | .inr (.opens ..) => true | _ => false
theorem up_serve (pk sg) {p : Bind.Adversary G κ (Raw L) α} (h : p.Calls isActive 0) (s : State G κ Γ L L') :
    (p.via up).serve (hostBy c code pk D nm Mac prf expandA dg sg) s =
      (fun y => (y.1, s)) <$> p.serve (real c D nm Mac prf expandA dg') (s.map (·.base)) := by
  have runs : (s.map (·.base)).map Bind.Run.run = s.map (·.run) := by rw [List.map_map]; rfl
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, map_bind]
    exact congrArg _ (funext fun b => ih b (h b))
  | hc x k ih =>
    have ih (r) := ih r ((h.2 r).mono (Nat.sub_le _ _))
    simp only [via_bind, via_call, serve_seq, serve_call, map_bind]
    rcases x with x | _ | _ | _ | _ | _ | _
    case inr.start | inr.deliver | inr.opens => exact absurd h.1 (by simp [isActive])
    · simp only [up, serve_call, hostBy, Keygen.Signed.pre, Bind.hostOn, bind_map_left, bind_assoc, Option.elim, map_pure, pure_bind, ih]
    all_goals
      simp only [up, ask, serve_call, hostBy, Keygen.Signed.pre, Bind.hostOn, pure_bind, Option.elim, map_pure, ih, runs]
theorem up_passes (k : ℕ) : Passes (paired G κ L c) (signed G κ Γ L c) (fun x (s : Unit) => (·, s) <$> up x) k k :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
theorem unread : Unread (paired G κ L c) isActive :=
  ⟨fun _ _ => .call_zero rfl 0, fun _ _ _ _ => .call_zero rfl 0, fun _ _ => Prog.Calls.map (.call_zero rfl 0)⟩
variable [EarlyRule]
/-- What follows the first stage, for a forger with no further call. -/
theorem after_up (strong : Bool) (k : ℕ) (out : Nunatak.Key → Bytes × Sig) (pk sg) (s : State G κ Γ L L') :
    (after (X := signed G κ Γ L c) c e e' Fw H expandA C strong k fun key _ => pure (out key)).serve
        (hostBy c code pk D nm Mac prf expandA dg sg) s =
      (fun y => (y.1, s)) <$> (after (X := paired G κ L c) c e e' Fw H expandA C strong k fun key _ => pure (out key)).serve
        (real c D nm Mac prf expandA dg') (s.map (·.base)) := by
  have a := (up_passes (G := G) (κ := κ) (Γ := Γ) c k).after c e e' Fw H expandA C strong (fun key _ => pure (out key)) ()
  rw [serve_still, Functor.map_map, id_map'] at a
  rw [← up_serve c code D nm Mac prf expandA dg dg' pk sg (after_calls c e e' Fw H expandA C (unread c) strong k
    (p := fun key _ => pure (out key)) fun _ _ => trivial), a]
  rfl
open Whole.Witness Delivery in
/-- After key generation, the network runs one batch and the five steps on `msg` through the hand-over of pair `k`, and plays the
corrupt party in its role on its own share and pair keys. The answer: the batch was delivered, and if the values of the three
seeds at its name pass both tests under a whole challenge, the output is their signature, the stock verifier accepts it, and the
log holds it. -/
def batchAndSign (k : ℕ) (roles : Roles) (n : B32) (msg : Bytes) (own : PState G κ) :
    Keygen.Signed.Adversary G κ Γ (Raw L) Prop := do
  let some u ← (signed G κ Γ L c).share k (c + 1) | pure False
  let some v ← (signed G κ Γ L c).share k (c + 2) | pure False
  let some w := own.kept | pure False
  let net := errandAt C (.plain H expandA) (corrupt c) Fw w.key w.pieces own.keys roles n msg
  let ((r, log, _), _) ← handed (X := signed G κ Γ L c) c e e' Fw H expandA C k u v
    (net.via fun x => call (R := Two (SignReply G κ Γ L) (BatchReply F M _)) (.inr x))
  let some (sd, true) := r.1 | pure False
  let some y ← (signed G κ Γ L c).bytes k (c + 1) c sd | pure False
  let seed (K : Piece) := if roles (lacking K) = c then Labels.seedOf e e' (Labels.streamsOf y.1)
    else seedOf F M (Engine.Wire.seeds Fw) own.keys roles K sd
  let X (K : Piece) := (seed K).nonce 0
  let P (K : Piece) := (seed K).attempt 0
  let s := keyOf (piecesOf c u v)
  pure (∀ J σ, PassesBoth ‹EarlyRule› H u.key.1 s (piecesOf c u v) roles J X P msg σ →
    Protocol.Whole (cOf H (fixedMu H (.of u.key.1 u.key.2) msg) (highBitsOf u.key.1.2 X P)) →
    r.2 = some σ ∧ verdict H (.of u.key.1 u.key.2) msg σ ∧ (msg, some σ) ∈ log)
theorem handed_up (k : ℕ) (u v : Share) (q : Prog (BatchCall F M (.plain H expandA)) (BatchReply F M _) α) :
    (handed (X := paired G κ L c) c e e' Fw H expandA C k u v
      (q.via fun x => call (R := Two (BindReply G κ L) (BatchReply F M _)) (.inr x))).via up =
    handed (X := signed G κ Γ L c) c e e' Fw H expandA C k u v
      (q.via fun x => call (R := Two (SignReply G κ Γ L) (BatchReply F M _)) (.inr x)) := by
  have a := (up_passes (G := G) (κ := κ) (Γ := Γ) c k).handed c e e' Fw H expandA C u v
    (q.via fun x => call (R := Two (BindReply G κ L) (BatchReply F M _)) (.inr x)) ()
  rw [serve_still, Functor.map_map, id_map', serve_via] at a
  refine a.trans (congrArg _ ((congrArg (Prod.fst <$> ·) (serve_still
    (fun x => call (R := Two (SignReply G κ Γ L) (BatchReply F M _)) (.inr x)) q ())).trans (by rw [Functor.map_map, id_map'])))
theorem batchAndSign_up (k : ℕ) (roles : Roles) (n : B32) (msg : Bytes) (own : PState G κ) :
    batchAndSign (Γ := Γ) c e e' Fw expandA H C k roles n msg own =
      (Bound.Witness.batchAndSign c e e' Fw expandA H C k roles n msg own).via up := by
  unfold batchAndSign Bound.Witness.batchAndSign
  rw [via_bind]
  refine congrArg _ (funext fun u => ?_)
  rcases u with _ | u
  · rfl
  dsimp only
  rw [via_bind]
  refine congrArg _ (funext fun v => ?_)
  rcases v with _ | v
  · rfl
  dsimp only
  rcases own.kept with _ | w
  · rfl
  dsimp only
  rw [via_bind, handed_up]
  refine congrArg _ (funext fun ⟨⟨⟨r, σ⟩, log, _⟩, _⟩ => ?_)
  rcases r with _ | ⟨sd, _ | _⟩
  iterate 2 rfl
  dsimp only
  rw [via_bind]
  refine congrArg _ (funext fun y => ?_)
  rcases y with _ | y <;> rfl
theorem handed_calls {X : Runs L} {o : X.O → Bool} (ho : Unread X o) (k : ℕ) (u v : Share) {p : BothProg X F M (.plain H expandA) α}
    (h : p.Calls (Sum.elim o fun _ => false) 0) : (handed c e e' Fw H expandA C k u v p).Calls o 0 := by
  refine bind0 (bind0 (ho.3 ..) fun _ => bind0 (ho.3 ..) fun _ => trivial) fun keys => bind0 (ho.2 ..) fun _ => bind0 (ho.2 ..) fun _ => ?_
  refine (batches_calls c Fw H expandA C _ _ _ _ h).serve (k := 1) (fun y f => ?_) _
  rw [one_mul]
  rcases y with y | y | ⟨y, i, j⟩
  · exact (Prog.Calls.call (o := o) y).map
  all_goals exact bind0 (ho.2 ..) fun _ => bind0 (ho.2 ..) fun _ => trivial
theorem batchAndSign_calls (k : ℕ) (roles : Roles) (n : B32) (msg : Bytes) (own : PState G κ) :
    (Bound.Witness.batchAndSign c e e' Fw expandA H C k roles n msg own).Calls isActive 0 := by
  unfold Bound.Witness.batchAndSign
  refine bind0 (.call_zero rfl 0) fun u => ?_
  rcases u with _ | u
  · trivial
  refine bind0 (.call_zero rfl 0) fun v => ?_
  rcases v with _ | v
  · trivial
  dsimp only
  rcases own.kept with _ | w
  · trivial
  refine bind0 (handed_calls c e e' Fw expandA H C (unread c) k u v
    (Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun _ => .call_zero rfl _) (.none _ _))) fun ⟨⟨⟨r, σ⟩, log, _⟩, _⟩ => ?_
  rcases r with _ | ⟨sd, _ | _⟩
  iterate 2 trivial
  refine bind0 (.call_zero rfl 0) fun y => ?_
  rcases y with _ | y <;> trivial
end Nunatak.Whole.Signed.Witness

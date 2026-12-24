import Nunatak.Whole.Signed.Late.Main
import Nunatak.Whole.Signed.Witness.Play
/-! # The game answers moves of the batches, and the counts count them

A forger follows key generation, has an honest first signer start a batch on the key of its pair, makes one signing request, which finds no
attempt, and forges, with no bound on its work, only if the start was answered. It wins. Its counts in the batches are met at one run, one start
and one request, and not at none. -/
noncomputable section
namespace Nunatak.Whole.Signed.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Signed (Scheme Said Plain hostBy)
open Nunatak.Engine.Keygen.Signed.Witness (Sure)
open Nunatak.Whole.Bytes (Both)
open Nunatak.Whole.Bound (paired BindReply)
open Nunatak.Engine.Delivery
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : FieldQ} {κ : Keygen.Kem} {Γ : Scheme} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party)
  {code : Party → Said κ → Bytes} (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Engine.Wire.Record F M L)
  (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Name → Both L L' × KRec G) (expandA : Rho → Mat) {dg : Keygen.Signed.Digest G κ Γ} (H : Bytes → Out)
  (C : Engine.Wire.Code F M L) (ik : Γ.PK)
/-- A start of a batch and a signing request. It ends on `σ` if the start was answered, and else on a signature that sets every hint. -/
def moves (roles : Roles) (σ : Sig) : Engine.Wire.Carried.ByteNet (.plain H expandA) F M (Bytes × Sig) := do
  let r ← Engine.Wire.Carried.ask (.pass (.start ⟨roles, 1, [], [0]⟩) rfl)
  let _ ← Engine.Wire.Carried.ask (.pass (.sign (.step1 0 [0])) rfl)
  pure ([], if r.isSome then σ else ⟨[], 0, fun _ => true⟩)
/-- The forger that follows key generation and then makes these moves. -/
def starter (ρ roles : Roles) (out : Nunatak.Key → Sig) : Forger (signed G κ Γ L c) F M (.plain H expandA) :=
  ⟨Unit, (fun _ => (0, ())) <$> follow c D nm Mac prf expandA ik ρ, fun _ pk _ =>
    (moves expandA H roles (out pk)).via fun x => call (R := Two (SignReply G κ Γ L) (BatchReply F M _)) (.inr x)⟩
/-- **The counts count moves**: they are met at one key generation and, in the batches, one run, one start and one request, and not with
no run, no start or no request. -/
theorem moves_counted (ρ roles : Roles) (out : Nunatak.Key → Sig) :
    let B := starter (κ := κ) (F := F) (M := M) c D nm Mac prf expandA H ik ρ roles out
    Starts c B 1 1 ∧ Generates c B 20 2160 ∧ B.Counts 0 0 ∧ B.Within ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ ∧ B.Requests 1 ∧
      ¬ B.Requests 0 ∧ ∀ b, B.Within b → 1 ≤ b.runs ∧ 1 ≤ b.starts := by
  intro B
  have k {o m} (h : (follow c D nm Mac prf expandA ik ρ).Calls o m) : B.KeyCalls o m :=
    fun _ _ => (calls_inl h.map).bind_le (b := 0) (fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) le_rfl
  have z (o : BatchCall F M (.plain H expandA) → Bool) (m) (h₁ : (o (.inr (.pass (.start ⟨roles, 1, [], [0]⟩) rfl))).toNat ≤ m)
      (h₂ : (o (.inr (.pass (.sign (.step1 0 [0])) rfl))).toNat ≤ m - (o (.inr (.pass (.start ⟨roles, 1, [], [0]⟩) rfl))).toNat) :
      B.BatchCalls o m := fun _ _ _ => ⟨h₁, fun _ => ⟨h₂, fun _ => trivial⟩⟩
  refine ⟨⟨(follow_calls c D nm Mac prf expandA ik (l := 0) (b := 0) ?_ ?_ ρ).map,
      k (follow_calls c D nm Mac prf expandA ik (l := 0) (b := 0) ?_ ?_ ρ)⟩,
    ⟨k (follow_calls c D nm Mac prf expandA ik (l := 0) (b := 1) ?_ ?_ ρ),
      k (follow_calls c D nm Mac prf expandA ik (l := 1) (b := 0) ?_ ?_ ρ)⟩, ⟨z _ _ ?_ ?_, z _ _ ?_ ?_⟩,
    ⟨z _ _ ?_ ?_, z _ _ ?_ ?_, z _ _ ?_ ?_, z _ _ ?_ ?_, z _ _ ?_ ?_, z _ _ ?_ ?_, z _ _ ?_ ?_, z _ _ ?_ ?_, z _ _ ?_ ?_, z _ _ ?_ ?_⟩,
    z _ _ ?_ ?_, fun h => absurd ((h () 0 true).2 none).1 (Nat.not_succ_le_self 0), fun b h => ⟨(h.1 () 0 true).1, (h.2.1 () 0 true).1⟩⟩
  all_goals intros; first | exact le_rfl | exact Nat.zero_le _
/-- The start is answered, the request finds no attempt, and nothing is logged. -/
theorem on_moves [EarlyRule] (roles : Roles) (hr : roles 1 ≠ c) (σ : Sig) (a s piece keys sv Hh Pd o) :
    On o (fun r => (r.1, r.2.1.2.proto.log) = (([], σ), [])) ((moves expandA H roles σ).serve
      (Engine.Wire.Carried.fixedHost (.plain H expandA) C (corrupt c) Fw a s piece keys sv Hh Pd) ((RState.init F M, RandState.init), False)) := by
  have hc : ¬ (corrupt c).At roles 1 := fun h => hr (by rw [← h.2]; exact roles.apply_symm_apply c)
  have tk : (RState.init F M).takes (roles 1) ⟨roles, 1, [], [0]⟩ := ⟨by simp [Plan.Ok, Plan.nonces], by simp⟩
  simp only [moves, Engine.Wire.Carried.ask, serve_seq, serve_call, Engine.Wire.Carried.fixedHost, Engine.Wire.host, engine,
    if_pos (And.intro hc tk), map_pure, Engine.Wire.hook]
  exact fun n => Eq.refl ((([] : Bytes), σ), ([] : List (Bytes × Option Sig)))
/-- The game on a forger that follows key generation and then calls the batches alone. -/
theorem mover_outside [EarlyRule] (strong : Bool) (ρ : Roles)
    (q : Nunatak.Key → Engine.Wire.Carried.ByteNet (.plain H expandA) F M (Bytes × Sig)) :
    outside c e e' Fw expandA H C strong (⟨Unit, (fun _ => (0, ())) <$> follow c D nm Mac prf expandA ik ρ, fun _ pk _ =>
        (q pk).via fun x => call (R := Two (SignReply G κ Γ L) (BatchReply F M _)) (.inr x)⟩ : Forger (signed G κ Γ L c) F M _) =
      follow c D nm Mac prf expandA ik ρ >>= fun _ => (0, ·) <$> (after (X := paired G κ L c) c e e' Fw H expandA C strong 0
        fun pk _ => (q pk).via fun x => call (R := Two (BindReply G κ L) (BatchReply F M _)) (.inr x)).via up := by
  have a := (up_passes (G := G) (κ := κ) (Γ := Γ) (L := L) c 0).after c e e' Fw H expandA C strong
    (fun pk _ => (q pk).via fun x => call (R := Two (BindReply G κ L) (BatchReply F M _)) (.inr x)) ()
  rw [serve_still, Functor.map_map, id_map'] at a
  rw [outside_eq, via_map, via_guard (follow_calls c D nm Mac prf expandA ik (l := 0) (b := 0) (fun _ => le_rfl)
    (fun _ _ _ _ _ _ _ _ => le_rfl) ρ), bind_map_left, a]
  refine congrArg _ (funext fun _ => congrArg _ (congrArg _ (funext fun pk => funext fun _ => ?_)))
  rw [serve_via]
  refine Eq.trans ?_ ((congrArg (Prod.fst <$> ·) (serve_still
    (fun x => call (R := Two (SignReply G κ Γ L) (BatchReply F M _)) (.inr x)) (q pk) ())).trans (by rw [Functor.map_map, id_map'])).symm
  exact via_via ..
variable [EarlyRule] (strong : Bool) (pl : Plain Γ code) (sure : Sure Γ) (hd : ∀ ik ρ hs, NoDraw (dg ik ρ hs))
include pl sure hd
/-- **The start is answered.** If the signer of the links is sure and the first signer is honest, the forger wins the game with the wider win, but
for the failures of the KEM. -/
theorem moves_answered (ρ roles : Roles) (hr : roles 1 ≠ c) : ∃ out, 1 - 3 * κ.fails ≤
    Late.later c code e e' Fw D nm Mac prf expandA dg H C strong Set.univ (starter c D nm Mac prf expandA H ik ρ roles out) := by
  let out (pk : Nunatak.Key) : Sig := epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ
  refine ⟨out, le_trans ?_ (Late.wider' H expandA G κ Γ F M e e' L L' C D nm Mac Fw prf c code dg strong _ _ pl)⟩
  let p (pk : Nunatak.Key) (_ : Bool) : BothProg (paired G κ L c) F M (.plain H expandA) (Bytes × Sig) :=
    (moves expandA H roles (out pk)).via fun x => call (R := Two (BindReply G κ L) (BatchReply F M _)) (.inr x)
  have e₀ := mover_outside (κ := κ) c e e' Fw D nm Mac prf expandA H C ik strong ρ fun pk => moves expandA H roles (out pk)
  rw [chance_univ, starter, e₀]
  refine follow_then c D nm Mac prf expandA ik pl sure hd ρ _ _ fun pk sg own s h w => ?_
  obtain ⟨u, v, -, ag, -, -, -, r1, r2, ⟨keys, -, r3⟩, y, r4⟩ := Bound.Witness.ended_reads c D nm Mac prf expandA Keygen.Signed.flat h
  obtain ⟨h1, h2, -⟩ := Control.parties c
  obtain ⟨σ, hσ⟩ := Nunatak.Witness.valid_exists H u.key.1 (s := keyOf (piecesOf c u v)) ⟨ag.2.2.2.1, ag.2.2.2.2.1⟩ []
  have ok : verdict H (.of u.key.1 u.key.2) [] (out u.key) :=
    epsilon_spec (p := fun σ => verdict H (.of u.key.1 u.key.2) [] σ) ⟨σ, by
      rw [ag.2.2.2.2.2]; exact of_eq_true (Prog.ret.inj ((accepts_pure H _ _ _).symm.trans hσ))⟩
  rw [serve_map, up_serve c code D nm Mac prf expandA dg Keygen.Signed.flat pk sg
    (after_calls c e e' Fw H expandA C (unread c) strong 0 (p := p) fun _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩)]
  simp only [Whole.after_eq, serve_seq, r1, r2, pure_bind, if_pos ag, serve_map]
  have key := Bound.Witness.handed_on c e e' Fw D nm Mac prf expandA _ H C (u := u) (v := v) r3 (r4 _ h1) (r4 _ h2)
    (moves expandA H roles (out u.key)) (P := fun r => r = (([], out u.key), []))
    fun o Hh => on_moves c Fw expandA H C roles hr _ _ _ _ _ _ Hh _ o
  simp only [Functor.map_map]
  refine leaves_map _ (leaves_mono key fun r hp => ?_)
  suffices h : won H strong (.of u.key.1 u.key.2) r.1 from And.intro h w.2
  refine .inl ?_
  have h₁ : r.1.1.1 = ([], out u.key) := congrArg Prod.fst hp.1
  have h₂ : r.1.1.2.1 = [] := congrArg Prod.snd hp.1
  rw [h₁, h₂]
  exact ⟨ok, by cases strong <;> simp⟩
end Nunatak.Whole.Signed.Witness

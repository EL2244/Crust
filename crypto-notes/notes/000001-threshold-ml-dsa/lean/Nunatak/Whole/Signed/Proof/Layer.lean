import Nunatak.Whole.Signed.Statement
import Nunatak.Whole.Bound.Proof.Top
/-! # The forger of the whole with the binding

The layer that signs and checks may stand above what follows the first stage or below it, since it passes the reads of the
hand-over on. So it makes a forger of the whole with the binding, whose calls are counted here. -/
noncomputable section
namespace Nunatak.Whole.Signed
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bound (pairAt paired BindCall BindReply serve_clear serve_idle via_idle both_calls)
open Nunatak.Engine.Keygen.Signed (Scheme Said layer strip shut keys askBind)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {Γ : Scheme} {F : Field₂} {M : EtaMac} {L : ℕ} {α : Type} (c : Party)
  (code : Party → Said κ → Bytes) (dg : Keygen.Signed.Digest G κ Γ)

theorem shut_calls {Q : Type} {R : Q → Type} (o : Q → Bool) (p : Prog Empty (fun _ => Unit) α) :
    (shut p : Prog Q R α).Calls o 0 :=
  Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun e => e.elim) (.none _ _)
theorem keys_calls {Q : Type} {R : Q → Type} (o : Q → Bool) : (keys (Γ := Γ) c : Prog Q R _).Calls o 0 :=
  bind0 (shut_calls o _) fun _ => bind0 (shut_calls o _) fun _ => trivial
/-- The marked calls of one answer of the layer, if the digest makes at most g of them. -/
theorem layer_calls {o : BindCall G κ L → Bool} {w : SignCall G κ Γ L → ℕ} {g : ℕ}
    (hg : ∀ ik ρ hs, ((dg ik ρ hs).via fun y => call (R := BindReply G κ L) (.inl y)).Calls o g)
    (h₀ : ∀ x, (o (.inl x)).toNat ≤ w (.inl x)) (h₁ : ∀ ρ, (o (.inr (.start ρ))).toNat ≤ w (.inr (.start ρ)))
    (h₂ : ∀ k i bad peer ik d msg xs src,
      (o (.inr (.deliver k i bad peer 0 src xs))).toNat + g ≤ w (.inr (.deliver k i bad peer ik d msg xs)))
    (h₃ : ∀ k i, (o (.inr (.share k i))).toNat ≤ w (.inr (.share k i)))
    (h₄ : ∀ k i p x, (o (.inr (.batch k i p x))).toNat ≤ w (.inr (.batch k i p x)))
    (h₅ : ∀ k i, (o (.inr (.link k i))).toNat ≤ w (.inr (.link k i)))
    (h₆ : ∀ k i, (o (.inr (.opens k i))).toNat ≤ w (.inr (.opens k i))) (h₇ : ∀ i m, g ≤ w (.inr (.other i m))) (ks x t) : (layer c code dg ks x t).Calls o (w x) := by
  rcases x with x | i | ⟨i, m | ⟨k, x, cts⟩⟩ | ρ | ⟨k, i, bad, peer, ik, d, msg, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩ <;>
    simp only [layer]
  · exact ((Prog.Calls.call _).mono (h₀ x)).map
  · trivial
  · exact .ite trivial ((shut_calls o _).mono (Nat.zero_le _)).map
  · exact .ite trivial ((hg ..).bind_le (b := 0) (fun _ => (shut_calls o _).map) (h₇ ..))
  · exact ((Prog.Calls.call _).mono (h₁ ρ)).map
  · split
    · trivial
    refine (shut_calls o _).bind_le (fun ok => (Prog.Calls.call _).bind_le (b := g) (fun y => ?_) (h₂ ..)) (zero_add _).le
    rcases y with _ | ⟨z, _ | _⟩
    iterate 2 trivial
    refine (hg ..).bind_le (b := 0) (fun v => bind0 ?_ fun _ => trivial) le_rfl
    rcases Keygen.Signed.ctsOf ((z (Keygen.third i c)).bind Sum.getLeft?) with _ | x
    exacts [trivial, shut_calls o _]
  · exact ((Prog.Calls.call _).mono (h₃ ..)).map
  · exact ((Prog.Calls.call _).mono (h₄ ..)).map
  · exact ((Prog.Calls.call _).mono (h₅ ..)).map
  · exact ((Prog.Calls.call _).mono (h₆ ..)).map
theorem digest_zero {o : BindCall G κ L → Bool} (h : ∀ x, o (.inl x) = false) (ik ρ hs) :
    ((dg ik ρ hs).via fun y => call (R := BindReply G κ L) (.inl y)).Calls o 0 :=
  Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun x => .call_zero (h x) _) (.none _ _)

/-- The reads of a share or of a record. -/
def isRead : SignCall G κ Γ L → Bool | .inr (.share ..) | .inr (.batch ..) => true | _ => false
theorem guard_cases (x : SignCall G κ Γ L) : isRead x = false ∧ guard x = call x ∨ ∃ r, guard x = pure r := by
  rcases x with x | _ | _ | _ | _ | _ | _ | _ | _
  case inr.share => exact .inr ⟨_, rfl⟩
  case inr.batch => exact .inr ⟨_, rfl⟩
  all_goals exact .inl ⟨rfl, rfl⟩
theorem guard_unread (x : SignCall G κ Γ L) : (guard x).Calls isRead 0 := by
  rcases guard_cases x with ⟨h, e⟩ | ⟨r, e⟩ <;> rw [e]
  exacts [.call_zero h 0, trivial]
theorem guarded (o : SignCall G κ Γ L → Bool) : Guarded (signed G κ Γ L c) o := fun _ x => by
  show (guard x).Calls o _
  rcases guard_cases x with ⟨-, e⟩ | ⟨r, e⟩ <;> rw [e]
  exacts [Prog.Calls.call x, trivial]
theorem layer_clear (ks x t) (hx : isRead x = false) : (layer (Yb := Raw L) c code dg ks x t).Calls Bound.isRead 0 := by
  have := layer_calls c code dg (o := Bound.isRead) (w := fun x => (isRead x).toNat) (digest_zero dg fun _ => rfl)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) ks x t
  rwa [hx] at this
theorem guard_idle (x : BindCall G κ L) (h : Bound.isRead x = false) : Bound.guard x = call x := by
  rcases x with x | _ | _ | _ | _ | _ | _ <;> first | rfl | cases h
theorem layer_passes (ks k) : Passes (signed G κ Γ L c) (paired G κ L c) (layer c code dg ks) k k :=
  ⟨fun i s => by simp only [ask, serve_call, layer]; rfl, fun i p x s => by simp only [ask, serve_call, layer]; rfl,
    fun i s => by simp only [ask, serve_map, serve_call, layer, Functor.map_map]; rfl⟩

section Stages
variable {W : World} (B : Forger (signed G κ Γ L c) F M W)
theorem stripped_first : (stripped c code dg B).first =
    keys c >>= fun ks => (fun r => (r.1.1.1, r.1.1, ks, r.2)) <$> B.one.serve (layer c code dg ks) [] := rfl
theorem stripped_one : (stripped c code dg B).one = (·, []) <$> (stripped c code dg B).first := by
  have h : B.one.Calls isRead 0 :=
    Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun x _ => (guard_unread x).map) (.none _ _) _
  refine serve_idle (o := Bound.isRead) (fun x hx => congrArg _ (guard_idle x hx)) ?_
  exact bind0 (keys_calls c _) fun ks => (serve_clear (layer_clear c code dg ks) h _).map
theorem stripped_rest (y pk b) : (stripped c code dg B).rest y pk b =
    Prod.fst <$> (B.two y.1.1 y.1.2 pk b).serve (beside (layer c code dg y.2.1)) y.2.2 := by
  simp only [stripped]
  congr 2
  funext x s
  rcases x with x | x <;> rfl
theorem stripped_two (j y pk b) : (stripped c code dg B).two j y pk b =
    Prod.fst <$> (B.two y.1.1 y.1.2 pk b).serve (beside (layer c code dg y.2.1)) y.2.2 := by
  have h : (B.two y.1.1 y.1.2 pk b).Calls (Sum.elim isRead fun _ => false) 0 :=
    two_calls B _ _ pk b (o := fun _ => false) guard_unread (Prog.Calls.of_le (by rintro (_ | _) h <;> exact h) (.none _ _))
  rw [Forger.two, stripped_rest]
  refine via_idle (o := Sum.elim Bound.isRead fun _ => false) ?_ (serve_clear ?_ h _).map
  · rintro (x | x) hx
    · exact (congrArg (Prog.via _) (guard_idle _ hx)).trans (via_call ..)
    · rfl
  · rintro (x | x) s hx
    exacts [calls_inl (layer_clear c code dg _ x s hx), (Prog.Calls.call_zero rfl 0).map]
/-- Both stages make at most the calls that the layer makes for two classes of the forger's calls. -/
theorem stripped_calls {o : BindCall G κ L → Bool} {o₁ o₂ : SignCall G κ Γ L → Bool} {k₁ k₂ m₁ m₂ : ℕ}
    (h : ∀ ks x t, (layer c code dg ks x t).Calls o (k₁ * (o₁ x).toNat + k₂ * (o₂ x).toNat)) (h₁ : B.KeyCalls o₁ m₁)
    (h₂ : B.KeyCalls o₂ m₂) : (stripped c code dg B).KeyCalls o (k₁ * m₁ + k₂ * m₂) := by
  intro pk t
  have e : (do
      let (_, x) ← (stripped c code dg B).first.via fun y => call (R := Two (paired G κ L c).RO (BatchReply F M W)) (.inl y)
      (stripped c code dg B).rest x pk t) = ((keys c).via fun y => call (R := Two (paired G κ L c).RO (BatchReply F M W)) (.inl y)) >>=
        fun ks => Prod.fst <$> ((B.one.via fun y => call (R := Two (signed G κ Γ L c).RO (BatchReply F M W)) (.inl y)) >>=
          fun r => B.two r.1.1 r.1.2 pk t).serve (beside (layer c code dg ks)) [] := by
    refine ((congrArg (· >>= _) ((congrArg (Prog.via _) (stripped_first c code dg B)).trans (via_bind ..))).trans
      (bind_assoc ..)).trans (congrArg _ (funext fun ks => ?_))
    rw [serve_seq, beside_inl, map_bind]
    exact ((congrArg (· >>= _) (via_map ..)).trans (bind_map_left ..)).trans
      (congrArg _ (funext fun r => stripped_rest c code dg B (r.1.1, ks, r.2) pk t))
  rw [e]
  refine (calls_inl (keys_calls c o)).bind_le (fun ks => Prog.Calls.map ?_) (zero_add _).le
  refine (Keygen.Bind.serve_budget (o' := Sum.elim o fun _ => false) (k₁ := k₁) (k₂ := k₂) (fun _ => 0) ?_
    (both_calls B (guarded c _) h₁ pk t) (both_calls B (guarded c _) h₂ pk t) []).mono (add_zero _).le
  rintro (x | x) s
  · exact ⟨0, le_rfl, calls_inl (h ks x s), leaves_all (fun _ => le_rfl) _⟩
  · exact ⟨0, le_rfl, (Prog.Calls.call_zero rfl _).map, fun _ => le_rfl⟩
theorem stripped_starts {n : ℕ} (h : B.first.Calls (· matches .inr (.start _)) n) :
    (stripped c code dg B).first.Calls Keygen.Bind.isStart n := by
  have h₁ : B.one.Calls (· matches .inr (.start _)) (1 * n) :=
    h.serve (fun x _ => by rw [one_mul]; exact (guarded c _ (fun _ => False) x).map) _
  refine (keys_calls c _).bind_le (fun ks => Prog.Calls.map ((h₁.serve (k := 1) (layer_calls c code dg
    (digest_zero dg fun _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ks) _).mono (b := n) (by omega))) (zero_add _).le
  all_goals intros; exact le_rfl
theorem stripped_batch {o m} (h : B.BatchCalls o m) : (stripped c code dg B).BatchCalls o m := by
  intro y pk t
  rw [stripped_rest, ← one_mul m]
  refine ((two_calls B _ _ pk t (o₁ := fun _ => false) (fun _ => .none _ _) (h _ pk t)).serve (k := 1) ?_ _).map
  rintro (x | x) s
  · exact calls_inl (.none _ _)
  · rw [one_mul]; exact (Prog.Calls.call (o := Sum.elim (fun _ => false) o) _).map
theorem stripped_generates (one : ∀ ik ρ hs, (dg ik ρ hs).Calls (fun _ => true) 1) {d q : ℕ} (h : Generates c B d q) :
    Bound.Generates c (stripped c code dg B) d (q + d) := by
  constructor
  · have := stripped_calls c code dg B (o := Keygen.Bind.isDeliver) (k₁ := 1) (k₂ := 0)
      (layer_calls c code dg (digest_zero dg fun _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun _ _ => Nat.zero_le _) h.1 h.2
    · rw [one_mul, zero_mul, add_zero] at this
      exact Bytes.recount this (by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl)
    all_goals intros; exact le_rfl
  · have := stripped_calls c code dg B (o := Sum.isLeft) (k₁ := 1) (k₂ := 1)
      (layer_calls c code dg (g := 1 * 1) (fun ik ρ hs => (one ik ρ hs).via fun _ => Prog.Calls.call_one _)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) h.2 h.1
    · simpa using this
    all_goals intros; exact le_rfl
end Stages

variable (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (expandA : Rho → Mat) (H : Bytes → Out)
  (C : Wire.Code F M L) (strong : Bool) [EarlyRule] (B : Forger (signed G κ Γ L c) F M (.plain H expandA))
/-- The layer below all that lies outside key generation is the game with the binding for the stripped forger. -/
theorem strip_outside : strip c code dg (outside c e e' Fw expandA H C strong B) =
    Bound.outside c e e' Fw expandA H C strong (stripped c code dg B) := by
  have o : outside c e e' Fw expandA H C strong B = B.one >>= fun r =>
      (r.1.1, ·) <$> after c e e' Fw H expandA C strong r.1.1 (B.two r.1.1 r.1.2) := rfl
  have o' : Bound.outside c e e' Fw expandA H C strong (stripped c code dg B) = (stripped c code dg B).one >>= fun r =>
      (r.1.1, ·) <$> after c e e' Fw H expandA C strong r.1.1 ((stripped c code dg B).two r.1.1 r.1.2) := rfl
  rw [o', stripped_one, bind_map_left, strip, o]
  refine Eq.trans (congrArg _ (funext fun ks => ?_))
    ((congrArg (· >>= _) (stripped_first c code dg B)).trans (bind_assoc ..)).symm
  rw [serve_seq, map_bind]
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (bind_map_left ..).symm
  have two := funext₂ (stripped_two c code dg B r.1.1.1 (r.1.1, ks, r.2))
  dsimp only at two ⊢
  rw [two, ← (layer_passes c code dg ks _).after, serve_map, Functor.map_map, Functor.map_map]
theorem outside_calls {o : SignCall G κ Γ L → Bool} {m : ℕ} (h₁ : ∀ k i, o (.inr (.share k i)) = false)
    (h₂ : ∀ k i p x, o (.inr (.batch k i p x)) = false) (h₃ : ∀ k i, o (.inr (.link k i)) = false) (h : B.KeyCalls o m) :
    (outside c e e' Fw expandA H C strong B).Calls o m :=
  first_calls (guarded c o) (ι := Nunatak.Key × Bool) B.first [] (f := fun i b => B.rest b.2 i.1 i.2)
    (fun b _ hb => (after_calls c e e' Fw H expandA C (X := signed G κ Γ L c) ⟨fun _ _ => .call_zero (h₁ ..) 0,
      fun _ _ _ _ => .call_zero (h₂ ..) 0, fun _ _ => Prog.Calls.map (.call_zero (h₃ ..) 0)⟩ strong b.1.1 fun pk t =>
        two_calls B _ _ pk t (guarded c o _) (hb (pk, t))).map) fun i => h i.1 i.2
end Nunatak.Whole.Signed

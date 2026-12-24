import Refine.Nunatak.Proof.JoinedLink.Any
/-! # The test over key generation's byte game -/
noncomputable section
namespace Refine.Nunatak.Joined
open Classical Function Common _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine
open _root_.Nunatak.Whole hiding isStart isDeliver isHash realPr realRuns others RunCall RunReply guard askRun joinRuns Joined
  others_step real_length others_calls own_zero others_starts real_calls keygenLoss
open _root_.Nunatak.Whole.Bytes
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {G : Engine.Keygen.FieldQ} {κ : Engine.Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} [EarlyRule] (c : Party)
  (D : Engine.Keygen.Wire.Code G L') (nm : Engine.Keygen.Str64 → Bytes → Engine.Keygen.Str64)
  (Mac : Engine.Keygen.Str32 → Bytes → Engine.Keygen.Wire.Tag)
  (prf : PairKey → Engine.Keygen.Name → Both L L' × Engine.Keygen.KRec G) (expandA : Rho → Mat) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Engine.Wire.Record F M L) (H : Bytes → Out) (C : Engine.Wire.Code F M L) (φ : α → Prop)
  (B : Forger (wired G κ L L') F M (.plain H expandA))
  (p : B.σ → Nunatak.Key → BothProg (wired G κ L L') F M (.plain H expandA) α)
/-- The adversary of the byte game for run j. -/
abbrev spotRun (j : ℕ) : Engine.Keygen.Wire.Adversary G κ (Raw L) :=
  (Prod.fst <$> (spotted c e e' Fw H expandA C φ {j} B p).serve (others c D nm Mac prf expandA j) [] : ByteProg G κ L Prop)
theorem spot_one (j : ℕ) : realPr c D nm Mac prf expandA (spotted c e e' Fw H expandA C φ {j} B p) ≤
    Engine.Keygen.Wire.realPr D nm Mac prf c expandA (spotRun c D nm Mac prf expandA e e' Fw H C φ B p j) := by
  have := spotted_split c e e' Fw H expandA C φ B p (joinRuns j) (Inv := Nunatak.Whole.Bytes.Joined j) (guarded_wired _) (fun x => ?_)
    (unread_wired (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl) (fun x t hx ht => (others_step c D nm Mac prf expandA j x t hx ht).1)
    (fun x t hx ht => (others_step c D nm Mac prf expandA j x t hx ht).2) (t := ([], [])) (.inl ⟨rfl, Nat.zero_le _⟩)
  · refine (this.pr _).trans_eq (congrArg _ ?_)
    rw [Engine.Keygen.Wire.play, via_map, via_serve, spotRun, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
    rfl
  · rcases x with (x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
    case inr =>
      by_cases h : k = j
      · simp only [Nunatak.Whole.Bytes.guard, if_pos h]; trivial
      · simp only [Nunatak.Whole.Bytes.guard, if_neg h]; exact .call_zero (by simp [opensAt, h]) 0
    all_goals first | trivial | exact .call_zero rfl 0
theorem spot_started {n : ℕ} (hn : Starts B n) : realPr c D nm Mac prf expandA (spotted c e e' Fw H expandA C φ Set.univ B p) =
    realPr c D nm Mac prf expandA (spotted c e e' Fw H expandA C φ (Finset.range n : Finset ℕ) B p) := by
  unfold realPr
  refine congrArg (Env.random Engine.Keygen.Call.law).Pr ?_
  refine (spotted_serve c e e' Fw H expandA C φ B p _ _ _).trans
    (Eq.trans ?_ (spotted_serve c e e' Fw H expandA C φ B p _ _ _).symm)
  replace hn : B.first.Calls isStart n := Prog.Calls.of_le (by rintro ((_ | _ | _ | _ | _ | _) | _) h <;> exact h) hn
  have h1 : B.one.Calls isStart n := by
    have := first_calls (W := .plain H expandA) (F := F) (M := M) (guarded_wired (L' := L') isStart) (ι := Unit) B.first [] (f := fun _ => pure)
      (g := pure) (fun _ _ _ => trivial) fun _ => by rw [bind_pure]; exact calls_inl hn
    rwa [bind_pure] at this
  refine bind_congr_leaves (leaves_serve_calls (Inv := fun m s => s.length + m ≤ n) (fun x s m hm hs =>
    leaves_mono (real_length c D nm Mac prf expandA x s) fun r hr => by omega) h1 (by simp)) fun r ⟨m, hm⟩ => ?_
  unfold restAt
  by_cases hk : r.1.1.1 < n
  · simp [hk]
  · have e1 : ∀ i, ((wired G κ L L').share r.1.1.1 i).serve (realRuns c D nm Mac prf expandA) r.2 = pure (none, r.2) := fun i => by
      simp only [askRun, serve_call, realRuns, Engine.Keygen.Wire.host, Engine.Keygen.host,
        List.getElem?_eq_none (show r.2.length ≤ r.1.1.1 by omega), Option.bind_none, ite_self, via_pure]
    rw [if_neg (c := _ ∈ ((Finset.range n : Finset ℕ) : Set ℕ) ∧ _) (by simp [hk])]
    split
    · simp only [spot, serve_seq, e1, pure_bind, serve_pure]
    · rfl
/-- The calls of both stages in a class. -/
abbrev Stages (o : RunCall G κ L → Bool) (m : ℕ) : Prop := ∀ pk, ((B.first.via fun y =>
    call (R := Two (wired G κ L L').RO (BatchReply F M (.plain H expandA))) (.inl y)) >>= fun b => p b.2 pk).Calls (Sum.elim o fun _ => false) m
theorem spotRun_calls (j) {d q : ℕ} (h₁ : Stages expandA H B p isDeliver d) (h₂ : Stages expandA H B p isHash q) :
    let A := spotRun c D nm Mac prf expandA e e' Fw H C φ B p j
    A.Calls (fun x => x matches .inr (.start _)) 1 ∧ A.Calls (fun x => x matches .inr (.deliver ..)) d ∧
      A.Calls Sum.isLeft (q + 300 * d) := by
  have hd := spotted_calls c e e' Fw H expandA C φ B p (guarded_wired (L' := L') isDeliver)
    (unread_wired (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl) {j} h₁
  have hq := spotted_calls c e e' Fw H expandA C φ B p (guarded_wired (L' := L') isHash)
    (unread_wired (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl) {j} h₂
  refine ⟨((others_starts c D nm Mac prf expandA j _ []).mono (by simp)).map, Prog.Calls.map ?_, Prog.Calls.map ?_⟩
  · rw [← one_mul d]
    refine hd.serve (fun x s => others_calls c D nm Mac prf expandA j x s (own_zero (fun _ => rfl) _) ?_ ?_ ?_ ?_ ?_) _
    all_goals intros; subst_vars; first | exact Nat.zero_le _ | exact le_rfl
  · have := Prog.Calls.serve_sum (o' := Sum.isLeft) (Finset.univ : Finset Bool) (fun b => if b then isHash else isDeliver)
      (fun b => if b then 1 else 300) (h := others c D nm Mac prf expandA j) (fun x s => ?_) (m := fun b => if b then q else d)
      (fun b _ => by cases b; exacts [hd, hq]) []
    · simpa using this
    · simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, one_mul]
      refine others_calls c D nm Mac prf expandA j x s ?_ ?_ ?_ ?_ ?_ ?_
      · rw [← one_mul (_ + _)]
        exact (real_calls c D nm Mac prf expandA x s).via (k := 1) fun y => Prog.Calls.call_one _
      all_goals intros; exact Nat.zero_le _
/-- The test over all runs, from the byte game with random bytes for each run. -/
theorem spot_total (kg : Engine.Keygen.Wire.Realizes) (hG : 2 ^ 16 < Fintype.card G.E) {n d q : ℕ} (hn : Starts B n)
    (h₁ : Stages expandA H B p isDeliver d) (h₂ : Stages expandA H B p isHash q) :
    realPr c D nm Mac prf expandA (spotted c e e' Fw H expandA C φ Set.univ B p) ≤ ∑ j ∈ Finset.range n,
      (keygenLoss c D nm Mac prf expandA (spotRun c D nm Mac prf expandA e e' Fw H C φ B p j) d q +
        Env.closed.Pr (sample (keyLaw expandA) >>= guessed c e e' Fw H expandA C φ B p prf (front c D nm Mac prf expandA j) j ([], []))) := by
  refine ((spot_started c D nm Mac prf expandA e e' Fw H C φ B p hn).trans_le
    (spotted_sum c e e' Fw H expandA C φ B p _ (Finset.range n) _ _)).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (spot_one c D nm Mac prf expandA e e' Fw H C φ B p j).trans ?_
  have hA := spotRun_calls c D nm Mac prf expandA e e' Fw H C φ B p j h₁ h₂
  have h1 := kg G κ _ L' D nm Mac prf expandA c (spotRun c D nm Mac prf expandA e e' Fw H C φ B p j) 1 d (q + 300 * d) hG
    (hA.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
    (hA.2.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h)) hA.2.2
  have h2 : Engine.Keygen.idealPr prf c expandA (Engine.Keygen.Wire.toLink D nm Mac prf c
      (spotRun c D nm Mac prf expandA e e' Fw H C φ B p j)) ≤
      Env.closed.Pr (sample (keyLaw expandA) >>= guessed c e e' Fw H expandA C φ B p prf (front c D nm Mac prf expandA j) j ([], [])) := by
    refine le_of_eq_of_le (congrArg _ ?_) (spotted_le c e e' Fw H expandA C φ B p prf (front_is c D nm Mac prf expandA j) raw_law ([], []))
    rw [Engine.Keygen.Wire.toLink, spotRun, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
    rfl
  have h4 := (abs_le.1 h1).2
  rw [Finset.sum_range_one, show q + 300 * d + d = q + 301 * d by omega] at h4
  simp only [keygenLoss]
  linarith

end Refine.Nunatak.Joined

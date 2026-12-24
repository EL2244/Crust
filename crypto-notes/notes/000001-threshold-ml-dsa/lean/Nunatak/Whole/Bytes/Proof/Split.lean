import Nunatak.Whole.Bytes.Proof.Calls
import Nunatak.Whole.Proof.Split
/-! # One run at a time, over bytes -/
noncomputable section
namespace Nunatak.Whole.Bytes
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} [EarlyRule] (c : Party)
  (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out) (C : Wire.Code F M L) (strong : Bool)
  (B : Forger (wired G κ L L') F M (.plain H expandA))
/-- The list of all runs from the other runs and the runs of the game below. -/
def joinRuns (j : ℕ) (t : List (Keygen.Run G κ (Both L L')) × List (Keygen.Run G κ (Both L L'))) : List (Keygen.Run G κ (Both L L')) :=
  match t.2 with
  | [] => t.1
  | r :: _ => t.1.set j r
/-- Run `j` has not started, or it is the one run of the game below. -/
def Joined (j : ℕ) (t : List (Keygen.Run G κ (Both L L')) × List (Keygen.Run G κ (Both L L'))) : Prop :=
  (t.2 = [] ∧ t.1.length ≤ j) ∨ ∃ r, t.2 = [r] ∧ j < t.1.length
omit [EarlyRule] in
theorem own_serve {α : Type} (p : Prog (Keygen.Call G κ) Keygen.Call.Reply α) (s) :
    (p.via fun y => call (R := ByteReply G κ L) (.inl y)).serve (fun y => realRuns c D nm Mac prf expandA (.inl y)) s = (·, s) <$> p := by
  rw [serve_via]
  exact (serve_still call p s).trans (by rw [via_self])
omit [EarlyRule] in
theorem others_step (j : ℕ) (x : RunCall G κ L) (t) (hx : opensAt (wired G κ L L') j x = false) (ht : Joined j t) :
    let p := (fun r => (r.1.1, r.1.2, r.2)) <$> (others c D nm Mac prf expandA j x t.1).serve (fun y => realRuns c D nm Mac prf expandA (.inl y)) t.2
    (fun r => (r.1, joinRuns j r.2)) <$> p = realRuns c D nm Mac prf expandA x (joinRuns j t) ∧ Leaves (fun r => Joined j r.2) p := by
  obtain ⟨s, s'⟩ := t
  have len : (joinRuns j (s, s')).length = s.length := by
    unfold joinRuns; dsimp only; split
    exacts [rfl, List.length_set]
  have get : ∀ {k : ℕ}, k ≠ j → (joinRuns j (s, s'))[k]? = s[k]? := fun hk => by
    unfold joinRuns; dsimp only; split
    exacts [rfl, List.getElem?_set_ne (Ne.symm hk)]
  have put : ∀ {k : ℕ} r, k ≠ j → joinRuns j (s.set k r, s') = (joinRuns j (s, s')).set k r := fun r hk => by
    unfold joinRuns; dsimp only; split
    exacts [rfl, List.set_comm _ _ hk]
  have here : (joinRuns j (s, s'))[j]? = s'[0]? := by
    rcases ht with ⟨rfl, h⟩ | ⟨r, rfl, h⟩
    exacts [List.getElem?_eq_none h, List.getElem?_set_self h]
  have putHere : ∀ r r', s'[0]? = some r → joinRuns j (s, s'.set 0 r') = (joinRuns j (s, s')).set j r' := fun r r' hr => by
    rcases ht with ⟨rfl, h⟩ | ⟨r, rfl, h⟩
    · cases hr
    · exact (List.set_set ..).symm
  have own : ∀ x : RunCall G κ L, (isStart x → s.length ≠ j) → Leaves (fun r => Joined j r.2) ((fun r => (r.1.1, r.1.2, r.2)) <$>
      ((realRuns c D nm Mac prf expandA x s).via fun y => call (R := ByteReply G κ L) (.inl y)).serve
        (fun y => realRuns c D nm Mac prf expandA (.inl y)) s') := fun x hx => by
    rw [own_serve, Functor.map_map]
    refine leaves_map _ (leaves_mono (real_length c D nm Mac prf expandA x s) fun r hr => ht.imp (fun h => ⟨h.1, ?_⟩)
      fun ⟨r', h⟩ => ⟨r', h.1, ?_⟩)
    · have := h.2
      cases e : isStart x
      · simp only [e, Bool.toNat_false] at hr; dsimp only at this ⊢; omega
      · have := hx e; simp only [e, Bool.toNat_true] at hr; dsimp only at *; omega
    · have := h.2; dsimp only at this ⊢; omega
  have below : ∀ y : Keygen.Wire.Ask G κ (Raw L), isStart (.inl (.inr y)) = false → Leaves (fun r => Joined j (s, r.2))
      (realRuns c D nm Mac prf expandA (.inl (.inr y)) s') := fun y hy =>
    leaves_mono (real_length c D nm Mac prf expandA _ s') fun r hr => by
      rw [hy] at hr
      rcases ht with ⟨rfl, h⟩ | ⟨r', rfl, h⟩
      · exact .inl ⟨List.length_eq_zero_iff.1 hr, h⟩
      · exact .inr ((List.length_eq_one_iff.1 hr).imp fun _ e => ⟨e, h⟩)
  rcases x with (x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
  · exact ⟨rfl, own _ (by simp)⟩
  · simp only [others]
    split
    · next h =>
      obtain ⟨rfl, -⟩ : s' = [] ∧ s.length ≤ j := ht.resolve_right fun ⟨_, _, h'⟩ => by dsimp only at h'; omega
      simp only [askByte, serve_map, serve_call, realRuns, Keygen.Wire.host, Keygen.host, via_bind, via_pure, Functor.map_map, map_bind, map_pure]
      refine ⟨congrArg _ (funext fun r => ?_), leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun r _ =>
        .inr ⟨r, rfl, by simp [h]⟩⟩
      simp [joinRuns, ← h]
    · next h =>
      refine ⟨?_, own _ fun _ => h⟩
      rw [own_serve]
      simp only [realRuns, Keygen.Wire.host, Keygen.host, via_bind, via_pure, Functor.map_map, map_bind, map_pure]
      congr 1; funext r
      rcases ht with ⟨rfl, -⟩ | ⟨r', rfl, h'⟩
      · rfl
      · simp only [joinRuns, List.set_append_left _ _ h']
  · by_cases h : k = j
    · simp only [others, if_pos h, askByte, serve_map, serve_call, Functor.map_map]
      refine ⟨?_, leaves_map _ (below (.deliver 0 i bad honest xs) rfl)⟩
      simp only [h, realRuns, Keygen.Wire.host, Keygen.host, here]
      rcases hr : s'[0]? with _ | r
      · rfl
      · dsimp only
        split_ifs
        · rfl
        · simp only [via_bind, via_pure, map_bind, map_pure, via_map, Functor.map_map, putHere _ _ hr]
    · simp only [others, if_neg h]
      refine ⟨?_, own _ (by simp)⟩
      rw [own_serve]
      simp only [Functor.map_map, realRuns, Keygen.Wire.host, Keygen.host, get h]
      rcases s[k]? with _ | r
      · rfl
      · dsimp only
        split_ifs
        · rfl
        · simp only [via_bind, via_pure, map_bind, map_pure, via_map, Functor.map_map, put _ h]
  · by_cases h : k = j
    · simp only [others, if_pos h, askByte, serve_map, serve_call, Functor.map_map]
      refine ⟨?_, leaves_map _ (below (.share 0 i) rfl)⟩
      simp only [h, realRuns, Keygen.Wire.host, Keygen.host, here]
      rfl
    · simp only [others, if_neg h]
      refine ⟨?_, own _ (by simp)⟩
      rw [own_serve]
      simp only [Functor.map_map, realRuns, Keygen.Wire.host, Keygen.host, get h]
      rfl
  · by_cases h : k = j
    · simp only [others, if_pos h, askByte, serve_map, serve_call, Functor.map_map]
      refine ⟨?_, leaves_map _ (below (.batch 0 i p x) rfl)⟩
      simp only [h, realRuns, Keygen.Wire.host, Keygen.host, here]
      rcases hr : s'[0]? with _ | r
      · rfl
      · dsimp only
        split_ifs
        · rfl
        · simp only [via_bind, via_pure, map_bind, map_pure, via_map, Functor.map_map, putHere _ _ hr]
        · rfl
    · simp only [others, if_neg h]
      refine ⟨?_, own _ (by simp)⟩
      rw [own_serve]
      simp only [Functor.map_map, realRuns, Keygen.Wire.host, Keygen.host, get h]
      rcases s[k]? with _ | r
      · rfl
      · dsimp only
        split_ifs
        · rfl
        · simp only [via_bind, via_pure, map_bind, map_pure, via_map, Functor.map_map, put _ h]
        · rfl
  · by_cases h : k = j
    · simp only [others, if_pos h, askByte, serve_map, serve_call, Functor.map_map]
      refine ⟨?_, leaves_map _ (below (.link 0 i) rfl)⟩
      simp only [h, realRuns, Keygen.Wire.host, Keygen.host, here]
      rfl
    · simp only [others, if_neg h]
      refine ⟨?_, own _ (by simp)⟩
      rw [own_serve]
      simp only [Functor.map_map, realRuns, Keygen.Wire.host, Keygen.host, get h]
      rfl
  · have h : k ≠ j := by simpa [opensAt] using hx
    simp only [others, if_neg h]
    refine ⟨?_, own _ (by simp)⟩
    simp only [realRuns, get h]
    rfl
theorem one_le (j : ℕ) : chance c e e' Fw D nm Mac prf expandA H C strong {j} B ≤
    Keygen.Wire.realPr D nm Mac prf c expandA (oneRun c e e' Fw D nm Mac prf expandA H C strong j B) := by
  have := split_of c e e' Fw H expandA C strong B (joinRuns j) (Inv := Joined j) (guarded_wired _) (fun x => ?_)
    (unread_wired (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl) (fun x t hx ht => (others_step c D nm Mac prf expandA j x t hx ht).1)
    (fun x t hx ht => (others_step c D nm Mac prf expandA j x t hx ht).2) (t := ([], [])) (.inl ⟨rfl, Nat.zero_le _⟩)
  · refine (this.pr _).trans_eq (congrArg _ ?_)
    rw [Keygen.Wire.play, via_map, via_serve, oneRun, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
    rfl
  · rcases x with (x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
    case inr =>
      by_cases h : k = j
      · simp only [guard, if_pos h]; trivial
      · simp only [guard, if_neg h]; exact .call_zero (by simp [opensAt, h]) 0
    all_goals first | trivial | exact .call_zero rfl 0
theorem started {n : ℕ} (hn : Starts B n) : chance c e e' Fw D nm Mac prf expandA H C strong Set.univ B ≤
    chance c e e' Fw D nm Mac prf expandA H C strong (Finset.range n : Finset ℕ) B := by
  unfold chance realPr
  refine le_of_eq (congrArg (Env.random Keygen.Call.law).Pr ?_)
  refine (outer_serve c e e' Fw H expandA C strong B _ _ _).trans
    (Eq.trans ?_ (outer_serve c e e' Fw H expandA C strong B _ _ _).symm)
  replace hn : B.first.Calls isStart n := Prog.Calls.of_le (by rintro ((_ | _ | _ | _ | _ | _) | _) h <;> exact h) hn
  have h1 : B.one.Calls isStart n := by
    have := first_calls (W := .plain H expandA) (F := F) (M := M) (guarded_wired (L' := L') isStart) (ι := Unit) B.first [] (f := fun _ => pure)
      (g := pure) (fun _ _ _ => trivial) fun _ => by rw [bind_pure]; exact calls_inl hn
    rwa [bind_pure] at this
  refine bind_congr_leaves (leaves_serve_calls (Inv := fun m s => s.length + m ≤ n) (fun x s m hm hs =>
    leaves_mono (real_length c D nm Mac prf expandA x s) fun r hr => by omega) h1 (by simp)) fun r ⟨m, hm⟩ => ?_
  unfold restOf
  by_cases hk : r.1.1.1 < n
  · simp [hk]
  · have e1 : ∀ i, ((wired G κ L L').share r.1.1.1 i).serve (realRuns c D nm Mac prf expandA) r.2 = pure (none, r.2) := fun i => by
      simp only [askRun, serve_call, realRuns, Keygen.Wire.host, Keygen.host, List.getElem?_eq_none (show r.2.length ≤ r.1.1.1 by omega), Option.bind_none,
        ite_self, via_pure]
    rw [if_neg (c := _ ∈ ((Finset.range n : Finset ℕ) : Set ℕ) ∧ _) (by simp [hk])]
    split
    · simp only [after_eq, serve_seq, e1, pure_bind, serve_pure]
    · rfl
end Nunatak.Whole.Bytes

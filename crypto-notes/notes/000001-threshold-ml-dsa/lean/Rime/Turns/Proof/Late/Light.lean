import Common.Hops.Main
import Rime.Proof.Sessions.CountShape
import Rime.Turns.Proof.Plan
/-! # Rime in turns: the counts of the two layers -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open Rime.Masked (setting Wraps Session)
open Rime.Share (calls_then calls_elim)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {α β : Type}
section Calls
variable {c : Dealt.Call (Masked.signer ρ W) ⊕ Side ρ W T → Bool} {a b : ℕ}
/-- A call of a hash below counts at most a, a message at most b, and a call of an own table nothing. -/
structure Prices (c : Dealt.Call (Masked.signer ρ W) ⊕ Side ρ W T → Bool) (a b : ℕ) : Prop where
  ora : ∀ x, x.isOra → Law.Calls c (below x) a
  msg : ∀ x, ¬ x.isOra → Law.Calls c (below x) b
  side : ∀ z n, Law.Calls c (side z) n
variable (P : Prices c a b)
include P
theorem calls_hashed (pk : PK) (msg : Bytes) : Law.Calls c (digest (hash (T := T)) pk msg) (2 * a) := by
  unfold digest
  exact calls_le (P.ora _ rfl) (fun _ => calls_le (m := 0) (P.ora _ rfl) (fun _ => calls_pure _) le_rfl) (by omega)
omit P in
theorem calls_sides {n : ℕ} {f : Fin n → U ρ W T α} (h : ∀ j, Law.Calls c (f j) 0) : Law.Calls c (each n f) 0 := calls_each (n := 0) h
theorem calls_approval (g i k Wk ctx M) : Law.Calls c (approval (T := T) g i k Wk ctx M) (2 * a) :=
  calls_le (m := 0) (calls_hashed P ..) (fun _ => calls_le (m := 0) (P.side _ 0) (fun _ => Law.calls_map.2
    (calls_sides fun _ => calls_ite (calls_ite (calls_pure _) (P.side _ 0)) (calls_pure _))) le_rfl) le_rfl
theorem calls_binding (g i l k s u S Wk cms sum ctx M) : Law.Calls c (binding (T := T) g i l k s u S Wk cms sum ctx M) (3 * a) := by
  unfold binding
  split
  · refine calls_ite (calls_ite ?_ (calls_pure _)) (calls_pure _)
    refine calls_le (calls_hashed P ..) (fun _ => calls_le (m := 0) (P.ora _ rfl) (fun _ => calls_ite ?_ (calls_pure _)) le_rfl) (by omega)
    exact calls_le (m := 0) (P.side _ 0) (fun _ => calls_pure _) le_rfl
  · exact calls_pure _
theorem calls_opened (p b') : Law.Calls c (opened (T := T) p b') b := Law.calls_map.2 (P.msg _ (by simp [Dealt.Call.isOra]))
theorem calls_filled (b' : Held ρ W T) : Law.Calls c (filled b') 0 :=
  Law.calls_map.2 (calls_sides fun _ => calls_ite (P.side _ 0) (calls_pure _))
theorem calls_shaded (s x) : Law.Calls c (shaded (T := T) s x) 0 := calls_elim (P.side _ 0) fun _ => calls_pure _
theorem calls_passCommit (i l free u salt s) : Law.Calls c (passCommit (T := T) i l free u salt s) b :=
  calls_ite (calls_pure _) (Law.calls_map.2 (P.msg _ (by simp [Dealt.Call.isOra])))
theorem calls_plainStep (form g i l free k s x) : Law.Calls c (plainStep (T := T) form g i l free k s x) (3 * a + b) := by
  cases x with
  | offer => exact Law.calls_mono (Law.calls_map.2 (P.msg _ (by simp [Dealt.Call.isOra]))) (by omega)
  | commit u salt => exact Law.calls_mono (calls_passCommit P ..) (by omega)
  | approve Wk ctx M => exact calls_ite (Law.calls_map.2 (Law.calls_mono (calls_approval P ..) (by omega))) (calls_pure _)
  | reveal u S Wk cms sum ctx M =>
    refine calls_le (calls_binding P ..) (fun o => ?_) le_rfl
    rcases o with _ | _ | b'
    · exact calls_pure _
    · exact calls_pure _
    · exact calls_le (m := 0) (calls_opened P ..) (fun _ => calls_le (n := 0) (m := 0) (calls_ite (calls_le (m := 0)
        (calls_filled P _) (fun _ => P.side _ 0) le_rfl) (calls_pure _)) (fun _ => calls_pure _) le_rfl) le_rfl
  | sign u sd ak =>
    rw [plainStep]
    split
    · refine calls_ite (calls_le (n := 0) (m := b) (calls_ite (Law.calls_map.2 (calls_filled P _)) (calls_pure _))
        (fun ok => Law.calls_map.2 ?_) (by omega)) (calls_pure _)
      exact calls_ite (P.msg _ (by simp [Dealt.Call.isOra])) (calls_pure _)
    · exact calls_pure _
theorem calls_release (z : b = 0) (ws) : ∀ s : Above ρ W T, Law.Calls c (release ws s) 0 := by
  induction ws with
  | nil => exact fun _ => calls_pure _
  | cons w ws ih =>
    intro s; rw [release]
    exact calls_ite (calls_le (m := 0) (calls_opened P ..) (fun _ => ih _) (by omega)) (Law.calls_map.2 (ih _))
theorem calls_lateStep (z : b = 0) (form g i l free k s x) : Law.Calls c (lateStep (T := T) form g i l free k s x) (3 * a) := by
  have m (x) (h : ¬ x.isOra) (n) : Law.Calls c (below x) n := Law.calls_mono (P.msg x h) (by omega)
  cases x with
  | offer => exact Law.calls_map.2 (m _ (by simp [Dealt.Call.isOra]) _)
  | commit u salt => exact Law.calls_mono (calls_passCommit P ..) (by omega)
  | approve Wk ctx M =>
    exact calls_ite (calls_le (m := 0) (calls_approval P ..) (fun _ => Law.calls_map.2 (calls_release P z _ _)) (by omega)) (calls_pure _)
  | reveal u S Wk cms sum ctx M =>
    refine calls_le (m := 0) (calls_binding P ..) (fun o => ?_) le_rfl
    rcases o with _ | _ | b'
    · exact calls_pure _
    · exact calls_pure _
    · refine calls_ite (calls_le (m := 0) (calls_opened P ..) (fun _ => calls_le (n := 0) (m := 0) (calls_ite (calls_pure _)
        (calls_ite (P.side _ 0) (calls_shaded P ..))) (fun _ => calls_pure _) le_rfl) (by omega)) (Law.calls_map.2 (P.side _ 0))
  | sign u sd ak =>
    rw [lateStep]
    split
    · exact calls_ite (calls_ite (Law.calls_map.2 (Law.calls_mono (P.ora _ rfl) (by omega)))
        (Law.calls_map.2 (calls_ite (m _ (by simp [Dealt.Call.isOra]) _) (calls_pure _)))) (calls_pure _)
    · exact calls_pure _
end Calls
theorem prices_ora : Prices (ρ := ρ) (W := W) (T := T) (onBelow Dealt.Call.isOra) 1 0 :=
  ⟨fun _ _ => calls_one _, fun x h => calls_call _ (by show x.isOra.toNat ≤ 0; simp [h]), fun _ _ => calls_call _ (Nat.zero_le _)⟩
theorem prices_msg : Prices (ρ := ρ) (W := W) (T := T) (onBelow (!Dealt.Call.isOra ·)) 0 1 :=
  ⟨fun x h => calls_call _ (by show (!x.isOra).toNat ≤ 0; simp [h]), fun _ _ => calls_one _, fun _ _ => calls_call _ (Nat.zero_le _)⟩

abbrev msgs : Dealt.Call (Masked.signer ρ W) ⊕ Side ρ W T → Bool := onBelow (!Dealt.Call.isOra ·)
/-- A count of calls, with what the results meet, inside a larger count. -/
theorem spends_keep {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {k n : ℕ} {L : α → Prop} {P : α → ℕ → Prop}
    (h : Law.Calls c p k) (l : Leaves L p) (le : k ≤ n) (i : ∀ a m, L a → n - k ≤ m → P a m) : Law.Spends c p n P := by
  induction p generalizing k n with
  | ret a => exact i _ _ l (Nat.sub_le ..)
  | draw p f ih => exact fun b hb => ih b (h b hb) (l b) le i
  | ask x f ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (l r) (Nat.sub_le_sub_right le _) fun a m la hm =>
      i a m la (by have := h.1; omega)⟩
theorem spends_release (ws) : ∀ (s : Above ρ W T) (n : ℕ),
    Law.Spends msgs (release ws s) (n + ws.length + s.waiting.length) fun s' r => n + s'.waiting.length ≤ r := by
  induction ws with
  | nil => exact fun s n => le_of_eq (by simp)
  | cons w ws ih =>
    intro s n; rw [release]
    split_ifs
    · refine Law.spends_bind.2 (Law.spends_of_calls (calls_opened prices_msg ..) (by simp; omega) fun sd m hm => ?_)
      refine Pass.spends_up (ih { s with gates := _ } n) (by simp at hm ⊢; omega) fun s' j j' e e' => ?_
      simp at hm e' ⊢; omega
    · refine Law.spends_map.2 (Pass.spends_up (ih s (n + 1)) (by simp; omega) fun s' j j' e e' => ?_)
      simp at e' ⊢; omega
theorem spends_lateStep (form g i l free k) (s : Above ρ W T) (x) (m : ℕ) : Law.Spends msgs (lateStep form g i l free k s x)
    (m + 1 + s.waiting.length) fun r n => m + r.2.waiting.length ≤ n := by
  have P := prices_msg (ρ := ρ) (W := W) (T := T)
  have one {γ : Type} {p : U ρ W T (γ × Above ρ W T)} (h : Law.Calls msgs p 1) (l : Leaves (·.2.waiting = s.waiting) p) :
      Law.Spends msgs p (m + 1 + s.waiting.length) fun r n => m + r.2.waiting.length ≤ n :=
    spends_keep h l (by omega) fun a n e le => by rw [e]; omega
  cases x with
  | offer => exact one (Law.calls_map.2 (calls_one _)) (leaves_map _ fun _ => rfl)
  | commit u salt => exact one (calls_passCommit P ..) (Share.leaves_ite (fun _ => rfl) fun _ => leaves_map _ fun _ => rfl)
  | approve Wk ctx M =>
    rw [lateStep]
    split_ifs
    · refine Law.spends_bind.2 (Law.spends_of_calls (calls_approval P ..) (by omega) fun r n hn => Law.spends_map.2 ?_)
      exact Pass.spends_up (spends_release s.waiting _ m) (by simp at hn ⊢; omega) fun s' j j' e e' => by simp at e' ⊢; omega
    · show m + s.waiting.length ≤ _; omega
  | reveal u S Wk cms sum ctx M =>
    refine Law.spends_bind.2 (Law.spends_of_calls (calls_binding P ..) (by omega) fun o n hn => ?_)
    rcases o with _ | _ | b'
    · show m + s.waiting.length ≤ n; omega
    · show m + s.waiting.length ≤ n; omega
    · dsimp only
      by_cases h : form = .tags ∨ s.Sent b'.x b'.ap
      · rw [if_pos h]
        exact spends_keep (k := 1) (L := fun r : _ × Above ρ W T => r.2.waiting = s.waiting) (calls_le (m := 0) (calls_opened P ..) (fun _ =>
            calls_le (n := 0) (m := 0) (calls_ite (calls_pure _) (calls_ite (P.side _ 0) (calls_shaded P ..)))
              (fun _ => calls_pure _) le_rfl) le_rfl)
            (Share.leaves_any _ fun _ => Share.leaves_any _ fun _ => rfl) (by omega) fun a j e le => by rw [e]; omega
      · rw [if_neg h]
        exact Law.spends_map.2 (Law.spends_of_calls (P.side _ 0) (by omega) fun r j hj => by simp; omega)
  | sign u sd ak =>
    rw [lateStep]
    split
    · exact one (calls_ite (calls_ite (Law.calls_map.2 (calls_one _)) (Law.calls_map.2 (calls_ite (calls_one _) (calls_pure _))))
        (calls_pure _)) (Share.leaves_ite (fun _ => Share.leaves_ite (fun _ => leaves_map _ fun _ => rfl) fun _ =>
          leaves_map _ fun _ => rfl) fun _ => rfl)
    · show m + s.waiting.length ≤ _; omega

variable {form : Form} {C' : PieceSet (setting ρ W)} {quorum : Bool}
  {gate : Above ρ W T → Gate ρ W T → U ρ W T Seed} {step}
theorem profile_relay (hg : ∀ s x k, Weigh Dealt.Call.isOra k (gate s x) 2) (x s) (o : Dealt.Call.isOra x) :
    ∃ f, relay (quorum := quorum) form C' gate step x s = (·, s) <$> f ∧ ∀ k, Weigh Dealt.Call.isOra k f (max k 2) := by
  rcases x with (x | ⟨gid, mu⟩ | x) | y | _ | _ | _ | _ | _ <;> try cases o
  · exact ⟨_, rfl, fun k => weigh_below rfl (le_max_left ..)⟩
  · exact ⟨_, rfl, fun k => weigh_side _ (by omega)⟩
  · exact ⟨_, rfl, fun k => weigh_mono (hg s x k) (le_max_right ..)⟩
  · exact ⟨_, rfl, fun k => weigh_below rfl (le_max_left ..)⟩
theorem spends_relay {c} {n : ℕ} {P : Above ρ W T → ℕ → Prop} {s : Above ρ W T} {b : ℕ}
    (msg : ∀ x, ¬ x.isOra → Law.Calls c (below (T := T) x) b) (le : b ≤ n) (same : ∀ s' m, s'.waiting = s.waiting → n - b ≤ m → P s' m)
    (move : ∀ s' s'' m, s''.waiting = s'.waiting → P s' m → P s'' m)
    (hs : ∀ g i l free k x, Law.Spends c (step g i l free k s x) n fun r m => P r.2 m) (x) (o : ¬ Dealt.Call.isOra x) :
    Law.Spends c (relay (quorum := quorum) form C' gate step x s) n fun r m => P r.2 m := by
  have one {γ : Type} (y) (h : ¬ y.isOra) (f : y.Reply → γ × Above ρ W T) (e : ∀ r, (f r).2.waiting = s.waiting) :
      Law.Spends c (f <$> below y) n fun r m => P r.2 m :=
    Law.spends_map.2 (Law.spends_of_calls (msg y h) le fun r m hm => same _ _ (e r) hm)
  rcases x with (x | ⟨gid, mu⟩ | x) | y | _ | img | ⟨i, E, k⟩ | ⟨gid, vs⟩ | ⟨i, l, free, x⟩ <;> try exact absurd rfl o
  · exact one _ (by simp [Dealt.Call.isOra]) _ fun _ => rfl
  · exact one _ (by simp [Dealt.Call.isOra]) _ fun r => by cases r <;> rfl
  · exact one _ (by simp [Dealt.Call.isOra]) _ fun r => by cases r <;> rfl
  · exact one _ (by simp [Dealt.Call.isOra]) _ fun r => by dsimp only; split; (split_ifs <;> rfl); rfl
  · rw [relay]
    split
    · exact Law.spends_map.2 ((hs ..).imp fun r m h => move r.2 _ _ rfl h)
    · exact same _ _ rfl (Nat.sub_le ..)
theorem light_of {L : Down (ρ := ρ) (W := W) (T := T) form quorum} (pr : L.Profile Dealt.Call.isOra Dealt.Call.isOra (max · 2))
    (st : L.Steps Dealt.Call.isOra (onBelow Dealt.Call.isOra) (fun _ => True) 3) (left : L.σ → ℕ → ℕ)
    (bu : ∀ N, L.Budget Dealt.Call.isOra (onBelow (!Dealt.Call.isOra ·)) left N N) : Light form L :=
  ⟨pr, fun B N h => ⟨(owns _ _ _ _ _ _ _ _ L _ _ B N h).1 _ _ st,
    (passes _ _ _ _ _ _ _ _ L _ _ _ pr).2.1 B N ((owns _ _ _ _ _ _ _ _ L _ _ B N h).2.1 left N (bu N))⟩⟩
theorem lights : Lights := fun ρ W T form C' => by
  refine ⟨light_of (profile_relay fun s x k => ?_) ⟨fun _ => trivial, fun x s o _ => ?_, fun _ _ _ => trivial⟩
      (fun s m => m + s.waiting.length) fun N => ⟨fun _ => le_rfl, fun x s m o => ?_, fun _ _ _ => trivial⟩,
    light_of (profile_relay fun s x k => weigh_side _ (by omega)) ⟨fun _ => trivial, fun x s o _ => ?_, fun _ _ _ => trivial⟩
      (fun _ m => m) fun N => ⟨fun _ => le_rfl, fun x s m o => ?_, fun _ _ _ => trivial⟩⟩
  · refine weigh_bind (n := 1) (m := 1) (weigh_side _ le_rfl) fun ap => ?_
    split_ifs
    · unfold shaded; cases s.gates (x.fill 0); exacts [weigh_side _ le_rfl, trivial]
    · exact weigh_side _ le_rfl
  · exact spends_relay (P := fun _ _ => True) prices_ora.msg (by omega) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun g i l free k x => Law.calls_iff.1 (calls_lateStep prices_ora rfl ..)) x o
  · exact spends_relay (P := fun s' r => m + s'.waiting.length ≤ r) prices_msg.msg (by omega) (fun s' r e le => by rw [e]; omega)
      (fun _ _ _ e h => by rw [e]; exact h) (fun g i l free k x => spends_lateStep ..) x o
  · exact spends_relay (P := fun _ _ => True) prices_ora.msg (by omega) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun g i l free k x => Law.calls_iff.1 (calls_plainStep prices_ora ..)) x o
  · exact spends_relay (P := fun _ r => m ≤ r) prices_msg.msg (by omega) (fun s' r e le => by omega)
      (fun _ _ _ _ h => h) (fun g i l free k x => Law.spends_of_calls (calls_plainStep prices_msg ..) (by omega) fun _ _ h => by omega) x o
end Rime.Turns

import Common.Hops.Proof.PassTop
import Refine.MoulinMajorityFull.Proof.ClaimSpec
import Refine.MoulinMajorityFull.Proof.RelayLayer
/-! # The calls that the relay makes below -/
open Common.Hop MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Sends onBelow)
variable {G : Setup} {α β : Type}

section
variable {Q : Type} {R : Q → Type} {γ : Type}
theorem calls_all {p : Prog Q R γ} {n : ℕ} (c : Q → Bool) (h : Law.Calls (fun _ => true) p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := h
    have e : (c x).toNat ≤ 1 := by cases c x <;> simp
    simp only [Bool.toNat_true] at h1 h2
    exact ⟨e.trans h1, fun r => Law.calls_mono (ih r (h2 r)) (by omega)⟩
theorem calls_ask {x : Q} {k : R x → Prog Q R γ} {n : ℕ} (h : ∀ r, Law.Calls (fun _ => true) (k r) n) :
    Law.Calls (fun _ => true) (Prog.ask x k) (n + 1) :=
  ⟨by simp, fun r => by simpa using h r⟩
theorem calls_ret {c : Q → Bool} {a : γ} {n : ℕ} : Law.Calls c (Prog.ret a : Prog Q R γ) n := trivial
end

theorem calls_mapM {Q ι γ : Type} {R : Q → Type} {c : Q → Bool} {f : ι → Prog Q R γ} {n : ℕ}
    (h : ∀ i, Law.Calls c (f i) n) (L : List ι) : Law.Calls c (L.mapM f) (L.length * n) := by
  induction L with
  | nil => trivial
  | cons i L ih =>
    rw [List.mapM_cons]
    exact calls_le (h i) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by simp [Nat.succ_mul]; omega)
theorem prog_bind_assoc {Q : Type} {R : Q → Type} {α β γ : Type} (p : Prog Q R α) (f : α → Prog Q R β)
    (g : β → Prog Q R γ) : (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | draw d k ih => simp only [Prog.bind, ih]
  | ask x k ih => simp only [Prog.bind, ih]
theorem calls_ask_free {Q : Type} {R : Q → Type} {γ : Type} {c : Q → Bool} {x : Q} {k : R x → Prog Q R γ} {n : ℕ}
    (hx : c x = false) (h : ∀ r, Law.Calls c (k r) n) : Law.Calls c (Prog.ask x k) n :=
  ⟨by simp [hx], fun r => by simpa [hx] using h r⟩
theorem calls_ask_one {Q : Type} {R : Q → Type} {γ : Type} {c : Q → Bool} {x : Q} {k : R x → Prog Q R γ} {n : ℕ}
    (h : ∀ r, Law.Calls c (k r) n) : Law.Calls c (Prog.ask x k) (n + 1) :=
  ⟨by cases c x <;> simp, fun r => Law.calls_mono (h r) (by cases c x <;> simp)⟩
abbrev msgs : Call G ⊕ Empty → Bool := onBelow (!isOra ·)
theorem approvalRead_calls (c : Call G ⊕ Empty → Bool) (nm m : Bytes) : Law.Calls c (approvalRead (G := G) nm m) 1 := by
  simp only [approvalRead, hashing, real, below, Law.map_eq, Prog.bind]
  exact calls_ask_one fun _ => calls_ret
theorem approvalRead_msgs (nm m : Bytes) : Law.Calls (msgs (G := G)) (approvalRead (G := G) nm m) 0 := by
  simp only [approvalRead, hashing, real, below, Law.map_eq, Prog.bind]
  exact calls_ask_free rfl fun _ => calls_ret
theorem withdrawReads_calls (c : Call G ⊕ Empty → Bool) (p : Proc G) (m : Bytes) :
    Law.Calls c (p.withdrawReads m) 549755813888 := by
  unfold Proc.withdrawReads
  refine calls_le (m := 0) (calls_mapM (fun n => approvalRead_calls c n m) _) (fun _ => trivial) ?_
  have : p.names.length ≤ 2 ^ 39 := List.length_take_le _ _
  norm_num at this ⊢; omega
theorem withdrawReads_msgs (p : Proc G) (m : Bytes) : Law.Calls (msgs (G := G)) (p.withdrawReads m) 0 := by
  unfold Proc.withdrawReads
  exact calls_le (m := 0) (calls_mapM (fun n => approvalRead_msgs n m) _) (fun _ => trivial) (by simp)

set_option maxHeartbeats 1000000 in
theorem host_calls (k : Kit G) (N : ℕ) (x : Move G) (s : St G) :
    Law.Calls (fun _ => true) (St.host k N x s) 549755813896 := by
  cases x <;>
  simp only [St.host, St.ask, St.start, St.sign, St.step, St.disclose, St.finish, Proc.word, Proc.approveKey, Proc.approve,
    Proc.vouch, Proc.reshare, passing, fileIn, RunOf.digest, keyHashing, certRead, approvalRead, real, below, saying, hashing,
    Law.map_eq, bind, pure, Prog.bind] <;>
  repeat (first
    | exact calls_ret
    | (apply calls_ask; intro _)
    | split
    | simp only [Prog.bind]
    | rw [prog_bind_assoc]
    | (refine calls_le (m := 7) (withdrawReads_calls _ _ _) (fun _ => ?_) (by norm_num)))
set_option maxHeartbeats 1000000 in
theorem host_msgs (k : Kit G) (N : ℕ) (x : Move G) (s : St G) : Law.Calls (msgs (G := G)) (St.host k N x s) 8 := by
  cases x <;>
  simp only [St.host, St.ask, St.start, St.sign, St.step, St.disclose, St.finish, Proc.word, Proc.approveKey, Proc.approve,
    Proc.vouch, Proc.reshare, passing, fileIn, RunOf.digest, keyHashing, certRead, approvalRead, real, below, saying, hashing,
    Law.map_eq, bind, pure, Prog.bind] <;>
  repeat (first
    | exact calls_ret
    | (apply calls_ask_free rfl; intro _)
    | (apply calls_ask_one; intro _)
    | split
    | simp only [Prog.bind]
    | rw [prog_bind_assoc]
    | (refine calls_le (m := 8) (withdrawReads_msgs _ _) (fun _ => ?_) (by norm_num)))

theorem relay_costs (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (hfin : ∀ a s, Law.Calls (fun _ => true) (fin a s) 0) :
    Relay.Costs (relay k N fin) := by
  have steps (c : Call G ⊕ Empty → Bool) :
      (relay k N fin).Steps Move.isOra c (fun _ => True) 549755813896 :=
    ⟨fun _ => trivial, fun x s _ _ => Law.calls_iff.1 (calls_all c (host_calls k N x s)),
      fun a s _ => Law.calls_mono (calls_all c (hfin a s)) (Nat.zero_le _)⟩
  have budget (M : ℕ) :
      (relay k N fin).Budget Move.isOra (msgs (G := G)) (fun _ m => 8 * m) M (8 * M) :=
    ⟨fun _ => Nat.le_refl _,
      fun x s m _ => Law.spends_of_calls (host_msgs k N x s) (by omega) fun _ _ h => by omega,
      fun a s m => Law.calls_mono (calls_all _ (hfin a s)) (Nat.zero_le _)⟩
  refine ⟨?_, fun A M hA => ⟨?_, ?_⟩⟩
  · rintro (z | f | _ | _ | _) s hx <;> simp [Move.isOra] at hx
    · exact ⟨real (.ora z), rfl, fun _ => ⟨rfl, by unfold weigh; omega, fun _ => trivial⟩⟩
    · exact ⟨real (.fn f), rfl, fun _ => ⟨rfl, by unfold weigh; omega, fun _ => trivial⟩⟩
  · have o := Pass.owns _ _ _ _ _ _ _ _ (relay k N fin) Move.isOra (onBelow isOra) A M hA
    exact o.2.2 _ _ (by unfold own; exact Nat.mul_le_mul_right _ (by norm_num)) (o.1 _ _ (steps _))
  · have o := Pass.owns _ _ _ _ _ _ _ _ (relay k N fin) Move.isOra (onBelow (!isOra ·)) A M hA
    refine Pass.sends_layer (c := weigh) ?_ (o.2.2 _ _ (by unfold sent; omega) (o.2.1 _ _ (budget M)))
    rintro (z | f | _ | _ | _) s hx <;> simp [Move.isOra] at hx
    · exact ⟨real (.ora z), rfl, fun _ => ⟨rfl, by unfold weigh; omega, fun _ => trivial⟩⟩
    · exact ⟨real (.fn f), rfl, fun _ => ⟨rfl, by unfold weigh; omega, fun _ => trivial⟩⟩
end Refine.MoulinMajorityFull

import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Proof.Packed.Base
import MoulinMajority.WithoutKeyFile.Model.Bytes.Approvals
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Join
open Classical Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} {N a b a₁ b₁ : ℕ}

structure Cnt (N : ℕ) (p : D G β) (a b : ℕ) : Prop where
  out : ∀ s : Hosts G, s.seen.length ≤ N → Law.Calls (fun _ => true) (p s) a ∧
    Law.Calls (!ByteMove.isOra ·) (p s) b ∧ Leaves (fun r => r.2.seen.length ≤ N + a) (p s)
theorem d_bind (p : D G β) (f : β → D G γ) (s : Hosts G) :
    (p >>= f) s = (p s).bind fun r => match r.1 with | some x => f x r.2 | none => .ret (none, r.2) := by
  show (p s).bind _ = _
  congr 1
  funext r
  rcases r with ⟨_ | x, s'⟩ <;> rfl
theorem calls_leaves {Q α : Type} {R : Q → Type} {c : Q → Bool} {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {n m : ℕ}
    (h : Law.Calls c p n) (l : Leaves P p) (u : ∀ x, P x → Law.Calls c (f x) m) : Law.Calls c (p.bind f) (n + m) := by
  induction p generalizing n with
  | ret x => exact Law.calls_mono (u x l) (Nat.le_add_left ..)
  | draw q g ih => exact fun y v => ih y (h y v) (l y)
  | ask x g ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun y => by
      rw [Nat.add_comm, Nat.add_sub_assoc h.1, Nat.add_comm]; exact ih y (h.2 y) (l y)⟩
theorem leaves_imp {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret x => exact i x h
  | draw q g ih => exact fun y => ih y (h y)
  | ask x g ih => exact fun y => ih y (h y)
theorem leaves_then {Q α : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β}
    (h : Leaves P p) (u : ∀ x, P x → Leaves P' (f x)) : Leaves P' (p.bind f) := by
  induction p with
  | ret x => exact u x h
  | draw q g ih => exact fun y => ih y (h y)
  | ask x g ih => exact fun y => ih y (h y)
theorem Cnt.mono {p : D G β} (h : Cnt N p a₁ b₁) (la : a₁ ≤ a) (lb : b₁ ≤ b) : Cnt N p a b := .mk fun s u =>
  ⟨Law.calls_mono (h.out s u).1 la, Law.calls_mono (h.out s u).2.1 lb, leaves_imp (h.out s u).2.2 fun _ v => by omega⟩
theorem cnt_bind {p : D G β} {f : β → D G γ} (hp : Cnt N p a₁ b₁) (la : a₁ ≤ a) (lb : b₁ ≤ b)
    (hf : ∀ x, Cnt (N + a₁) (f x) (a - a₁) (b - b₁)) : Cnt N (p >>= f) a b := .mk fun s u => by
  rw [d_bind]
  obtain ⟨h1, h2, h3⟩ := hp.out s u
  refine ⟨?_, ?_, leaves_then h3 fun r v => ?_⟩
  · refine (Nat.add_sub_cancel' la) ▸ calls_leaves h1 h3 fun r v => ?_
    rcases r with ⟨_ | x, s'⟩
    exacts [trivial, ((hf x).out s' v).1]
  · refine (Nat.add_sub_cancel' lb) ▸ calls_leaves h2 h3 fun r v => ?_
    rcases r with ⟨_ | x, s'⟩
    exacts [trivial, ((hf x).out s' v).2.1]
  · rcases r with ⟨_ | x, s'⟩
    · exact v.trans (by omega)
    · exact leaves_imp ((hf x).out s' v).2.2 fun _ w => by omega
theorem cnt_get {f : Hosts G → D G γ} (hf : ∀ s : Hosts G, s.seen.length ≤ N → Cnt N (f s) a b) : Cnt N (get >>= f) a b :=
  .mk fun s u => (hf s u).out s u
theorem cnt_pure (x : β) : Cnt N (pure x : D G β) a b := .mk fun _ u => ⟨trivial, trivial, u.trans (Nat.le_add_right ..)⟩
theorem cnt_fail : Cnt N (failure : D G β) a b := .mk fun _ u => ⟨trivial, trivial, u.trans (Nat.le_add_right ..)⟩
theorem cnt_need (p : Prop) : Cnt N (need p : D G Unit) 0 0 := by
  unfold need; split_ifs; exacts [cnt_pure _, cnt_fail]
theorem cnt_set {s' : Hosts G} (h : s'.seen.length ≤ N) : Cnt N (set s' : D G PUnit) 0 0 := .mk fun _ _ => ⟨trivial, trivial, h⟩
theorem cnt_modify {f : Hosts G → Hosts G} (h : ∀ s, (f s).seen = s.seen) : Cnt N (modify f : D G PUnit) 0 0 :=
  .mk fun s u => ⟨trivial, trivial, (congrArg List.length (h s)).trans_le u⟩
theorem cnt_pass (x : ByteMove G) (f : x.Reply → Option β) : Cnt N (pass x f) 1 1 := .mk fun _ u =>
  ⟨⟨le_rfl, fun _ => trivial⟩, ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ => u.trans (Nat.le_add_right ..)⟩
theorem cnt_ora (z) : Cnt N (ora z : D G _) 1 0 := .mk fun _ u =>
  ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, fun _ => u.trans (Nat.le_add_right ..)⟩
theorem cnt_hashed (w y) : Cnt N (hashed w y : D G _) 1 0 := .mk fun _ u =>
  ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, fun _ => Nat.succ_le_succ u⟩
theorem cnt_map {p : D G β} (f : β → γ) (h : Cnt N p a b) : Cnt N (f <$> p) a b :=
  cnt_bind (f := fun x => pure (f x)) h le_rfl le_rfl fun _ => cnt_pure _
theorem cnt_ite {P : Prop} [Decidable P] {p q : D G β} (h : Cnt N p a b) (h' : Cnt N q a b) : Cnt N (if P then p else q) a b := by
  split_ifs <;> assumption
theorem cnt_key (r : Report) : Cnt N (r.keyHash : D G _) 3 0 := by
  unfold Report.keyHash
  repeat' (first
    | exact fun (_ : Hosts G) => rfl | with_reducible_and_instances exact cnt_pure _ | with_reducible_and_instances exact cnt_fail
    | with_reducible_and_instances refine (cnt_modify ?_).mono (by omega) (by omega)
    | with_reducible_and_instances exact (cnt_hashed _ _).mono (by omega) (by omega) | with_reducible_and_instances exact (cnt_pass _ _).mono (by omega) (by omega)
    | with_reducible_and_instances refine cnt_get fun _ _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_hashed _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_ora _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_need _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pass _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_set (by assumption)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_modify ?_) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pure (a := 0) (b := 0) _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_fail (a := 0) (b := 0)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_ite ?_ ?_ | split | dsimp only)
theorem cnt_holding (r : Report) : Cnt N (holding r : D G _) 1 0 := cnt_map _ (cnt_hashed _ _)
theorem cnt_verify (pk m σ) : Cnt N (verify (fun y => (ora (.h y) : D G _)) pk m σ) 4 0 := by
  unfold verify recompute digest
  refine cnt_bind (a₁ := 3) (b₁ := 0) (cnt_bind (a₁ := 2) (b₁ := 0) ?_ (by omega) (by omega) fun _ => ?_) (by omega) (by omega) fun _ => ?_
  all_goals repeat' (first
    | exact fun (_ : Hosts G) => rfl | with_reducible_and_instances exact cnt_pure _ | with_reducible_and_instances exact cnt_fail
    | with_reducible_and_instances refine (cnt_modify ?_).mono (by omega) (by omega)
    | with_reducible_and_instances exact (cnt_hashed _ _).mono (by omega) (by omega) | with_reducible_and_instances exact (cnt_pass _ _).mono (by omega) (by omega)
    | with_reducible_and_instances refine cnt_get fun _ _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_hashed _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_ora _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_need _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pass _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_set (by assumption)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_modify ?_) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pure (a := 0) (b := 0) _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_fail (a := 0) (b := 0)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_ite ?_ ?_ | split | dsimp only)
theorem cnt_cert (f : File) : Cnt N (certified f : D G _) 6 0 := by
  unfold certified
  repeat' (first
    | exact fun (_ : Hosts G) => rfl | with_reducible_and_instances exact cnt_pure _ | with_reducible_and_instances exact cnt_fail
    | with_reducible_and_instances refine (cnt_modify ?_).mono (by omega) (by omega)
    | with_reducible_and_instances exact (cnt_hashed _ _).mono (by omega) (by omega) | with_reducible_and_instances exact (cnt_pass _ _).mono (by omega) (by omega)
    | with_reducible_and_instances refine cnt_get fun _ _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_hashed _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_ora _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_need _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pass _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_set (by assumption)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_modify ?_) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pure (a := 0) (b := 0) _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_fail (a := 0) (b := 0)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_holding _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_verify _ _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_ite ?_ ?_ | split | dsimp only)
variable (k : Kit G)
theorem cnt_own (h r) : Cnt N (ownRecord k h r) 6 0 := by
  unfold ownRecord
  repeat' (first
    | exact fun (_ : Hosts G) => rfl | with_reducible_and_instances exact cnt_pure _ | with_reducible_and_instances exact cnt_fail
    | with_reducible_and_instances refine (cnt_modify ?_).mono (by omega) (by omega)
    | with_reducible_and_instances exact (cnt_hashed _ _).mono (by omega) (by omega) | with_reducible_and_instances exact (cnt_pass _ _).mono (by omega) (by omega)
    | with_reducible_and_instances refine cnt_get fun _ _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_hashed _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_ora _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_need _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pass _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_set (by assumption)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_modify ?_) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pure (a := 0) (b := 0) _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_fail (a := 0) (b := 0)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_key _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_ite ?_ ?_ | split | dsimp only)
theorem cnt_word (w : OperatorCall G) : Cnt N (w.answer k) 20 0 := by
  cases w <;> unfold OperatorCall.answer
  all_goals repeat' (first
    | exact fun (_ : Hosts G) => rfl | with_reducible_and_instances exact cnt_pure _ | with_reducible_and_instances exact cnt_fail
    | with_reducible_and_instances refine (cnt_modify ?_).mono (by omega) (by omega)
    | with_reducible_and_instances exact (cnt_hashed _ _).mono (by omega) (by omega) | with_reducible_and_instances exact (cnt_pass _ _).mono (by omega) (by omega)
    | with_reducible_and_instances refine cnt_get fun _ _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_hashed _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_ora _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_need _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pass _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_set (by assumption)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_modify ?_) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pure (a := 0) (b := 0) _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_fail (a := 0) (b := 0)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_key _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_holding _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_cert _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_own _ _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_map _ (cnt_own _ _ _)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_ite ?_ ?_ | split | dsimp only)
theorem cnt_starting (j data) : Cnt N (starting k j data) 20 1 := by
  unfold starting
  repeat' (first
    | exact fun (_ : Hosts G) => rfl | with_reducible_and_instances exact cnt_pure _ | with_reducible_and_instances exact cnt_fail
    | with_reducible_and_instances refine (cnt_modify ?_).mono (by omega) (by omega)
    | with_reducible_and_instances exact (cnt_hashed _ _).mono (by omega) (by omega) | with_reducible_and_instances exact (cnt_pass _ _).mono (by omega) (by omega)
    | with_reducible_and_instances refine cnt_get fun _ _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_hashed _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_ora _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_need _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pass _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_set (by assumption)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_modify ?_) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pure (a := 0) (b := 0) _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_fail (a := 0) (b := 0)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_key _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_ite ?_ ?_ | split | dsimp only)
theorem cnt_respond (c common private') : Cnt N (respond k c common private') 20 1 := by
  unfold respond
  repeat' (first
    | exact fun (_ : Hosts G) => rfl | with_reducible_and_instances exact cnt_pure _ | with_reducible_and_instances exact cnt_fail
    | with_reducible_and_instances refine (cnt_modify ?_).mono (by omega) (by omega)
    | with_reducible_and_instances exact (cnt_hashed _ _).mono (by omega) (by omega) | with_reducible_and_instances exact (cnt_pass _ _).mono (by omega) (by omega)
    | with_reducible_and_instances refine cnt_get fun _ _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_hashed _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_ora _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_need _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pass _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_set (by assumption)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_modify ?_) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pure (a := 0) (b := 0) _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_fail (a := 0) (b := 0)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_key _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_ite ?_ ?_ | split | dsimp only)
theorem cnt_act (x : ByteMove G) : Cnt N (act k x) 20 1 := by
  cases x <;> unfold act
  case start => exact cnt_starting ..
  case reply => exact cnt_respond ..
  all_goals repeat' (first
    | exact fun (_ : Hosts G) => rfl | with_reducible_and_instances exact cnt_pure _ | with_reducible_and_instances exact cnt_fail
    | with_reducible_and_instances refine (cnt_modify ?_).mono (by omega) (by omega)
    | with_reducible_and_instances exact (cnt_hashed _ _).mono (by omega) (by omega) | with_reducible_and_instances exact (cnt_pass _ _).mono (by omega) (by omega)
    | with_reducible_and_instances refine cnt_get fun _ _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_hashed _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_ora _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_need _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pass _ _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_set (by assumption)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_modify ?_) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_pure (a := 0) (b := 0) _) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_bind (cnt_fail (a := 0) (b := 0)) (by omega) (by omega) fun _ => ?_
    | with_reducible_and_instances refine cnt_ite ?_ ?_ | split | dsimp only)
theorem answer_cnt (x : Call G) (s : Hosts G) : Law.Calls (fun _ => true) (answer k x s) 20 ∧
    Law.Calls (!ByteMove.isOra ·) (answer k x s) 1 ∧ Leaves (fun r => r.2.seen.length ≤ s.seen.length + 20) (answer k x s) := by
  rcases x with w | x
  · exact ((cnt_word k w).mono le_rfl (Nat.zero_le 1)).out s le_rfl
  · cases x
    case committee a b => exact (cnt_act k (.committee a b)).out s le_rfl
    case start a b => exact (cnt_act k (.start a b)).out s le_rfl
    case reply a b c => exact (cnt_act k (.reply a b c)).out s le_rfl
    case abort a => exact (cnt_act k (.abort a)).out s le_rfl
    case sign a b => exact (cnt_act k (.sign a b)).out s le_rfl
    all_goals first
      | exact ⟨⟨(by decide : 1 ≤ 20), fun _ => trivial⟩, ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ => Nat.le_add_right ..⟩
end MoulinMajority.WithoutKeyFile.Approvals.Join

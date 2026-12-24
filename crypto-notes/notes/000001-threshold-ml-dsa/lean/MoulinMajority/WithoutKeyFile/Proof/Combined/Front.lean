import MoulinMajority.Proof.FlowBase
import MoulinMajority.WithoutKeyFile.Proof.Approvals.JoinPath
import MoulinMajority.WithoutKeyFile.Proof.Approvals.JoinSmall
import MoulinMajority.WithoutKeyFile.Proof.Combined.Plan
open Common.Hop MoulinMajority.WithoutKeyFile.Approvals
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.WithoutKeyFile.Approvals.Join
variable {G : Setup} {α β : Type}

theorem small_tested : Approvals.Small (G := G) fun o : End G => tested o.1 := fun o s => by
  rcases o with ⟨w | o | o, y⟩
  exacts [(cnt_pure (N := s.seen.length) _).out s le_rfl, small_cert o s, small_trust o s]

theorem answer_one (k : Kit G) (x : Call G) (h : isOra x) (s : Hosts G) : Law.Calls ByteMove.isOra (Approvals.answer k x s) 1 := by
  rcases x with w | x
  · cases h
  · cases x
    case ora | fn => exact ⟨le_rfl, fun _ => trivial⟩
    all_goals cases h

theorem calls_add {Q γ δ : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R γ} {f : γ → Prog Q R δ} {a b : ℕ}
    (h : Law.Calls c p a) (u : ∀ x, Law.Calls c (f x) b) : Law.Calls c (p.bind f) (a + b) := by
  induction p generalizing a with
  | ret x => exact Law.calls_mono (u x) (Nat.le_add_left ..)
  | draw q g ih => exact fun y v => ih y (h y v)
  | ask x g ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun y => Law.calls_mono (ih y (h.2 y)) (by have := h.1; omega)⟩

theorem serve_calls (k : Kit G) {p : Prog (Call G) Reply β} {h M : ℕ} (c : Law.Calls isOra p h)
    (u : Law.Calls (!isOra ·) p M) (s : Hosts G) : Law.Calls ByteMove.isOra (p.serve (Approvals.answer k) s) (h + 20 * M) := by
  have one (x : ByteMove G) : x.isOra.toNat ≤ true.toNat := Bool.toNat_le _
  induction p generalizing h M s with
  | ret a => trivial
  | draw q f ih => exact fun b m => ih b (c b m) (u b m) s
  | ask x f ih =>
    by_cases e : isOra x
    · have l : 1 ≤ h := by simpa [e] using c.1
      have c' (r) : Law.Calls isOra (f r) (h - 1) := by simpa [e] using c.2 r
      have u' (r) : Law.Calls (!isOra ·) (f r) M := by simpa [e] using u.2 r
      exact Law.calls_mono (calls_add (answer_one k x e s) fun r => ih r.1 (c' r.1) (u' r.1) r.2) (by omega)
    · have l : 1 ≤ M := by simpa [e] using u.1
      have c' (r) : Law.Calls isOra (f r) h := by simpa [e] using c.2 r
      have u' (r) : Law.Calls (!isOra ·) (f r) (M - 1) := by simpa [e] using u.2 r
      exact Law.calls_mono (calls_add (calls_less (answer_cnt k x s).1 one) fun r => ih r.1 (c' r.1) (u' r.1) r.2) (by omega)

theorem gate_calls (k : Kit G) {out : α → D G (Bool × Win)} (small : Approvals.Small out) {A : (Party G → Bytes) → Prog (Call G) Reply α}
    {h M : ℕ} (c : ∀ i, Law.Calls isOra (A i) h) (u : Sends isOra A M) (i) :
    Law.Calls ByteMove.isOra ((approvalLayer k out).run A i) (h + 20 * M + 32) := by
  rw [gate_run]
  exact calls_add (serve_calls k (c i) (u i) _) fun r => Law.calls_map.2 (calls_less (small r.1 r.2).1 fun _ => Bool.toNat_le _)
theorem gate_sends (k : Kit G) {out : α → D G (Bool × Win)} (small : Approvals.Small out) {A : (Party G → Bytes) → Prog (Call G) Reply α}
    {M : ℕ} (u : Sends isOra A M) : Sends ByteMove.isOra ((approvalLayer k out).run A) (M + 2) := by
  have P := tools.passes _ _ _ _ _ _ _ _ (approvalLayer k out) isOra ByteMove.isOra id (gate_profile k out)
  have := (tools.owns _ _ _ _ _ _ _ _ (approvalLayer k out) isOra _ A M u).1 _ _ (gate_steps k out (!ByteMove.isOra ·) 1
    (fun x s => (answer_cnt k x s).2.1) fun a s => Law.calls_mono (small a s).2.1 (Nat.zero_le _))
  rw [one_mul] at this
  exact P.2.1 A _ this

theorem front_of (m : Met) : FrontCalls := fun G k n M h A ok hM => by
  obtain ⟨s, -, c⟩ := m G k n M A ok hM
  exact ⟨fun i => Law.calls_mono (gate_sends k small_tested s i) (by omega), fun hA i =>
    Law.calls_mono (gate_calls k small_tested (c h hA) s i) (by omega)⟩
end MoulinMajority.WithoutKeyFile.OnBytes

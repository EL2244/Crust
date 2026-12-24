import MoulinMajority.Model.Bytes.KemQueries
import MoulinMajority.Proof.UniformRelay.One
open MoulinMajority.Approvals MoulinMajority.ManyKeys MoulinMajority.OnBytes MoulinMajority.OnBytes.SolverCalls
noncomputable section
namespace MoulinMajority.UniformRelay.Approved
open Classical Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.OnBytes.KemSolverCalls
open MoulinMajority.OnBytes (End Play meeting front probed)
open Common (Layer onBelow)
open Common.Hop (tools Weigh)
variable {G : Setup} {α β : Type} (k : Kit G)

section
variable {I Q I' Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {L : Layer I R α I' R' β} {o : Q → Bool} {o' o'' : Q' → Bool}
theorem passed {c Inv w N} {A : I → Prog Q R α} (p : L.Profile o o' c) (s : L.Steps o (onBelow (!o' ·)) Inv w) (h : Sends o A N) :
    Sends o' (L.run A) (w * (N + 2)) :=
  (tools.passes _ _ _ _ _ _ _ _ L o o' c p).2.1 A _ ((tools.owns _ _ _ _ _ _ _ _ L o _ A N h).1 _ _ s)
theorem weigh_more (l : ∀ x, o' x → o'' x) {p : Prog (Q' ⊕ Z) (Two R' V) β} {n m : ℕ} (h : Weigh o' n p m) : Weigh o'' n p m := by
  induction p generalizing m with
  | ret a => trivial
  | draw q f ih => exact h.elim
  | ask y f ih =>
    rcases y with x | z
    exacts [⟨l x h.1, h.2.1, fun r => ih r (h.2.2 r)⟩, ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem ring_quiet (c : Q → Bool) (t own) (x : KemCall G) (s) : Law.Calls c (KemCall.answer (R := R) k t own x s) 0 := by
  cases x
  · rw [KemCall.answer]; split
    exacts [fun _ _ => trivial, trivial]
  · trivial
end
theorem many_sent : (toMany k).Steps (fun _ => false) (onBelow fun _ => !false) (fun _ => True) 1 := by
  refine ⟨fun _ _ _ => trivial, fun x s _ _ => Law.calls_iff.1 ?_, fun _ _ _ => trivial⟩
  cases x <;> dsimp only [toMany] <;> split
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩, trivial]
theorem kem_sent (n h) : (toKem k n h).Steps (fun _ => false) (onBelow fun _ => !false) (fun _ => True) 1 := by
  refine ⟨fun _ _ _ => trivial, fun x ⟨s, y⟩ _ _ => Law.calls_iff.1 ?_, fun _ _ _ => trivial⟩
  cases x <;> dsimp only [toKem] <;> split_ifs
  all_goals first
    | exact ⟨le_rfl, fun _ => trivial⟩ | exact fun _ _ => trivial | trivial
    | exact Law.calls_map.2 (Law.calls_mono (ring_quiet ..) (Nat.zero_le _))
theorem safe_sent {B : (Party G → Bytes) → Prog (SecretCall G) SecretCall.Reply Bool} {M : ℕ} (h : Sends direct B M) :
    Sends (fun _ => false) ((safe k false).run B) (1 * (M + 2)) := by
  refine passed (c := fun _ => 1) (fun x s hx => ?_) (Inv := fun _ => True)
    ⟨fun _ => trivial, fun x s _ _ => Law.calls_iff.1 (ByteMove.safe_rings k s x), fun _ _ _ => trivial⟩ h
  cases x with
  | ask f => exact ⟨.ask (.inr f) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | tag n y => exact ⟨(·.read 0 32) <$> Safe.prfAt (s.pairs.getD n []) "echo" y, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | check n y τ =>
    exact ⟨(fun u => decide (τ = u.read 0 32)) <$> Safe.prfAt (s.pairs.getD n []) "echo" y, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | _ => cases hx
theorem less_direct (x : SecretCall G) : (!direct x).toNat ≤ (!Sec.isOra x).toNat := by cases x <;> simp [direct, Sec.isOra]
theorem above_sent (hk : k.Ok) (last : α → State G → Box.X Bool) {A N} (h : Sends ByteMove.isOra A N) :
    Sends direct ((above k last).run A) (2 ^ 30 * (N + 2)) := fun i =>
  Join.calls_less (passed (Byte.above_profile k last) (ByteMove.above_moves k last hk) h i) less_direct
theorem probed_sends (hk : k.Ok) (level : ℕ) {A N} (h : Sends ByteMove.isOra A N) :
    Sends direct ((probed k level).run A) (2 ^ 30 * (N + 2)) := by
  have s := ByteMove.above_moves k (α := Told' G) (fun _ _ => pure false) hk
  refine passed (L := probed k level) (c := fun n => 2 * max n 1) (fun x t hx => ?_) (Inv := fun t => Count.Inv t.1)
    ⟨fun pk => (grown_first pk).1, fun x t hx i => ?_, fun a t _ => Law.calls_mono (probed_direct k level a t) (Nat.zero_le _)⟩ h
  · obtain ⟨f, e, w⟩ := Byte.above_profile k (α := Told' G) (fun _ _ => pure false) x t hx
    exact ⟨f, (congrFun (congrFun (probed_host k level) x) t).trans e,
      fun n => weigh_more (fun y hy => by cases y <;> first | rfl | cases hy) (w n)⟩
  · rw [probed_host]
    exact ByteMove.YCount.spends_ends (Law.calls_iff.1 (Join.calls_less (c' := onBelow (!direct ·))
      (Hop.Made.calls_of_spends (s.host x t hx i))
      fun | .inl y => less_direct y | .inr _ => le_rfl)) (ends_of_spends (s.host x t hx i)) |>.imp fun _ _ u => u.2
theorem approvals_sent (aim : α → OnBytes.Aim) {A N} (h : Sends isOra A N) :
    Sends ByteMove.isOra ((layer k aim).run A) (1 * (N + 2)) :=
  let ⟨_, _, r, _, s, _⟩ := leads_approvals k aim 1
  passed (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1 s h
theorem many_sends {B : (Party G → Bytes) → Prog (SecretCall G) SecretCall.Reply Bool} {M n : ℕ} (h : Sends direct B M) (l : 4 + M ≤ n) :
    Sends (fun _ => false) ((toMany k).run ((safe k false).run B)) n := fun i =>
  Law.calls_mono (passed (many_profile k) (many_sent k) (safe_sent k h) i) (by omega)
theorem kem_sends (j s) {B : (Party G → Bytes) → Prog (SecretCall G) SecretCall.Reply Bool} {M n : ℕ} (h : Sends direct B M) (l : 4 + M ≤ n) :
    Sends (fun _ => false) ((toKem k j s).run ((safe k false).run B)) n := fun i =>
  Law.calls_mono (passed (ByteMove.kem_profile k j s) (kem_sent k j s) (safe_sent k h) i) (by omega)
theorem front_sent (hk : k.Ok) (n : ℕ) {A N} (h : Sends Play.isOra A N) :
    Sends ByteMove.isOra (front k n A) (1 * (128 * (N + 2) + 2)) := by
  obtain ⟨_, _, r, _, s, _⟩ := leads_meeting k hk n 1 (α := OnBytes.Aim)
  have u := passed (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1 s h
  rw [meeting_run] at u
  exact approvals_sent k (fun o : End G => o.1) u
theorem sums (N : ℕ) : 4 + 2 ^ 30 * (N + 2) ≤ 2 ^ 31 * (N + 2) ∧ 4 + 2 ^ 30 * (1 * (N + 2) + 2) ≤ 2 ^ 32 * (N + 2) ∧
    4 + 2 ^ 30 * (1 * (128 * (N + 2) + 2) + 2) ≤ 2 ^ 38 * (N + 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith [Nat.zero_le N]
theorem kemQueries : KemQueries := fun G k hk =>
  ⟨fun α last A N h => @many_sends G k _ _ _ (@above_sent G α k hk last A N h) (sums N).1, fun α aim last =>
    have u (A N h) := @above_sent G _ k hk last _ _ (@approvals_sent G α k aim A N h)
    ⟨fun n j A N h => @kem_sends G k n j _ _ _ (@u A N h) (sums N).2.1, fun A N h => @many_sends G k _ _ _ (@u A N h) (sums N).2.1⟩,
    fun level n A N h => @many_sends G k _ _ _ (@probed_sends G k hk level _ _ (@front_sent G k hk n A N h)) (sums N).2.2⟩
end MoulinMajority.UniformRelay.Approved

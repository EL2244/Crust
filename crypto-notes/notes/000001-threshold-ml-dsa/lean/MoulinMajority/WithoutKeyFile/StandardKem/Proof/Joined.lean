import MoulinMajority.WithoutKeyFile.StandardKem.Joined
import MoulinMajority.StandardKem.Proof.Joined
import MoulinMajority.WithoutKeyFile.Algorithms.Main
import Moulin.TwoPhase.Proof.Below
/-! # The joined bound -/
open MoulinMajority.ManyKeys MoulinMajority.WithoutKeyFile.OnBytes MoulinMajority.WithoutKeyFile.OnBytes.SolverCalls MoulinMajority.WithoutKeyFile.OnBytes.KemSolverCalls
noncomputable section
namespace MoulinMajority.WithoutKeyFile.StandardKem
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open MoulinMajority.StandardKem (toStandard standard spread manyToOne standard_same sends_below)
open MoulinMajority.UniformRelay.Approved (weigh_more less_direct kem_sends sums)
open Common (onBelow)
open Common.Hop (tools)
variable {G : Setup} {k : Kit G}

section
open MoulinMajority.Linking MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.WithoutKeyFile.UniformRelay.Approved
variable (k) {α : Type}
theorem probed_sends (hk : k.Ok) (level : ℕ) {A N} (h : Common.Sends ByteMove.isOra A N) :
    Common.Sends direct ((probed k level).run A) (2 ^ 30 * (N + 2)) := by
  have s := ByteMove.above_moves k (α := Told' G) (fun _ _ => pure false) hk
  refine MoulinMajority.UniformRelay.Approved.passed (L := probed k level) (c := fun n => 2 * max n 1) (fun x t hx => ?_) (Inv := fun t => Count.Inv t.1)
    ⟨fun pk => (grown_first pk).1, fun x t hx i => ?_, fun a t _ => Law.calls_mono (probed_direct k level a t) (Nat.zero_le _)⟩ h
  · obtain ⟨f, e, w⟩ := Byte.above_profile k (α := Told' G) (fun _ _ => pure false) x t hx
    exact ⟨f, (congrFun (congrFun (probed_host k level) x) t).trans e,
      fun n => weigh_more (fun y hy => by cases y <;> first | rfl | cases hy) (w n)⟩
  · rw [probed_host]
    exact ByteMove.YCount.spends_ends (Law.calls_iff.1 (Join.calls_less (c' := onBelow (!direct ·))
      (Hop.Made.calls_of_spends (s.host x t hx i))
      fun | .inl y => less_direct y | .inr _ => le_rfl)) (MoulinMajority.OnBytes.KemSolverCalls.ends_of_spends (s.host x t hx i)) |>.imp fun _ _ u => u.2
theorem approvals_sent (aim : α → OnBytes.Aim) {A N} (h : Common.Sends isOra A N) :
    Common.Sends ByteMove.isOra ((layer k aim).run A) (1 * (N + 2)) :=
  let ⟨_, _, r, _, s, _⟩ := leads_approvals k aim 1
  MoulinMajority.UniformRelay.Approved.passed (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1 s h
theorem front_sent (hk : k.Ok) (n : ℕ) {A N} (h : Common.Sends Play.isOra A N) :
    Common.Sends ByteMove.isOra (front k n A) (1 * (128 * (N + 2) + 2)) := by
  obtain ⟨_, _, r, _, s, _⟩ := leads_meeting k hk n 1 (α := OnBytes.Aim)
  have u := MoulinMajority.UniformRelay.Approved.passed (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1 s h
  rw [meeting_run] at u
  exact approvals_sent k (fun o : End G => o.1) u
end
theorem asks (hk : k.Ok) (level n m p) (A M) (hs : Common.Sends Play.isOra A M) : Common.Sends (fun _ => false)
    ((toKem k m p).run ((safe k false).run ((probed k level).run (front k n A)))) (2 ^ 38 * (M + 2)) :=
  @kem_sends G k m p _ _ _ (@probed_sends G k hk level _ _ (@front_sent G k hk n A M hs)) (sums M).2.2
theorem term_le (hk : k.Ok) {level n M A ε} (hs : Common.Sends Play.isOra A M)
    (h : ∀ m < k.m, ∀ p, k.host p = p → standard k.K (solver k level n m p A) ≤ ε) :
    advantage k ((safe k false).run ((probed k level).run (front k n A))) ≤ kemTerm k M ε :=
  (manyToOne G k _ (2 ^ 38 * (M + 2)) ε fun m hm p hp => ⟨@asks G k hk level n m p A M hs, h m hm p hp⟩).trans_eq
    (by rw [kemTerm]; push_cast; norm_num)
theorem atPrograms : AtPrograms := fun G k level n M hk hc A h c1 c2 hs Y _ hY hε =>
  (WithoutKeyFile.combined.1 level G k n M hk hc).2 A h c1 c2 hs Y _ (term_le hk hs hε) hY
theorem atCircuits : AtCircuits := fun G k level n M hk hc A q d h c1 c2 c3 c4 hs b => by
  have light κ := Algorithms.light_in_front.2 G k n hk κ
  have one {I' Q' β T : Type} {R' : Q' → Type} {L : Layer (Party G → Bytes) Play.Reply OnBytes.Aim I' R' β} {o' F} {data : L.σ → T} {fits w}
      (r : MoulinMajority.Algorithms.IsAlgorithm L Play.isOra o' F data fits w) (b) : ∃ D, Moulin.TwoPhase.Circuit L o' A 2 q d (w * (M + 2) + 2 * h) b D ∧
        ∀ i, Quantum.SameOnTables o' (F A.shadow i) (D i) := by
    obtain ⟨s, a, r⟩ := r
    obtain ⟨D, c, t⟩ := (Moulin.TwoPhase.below _ _ _ _ _ _ _ _ _ L _ _ _ _ (fun _ => fits) a _ 2 (fun N => w * (N + 2)) 4 r A q d h M c1 hs).1 b
    exact ⟨D, c, fun i σ g x st => (s A.shadow i σ g x).trans (t i σ g x st)⟩
  choose S s1 s2 using fun κ => one (light κ).1 false
  choose T t1 t2 using fun κ => one (light κ).2 b
  choose a r using fun m p => Algorithms.one_kem_key G k m p hk level n
  choose U u1 u2 using fun m p => (Moulin.TwoPhase.below _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => True) (a m p) _ 2 KemSolverCalls.own 4 (r m p) A q d h M c1 hs).2
    _ _ _ _ toStandard rfl (inferInstanceAs (IsEmpty Empty)) False
  refine ⟨S, T, U, fun κ => ⟨s1 κ, t1 κ⟩, fun m p => ⟨u1 m p, u2 m p⟩, fun Y ε hY hε => (WithoutKeyFile.combined.1 level G k n M hk hc).1 A q d h c1 c2 c3 c4 hs Y _
    (term_le hk hs fun m hm p hp => (standard_same _ (u2 m p)).trans_le (hε m hm p hp)) fun κ hκ => ?_⟩
  exact (congrArg₂ (· + ·) (MoulinMajority.Algorithms.same_advantage.1 _ _ (s2 κ)) (MoulinMajority.Algorithms.same_advantage.2.1 _ _ (t2 κ))).trans_le (hY κ hκ)
theorem decapsulations : Decapsulations := fun G k level n m p hk => by
  obtain ⟨_, r⟩ := Algorithms.one_kem_key G k m p hk level n
  refine ⟨funext fun A => ?_, fun A N h => ?_⟩
  · unfold solver layers
    rw [Hop.composes]
    exact congrArg toStandard.run (r.1 A)
  · unfold solver
    exact @sends_below k.K _ _ (@asks G k hk level n m p A N h)
end MoulinMajority.WithoutKeyFile.StandardKem

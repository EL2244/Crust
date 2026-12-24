import MoulinMajority.StandardKem.Joined
import MoulinMajority.StandardKem.Proof.Step
import MoulinMajority.Main
import MoulinMajority.Algorithms.Main
import Moulin.TwoPhase.Proof.Below
/-! # The joined bound -/
open MoulinMajority.ManyKeys MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.StandardKem
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction
variable {G : Setup} {k : Kit G}

theorem manyToOne : ManyToOne := many_of OnBytes.one_kem_key.1
theorem standard_same (K : Kem) {D D'} (e : ∀ i, Quantum.Same (D i) (D' i)) : standard K D = standard K D' :=
  congrArg abs (congrArg₂ (· - ·) (Prog.Same.pr (.right _ fun _ => .right _ fun _ => .right _ fun _ => Prog.Same.via (e _) _) _)
    (Prog.Same.pr (.right _ fun _ => .right _ fun _ => .right _ fun _ => Prog.Same.via (e _) _) _))
theorem asks (hk : k.Ok) (level n m p) (A M) (hs : Common.Sends Play.isOra A M) : Common.Sends (fun _ => false)
    ((toKem k m p).run ((safe k false).run ((probed k level).run (front k n A)))) (2 ^ 38 * (M + 2)) :=
  @UniformRelay.Approved.kem_sends G k m p _ _ _ (@UniformRelay.Approved.probed_sends G k hk level _ _
    (@UniformRelay.Approved.front_sent G k hk n A M hs)) (UniformRelay.Approved.sums M).2.2
theorem term_le (hk : k.Ok) {level n M A ε} (hs : Common.Sends Play.isOra A M)
    (h : ∀ m < k.m, ∀ p, k.host p = p → standard k.K (solver k level n m p A) ≤ ε) :
    advantage k ((safe k false).run ((probed k level).run (front k n A))) ≤ kemTerm k M ε :=
  (manyToOne G k _ (2 ^ 38 * (M + 2)) ε fun m hm p hp => ⟨@asks G k hk level n m p A M hs, h m hm p hp⟩).trans_eq
    (by rw [kemTerm]; push_cast; norm_num)
theorem atPrograms : AtPrograms := fun G k level n M hk hc A h c1 c2 hs Y _ hY hε =>
  (OnBytes.combined.1 level G k n M hk hc).2 A h c1 c2 hs Y _ (term_le hk hs hε) hY
theorem atCircuits : AtCircuits := fun G k level n M hk hc A q d h c1 c2 c3 c4 hs b => by
  have light κ := Algorithms.light_in_front.2 G k n hk κ
  have one {I' Q' β T : Type} {R' : Q' → Type} {L : Layer (Party G → Bytes) Play.Reply OnBytes.Aim I' R' β} {o' F} {data : L.σ → T} {fits w}
      (r : Algorithms.IsAlgorithm L Play.isOra o' F data fits w) (b) : ∃ D, Moulin.TwoPhase.Circuit L o' A 2 q d (w * (M + 2) + 2 * h) b D ∧
        ∀ i, Quantum.SameOnTables o' (F A.shadow i) (D i) := by
    obtain ⟨s, a, r⟩ := r
    obtain ⟨D, c, t⟩ := (Moulin.TwoPhase.below _ _ _ _ _ _ _ _ _ L _ _ _ _ (fun _ => fits) a _ 2 (fun N => w * (N + 2)) 4 r A q d h M c1 hs).1 b
    exact ⟨D, c, fun i σ g x st => (s A.shadow i σ g x).trans (t i σ g x st)⟩
  choose S s1 s2 using fun κ => one (light κ).1 false
  choose T t1 t2 using fun κ => one (light κ).2 b
  choose a r using (Algorithms.kem_linear G k level n hk).2
  choose U u1 u2 using fun m p => (Moulin.TwoPhase.below _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => True) (a m p) _ 2 (fun N => 2 ^ 47 * (N + 2)) 4 (r m p) A q d h M c1 hs).2
    _ _ _ _ toStandard rfl (inferInstanceAs (IsEmpty Empty)) False
  refine ⟨S, T, U, fun κ => ⟨s1 κ, t1 κ⟩, fun m p => ⟨u1 m p, u2 m p⟩, fun Y ε hY hε => (OnBytes.combined.1 level G k n M hk hc).1 A q d h c1 c2 c3 c4 hs Y _
    (term_le hk hs fun m hm p hp => (standard_same _ (u2 m p)).trans_le (hε m hm p hp)) fun κ hκ => ?_⟩
  exact (congrArg₂ (· + ·) (Algorithms.same_advantage.1 _ _ (s2 κ)) (Algorithms.same_advantage.2.1 _ _ (t2 κ))).trans_le (hY κ hκ)
theorem sends_below (K : Kem) {D : Bytes → Prog (Option Bytes) CcaReply Bool} {e : ℕ} (h : Common.Sends (fun _ => false) D e) :
    Common.Sends (fun _ => false) (toStandard.run D) e := (stepped K D e fun y => fewer (h y)).2
theorem decapsulations : Decapsulations := fun G k level n m p hk => by
  obtain ⟨_, r⟩ := (Algorithms.kem_linear G k level n hk).2 m p
  refine ⟨funext fun A => ?_, fun A N h => ?_⟩
  · unfold solver layers
    rw [Hop.composes]
    exact congrArg toStandard.run (r.1 A)
  · unfold solver
    exact @sends_below k.K _ _ (@asks G k hk level n m p A N h)
end MoulinMajority.StandardKem

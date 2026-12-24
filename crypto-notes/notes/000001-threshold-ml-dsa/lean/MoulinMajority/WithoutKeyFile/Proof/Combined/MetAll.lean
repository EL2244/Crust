import Common.Hops.Proof.ToolsHold
import MoulinMajority.WithoutKeyFile.Proof.Combined.MetLate
import MoulinMajority.WithoutKeyFile.Proof.Combined.MetLayer
import MoulinMajority.WithoutKeyFile.Proof.Combined.Plan
open Common.Hop MoulinMajority.ByteBlame MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile.Approvals
open Common (Layer Nothing Gains Sends onBelow)
open Common.Hop.Pass (spends_up)
open MoulinMajority.OnBytes.Node
variable {G : Setup} {α β : Type} {w o m : ℕ} (k : Kit G)

def Steady (w : ℕ) (h : CoordinatorProg G β) : Prop := ∃ o m, Paced w h o m fun _ _ _ => True
theorem spends_upToAt {h : CoordinatorProg G β} (u : Paced w h o m fun _ _ _ => True) (s : Log G) :
    Law.Spends isOra (upToAt k h s) o (fun r _ => Steady w (rest h r.1)) ∧
      Law.Spends (!isOra ·) (upToAt k h s) m fun r _ => Steady w (rest h r.1) := by
  induction h generalizing s o m with
  | ret a => exact ⟨⟨o, m, u⟩, ⟨o, m, u⟩⟩
  | draw p g ih => exact ⟨fun b hb => Law.spends_map.2 (ih b (u b hb) s).1, fun b hb => Law.spends_map.2 (ih b (u b hb) s).2⟩
  | ask x g ih =>
    rcases x with x | _ | q
    · exact ⟨⟨u.1, fun y => Law.spends_map.2 (ih y (u.2.2 y) _).1⟩, ⟨u.2.1, fun y => Law.spends_map.2 (ih y (u.2.2 y) _).2⟩⟩
    · exact ⟨Law.spends_map.2 (ih _ (u _) s).1, Law.spends_map.2 (ih _ (u _) s).2⟩
    · exact ⟨⟨o, m, u⟩, ⟨o, m, u⟩⟩
theorem spends_answered {h : CoordinatorProg G β} (u : Steady w h) (a : ByteBlame.CorruptReply G) (s : Log G) :
    Law.Spends isOra (answered k h a s) w (fun r _ => Steady w (rest h r.1)) ∧
      Law.Spends (!isOra ·) (answered k h a s) 128 fun r _ => Steady w (rest h r.1) := by
  rcases h with _ | _ | ⟨x | _ | q, f⟩
  iterate 4 exact ⟨u, u⟩
  obtain ⟨o, m, u⟩ := u
  exact ⟨Law.spends_map.2 (spends_upToAt k (u _) _).1, Law.spends_map.2 (spends_upToAt k (u _) _).2⟩
theorem calls_passed (c : Call G → Bool) (mine : List ℕ) (x : Call G) (s : Log G) : Law.Calls c (passed k mine x s) (c x).toNat := by
  have e (z : ByteMove G) {p q : Prog (Call G) Reply (Option Bytes × Log G)} {n} (a : Law.Calls c p n) (b : Law.Calls c q n) :
      Law.Calls c (if Holds mine z then p else q) n := by split_ifs <;> assumption
  rcases x with x | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  · cases x
    case reply | abort | sign => exact e _ trivial ⟨le_rfl, fun _ => trivial⟩
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
variable {H : CoordinatorProg G (β × List ℕ)}
theorem spends_served (x : Play G) {z : Node H × Log G} (u : Steady w (rest H z.1)) :
    Law.Spends isOra (served k H x z) (if x.isOra then 1 else w) (fun r _ => Steady w (rest H r.2.1)) ∧
      Law.Spends (!isOra ·) (served k H x z) 128 fun r _ => Steady w (rest H r.2.1) := by
  rcases x with x | a
  · refine ⟨Law.spends_map.2 (Law.spends_of_calls (calls_passed k _ _ x _) ?_ fun _ _ _ => u),
      Law.spends_map.2 (Law.spends_of_calls (calls_passed k _ _ x _) ((Bool.toNat_le _).trans (by omega)) fun _ _ _ => u)⟩
    show _ ≤ if isOra x then 1 else w
    cases isOra x <;> simp
  · exact ⟨Law.spends_map.2 ((spends_answered k u a _).1.imp fun r _ e => (rest_below H z.1 r.1).symm ▸ e),
      Law.spends_map.2 ((spends_answered k u a _).2.imp fun r _ e => (rest_below H z.1 r.1).symm ▸ e)⟩
theorem calls_served {p : Prog (Play G) Play.Reply α} {n M : ℕ} {z : Node H × Log G} (u : Steady w (rest H z.1))
    (a : Law.Calls Play.isOra p n) (b : Law.Calls (!Play.isOra ·) p M) : Law.Calls isOra (p.serve (served k H) z) (n + w * M) := by
  induction p generalizing z n M with
  | ret _ => trivial
  | draw p g ih => exact fun y hy => ih y u (a y hy) (b y hy)
  | ask x g ih =>
    have e := (spends_served k x u).1
    obtain ⟨a₁, a₂⟩ := a; obtain ⟨b₁, b₂⟩ := b
    refine Law.calls_bind.2 ?_
    cases h : x.isOra <;> simp only [h, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero, if_true,
      Bool.false_eq_true, if_false] at a₁ a₂ b₁ b₂ e
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' b₁
      exact spends_up e (by rw [Nat.mul_add]; omega) fun r _ _ v l => Law.calls_mono (ih r.1 v (a₂ _) (b₂ _))
        (by simp only [Nat.add_sub_cancel, Nat.mul_add] at l ⊢; omega)
    · exact spends_up e (by omega) fun r _ _ v l => Law.calls_mono (ih r.1 v (a₂ _) (b₂ _)) (by omega)
theorem spends_inl {Q Z γ : Type} {R : Q → Type} {V : Z → Type} {c : Q → Bool} {p : Prog Q R γ} {n : ℕ} {P : γ → ℕ → Prop}
    (h : Law.Spends c p n P) :
    Law.Spends (onBelow c) (p.via fun y => (.ask (.inl y) .ret : Prog (Q ⊕ Z) (Two R V) (R y))) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem meeting_steps (u : Steady w H) :
    (meeting k H α).Steps Play.isOra (onBelow isOra) (fun z => Steady w (rest H z.1)) w ∧
      (meeting k H α).Steps Play.isOra (onBelow (!isOra ·)) (fun z => Steady w (rest H z.1)) 128 := by
  have start : Steady w (rest H (root H)) := (rest_root H).symm ▸ u
  refine ⟨⟨fun _ => start, fun x z h v => spends_inl ?_, fun _ _ _ => trivial⟩,
    ⟨fun _ => start, fun x z _ v => spends_inl (spends_served k x v).2, fun _ _ _ => trivial⟩⟩
  have := (spends_served k x v).1
  rwa [if_neg h] at this

theorem steady_hub (ok : G.Ok) (n : ℕ) : Steady (2 ^ 22) (coordinator (G := G) n) := ⟨_, _, paced_hub ok n⟩
theorem met_holds : Met := by
  intro G k n M A ok hM
  have u := steady_hub ok.1 n
  have P := tools.passes _ _ _ _ _ _ _ _ (meeting k (coordinator n) Aim) Play.isOra isOra id (meeting_profile k _)
  have O (c) := (tools.owns _ _ _ _ _ _ _ _ (meeting k (coordinator n) Aim) Play.isOra c A M hM).1
  have e : (meeting k (coordinator n) Aim).run A = met k n A := meeting_run k _ A
  refine ⟨e ▸ P.2.1 A _ (O _ _ _ (meeting_steps k u).2), fun v hv => e ▸ P.1 ⟨root _, {}⟩ A v _ (O _ _ _ (meeting_steps k u).1) hv,
    fun h hA i => ?_⟩
  have e' := meet_eq k (coordinator n) (A i) (root _, {})
  rw [rest_root] at e'
  refine (congrArg (Law.Calls _ · _) e').mpr (Law.calls_map.2 (Law.calls_mono (calls_served k (by rwa [rest_root]) (hA i) (hM i)) ?_))
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _
end MoulinMajority.WithoutKeyFile.OnBytes

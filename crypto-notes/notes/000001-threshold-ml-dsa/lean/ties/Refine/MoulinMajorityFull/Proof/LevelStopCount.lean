import Refine.MoulinMajorityFull.Proof.LevelStopLayer
import MoulinMajority.Proof.PostPlan
open MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.OnBytes (Node)
open Common (onBelow)
variable {G : Setup} {α β : Type} (k : Kit G)

def LeavesS {Q γ : Type} {R : Q → Type} (P : γ → Prop) : Prog Q R γ → Prop
  | .ret a => P a
  | .draw d g => ∀ b ∈ d.support, LeavesS P (g b)
  | .ask _ g => ∀ r, LeavesS P (g r)
section
variable {Q Q' γ δ : Type} {R : Q → Type} {R' : Q' → Type}
theorem spends_and {c : Q → Bool} {p : Prog Q R γ} {n : ℕ} {P : γ → ℕ → Prop} {B : γ → Prop}
    (h : Law.Spends c p n P) (l : LeavesS B p) : Law.Spends c p n fun a m => P a m ∧ B a := by
  induction p generalizing n with
  | ret a => exact ⟨h, l⟩
  | draw d g ih => exact fun b hb => ih b (h b hb) (l b hb)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
theorem leavesS_map {B : δ → Prop} (f : γ → δ) {p : Prog Q R γ} (h : LeavesS (fun a => B (f a)) p) :
    LeavesS B (f <$> p) := by
  induction p with
  | ret a => exact h
  | draw d g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih => exact fun r => ih r (h r)
theorem leavesS_imp {B B' : γ → Prop} {p : Prog Q R γ} (h : LeavesS B p) (u : ∀ a, B a → B' a) : LeavesS B' p := by
  induction p with
  | ret a => exact u a h
  | draw d g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih => exact fun r => ih r (h r)
theorem leavesS_all {B : γ → Prop} (hB : ∀ a, B a) : ∀ p : Prog Q R γ, LeavesS B p
  | .ret a => hB a
  | .draw _ g => fun b _ => leavesS_all hB (g b)
  | .ask _ g => fun r => leavesS_all hB (g r)
theorem leavesS_via {B : γ → Prop} (h : (x : Q) → Prog Q' R' (R x)) {p : Prog Q R γ} (l : LeavesS B p) :
    LeavesS B (p.via h) := by
  induction p with
  | ret a => exact l
  | draw d g ih => exact fun b hb => ih b (l b hb)
  | ask x g ih =>
    show LeavesS B ((h x).bind fun r => (g r).via h)
    generalize h x = q
    induction q with
    | ret r => exact ih r (l r)
    | draw d' g' ih' => exact fun b hb => ih' b
    | ask y g' ih' => exact fun r => ih' r
end

theorem calls_upToAt (K : ℕ) : ∀ (h : CoordinatorProg G β) (s : Log G), Law.Calls coordinatorAsks h K →
    LeavesS (fun r : Node h × Log G => Law.Calls coordinatorAsks (Node.rest h r.1) K) (upToAt k h s) := by
  intro h
  induction h with
  | ret a => intro s _; trivial
  | draw p g ih => intro s hc b hb; exact leavesS_map _ (ih b s (hc b hb))
  | ask x g ih =>
    intro s hc
    rcases x with x | (_ | q)
    · exact fun y => leavesS_map _ (ih y _ (Law.calls_mono (hc.2 y) (Nat.sub_le _ _)))
    · exact leavesS_map _ (ih _ s (by simpa [coordinatorAsks] using hc.2 _))
    · exact hc
theorem calls_answered (K : ℕ) (h : CoordinatorProg G β) (a : ByteBlame.CorruptReply G) (s : Log G) (hc : Law.Calls coordinatorAsks h K) :
    LeavesS (fun r : Node h × Log G => Law.Calls coordinatorAsks (Node.rest h r.1) K) (answered k h a s) := by
  rcases h with _ | _ | ⟨x | _ | q, f⟩
  iterate 4 exact hc
  exact leavesS_map _ (calls_upToAt k K _ _ (by simpa [coordinatorAsks] using hc.2 _))
variable {H : CoordinatorProg G (β × List ℕ)}
theorem calls_served (K : ℕ) (x : Play G) (z : Node H × Log G) (hc : Law.Calls coordinatorAsks (Node.rest H z.1) K) :
    LeavesS (fun r => Law.Calls coordinatorAsks (Node.rest H r.2.1) K) (OnBytes.served k H x z) := by
  rcases x with x | a
  · exact leavesS_map _ (leavesS_all (fun _ => hc) _)
  · refine leavesS_map _ (leavesS_imp (calls_answered k K (Node.rest H z.1) a z.2 hc) fun r e => ?_)
    show Law.Calls coordinatorAsks (Node.rest H (Node.below H z.1 r.1)) K
    rw [Node.rest_below]; exact e
theorem finish_calls (s : Log G) : ∀ (p : CoordinatorProg G β) (K : ℕ), Law.Calls coordinatorAsks p K → Law.Calls isOra (finishCoordinator s p) K := by
  intro p
  induction p with
  | ret a => intro _ _; trivial
  | draw d g ih => intro K hc b hb; exact ih b K (hc b hb)
  | ask x g ih =>
    intro K hc
    rcases x with x | (_ | q)
    · rcases x with z | f | _ | _ | _ | _ | _ | _ | _ | _
      · exact ⟨hc.1, fun y => ih y _ (hc.2 y)⟩
      · exact ⟨hc.1, fun y => ih y _ (hc.2 y)⟩
      all_goals exact ih none K (by simpa [coordinatorAsks] using hc.2 none)
    · exact ih _ K (by simpa [coordinatorAsks] using hc.2 _)
    · exact ih _ K (by simpa [coordinatorAsks] using hc.2 _)

theorem meetingFin_stepsK {w K : ℕ} (u : OnBytes.Steady w H) (hc : Law.Calls coordinatorAsks H K) :
    (meetingFin k H α).Steps Play.isOra (onBelow isOra)
        (fun z => OnBytes.Steady w (Node.rest H z.1) ∧ Law.Calls coordinatorAsks (Node.rest H z.1) K) (max w K) ∧
      (meetingFin k H α).Steps Play.isOra (onBelow (!isOra ·))
        (fun z => OnBytes.Steady w (Node.rest H z.1) ∧ Law.Calls coordinatorAsks (Node.rest H z.1) K) 128 := by
  obtain ⟨s1, s2⟩ := meeting_steps k (α := α) u
  have i0 : OnBytes.Steady w (Node.rest H (Node.root H)) ∧ Law.Calls coordinatorAsks (Node.rest H (Node.root H)) K := by
    rw [Node.rest_root]; exact ⟨u, hc⟩
  refine ⟨⟨fun i => i0, fun x s hx v => spends_and (spends_widen (s1.host x s hx v.1) (le_max_left _ _))
      (leavesS_via _ (calls_served k K x s v.2)), fun a s v => ?_⟩,
    ⟨fun i => i0, fun x s hx v => spends_and (s2.host x s hx v.1) (leavesS_via _ (calls_served k K x s v.2)), fun a s _ => ?_⟩⟩
  · exact Law.calls_map.2 (Law.calls_mono (calls_inl (finish_calls s.2 _ K v.2)) (le_max_right _ _))
  · exact Law.calls_map.2 (Law.calls_mono (calls_inl (finishCoordinator_plain s.2 _)) (Nat.zero_le _))
end Refine.MoulinMajorityFull.Level

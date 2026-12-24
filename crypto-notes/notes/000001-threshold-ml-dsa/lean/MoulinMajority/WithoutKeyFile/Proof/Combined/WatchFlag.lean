import MoulinMajority.Proof.Combined.WatchLog
import MoulinMajority.WithoutKeyFile.Proof.Combined.WatchHit
import MoulinMajority.WithoutKeyFile.Proof.Combined.WatchTie
open Common.Hop MoulinMajority.ByteBlame MoulinMajority.OnBytes MoulinMajority.WithoutKeyFile.Approvals
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.Approvals
open Common (Layer Game Nothing)
open Common.Hop (Seen logger raise)
open Shared.Gauss.Tool
open MoulinMajority.OnBytes.Node
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β : Type} (k : Kit G)

theorem marks_true {Q : Type} {R : Q → Type} {hit : (x : Q) → R x → Prop} {odd : β → Prop} (p : Prog Q R β) {t : Prop} (h : t) :
    Marks hit odd p t := by
  induction p generalizing t with
  | ret a => exact fun _ => h
  | draw q g ih => exact fun b => ih b h
  | ask x g ih => exact fun y => ih y (.inl h)
theorem marks_upToAt {h : CoordinatorProg G β} (u : Untied h) (s : Log G) {t : Prop} (e : s.odd → t) :
    Marks Hit (fun r => r.2.odd ∨ ¬ Untied (rest h r.1)) (upToAt k h s) t := by
  induction h generalizing s t with
  | ret a => exact fun c => e (c.resolve_right fun n => n trivial)
  | draw p g ih => exact fun b => Marks.map _ (ih b (u b) s e)
  | ask x g ih =>
    rcases x with x | _ | q
    · refine fun y => Marks.map _ (ih y (u.2 y) _ fun c => ?_)
      exact (Bool.or_eq_true _ _ ▸ c : _ ∨ _).imp e fun c => ⟨of_decide_eq_true c, fun a z w => u.1 a z (congrArg _ w)⟩
    · exact Marks.map _ (ih _ (u.2 _) s e)
    · exact fun c => e (c.resolve_right fun n => n u)
theorem marks_answered {h : CoordinatorProg G β} (u : Untied h) (a : ByteBlame.CorruptReply G) (s : Log G) {t : Prop} (e : s.odd → t) :
    Marks Hit (fun r => r.2.odd ∨ ¬ Untied (rest h r.1)) (answered k h a s) t := by
  rcases h with _ | _ | ⟨x | _ | q, f⟩
  iterate 4 exact fun c => e (c.resolve_right fun n => n u)
  exact Marks.map _ (marks_upToAt k (u.2 _) _ e)
theorem after_odd (s : Log G) (x : Call G) (y : Approvals.Reply x) : (s.after k x y).odd = s.odd := by
  unfold Log.after; split <;> rfl
theorem marks_passed (mine : List ℕ) (x : Call G) (s : Log G) {t : Prop} (e : s.odd → t) :
    Marks Hit (fun r => r.2.odd) (passed k mine x s) t := by
  have go : Marks Hit (fun r : Approvals.Reply x × Log G => r.2.odd) (.ask x fun y => .ret (y, s.after k x y)) t :=
    fun y c => .inl (e (after_odd k s x y ▸ c))
  have either (z : ByteMove G) {p q : Prog (Call G) Approvals.Reply (Option Bytes × Log G)} (a : Marks Hit (fun r => r.2.odd) p t)
      (b : Marks Hit (fun r => r.2.odd) q t) : Marks Hit (fun r => r.2.odd) (if Holds mine z then p else q) t := by
    split_ifs <;> assumption
  rcases x with x | x
  · exact go
  · cases x
    case reply | abort | sign => exact either _ e go
    all_goals exact go
variable {H : CoordinatorProg G (β × List ℕ)}
def Raised (z : Node H × Log G) : Prop := z.2.odd ∨ ¬ Untied (rest H z.1)
theorem marks_served (x : Play G) (z : Node H × Log G) {t : Prop} (e : Raised z → t) :
    Marks Hit (fun r => Raised r.2) (served k H x z) t := by
  by_cases u : Untied (rest H z.1)
  · rcases x with x | a
    · refine Marks.map _ ?_
      have := marks_passed k (links (rest H z.1)) x z.2 fun c => e (.inl c)
      simpa only [Raised, u, not_true, or_false] using this
    · refine Marks.map _ ?_
      have := marks_answered k u a z.2 fun c => e (.inl c)
      simpa only [Raised, rest_below] using this
  · exact marks_true _ (e (.inr u))

theorem flagged_le (n : ℕ) (A : CombinedAdversary G) : (flagged k).chance (met k n A) ≤
    (Game.logged ((meeting k (coordinator n) Aim).comp (flagged k)) Play.isOra (fun _ => true)
      fun _ _ l => ∃ a ∈ l, a.2 ∈ oddAt k a.1).chance A := by
  rw [← show (meeting k (coordinator n) Aim).run A = met k n A from meeting_run k _ A, ← chance_comp]
  refine flag_le _ _ A (fun s => Raised s.1) (fun _ => True) ?_ (fun x s c => ?_) (fun x s l _ _ u => ?_) fun a s l => ?_
  · rw [show raise (((meeting k (coordinator n) Aim).comp (flagged k)).first ()) = _ from raise_bind _ _]
    refine Rule.leaves_bind (Rule.leaves_true _) fun y _ => ⟨trivial, fun c => c.elim nofun fun c => c ?_⟩
    exact (rest_root _).symm ▸ hub_untied n
  · obtain ⟨f, e, -⟩ := flagged_profile k n x s c
    rw [e, raise_map]
    exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => rfl
  · rw [show raise (((meeting k (coordinator n) Aim).comp (flagged k)).host x s) = _ from
      (raise_map _ _).trans (congrArg _ (raise_through (flagged k) (served k (coordinator n) x s.1) s.2))]
    exact leaves_served (leaves_imp (Marks.served (logged_hit k) (marks_served k x s.1 id) s.2 l u) fun r e => ⟨trivial, e⟩)
  · exact ⟨fun c => .inl c, rfl⟩
end MoulinMajority.WithoutKeyFile.OnBytes

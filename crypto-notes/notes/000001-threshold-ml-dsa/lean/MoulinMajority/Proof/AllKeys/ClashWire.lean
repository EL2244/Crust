import Moulin.Proof.Gauss.Core.GuardMix
import Moulin.Proof.Signer.Whole.TopClash
import MoulinMajority.Proof.AllKeys.ClashPlantHost
import MoulinMajority.Proof.AllKeys.ClashPlantKeep
open Common.Hop Shared.Gauss Moulin.Proof Moulin.Proof.OneKey
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.OneKey (omega0 lookup_put)
open scoped ENNReal
variable (C : Caps)

abbrev Logged := List KeyState × Hop.Seen Box.Ora.Ans
def wrapL {x : IdealSigner.Call} (s : Logged) (p : Box.X (x.Reply × List KeyState)) : Box.X (x.Reply × Logged) :=
  if IdealSigner.Call.isOra x then (fun r => (r.1, r.2, s.2)) <$> p else (fun r => (r.1.1, r.1.2, r.2)) <$> p.serve (logger Up.watched) s.2
def hostL (w : Plants) (x : IdealSigner.Call) (s : Logged) : Box.X (x.Reply × Logged) := wrapL s (hostP C w x s.1)

theorem wrapL_draw {x : IdealSigner.Call} {Y : Type} (s : Logged) (q : PMF Y) (k : Y → Box.X (x.Reply × List KeyState)) :
    wrapL s (sample q >>= k) = sample q >>= fun v => wrapL s (k v) := by
  unfold wrapL
  split_ifs
  · exact _root_.map_bind _ _ _
  · rw [Up.serve_bind, _root_.map_bind]; rfl
theorem fixed_wrapL_a {x : IdealSigner.Call} (g : (z : Box.Ora) → z.Ans) (hx : IdealSigner.Call.isOra x = false) (s : Logged) (rho : Key)
    (k : Mat → Box.X (x.Reply × List KeyState)) : fixed g (wrapL s (call (Box.Ora.a rho) >>= k)) = fixed g (wrapL s (k (g (.a rho)))) := by
  unfold wrapL
  simp only [hx, Bool.false_eq_true, if_false, Up.serve_bind]
  rfl
theorem leaves_wrapL {x : IdealSigner.Call} (g : (z : Box.Ora) → z.Ans) (s : Logged) {P : x.Reply × List KeyState → Prop}
    {p : Box.X (x.Reply × List KeyState)} (h : Leaves P p) : ∀ r ∈ (fixed g (wrapL s p)).support, P (r.1, r.2.1) := by
  unfold wrapL
  split_ifs
  · exact Core.Mix.leaves_fixed g (leaves_map' h fun a ha => ha)
  · exact Core.Mix.leaves_fixed g (leaves_map' (Share.leaves_logger _ h s.2) fun a ha => ha.1)

section
variable (g : (z : Box.Ora) → z.Ans) {α : Type} (fin : α → Logged → ℝ≥0∞) (p : Prog IdealSigner.Call IdealSigner.Call.Reply α) (s : Logged)
abbrev hostG (w : Plants) : (x : IdealSigner.Call) → Logged → PMF (x.Reply × Logged) := fun x s => fixed g (hostL C w x s)
theorem hostG_grows (w : Plants) (x : IdealSigner.Call) (s : Logged) : ∀ r ∈ (hostG C g w x s).support, Grows s.1 r.2.1 :=
  leaves_wrapL g s (hostP_grows C w x s.1)

theorem late_S (n : ℕ) (w : Plants) (hw : w.1 n = Option.none) :
    Hop.val (hostG C g w) fin p s = avg keyLaw fun v => Hop.val (hostG C g (w.putS n v)) fin p s := by
  refine val_late keyLaw (fun _ => True) (fun s => n < s.1.length) (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩)
    (fun x s _ sp => ⟨fun v => ?_, fun r hr => lt_of_lt_of_le sp (hostG_grows C g w x s r hr).1⟩) (fun x s _ sp => ?_) p s trivial
  · simp only [hostG, hostL, hostP_putS C w n v x s.1 fun d => by rw [d.2.1] at sp; exact lt_irrefl _ sp]
  · by_cases d : DrawsS C n x s.1
    · refine .inr ⟨?_, fun v r hr => leaves_wrapL g s (hostP_spentS C _ n v (by simp [Plants.putS]) x s.1 d) r hr⟩
      obtain ⟨⟨cls, rfl⟩, hl, hk⟩ := d
      simp only [hostG, hostL, hostP_drawS C w n hw cls s.1 hl hk]
      rw [wrapL_draw, Core.Mix.fixed_draw]
    · exact .inl fun v => by simp only [hostG, hostL, hostP_putS C w n v x s.1 d]
theorem late_O (n : ℕ) (w : Plants) (hw : w.2.1 n = Option.none) :
    Hop.val (hostG C g w) fin p s = avg (unif Omega) fun v => Hop.val (hostG C g (w.putO n v)) fin p s := by
  refine val_late (unif Omega) (fun _ => True) (fun s => ∃ k ∈ s.1[n]?, omega0 k ≠ Option.none)
    (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩) (fun x s _ sp => ⟨fun v => ?_, fun r hr => ?_⟩)
    (fun x s _ sp => ?_) p s trivial
  · refine congrArg (fixed g) (congrArg (wrapL s) (hostP_putO C w n v x s.1 fun ⟨_, k, hk, r, hr, hω⟩ => ?_))
    obtain ⟨k', hk', h'⟩ := sp
    rw [Option.mem_def] at hk hk' hr
    rw [hk] at hk'; cases hk'
    exact h' (by simp [omega0, hr, hω])
  · obtain ⟨k, hk, h⟩ := sp
    obtain ⟨k', hk', h'⟩ := (hostG_grows C g w x s r hr).2 n k hk
    exact ⟨k', hk', h'.1 h⟩
  · by_cases d : DrawsO n x s.1
    · refine .inr ⟨?_, fun v r hr => leaves_wrapL g s (hostP_spentO C _ n v (by simp [Plants.putO]) x s.1 d) r hr⟩
      have hx : IdealSigner.Call.isOra x = false := by rw [d.1]; rfl
      simp only [hostG, hostL, hostP_drawO C w n hw x s.1 d, wrapL_draw, Core.Mix.fixed_draw]
    · exact .inl fun v => by simp only [hostG, hostL, hostP_putO C w n v x s.1 d]
theorem late_Q (n : ℕ) (w : Plants) (hw : w.2.2 n = Option.none) :
    Hop.val (hostG C g w) fin p s = avg (unif Moulin.Proof.Quotient) fun v => Hop.val (hostG C g (w.putQ n v)) fin p s := by
  refine val_late (unif Moulin.Proof.Quotient) (fun _ => True) (fun s => ∃ k ∈ s.1[n]?, k.shown ≠ Option.none)
    (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩) (fun x s _ sp => ⟨fun v => ?_, fun r hr => ?_⟩)
    (fun x s _ sp => ?_) p s trivial
  · refine congrArg (fixed g) (congrArg (wrapL s) (hostP_putQ C w n v x s.1 fun ⟨_, k, hk, _, hs⟩ => ?_))
    obtain ⟨k', hk', h'⟩ := sp
    rw [Option.mem_def] at hk hk'
    rw [hk] at hk'; cases hk'
    exact h' hs
  · obtain ⟨k, hk, h⟩ := sp
    obtain ⟨k', hk', h'⟩ := (hostG_grows C g w x s r hr).2 n k hk
    exact ⟨k', hk', h'.2 h⟩
  · by_cases d : DrawsQ n x s.1
    · refine .inr ⟨?_, fun v r hr => leaves_wrapL g s (hostP_spentQ C _ n v (by simp [Plants.putQ]) x s.1 d) r hr⟩
      have hx : IdealSigner.Call.isOra x = false := by rw [d.1]; rfl
      obtain ⟨rho, K, e1, e2⟩ := hostP_drawQ C w n hw x s.1 d
      simp only [hostG, hostL, e1, e2, fixed_wrapL_a g hx, wrapL_draw, Core.Mix.fixed_draw]
    · exact .inl fun v => by simp only [hostG, hostL, hostP_putQ C w n v x s.1 d]
end
end MoulinMajority.AllKeys

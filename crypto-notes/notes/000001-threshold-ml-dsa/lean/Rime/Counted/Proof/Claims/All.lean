import Rime.Counted.Proof.Claims.Family
import Rime.Counted.Proof.Claims.Party
import Rime.Proof.Shake.AllMore
open _root_.Cost Rime.Bound Rime.Model
noncomputable section
set_option synthInstance.maxSize 2000
set_option maxRecDepth 20000
namespace Rime.Counted
open Classical Finset Common Rime.Keygen
open Rime
open Rime.Shake.Least (union printed_le')
variable {x : Caps} {D : Val → PMF ℤ} {c : Row → ℕ → ℕ → ℕ} {a : ℝ} {b : ℕ} {e : Tests} {k : Model.Counts} {v : Gains}

theorem against {A : Adversary x} {claim : Gains → Prop} (h : ∀ v, Pos v → Fresh v → v.Bounds Sum.isLeft A → claim v) : Against x A claim :=
  ⟨h, fun n u => h _ (pos_counted n) (fun _ _ _ _ => le_rfl) ((tools.meets _ _ _ _ _).1 A n u),
    fun Q n d l u e => h _ (pos_quantum n d l) (fun _ _ _ _ => Real.sqrt_nonneg _) (e ▸ (tools.meets _ _ _ _ _).2 Q n d l u)⟩
theorem game_le (H : Hyps x D) (ok : Choice.Ok ⟨a, b, x.tries⟩) (eo : e.Ok x.ρ) (u : k.Under x.W) (p : Pos v) (f : Fresh v) {A : Adversary x}
    (g : v.Bounds Sum.isLeft A) (s : Sends Sum.isLeft A x.N) {Y : Family x ℝ} (l : (held x A).Le Y) :
    (Shake.game e x.C x.S k False x.weak).chance A ≤ bound x Y a b v :=
  ((Shake.more.2.2.2.2.1.2.2.1 x.ρ H.row _ _ _ _ (wire x.suite) x.S x.b (wired x) ⟨H.ok, shows_wire _⟩ x.U x.dl ⟨a, b, x.tries⟩ e k x.weak v x.N A
    H.fit ok eo u ⟨p, g⟩ s).trans_eq (side_held x A a b v)).trans (side_le H.row ok (ended_le x A l) p f)
structure Moves (m : ∀ x, Mode x) (o : Bool) : Prop where
  (mark : ∀ x, (m x).o = (o && ·.isLeft)) (T : ∀ x h, (m (x.at h)).T = (m x).T)
  (pre : ∀ x h A Λ, (m x).pre A Λ → (m (x.at h)).pre (atParty x h A) Λ) (cap : ∀ x h A, (m (x.at h)).cap (atParty x h A) = atParty x h ((m x).cap A))
theorem moves_ruled : Moves ruled true := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ p => p.at, fun _ _ _ => rfl⟩
theorem moves_printed : Moves printed false := ⟨fun _ => rfl, fun _ _ => rfl,
  fun x h _ _ p => ⟨p.1.at, fun vk => (renames x h true).writes (p.2 vk)⟩, fun x h A => ((renames x h true).cut A (blank x) x.q).symm⟩
theorem parties {m o} (M : Moves m o) (H : Hyps x D) (P : ∀ x, Hyps x D → PartsBy D (m x) c) : ∃ F : Fin x.ρ.n → Family x Reduction,
    ∀ y A Λ, (m x).pre A Λ → let T (i) := (m x).T y Λ (c x.ρ i); (∀ h, AllFast x D y c (m x).o T A (F h)) ∧
      ∀ h ∉ x.W.C, ∀ a b e k v, Choice.Ok ⟨a, b, x.tries⟩ → Tests.Ok e x.ρ → Counts.Under k x.W → Pos v → Fresh v →
        v.Bounds Sum.isLeft ((m x).cap A) → Sends Sum.isLeft ((m x).cap A) x.N →
        (Shake.game e (x.at h).C (x.at h).S k False x.weak).chance (atParty x h ((m x).cap A)) ≤
          bound x (advantages x D y (m x).o T A (F h)) a b v := by
  choose F hF using fun h (g : h ∉ x.W.C) => five (H.at g) (P _ (H.at g))
  refine ⟨fun h => if g : h ∉ x.W.C then (F h g).back else (F _ H.fit.honest).back, fun y A Λ p => ?_⟩
  have one (h g) := hF h g y _ Λ (M.pre x h A Λ p)
  simp only [M.mark, M.T, M.cap] at one ⊢
  refine ⟨fun h => ?_, fun h g a b e k v ok eo u pos f gv s => ?_⟩
  · split_ifs with g
    exacts [(allFast_at H (one _ _).1).1, (allFast_at H (one _ _).1).1]
  · rw [dif_pos g]
    refine (game_le (H.at g) ok eo u pos f (Moves.named_bounds _ _ _ (left_toParty x h) _ v gv)
      (Moves.named_sends _ _ _ (left_toParty x h) _ _ s) (one h g).2).trans ?_
    rw [side_back]
    exact side_le H.row ok (allFast_at H (one h g).1).2 pos f
theorem union_le (A : Adversary x) : (Shake.game e x.C x.S k True x.weak).chance A ≤
    ∑ h ∈ univ \ x.W.C, (Shake.game e (x.at h).C (x.at h).S k False x.weak).chance (atParty x h A) :=
  ((union x.ρ x.W _ (wire x.suite) x.S A).1 e k x.weak).trans_eq (sum_congr rfl fun h _ => congrArg (Shake.game e (x.at h).C (x.at h).S k False x.weak).chance (atParty_eq x h A))
theorem claims_of (h : Parts c) : Claims c := by
  constructor <;> intro x D row ok short fit floor samples caps <;> have H : Hyps x D := ⟨row, ok, short, fit, floor, samples, caps⟩
  · obtain ⟨F, hF⟩ := parties moves_ruled H fun _ H => (h.by H).1
    refine ⟨F, fun y A p => ⟨(hF y A 0 p).1, fun a b e k ok eo u => against fun v pos f g => ?_⟩⟩
    have one (j hj) := (hF y A 0 p).2 j hj a b e k v ok eo u pos f g p.1
    refine ⟨?_, (union_le A).trans (sum_le_sum fun j hj => one j (mem_sdiff.1 hj).2)⟩
    exact (congrArg _ (atParty_self x A)).ge.trans (one x.W.h fit.honest)
  · obtain ⟨F, hF⟩ := parties moves_printed H fun _ H => (h.by H).2
    refine ⟨F, fun y A Λ p w => ⟨(hF y A Λ ⟨p, w⟩).1, fun a b e k ok eo u q => ?_⟩⟩
    have cut : Shake.Least.capped k (blank x) A = (printed x).cap A := by unfold Shake.Least.capped; rw [q]; rfl
    refine ((printed_le' e x.C x.S k True x.weak (blank x) A).trans_eq (congrArg _ cut)).trans ((union_le _).trans (sum_le_sum fun j hj => ?_))
    exact (hF y A Λ ⟨p, w⟩).2 j (mem_sdiff.1 hj).2 a b e k _ ok eo u (pos_counted _) (fun _ _ _ _ => le_rfl)
      ((tools.meets _ _ _ _ _).1 _ _ fun _ => cut_calls _ _ _ _) fun i => cut_keeps _ _ _ (p.1 i)
end Rime.Counted

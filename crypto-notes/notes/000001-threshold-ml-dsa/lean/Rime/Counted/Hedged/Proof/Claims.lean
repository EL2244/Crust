import Rime.Counted.Hedged.Proof.Form
import Rime.Counted.Proof.Claims.All
import Rime.Proof.Identity.Game.ShakeAll
open _root_.Cost Rime.Bound Rime.Model
noncomputable section
set_option exponentiation.threshold 1500
set_option maxRecDepth 20000
namespace Rime.Counted.Hedged
open Classical Finset Common Rime.Keygen Rime.Counted
open Rime
open Common (Bytes Mat Vec Fq Out Prog)
open Rime.Shake.Least (printed_le')
open Cost.Data (code)
variable {x : Caps} {D : Val → PMF ℤ} {c c' : Row → ℕ → ℕ → ℕ} {a : ℝ} {b : ℕ} {e : Tests} {k : Model.Counts} {v : Gains}

def ForgesBy (D : Val → PMF ℤ) (m : Mode x) (c : Row → ℕ → ℕ → ℕ) : Prop := ∀ use (j : HonestParty x.G),
  ∃ M, Solves D m 0 (c x.ρ 0) (B 2592) (Hedges x.L) (Bytes × Bytes) Sum.isLeft (heldUf x use j) (fun _ => 0) M
theorem five {m : Mode x} (H : Hyps x D) (h : PartsBy D m c) (u : ForgesBy D m c') (e : ∀ ρ i, i ≠ 0 → c' ρ i = c ρ i) :
    ∃ F : Family x Reduction, ∀ y A Λ, m.pre A Λ → let T (i) := m.T y Λ (c' x.ρ i)
      AllFast x D y c' m.o T A F ∧ (swap x (m.cap A) (held x (m.cap A))).Le (advantages x D y m.o T A F) := by
  obtain ⟨F, hF⟩ := Counted.five H h
  choose U hU using u
  refine ⟨{ F with forgery use j := U use (if g : Honest (G := x.G) j then ⟨j, g⟩ else ⟨_, H.fit.honest⟩) }, fun y A Λ pre => ?_⟩
  obtain ⟨⟨-, f⟩, l⟩ := hF y A Λ pre
  have e₁ := e x.ρ 1 (by decide); have e₂ := e x.ρ 2 (by decide); have e₃ := e x.ρ 3 (by decide); have e₄ := e x.ρ 4 (by decide)
  refine ⟨⟨fun use j => (hU use _ y A Λ pre).1, ?_⟩, fun use j (g : Honest (G := x.G) j) => ?_, l.kem, l.prf, fun r hr => ?_, fun r hr => ?_⟩
  · simp only [e₁, e₂, e₃, e₄]; exact f
  · simp only [swap, advantages, dif_pos g]; exact hedged_near H (hU use _ y A Λ pre).2
  · have := l.key r hr
    simp only [swap, advantages, Counted.advantages, e₃] at this ⊢; exact this
  · have := l.sis r hr
    simp only [swap, advantages, Counted.advantages, e₄] at this ⊢; exact this
theorem allFast_at {h : Fin x.ρ.n} {y T} {A : Adversary x} {F : Family (x.at h) Reduction} {o : Bool} (H : Hyps x D)
    (f : AllFast (x.at h) D y c (o && ·.isLeft) T (atParty x h A) F) : AllFast x D y c (o && ·.isLeft) T A F.back ∧
      (advantages (x.at h) D y (o && ·.isLeft) T (atParty x h A) F).back.Le (advantages x D y (o && ·.isLeft) T A F.back) := by
  refine ⟨⟨fun use j => (f.1 use j).at.1, fun r hr => let g := f.2 r hr
    ⟨fun j hj m hm => (g.1 j hj m hm).at.1, fun j => (g.2.1 j).at.1, g.2.2.1.at.1, g.2.2.2.at.1⟩⟩,
    fun use j _ => hedged_near H (f.1 use j).at.2, fun r hr j hj m hm => add_le_add ?_ le_rfl, fun r hr j => add_le_add ?_ le_rfl,
    fun r hr => ⟨add_nonneg (abs_nonneg _) (by positivity), add_le_add ?_ le_rfl⟩, fun r hr => add_le_add ?_ le_rfl⟩
  · exact (cca_near (e := 0) H zero_le le_rfl ((f.2 r hr).1 j hj m hm).at.2).trans_eq (by simp only [mul_zero, add_zero]; rfl)
  · exact (four_near (e := 0) H zero_le le_rfl (((f.2 r hr).2.1 j).at.2 () (by decide))).trans_eq (by simp only [mul_zero, add_zero]; rfl)
  · exact (mlwe_near (e := 0) zero_le le_rfl (f.2 r hr).2.2.1.at.2 _).trans_eq (by simp only [mul_zero, add_zero]; rfl)
  · exact (target_near (e := 0) zero_le le_rfl (f.2 r hr).2.2.2.at.2).trans_eq (add_zero _)
theorem side_back {h : Fin x.ρ.n} (H : Family (x.at h) ℝ) (a b v) : bound (x.at h) H a b v = bound x H.back a b v := rfl
theorem game_le (H : Hyps x D) (ok : Choice.Ok ⟨a, b, x.tries⟩) (eo : e.Ok x.ρ) (u : k.Under x.W) (p : Pos v) (f : Fresh v) {A : Adversary x}
    (g : v.Bounds Sum.isLeft A) (s : Sends Sum.isLeft A x.N) {Y : Family x ℝ} (l : (swap x A (held x A)).Le Y) :
    (Shake.game e x.C x.S k False x.weak).chance A ≤ bound x Y a b v :=
  ((Shake.Identity.claims.1.2.1 x.ρ H.row _ _ _ _ (wire x.suite) x.S x.b (wired x) ⟨H.ok, shows_wire _⟩ x.U x.dl ⟨a, b, x.tries⟩ e k x.weak v x.N A []
    H.fit ok eo u ⟨p, g⟩ s).1.trans_eq (side_held x A a b v)).trans (side_le H.row ok (swap_le x A l) p f)
theorem seats {m o} (M : Moves m o) (H : Hyps x D) (P : ∀ x, Hyps x D → PartsBy D (m x) c) (U : ∀ x, Hyps x D → ForgesBy D (m x) c')
    (e : ∀ ρ i, i ≠ 0 → c' ρ i = c ρ i) : ∃ F : Fin x.ρ.n → Family x Reduction,
    ∀ y A Λ, (m x).pre A Λ → let T (i) := (m x).T y Λ (c' x.ρ i); (∀ h, AllFast x D y c' (m x).o T A (F h)) ∧
      ∀ h ∉ x.W.C, ∀ a b e k v, Choice.Ok ⟨a, b, x.tries⟩ → Tests.Ok e x.ρ → Counts.Under k x.W → Pos v → Fresh v →
        v.Bounds Sum.isLeft ((m x).cap A) → Sends Sum.isLeft ((m x).cap A) x.N →
        (Shake.game e (x.at h).C (x.at h).S k False x.weak).chance (atParty x h ((m x).cap A)) ≤
          bound x (advantages x D y (m x).o T A (F h)) a b v := by
  choose F hF using fun h (g : h ∉ x.W.C) => five (H.at g) (P _ (H.at g)) (U _ (H.at g)) e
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
theorem claims_of (h : Parts c) (h' : Forges c') (e : ∀ ρ i, i ≠ 0 → c' ρ i = c ρ i) : Claims c' := by
  constructor <;> intro x D row ok short fit floor samples caps <;> have H : Hyps x D := ⟨row, ok, short, fit, floor, samples, caps⟩
  · obtain ⟨F, hF⟩ := seats moves_ruled H (fun _ H => (h.by H).1) (fun x H use j => (h' x D H use j).both.1) e
    refine ⟨F, fun y A p => ⟨(hF y A 0 p).1, fun a b e k ok eo u => against fun v pos f g => ?_⟩⟩
    have one (j hj) := (hF y A 0 p).2 j hj a b e k v ok eo u pos f g p.1
    refine ⟨?_, (union_le A).trans (sum_le_sum fun j hj => one j (mem_sdiff.1 hj).2)⟩
    exact (congrArg _ (atParty_self x A)).ge.trans (one x.W.h fit.honest)
  · obtain ⟨F, hF⟩ := seats moves_printed H (fun _ H => (h.by H).2) (fun x H use j => (h' x D H use j).both.2) e
    refine ⟨F, fun y A Λ p w => ⟨(hF y A Λ ⟨p, w⟩).1, fun a b e k ok eo u q => ?_⟩⟩
    have cut : Shake.Least.capped k (blank x) A = (printed x).cap A := by unfold Shake.Least.capped; rw [q]; rfl
    refine ((printed_le' e x.C x.S k True x.weak (blank x) A).trans_eq (congrArg _ cut)).trans ((union_le _).trans (sum_le_sum fun j hj => ?_))
    exact (hF y A Λ ⟨p, w⟩).2 j (mem_sdiff.1 hj).2 a b e k _ ok eo u (pos_counted _) (fun _ _ _ _ => le_rfl)
      ((tools.meets _ _ _ _ _).1 _ _ fun _ => cut_calls _ _ _ _) fun i => cut_keeps _ _ _ (p.1 i)
end Rime.Counted.Hedged

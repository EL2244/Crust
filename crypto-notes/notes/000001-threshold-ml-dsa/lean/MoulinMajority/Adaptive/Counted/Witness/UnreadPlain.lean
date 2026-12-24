import MoulinMajority.Adaptive.Counted.Witness.Held
import MoulinMajority.Adaptive.Counted.Witness.Signs
import MoulinMajority.Adaptive.Static.Proof.AlgShift
import MoulinMajority.Adaptive.Static.Proof.FlowStShows
import MoulinMajority.Adaptive.Static.Proof.Programs.All
/-! # Plain runs go on alike under trimmed replies -/
noncomputable section
namespace MoulinMajority.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Front
variable {G : Setup} {β : Type} {t : Task G} {P : Plan} (hG : G.Fit) (ht : t.Ok) (i : Party G)
  (hp : ∀ j o b, P.points t j (held t o) b = P.points t j o b)

include hp in
theorem held_eval (j o) : P.eval t j (held t o) = P.eval t j o := funext fun x => by simp only [Plan.eval, hp]
include hp in
theorem alike_openings : ∀ (p p' : Program Affine β) n seen m x x', Same p p' n → (∀ o, x' (held t o) = x o) →
    Front.Alike t (held t) (fun y y' => y' = y) (P.openings t i p n seen m x) (P.openings t i p' n seen m x')
  | .fail, _, _, _, _, _, _, _, _ => trivial
  | .done _, _, _, _, _, _, _, rfl, _ => rfl
  | .step c k, _, n, seen, m, _, _, ⟨le, k', rfl, h⟩, hx => by
    have e := List.length_zipWith (f := fun (c : Relation Affine) (r : Affine) => (c.pairs, c.v - r)) (l₁ := c) (l₂ := (assign c n).1)
    rw [@st_assign_length ⟨fun _ => False⟩, min_self] at e
    refine ⟨⟨rfl, fun o => by simp only [hx, held_padded, held_eval hp]⟩, fun r _ => ?_⟩
    dsimp only
    rw [List.map_congr_left (f := fun j => ((trimmed t r).sum j).1) (g := fun j => (r.sum j).1) fun j hj => congrArg Prod.fst (head_at r.sum ((List.mem_range.1 hj).trans_le (e.trans_le le)))]
    exact alike_openings _ _ _ _ _ _ _ (h _ (by rw [List.length_map, List.length_range, e])) fun _ => rfl
theorem alike_pure {S : β → β → Prop} {b b' : β} (h : S b b') : Front.Alike t (held t) S (pure b : PreCommit G β) (pure b') := h
attribute [local irreducible] Front.Alike
theorem alike_foldRound (n R) {x x' : PartyState G → ℕ → Check.Kp} (h : ∀ o, x' (held t o) = x o) :
    Front.Alike t (held t) (fun y y' => y' = y) (foldRound t i n R x) (foldRound t i n R x') :=
  (alike_exchange fun o => by simp only [h, held_padded]).map fun y _ e => e ▸ funext fun m => congrArg Prod.fst (wide_near fun k hk =>
    Prod.ext (if_pos (show 8 * m.val + k < _ by omega)) (if_pos (show 0 + k < _ by omega)))
include hG ht hp
theorem alike_check (l n) : Front.Alike t (held t) (fun _ _ => True) (P.check t i l n) (P.check t i l n) := by
  have ev := held_eval hp i
  have D := dealers_many hG ht
  unfold Plan.check; dsimp only
  refine Front.Alike.bind (fun _ _ e => ?_) (alike_openCoin hG ht i fun o => by rw [ev, hp]); subst e
  refine Front.Alike.bind (fun _ _ e => ?_) (alike_foldRound i _ _ fun o => by rw [ev]); subst e
  refine Front.Alike.bind (fun _ _ e => ?_) (alike_openCoin hG ht i fun o => by rw [ev]); subst e
  refine Front.Alike.bind (fun _ _ e => ?_) (alike_foldRound i _ _ fun o => by rw [ev]); subst e
  refine Front.Alike.bind (fun _ _ e => ?_) (alike_openCoin hG ht i fun o => by rw [ev]); subst e
  refine Front.Alike.bind (fun _ _ _ => ?_) (alike_require id)
  refine Front.Alike.bind (fun l _ e => ?_) (alike_listing i _ _ fun o => by rw [ev, hp, hp]); subst e
  refine Front.Alike.bind (fun v v' e => ?_) (alike_fitted hG D.1 D.2 _ fun j m => by rw [heads_at (joins_dealer (List.mem_toFinset.1 m)), skip_head])
  have w (k) (hk : k ≤ 16) : wide (skip (k, 0) (v' 0)) = wide (skip (k, 0) (v 0)) := wide_near fun a ha => by
    rw [e 0 (Nat.zero_le _)]; exact Prod.ext (if_pos (by omega)) (if_pos (by omega))
  have w0 : wide (v' 0) = wide (v 0) := (wide_near fun _ _ => by simp [skip]).trans ((w 0 (by omega)).trans (wide_near fun _ _ => by simp [skip]))
  refine Front.Alike.bind (fun _ _ _ => ?_) (alike_require fun h => by rwa [w0, w 8 (by omega), w 16 le_rfl])
  refine (alike_fitted hG ht.1 (by have := parties_many hG ht; omega) (8, 16) fun j m => ?_).map fun _ _ _ => trivial
  rw [heads_at (joins_party m), cut_head _ (by norm_num) (by norm_num)]
  exact funext fun k => Prod.ext (by simp only [MoulinMajority.cut]; split_ifs <;> rfl) (by simp only [MoulinMajority.cut]; split_ifs <;> rfl)
omit hp in
theorem alike_plain (hk : t.slots = 0) : Front.Alike t (held t) (fun κ κ' : PrepResult G => κ'.revealed = κ.revealed ∧ ∀ j o, κ'.out j (held t o) = κ.out j o)
    (t.plan.party t i) (t.plan.party t i) := by
  let _ := Bad.of (G := G) ∅
  have F := planned G hG t ht hk
  have hp (j o b) := held_points t.plan o b (count_le F b) j
  have mask (o) : t.plan.nonceMask t i (held t o) = t.plan.nonceMask t i o := by simp only [Plan.nonceMask, if_pos hk, hp]
  have K : t.attempts ≤ 32 := by
    rcases t with _ | ⟨_, _, _⟩ | _
    exacts [Nat.zero_le _, ht.2.2.2.2.1, Nat.zero_le _]
  have A : t.audits = t.attempts := if_pos hk
  unfold Plan.party
  refine Front.Alike.bind (fun _ _ _ => ?_) (alike_exchange fun _ => rfl)
  rw [if_neg (not_not.2 hk)]
  refine Front.Alike.bind (fun _ _ _ => ?_) (alike_exchange fun o => by simp only [held_entry])
  split_ifs
  · unfold Plan.engine; dsimp only
    refine Front.Alike.bind (fun r _ e => ?_) (alike_exchange fun o => by
      simp only [held_padded, held_eval hp, held_rounding (mask o) (show t.attempts + t.audits ≤ 64 by omega)])
    subst e
    have s (n) (h : n < t.plan.signs) : (trimmed t r.1).sum n = r.1.sum n := head_at _ (h.trans_le (F.counts.1.trans (by norm_num)))
    refine Front.Alike.bind (fun _ _ h => ?_) (alike_require fun h => ⟨fun n hn => s n hn ▸ h.1 n hn, h.2⟩)
    rw [List.map_congr_left (f := fun n => (([(cell false n, cell false n)], (0 : Affine)), ((trimmed t r.1).sum n).1)) fun n hn => by rw [s n (List.mem_range.1 hn)]]
    refine Front.Alike.bind (fun y _ e => ?_) (alike_openings i hp _ _ _ _ _ _ _ (plan_same F (fun n => head_at r.1.sum) r.1) fun o => ?_)
    · subst e
      refine Front.Alike.bind (fun _ _ _ => ?_) (alike_check hG ht i hp _ _)
      refine Front.Alike.bind (fun _ _ _ => ?_) (alike_exchange fun _ => rfl)
      exact alike_pure ⟨rfl, fun j o => by simp only [held_eval hp, hp]; rfl⟩
    · split_ifs
      exacts [rfl, held_audit (mask o) (by omega) (h.2.2.trans (range_subset_range.2 (by omega)))]
  · refine Front.Alike.bind (fun _ _ _ => ?_) (alike_exchange fun _ => rfl)
    exact alike_pure ⟨rfl, fun j o => by simp only [hp, held_curve]⟩
end MoulinMajority.Adaptive.Counted.Witness

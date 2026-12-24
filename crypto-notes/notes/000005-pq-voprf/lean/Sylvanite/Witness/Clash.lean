import Sylvanite.Witness.Live
import Sylvanite.Witness.Password
import Sylvanite.Proof.Math.Final.LawsCost
import Sylvanite.Proof.Math.Final.Fresh
import Sylvanite.Proof.Math.Protocol.Client.KeySound
/-! Different hash queries have different answers, up to the birthday bound. -/
open ENNReal
namespace Sylvanite.Witness.Clash
open Final Final.Model Privacy
open Sylvanite.Comp hiding pure

section generic
variable {Q : Type} {R : Q → Type} {V α : Type} (v : (Σ q, R q) → Option V)

/-- Asks each query and returns it with its answer. -/
def seen : List Q → Comp Q R (Log Q R)
  | [] => pure []
  | q :: qs => .query q fun r => (⟨q, r⟩ :: ·) <$> seen qs

/-- Two different queries of the list whose answers under `H` read as one value. -/
def Twice (H : ∀ q, R q) (qs : List Q) : Prop :=
  ∃ q ∈ qs, ∃ q' ∈ qs, q ≠ q' ∧ ∃ a, v ⟨q, H q⟩ = some a ∧ v ⟨q', H q'⟩ = some a

theorem eval_seen (H : ∀ q, R q) (qs : List Q) :
    (seen qs).eval H = PMF.pure (qs.map fun q => ⟨q, H q⟩) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [seen, eval_query, eval_map, ih, PMF.pure_map, List.map_cons]

theorem seen_cost (qs : List Q) : (seen (R := R) qs).QBound qs.length := by
  induction qs with
  | nil => exact .pure _ _
  | cons q qs ih => exact Cost.query' (fun _ => ih.map _) (by simp; omega)

theorem then_seen_cost {c : Comp Q R (List Q)} {T n : ℕ} (hc : c.QBound T)
    (hn : Omu.All (·.length ≤ n) c) : (c >>= seen).QBound (T + n) := by
  induction hc with
  | pure a m => exact (seen_cost a).mono (le_add_left hn)
  | query q k m _ ih => exact Cost.query' (fun r => ih r (hn r)) (by omega)
  | sample p k m _ ih => exact .sample _ _ _ fun b => ih b (hn b)

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem seen_sub (qs : List Q) (L : Log Q R) :
    ∀ o ∈ ((seen qs).run (ro (unif R)) L).support, o.1 ⊆ o.2 := by
  induction qs generalizing L with
  | nil => intro o ho; simp [seen] at ho; simp [ho]
  | cons q qs ih =>
    intro o ho
    simp only [seen, run_query, run_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
    obtain ⟨a, ha, b, hb, rfl⟩ := ho
    exact List.cons_subset.2 ⟨List.of_mem_dlookup (run_ro_le _ _ _ b hb q _ (ro_get _ ha)), ih _ b hb⟩

/-- The birthday bound: if each answer reads as a given value with probability at most ε and `c >>= seen` makes at most
T queries, a clash among the answers has probability at most T * (T * ε). -/
theorem clash_le {ε : ℝ≥0∞} (h : ∀ q a, Pr (unif R q) (fun r => v ⟨q, r⟩ = some a) ≤ ε)
    {c : Comp Q R (List Q)} {T : ℕ} (hc : (c >>= seen).QBound T) :
    Pr (out (unif R) (c >>= seen) []) (Collides v) ≤ T * (T * ε) := by
  refine le_trans ?_ (collides_le v h hc)
  rw [out, Pr_map]
  refine Pr_mono _ fun o ho ⟨x, hx, y, hy, e⟩ => ?_
  simp only [run_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨a, -, ho⟩ := ho
  exact ⟨x, seen_sub _ _ o ho hx, y, seen_sub _ _ o ho hy, e⟩

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem eval_clash (H : ∀ q, R q) (c : Comp Q R (List Q)) :
    Pr ((c >>= seen).eval H) (Collides v) = Pr (c.eval H) (Twice v H) := by
  simp only [eval_bind, eval_seen]
  refine (Pr_map _ _ _).trans (congrArg _ (funext fun qs => propext ?_))
  simp [Collides, Twice]

/-- The birthday bound holds for any event that, under each hash function, is at most as likely as a clash among the
queries that `c` names. -/
theorem le_of_twice {ε : ℝ≥0∞} (h : ∀ q a, Pr (unif R q) (fun r => v ⟨q, r⟩ = some a) ≤ ε)
    {c : Comp Q R (List Q)} {T : ℕ} (hc : (c >>= seen).QBound T) {d : Comp Q R α} {E : α → Prop}
    (hd : ∀ H, Pr (d.eval H) E ≤ Pr (c.eval H) (Twice v H)) :
    Pr (out (unif R) d []) E ≤ T * (T * ε) :=
  (ro_le_of_eval _ fun H _ => (hd H).trans_eq (eval_clash v H c).symm).trans (clash_le v h hc)
end generic

/-- A typed program has the same law over strings. -/
theorem out_read {S : Suite} {Z : Seeding S} (β : Bridge Bytes Block Z.Q Z.R) {α} (c : Z.M α) :
    out (unif (Bridge.RB Bytes Block)) (c.subst β.read) [] = out (unif Z.R) c [] := by
  rw [out, ← Seeding.liftR_lower, β.law, Seeding.liftR_raise, run_map, PMF.map_comp]; rfl

end Sylvanite.Witness.Clash

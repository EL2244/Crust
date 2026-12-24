import Flurry.Proof.StoreDefs
import Flurry.Proof.BaseStep
import Common.MLDSA
import Common.Basic
/-! # Stores: the relation after Open -/
noncomputable section
open Common
namespace Flurry.Store
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {g : Oracle G} {A : Mat} {m : Mem G} {K K' K₂' : Mid G} {W : Request G → Party G → Cover}
  {Y : Request G → Party G → Pair}
/-- The guard's test at Open. -/
def First (m : Mem G) (k : Key G) : Prop := ∀ e ∈ m.opened, e.2.1 = k.kid → e.2.2 = k.toOpening ∧ e.1 ≠ k.i
theorem not_full {k : Key G} (f : First m k) (hi : k.i ∈ k.D \ G.C) {grp D} (h : Has m k.kid grp D) : ¬ Full m k.kid D := by
  obtain ⟨j, e, h, rfl, rfl⟩ := h
  intro w; obtain rfl := (f _ h rfl).1
  obtain ⟨e', h'⟩ := w _ hi; exact (f _ h' rfl).2 rfl
theorem has_open {o} {k : Key G} (f : First m k) {kid grp D} (h : Has (m.afterOpen o k) kid grp D) :
    (kid = k.kid → grp = k.grp ∧ D = k.D) ∧ (kid ≠ k.kid → Has m kid grp D) := by
  obtain ⟨j, e, h, rfl, rfl⟩ := h
  rcases List.mem_cons.1 h with h | h
  · cases h; exact ⟨fun _ => ⟨rfl, rfl⟩, fun n => (n rfl).elim⟩
  · exact ⟨fun n => by obtain rfl := (f _ h n).1; exact ⟨rfl, rfl⟩, fun _ => ⟨j, e, h, rfl, rfl⟩⟩
theorem opened_open {o} {k : Key G} {kid j} : (m.afterOpen o k).Opened kid j ↔ (kid = k.kid ∧ j = k.i) ∨ m.Opened kid j := by
  refine ⟨fun ⟨e, h⟩ => ?_, fun h => h.elim
    (fun ⟨a, b⟩ => ⟨k.toOpening, by subst a b; exact List.mem_cons_self⟩) fun ⟨e, h⟩ => ⟨e, List.mem_cons_of_mem _ h⟩⟩
  rcases List.mem_cons.1 h with h | h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨e, h⟩
theorem match_open (I : m.Inv) (h : Match g A m K K' W Y) {o b} {k : Key G} (hb : m.offers o = some b) (f : First m k)
    (hi : k.i ∈ k.D \ G.C) (sp v) (s s' : Pair)
    (same : mix ((K.write True (.piece k.grp k.i) sp v).piece o k s) K₂' = K₂')
    (pieces : K₂'.pieces = update K'.pieces k.kid (update (K'.pieces k.kid) k.i (K.points o, s')))
    (pads : K₂'.pads = K'.pads) (sum : K₂'.sum = K'.sum) (z : K₂'.z = K'.z) (debt : K₂'.debt = K'.debt)
    (ch : K₂'.chal = K'.chal)
    (plant : ∀ kid ≠ k.kid, K₂'.plant kid = K'.plant kid) (secret : ∀ n < K'.count, K₂'.secret n = K'.secret n)
    (count : K'.count ≤ K₂'.count)
    (which : (¬ Final k.D k.i (m.Opened k.kid) ∧ s' = s ∧ K₂'.plant k.kid = none) ∨
      (Final k.D k.i (m.Opened k.kid) ∧ s' = 0 ∧ ∃ t, K₂'.plant k.kid = some (K'.count, t) ∧ K'.count < K₂'.count ∧
        K₂'.secret K'.count = rot₂ (turnAt g k.D k.kid k.i) s)) :
    Match g A (m.afterOpen o k) ((K.write True (.piece k.grp k.i) sp v).piece o k s) K₂' W Y := by
  have left : ((K.write True (.piece k.grp k.i) sp v).piece o k s).pieces =
      update K.pieces k.kid (update (K.pieces k.kid) k.i (K.points o, s)) := rfl
  have none : K'.plant k.kid = none := by
    by_contra n; obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 n
    obtain ⟨-, grp, D, h1, h2, -⟩ := h.lead _ p hp; exact not_full f hi h1 h2
  have other {ct : Request G} {j} (hj : m.Bound ct j) : ct.kid ≠ k.kid := fun e => by
    obtain ⟨-, grp, D, h1, h2⟩ := of_bound I hj; rw [e] at h1 h2; exact not_full f hi h1 h2
  have grow {kid D} (w : Full m kid D) : Full (m.afterOpen o k) kid D := fun j hj => opened_open.2 (.inr (w j hj))
  have keepS {kid p} (hp : K'.plant kid = some p) : K₂'.secret p.1 = K'.secret p.1 := secret _ (h.lead _ p hp).1
  refine ⟨same, fun kid j => ?_, fun kid hk j => ?_, fun kid p hp => ?_, fun kid grp D h1 h2 => ?_,
    fun τ a ct k' h1 h2 h3 => ?_, fun ct grp D j h1 h2 => ?_, fun st sd w hw => ?_, fun kid j sd hj => ?_, ?_,
    fun ct grp D h1 ⟨j, hj⟩ h2 => ?_, ?_, fun ct grp D j h1 h2 l hl => ?_, fun ct grp D p h1 h2 h3 ⟨j, hj, h4⟩ => ?_,
    fun ct c hc => ?_⟩
  · rw [left, pieces]
    by_cases e : kid = k.kid
    · subst e; by_cases e' : j = k.i
      · subst e'; simp
      · simp [update_of_ne e', h.points]
    · simp [update_of_ne e, h.points]
  · rw [left, pieces]
    by_cases e : kid = k.kid
    · subst e
      rcases which with ⟨-, rfl, -⟩ | ⟨-, -, t, ht, -⟩
      · by_cases e' : j = k.i
        · subst e'; simp
        · simp [update_of_ne e', h.plain _ none]
      · rw [ht] at hk; cases hk
    · simp [update_of_ne e, h.plain kid (plant kid e ▸ hk)]
  · rw [left, pieces]
    by_cases e : kid = k.kid
    · subst e
      rcases which with ⟨-, -, ht⟩ | ⟨fin, rfl, t, ht, c1, c2⟩
      · rw [ht] at hp; cases hp
      · rw [ht] at hp; cases hp
        refine ⟨c1, k.grp, k.D, ⟨k.i, _, List.mem_cons_self, rfl, rfl⟩, fun j hj => opened_open.2 ?_, k.i, hi,
          by simpa using c2, by simp, fun j hj => by simp [update_of_ne hj, h.plain _ none]⟩
        by_cases e' : j = k.i; exacts [.inl ⟨rfl, e'⟩, .inr (fin j hj e')]
    · rw [plant kid e] at hp
      obtain ⟨c, grp, D, ⟨i, e', h1, h2⟩, h3, h4⟩ := h.lead kid p hp
      refine ⟨c.trans_le count, grp, D, ⟨i, e', List.mem_cons_of_mem _ h1, h2⟩, grow h3, ?_⟩
      simpa only [update_of_ne e, keepS hp] using h4
  · by_cases e : kid = k.kid
    · subst e; obtain ⟨rfl, rfl⟩ := (has_open f h1).1 rfl
      rcases which with ⟨n, -, -⟩ | ⟨-, -, t, ht, -⟩
      · exact (n fun j hj e' => (opened_open.1 (h2 j hj)).resolve_left fun x => e' x.2).elim
      · simp [ht]
    · rw [plant kid e]
      exact h.planted kid grp D ((has_open f h1).2 e) fun j hj => (opened_open.1 (h2 j hj)).resolve_left fun x => e x.1
  · obtain ⟨-, k₀, h4, -⟩ := I.tokens τ a h1
    have e : a.key ≠ o := fun e => by rw [e, (I.offers o b hb).2.2.1] at h4; cases h4
    exact h.nonce τ a ct k' h1 h2 (by simpa [Mem.afterOpen, update_of_ne e] using h3)
  · obtain ⟨sd, hsd⟩ := h.cell ct grp D j ((has_open f h1).2 (other h2)) h2
    exact ⟨sd, (update_of_ne (by simp [stem]) _ _).trans hsd⟩
  · by_cases e : (st, sd) = (.piece k.grp k.i, sp)
    · cases e; obtain rfl : v = w := Option.some.inj ((update_self _ _ K.cells).symm.trans hw); exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.logged st sd w ((update_of_ne e _ _).symm.trans hw))
  · exact (update_of_ne (by simp) _ _).trans (h.clean kid j sd hj)
  · rw [pads, sum]; exact h.part
  · obtain ⟨p, h3, h4⟩ := h.full ct grp D ((has_open f h1).2 (other hj)) ⟨j, hj⟩ h2
    exact ⟨p, (plant _ (other hj)).trans h3, by rw [z, keepS h3]; exact h4⟩
  · rw [debt]; exact h.quiet
  · exact (h.seen ct grp D j ((has_open f h1).2 (other (I.answered.2 j ct h2))) h2 l hl).imp fun _ => List.mem_cons_of_mem _
  · have e := other (h3 j hj); rw [plant _ e] at h2
    rw [debt, keepS h2]; exact h.owed ct grp D p ((has_open f h1).2 e) h2 h3 ⟨j, hj, h4⟩
  · obtain ⟨⟨j, hj⟩, d, e⟩ := h.fixed ct c (ch ▸ hc)
    exact ⟨⟨j, hj⟩, d, fun grp D h1 => e grp D ((has_open f h1).2 (other hj))⟩
end Flurry.Store

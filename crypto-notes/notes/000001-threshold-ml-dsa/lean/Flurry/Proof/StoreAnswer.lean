import Flurry.Proof.StoreReveal
import Common.MLDSA
import Common.Tools.RingRot
import Common.Tools.Ring
import Common.Basic
/-! # Stores: the relation after Answer -/
noncomputable section
open Common
namespace Flurry.Store
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {g : Oracle G} {A : Mat} {m : Mem G} {K K' K₂' : Mid G} {W : Request G → Party G → Cover}
  {Y : Request G → Party G → Pair}
theorem match_answer (I : m.Inv) (h : Match g A m K K' W Y) {τ} {k : Key G} {a} {ct : Request G}
    (ha : m.tokens τ = some a) (hc : a.bound = some ct) (hk : m.keys a.key = some k)
    (seen : ∀ l ∈ ct.S, ∃ sd, (.inl (.commit (k.token l) sd), ct.L l) ∈ K.log) (d d' : Share) (e₀ : Fin 256 → ℤ)
    (owed : Done m ct → ∀ p, K'.plant ct.kid = some p → (∃ j ∈ ct.S \ G.C, j ≠ k.i ∧ (j, ct) ∉ m.answered) →
      d = d' + ∑ j ∈ ct.S \ G.C with j = k.i ∨ (j, ct) ∈ m.answered,
        extra (chal g A k.grp k.D ct (W ct)) ct (Y ct j) (K'.secret p.1) j) :
    Match g A (m.afterAnswer τ a.key k ct e₀) { K with debt := update K.debt ct d } { K' with debt := update K'.debt ct d' } W Y := by
  obtain ⟨-, k₀, h1, h2⟩ := I.tokens τ a ha
  cases hk.symm.trans h1
  have has : Has m ct.kid k.grp k.D := (h2 ct hc).1 ▸ has_key I hk
  have mem {j c} : (j, c) ∈ (m.afterAnswer τ a.key k ct e₀).answered ↔ (j = k.i ∧ c = ct) ∨ (j, c) ∈ m.answered := by
    simp [Mem.afterAnswer]
  refine ⟨congrArg (fun P : Mid G => ({ P with debt := update K'.debt ct d' } : Mid G)) h.same, h.points, h.plain, h.lead,
    h.planted, fun τ' a' c k' h3 h4 h5 => ?_, h.cell, h.logged, h.clean, h.part, h.full, fun c hq => ?_,
    fun c grp D j h3 h4 => ?_, fun c grp D p h3 h4 h5 ⟨j, hj, h6⟩ => ?_, h.fixed⟩
  · have h6 : m.tokens τ' = some a' := by
      by_cases e : τ' = τ
      · subst e; cases (update_self _ _ m.tokens).symm.trans h3
      · exact (update_of_ne e _ _).symm.trans h3
    by_cases e : a'.key = a.key
    · obtain rfl : _ = k' := Option.some.inj ((update_self _ _ m.keys).symm.trans (e ▸ h5))
      exact h.nonce τ' a' c k h6 h4 (e ▸ hk)
    · exact h.nonce τ' a' c k' h6 h4 ((update_of_ne e _ _).symm.trans h5)
  · have e : c ≠ ct := fun e => hq k.i (mem.2 (.inl ⟨rfl, e⟩))
    show update K.debt ct d c = update K'.debt ct d' c
    rw [update_of_ne e, update_of_ne e]; exact h.quiet c fun j x => hq j (mem.2 (.inr x))
  · rcases mem.1 h4 with ⟨-, rfl⟩ | h4
    · obtain ⟨rfl, rfl⟩ := has_one I h3 has
      rw [(h2 c hc).1]; exact seen
    · exact h.seen c grp D j h3 h4
  · show update K.debt ct d c = update K'.debt ct d' c + _
    by_cases e : c = ct
    · subst e; obtain ⟨rfl, rfl⟩ := has_one I h3 has
      rw [update_self, update_self, owed h5 p h4 ⟨j, hj, fun x => h6 (mem.2 (.inl ⟨x, rfl⟩)), fun x => h6 (mem.2 (.inr x))⟩]
      simp only [mem, and_true]
    · rw [update_of_ne e, update_of_ne e, h.owed c grp D p h3 h4 h5 ⟨j, hj, fun x => h6 (mem.2 (.inr x))⟩]
      simp only [mem, e, and_false, false_or]
/-- The two games' shares differ by the point of L on the hidden piece. -/
theorem share_eq (I : m.Inv) (h : Match g A m K K' W Y) {κ} {k : Key G} (hk : m.keys κ = some k) {p}
    (hp : K'.plant k.kid = some p) : K.share κ k (turnAt g k.D k.kid) =
      K'.share κ k (turnAt g k.D k.kid) + line G.C k.i • modq (K'.secret p.1).1 := by
  obtain ⟨-, grp, D, h1, -, L, hL, h2, h3, h4⟩ := h.lead _ p hp
  obtain ⟨rfl, rfl⟩ := has_one I h1 (has_key I hk)
  have hb : K'.base = K.base := (congrArg (·.base) h.same).symm
  rw [Kept.share, Kept.share, hb, add_assoc, ← add_sum_erase _ _ hL, ← add_sum_erase _ _ hL, h2, h3, h.points,
    sum_congr rfl fun j hj => by rw [← h.points, ← h4 j (ne_of_mem_erase hj)]]
  simp only [rot₂, modq_rot, rot_add, rot_smul, Prod.fst_zero, modq_zero, smul_zero, add_zero]
  abel
/-- The payload of the first game is that of the second with the party's extra part. -/
theorem pay_eq (I : m.Inv) (h : Match g A m K K' W Y) {τ} {k : Key G} {a} {ct : Request G} (ha : m.tokens τ = some a)
    (hc : a.bound = some ct) (hk : m.keys a.key = some k) {p} (hp : K'.plant k.kid = some p) (c) (v : Share) :
    rot (spinAt g ct k.i) (modq (K.x τ).1) + scale c (weight ct.S k.i • K.share a.key k (turnAt g k.D k.kid)) + v =
      (0 + scale c (weight ct.S k.i • K'.share a.key k (turnAt g k.D k.kid)) + v) + extra c ct (Y ct k.i) (K'.secret p.1) k.i := by
  rw [share_eq I h hk hp, h.nonce τ a ct k ha hc hk, extra, smul_add, Common.scale_add]
  simp only [rot₂, modq_rot]; abel
/-- The extra parts of all honest parties add up to the stored answer. -/
theorem extra_sum (few : #G.C < G.T ∧ G.T ≤ G.N ∧ G.N < q) (c) (ct : Request G) (ht : G.T ≤ #ct.S) (y : Party G → Pair)
    (s : Pair) : ∑ j ∈ ct.S \ G.C, extra c ct (y j) s j = modq (scale₂ c s + ∑ j ∈ ct.S \ G.C, y j).1 := by
  simp only [extra, sum_add_distrib, ← scale_sum, smul_smul, ← sum_smul, sums G.N G.T G.C ct.S few.2.2 few.1 ht, one_smul,
    Prod.fst_add, Prod.fst_sum, modq_add, modq_sum, scale₂, Common.modq_scale]
  exact add_comm ..
/-- On a good run, the pads that pass the test of a request that all honest parties bound give its challenge. -/
theorem pads_eq (h : Match g A m K K' W Y) (good : K.Good) {k : Key G} {ct : Request G} (kid : ct.kid = k.kid)
    (has : Has m ct.kid k.grp k.D) (done : Done m ct) {sd : Party G → Seed} {pad : Party G → Cover}
    (read : ∀ j ∈ ct.S, (.inl (.commit (k.token j) (sd j)), ct.L j) ∈ K.log ∧
      pad j = (K.cells (k.token j, sd j)).elim (gP g (k.token j) (ct.L j)) (·.2)) :
    G.clip (sampleInBall (gF g (take 48 (gF g (point A k.row ct (spinAt g ct) pad))))) = chal g A k.grp k.D ct (W ct) := by
  rw [chal, point_congr A _ ct _ (p := pad) fun j hj => ?_]
  rw [(read j hj).2, kid]
  split_ifs with e
  · rw [h.clean _ j _ e]; rfl
  · obtain ⟨sd', hs⟩ := h.cell ct _ _ j has (done j (mem_sdiff.2 ⟨hj, e⟩))
    have := good.1 _ (h.logged _ _ _ hs) _ (read j hj).1 rfl
    rw [kid] at this hs; cases this
    exact congrArg (Option.elim · _ (·.2)) hs
end Flurry.Store

-- Counterpart under static corruption: `MoulinMajority.Proof.Findings.Deal`.
import MoulinMajority.Adaptive.Static.Proof.Findings.Plan
open Common Moulin MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Find
open Classical Finset
open Moulin.Engine (nth)
variable {G : Setup}

def Nodes (s : Finset (Party G)) : Prop := Set.InjOn G.point s ∧ ∀ i ∈ s, 1 ≤ G.point i ∧ G.point i ≤ 128

theorem through_is_curve {V : Type} [AddCommGroup V] [Module Twin V] (s : Finset (Party G)) (v : Party G → V) {d : ℕ}
    (hd : #s ≤ d + 1) : ∃ c : ℕ → V, ∀ e, through G.point s v e = curve d c e := by
  let _ : DecidableEq (Party G) := fun a b => Classical.propDecidable (a = b)
  let p (a : Party G) : Polynomial Twin := ∏ b ∈ s.erase a,
    ((Polynomial.X - Polynomial.C ((G.point b : ℕ) : Twin)) * Polynomial.C (((G.point a : ℕ) : Twin) - (G.point b : ℕ))⁻¹)
  have hp : ∀ a ∈ s, (p a).natDegree < d + 1 := by
    intro a ha
    have one : ∀ b, ((Polynomial.X - Polynomial.C ((G.point b : ℕ) : Twin)) *
        Polynomial.C (((G.point a : ℕ) : Twin) - (G.point b : ℕ))⁻¹).natDegree ≤ 1 := fun b =>
      Polynomial.natDegree_mul_le.trans (by simpa using Polynomial.natDegree_X_sub_C_le (((G.point b : ℕ) : Twin)))
    calc (p a).natDegree ≤ ∑ b ∈ s.erase a, 1 := (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun b _ => one b)
      _ = #s - 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem ha]
      _ < d + 1 := by omega
  refine ⟨fun k => ∑ a ∈ s, (p a).coeff k • v a, fun e => ?_⟩
  simp only [through, curve, weight, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ev : (p a).eval (e : Twin) = ∏ b ∈ s.erase a, ((e : Twin) - G.point b) * ((G.point a : Twin) - G.point b)⁻¹ := by
    simp [p, Polynomial.eval_prod]
  refine Eq.trans (congrArg (· • v a) ev.symm) ?_
  rw [Polynomial.eval_eq_sum_range' (hp a ha), Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, mul_comm]

theorem eval_curve (Q : Polynomial Vals) {D : ℕ} (h : Q.natDegree < D + 1) (e : ℕ) :
    Q.eval (fun _ => (e : Twin)) = curve D Q.coeff e := by
  rw [Polynomial.eval_eq_sum_range' h]
  refine Finset.sum_congr rfl fun k _ => ?_
  funext n
  simp [mul_comm]

theorem curve_poly (d : ℕ) (c : ℕ → Vals) : ∃ Q : Polynomial Vals, Q.natDegree < d + 1 ∧
    ∀ e : ℕ, curve d c e = Q.eval (fun _ => (e : Twin)) := by
  refine ⟨∑ k ∈ range (d + 1), Polynomial.C (c k) * Polynomial.X ^ k, ?_, fun e => ?_⟩
  · refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
  · simp only [curve, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    funext n
    simp [mul_comm]

theorem cast_inj_on {p : ℕ} (hp : 128 < p) {s : Finset (Party G)} (hs : Nodes s) :
    Set.InjOn (fun i => ((G.point i : ℕ) : ZMod p)) s := by
  intro a ha b hb h
  apply hs.1 ha hb
  have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt (by have := (hs.2 a ha).2; omega), Nat.mod_eq_of_lt (by have := (hs.2 b hb).2; omega)] at h'

theorem through_curve {s : Finset (Party G)} (hs : Nodes s) {d : ℕ} (hd : d < #s) (c : ℕ → Vals) (e : ℕ) :
    through G.point s (fun i => curve d c (G.point i)) e = curve d c e := by
  let _ : DecidableEq (Party G) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨Q, hQ, eQ⟩ := curve_poly d c
  funext n
  have key : ∀ {K : Type} [Field K] (φ : Twin →+* K), (∀ x : Twin, φ x⁻¹ = (φ x)⁻¹) →
      Set.InjOn (fun i => φ (G.point i : Twin)) s →
      φ (through G.point s (fun i => curve d c (G.point i)) e n) = φ (curve d c e n) := by
    intro K _ φ hinv hinj
    let q : Polynomial K := Q.map (φ.comp (Pi.evalRingHom (fun _ : ℕ => Twin) n))
    have ev : ∀ m : ℕ, φ (curve d c m n) = q.eval (φ (m : Twin)) := by
      intro m
      rw [eQ, Polynomial.eval_map]
      change φ (Pi.evalRingHom (fun _ : ℕ => Twin) n (Polynomial.eval₂ (RingHom.id _) (fun _ => (m : Twin)) Q)) = _
      rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, RingHom.comp_id]
      rfl
    have hq : q.degree < #s := by
      refine (Polynomial.degree_le_natDegree).trans_lt ?_
      have h1 : q.natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
      exact_mod_cast (show q.natDegree < #s by omega)
    rw [ev, Lagrange.eq_interpolate hinj hq]
    simp only [through, weight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_prod, map_sub, hinv,
      Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis,
      Polynomial.eval_prod, Lagrange.basisDivisor, Polynomial.eval_sub, Polynomial.eval_X, ev]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [mul_comm]
  refine Prod.ext ?_ ?_
  · exact key (RingHom.fst Fp Fq) (fun _ => rfl) (by simpa using cast_inj_on (p := Moulin.P) (by decide) hs)
  · exact key (RingHom.snd Fp Fq) (fun _ => rfl) (by simpa using cast_inj_on (p := Common.q) (by decide) hs)

theorem eq_zero_of_eq_neg_twin {x : Twin} (h : x = -x) : x = 0 := by
  have two : ∀ {K : Type} [Field K], (2 : K) ≠ 0 → ∀ a : K, a = -a → a = 0 := by
    intro K _ h2 a ha
    have : (2 : K) * a = 0 := by rw [two_mul]; nth_rewrite 2 [ha]; exact add_neg_cancel a
    exact (mul_eq_zero.1 this).resolve_left h2
  exact Prod.ext (two (by decide) _ (congrArg Prod.fst h)) (two (by decide) _ (congrArg Prod.snd h))

theorem eq_zero_of_eq_neg_vals {x : Vals} (h : x = -x) : x = 0 :=
  funext fun n => eq_zero_of_eq_neg_twin (congrFun h n)

theorem pads_cancel_of {o : Party G → PartyState G} {s : Finset (Party G)}
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (o i).streams j = ((o j).streams i).swap) (u : Use) : ∑ i ∈ s, padOver i s (o i).streams u = 0 := by
  let g (i j : Party G) : Vals := if i = j then 0 else if i < j then nth (((o i).streams j).1 u) else -nth (((o i).streams j).2 u)
  have anti : ∀ i ∈ s, ∀ j ∈ s, g j i = -g i j := by
    intro i hi j hj
    by_cases e : i = j
    · subst e; simp [g]
    have kj := ha i hi j hj e
    have A : ((o j).streams i).1 = ((o i).streams j).2 := by rw [kj]; rfl
    have B : ((o j).streams i).2 = ((o i).streams j).1 := by rw [kj]; rfl
    rcases lt_or_gt_of_ne e with l | l
    · simp [g, e, Ne.symm e, l, not_lt.2 l.le, B]
    · simp [g, e, Ne.symm e, l, not_lt.2 l.le, A]
  have split : ∑ i ∈ s, padOver i s (o i).streams u = ∑ i ∈ s, ∑ j ∈ s, g i j := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [padOver, if_pos hi, ← Finset.sum_erase_add _ _ hi]
    simp only [g, if_pos rfl, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hj))]
  rw [split]
  refine eq_zero_of_eq_neg_vals ?_
  calc ∑ i ∈ s, ∑ j ∈ s, g i j = ∑ i ∈ s, ∑ j ∈ s, g j i := Finset.sum_comm
    _ = ∑ i ∈ s, ∑ j ∈ s, -g i j := Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => anti i hi j hj
    _ = -∑ i ∈ s, ∑ j ∈ s, g i j := by simp only [Finset.sum_neg_distrib]

theorem pads_cancel {t : Task G} {o : Party G → PartyState G} (ha : Agree t o) {s : Finset (Party G)} (hs : s ⊆ t.dealers.toFinset)
    (u : Use) : ∑ i ∈ s, padOver i s (o i).streams u = 0 := by
  have sub : ∀ i ∈ s, i ∈ t.parties := by
    intro i hi
    have := List.mem_toFinset.1 (hs hi)
    unfold Task.dealers at this
    split at this
    · exact (Finset.mem_sort _).1 this
    · exact (Finset.mem_sort _).1 (List.mem_of_mem_take this)
  exact pads_cancel_of (fun i hi j hj e =>
    ha.keys i (sub i hi) j ⟨Finset.mem_erase.2 ⟨Ne.symm e, sub j hj⟩, Or.inl (List.mem_toFinset.1 (hs hi))⟩) u

theorem through_node {V : Type} [AddCommGroup V] [Module Twin V] {s : Finset (Party G)} (hs : Nodes s) (v : Party G → V)
    {j : Party G} (hj : j ∈ s) : through G.point s v (G.point j) = v j := by
  let _ : DecidableEq (Party G) := fun a b => Classical.propDecidable (a = b)
  unfold through
  rw [Finset.sum_eq_single j]
  · have : weight G.point s j (G.point j) = 1 := by
      unfold weight
      refine Finset.prod_eq_one fun b hb => ?_
      obtain ⟨hbj, hb'⟩ := Finset.mem_erase.1 hb
      have n1 : ((G.point j : ℕ) : Fp) - (G.point b : ℕ) ≠ 0 :=
        sub_ne_zero.2 fun e => hbj (cast_inj_on (p := Moulin.P) (by decide) hs hj hb' e).symm
      have n2 : ((G.point j : ℕ) : Fq) - (G.point b : ℕ) ≠ 0 :=
        sub_ne_zero.2 fun e => hbj (cast_inj_on (p := Common.q) (by decide) hs hj hb' e).symm
      exact Prod.ext (by simp [mul_inv_cancel₀ n1]) (by simp [mul_inv_cancel₀ n2])
    rw [this, one_smul]
  · intro a _ hne
    have : weight G.point s a (G.point j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hne, hj⟩) (by simp)
    rw [this, zero_smul]
  · intro h; exact absurd hj h

def outputsL (t : Task G) (b : Bool) (s : List (Party G)) : (Party G → Vals) →ₗ[Twin] Vals where
  toFun := t.plan.outputs t b s
  map_add' x y := by
    funext n
    simp only [Plan.outputs, cut, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    refine Prod.ext ?_ ?_ <;> split_ifs <;> simp
  map_smul' a x := by
    funext n
    simp only [Plan.outputs, cut, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    refine Prod.ext ?_ ?_ <;> split_ifs <;>
      simp only [mul_left_comm _ a, ← Finset.mul_sum, Prod.fst_mul, Prod.snd_mul, mul_zero]

theorem outputs_congr (t : Task G) (b : Bool) (s : List (Party G)) (hw : 0 < t.width) {g g' : Party G → Vals}
    (h : ∀ i ∈ s, ∀ k, (k < ceilDiv (t.plan.count t b).1 t.width → (g i k).1 = (g' i k).1) ∧
      (k < ceilDiv (t.plan.count t b).2 t.width → (g i k).2 = (g' i k).2)) :
    t.plan.outputs t b s g = t.plan.outputs t b s g' := by
  have lt : ∀ c n, n < c → n / t.width < ceilDiv c t.width := by
    intro c n hn
    unfold ceilDiv
    have h1 : n / t.width * t.width ≤ n := Nat.div_mul_le_self n t.width
    have h2 : (n / t.width + 1) * t.width ≤ c + t.width - 1 := by rw [add_mul, one_mul]; omega
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le hw).2 h2)
  funext n
  simp only [Plan.outputs]
  refine Prod.ext ?_ ?_
  · by_cases hn : n < (t.plan.count t b).1
    · simp only [cut, hn, if_true, Prod.fst_sum, Prod.fst_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(h i (List.mem_toFinset.1 hi) _).1 (lt _ _ hn)]
    · simp [cut, hn]
  · by_cases hn : n < (t.plan.count t b).2
    · simp only [cut, hn, if_true, Prod.snd_sum, Prod.snd_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(h i (List.mem_toFinset.1 hi) _).2 (lt _ _ hn)]
    · simp [cut, hn]

theorem points_curve {t : Task G} {o : Party G → PartyState G} (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (ha : Agree t o) (b : Bool) :
    ∃ c : ℕ → Vals, ∀ j ∈ t.holders b, t.plan.points t j (o j) b = curve t.f c (G.point j) := by
  have nodes : ∀ s ⊆ G.members t.committee, Nodes s := fun s hs =>
    ⟨((hG.2 t.committee).1.injOn).mono (by exact_mod_cast hs), fun i _ => hG.1 i⟩
  have dealers_old : ∀ i ∈ t.dealers, i ∈ t.parties := by
    intro i hi
    unfold Task.dealers at hi
    split at hi
    · exact (Finset.mem_sort _).1 hi
    · exact (Finset.mem_sort _).1 (List.mem_of_mem_take hi)
  have seats_old : ∀ j ∈ t.holders b, j ∈ t.parties := by
    intro j hj
    unfold Task.holders at hj
    split_ifs at hj with hb
    · exact (Finset.mem_sort _).1 hj
    · exact dealers_old j hj
  have hdeg : t.degree b = t.f := by
    cases t with
    | reshare S k ρ => exact absurd hn (ht.2.2.2.2.2).ne_empty
    | _ => cases b <;> rfl
  have hw : 0 < t.width := by
    have h2 : G.threshold t.committee ≤ #t.parties := ht.2.2.1
    have h3 : 0 < #t.parties := ht.2.1.card_pos
    have hl : t.dealers.length = min (2 * t.f + 1) (#t.parties) := by
      cases t with
      | reshare S k ρ => exact absurd hn (ht.2.2.2.2.2).ne_empty
      | _ => simp [Task.dealers, List.length_take, Finset.length_sort]
    have hf : t.f = (G.threshold t.committee - 1) / 2 := rfl
    unfold Task.width; omega
  have seeded_home : ∀ i, (t.seeded b i).toFinset ⊆ G.members t.committee := by
    intro i x hx
    have hx := List.mem_of_mem_take (List.mem_toFinset.1 hx)
    rw [List.mem_rotate] at hx
    split_ifs at hx
    · exact ht.1 (dealers_old x hx)
    · exact ht.1 (seats_old x hx)
  have cc : ∀ i, ∃ c : ℕ → Vals, ∀ e, (o i).curve t i b e = curve t.f c e := fun i =>
    through_is_curve _ _ (((List.toFinset_card_le _).trans (List.length_take_le _ _)).trans_eq (by rw [hdeg]))
  choose c hc using cc
  refine ⟨fun k => outputsL t b t.dealers (fun i => c i k), fun j hj => ?_⟩
  have step : t.plan.points t j (o j) b = outputsL t b t.dealers (fun i => (o i).curve t i b (G.point j)) := by
    rw [Plan.points, if_pos hj]
    refine outputs_congr t b t.dealers hw fun i hi k => ?_
    have hio : i ∈ t.parties := dealers_old i hi
    have hjo : j ∈ t.parties := seats_old j hj
    by_cases hij : i = j
    · subst hij; simp
    have key : (o j).streams i = ((o i).streams j).swap := ha.keys j hjo i ⟨Finset.mem_erase.2 ⟨hij, hio⟩, Or.inr (.inl hi)⟩
    by_cases hu : t.Unseeded b i j
    · have hh := ha.handed b i hio j hjo
      simp only [hij, if_false, hu, if_true, hh, Plan.entry, key, Prod.snd_swap]
      constructor <;> intro hk <;> simp [cut, hk]
    · have hs : j ∈ t.seeded b i := by
        by_contra hs
        exact hu ⟨hi, hj, Ne.symm hij, hs⟩
      have node := through_node (nodes _ (seeded_home i)) (fun x => nth (((o i).streams x).1 (.point b)))
        (List.mem_toFinset.2 hs)
      simp only [hij, if_false, hu, key, Prod.snd_swap, PartyState.curve, node]
      simp
  rw [step]
  have e : (fun i => (o i).curve t i b (G.point j)) = curve t.f (fun k i => c i k) (G.point j) := by
    funext i; rw [hc]; simp [curve, Finset.sum_apply]
  rw [e]
  simp [curve, map_sum, map_smul]

end MoulinMajority.Adaptive.Find

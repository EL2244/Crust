import OracleKit.Slots
import OracleKit.Walks
/-! (W), (F) and (F*). -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y Dg ι : Type} [Fintype X] [Fintype Y] [AddCommGroup Y] [Fintype ι]
  {A : Finset X} (χ : X → AddChar Y ℂ) {Γ₀ : DB X Y} {p : ℝ} {G : DB X Y → Prop}

theorem links_defaults (s : Slots X Y Dg ι) (flat : Flat s.dig p) (p0 : 0 ≤ p) (small : p ≤ 1 / 2 ^ 11) (sub : ∀ b, s.El b ⊆ A)
    (pat : ∀ Γ Γ', Off A Γ₀ Γ → Off A Γ₀ Γ' → s.Q Γ → s.Q Γ' → s.Same Γ Γ' → G Γ → G Γ') :
    Lk (fun Γ => G Γ ∧ s.Q Γ) (block A χ) (fun Γ => (¬ G Γ ∧ s.Q Γ) ∧ Off A Γ₀ Γ) (∑ b, √(13 * #(s.El b) * p)) := by
  have := s.slots_sum (c := fun b => √(13 * #(s.El b) * p)) (fun _ => Real.sqrt_nonneg _) (fun b =>
    (s.one_slot χ flat p0 b (sub b)).le (by
      split_ifs with ne
      · exact slot_const p0 small ne.card_pos
      · simp [not_nonempty_iff_eq_empty.1 ne])) univ
  refine lk_congr (fun Γ Γ' a b => ?_) (this.mono (fun _ _ _ _ a => a.2) fun _ a => a.1.2)
  by_cases z : block A χ Γ Γ' = 0
  · simp [sch, z]
  refine (if_pos (by_contra fun n => b.1.1 (pat Γ Γ' (off_trans Subset.rfl (bat_off z) b.2) b.2 a.2 b.1.2 ?_ a.1))).symm
  have e := fun c => s.pat_eq.1 (show s.pat c Γ = s.pat c Γ' from by_contra fun k => n ⟨c, mem_univ _, k⟩)
  exact ⟨fun c => (e c).1, fun c => (e c).2⟩

theorem of_adj {P C : DB X Y → Prop} {c : ℝ} (c0 : 0 ≤ c) (h : Lk P (bat A fun x => (cellU (χ x))ᴴ) C c) :
    Lk C (block A χ) P c := by
  have := h.adj c0
  rwa [← bat_adj, conjTranspose_conjTranspose] at this
theorem sqrt_wt {B : Type} [Fintype B] {f : B → ℝ} {a : ℝ} (a0 : 0 ≤ a) {v : B → ℂ} (h : ∀ b, v b ≠ 0 → f b ≤ a) :
    √(∑ b, f b * ‖v b‖ ^ 2) ≤ √a * nm v := by
  rw [← Real.sqrt_sq (nm_nonneg v), ← Real.sqrt_mul a0, nm_sq, mul_sum]
  refine Real.sqrt_le_sqrt (sum_le_sum fun b _ => ?_)
  by_cases z : v b = 0
  · simp [z]
  · exact mul_le_mul_of_nonneg_right (h b z) (sq_nonneg _)

/-- The walk that visits the slots in turn. -/
def Slots.walk (s : Slots X Y Dg ι) : Walk X Y Dg :=
  ⟨s.dig, fun l => if h : l.length < Fintype.card ι then
    some (s.v ((Fintype.equivFin ι).symm ⟨_, h⟩), s.El ((Fintype.equivFin ι).symm ⟨_, h⟩)) else none⟩
section
omit [Fintype X] [Fintype Y] [AddCommGroup Y]
variable {s : Slots X Y Dg ι} {Γ Γ' : DB X Y}
theorem walk_nxt {l v El} (h : s.walk.nxt l = some (v, El)) :
    ∃ b, (Fintype.equivFin ι b : ℕ) = l.length ∧ v = s.v b ∧ El = s.El b := by
  simp only [Slots.walk] at h
  split_ifs at h with k
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨(Fintype.equivFin ι).symm ⟨_, k⟩, by simp, rfl, rfl⟩
theorem walk_det (q : s.Q Γ) : s.walk.Det Γ := fun l v El x x' _ h a a' b b' => by
  obtain ⟨c, -, rfl, rfl⟩ := walk_nxt h
  exact q c x x' ⟨a, b⟩ ⟨a', b'⟩
theorem walk_full (h : ∀ b, ∃ x, s.Fills Γ b x) : ∀ j ≤ Fintype.card ι, ∃ l, s.walk.Finds Γ l ∧ l.length = j
  | 0, _ => ⟨[], .nil, rfl⟩
  | j + 1, k => by
    obtain ⟨l, f, rfl⟩ := walk_full h j (by omega)
    obtain ⟨x, a, b⟩ := h ((Fintype.equivFin ι).symm ⟨_, k⟩)
    exact ⟨x :: l, .cons f (dif_pos k) a b, rfl⟩
theorem walk_both {l} (f : s.walk.Finds Γ l) (f' : s.walk.Finds Γ' l) (len : l.length = Fintype.card ι) (b : ι) :
    ∃ x, s.Fills Γ b x ∧ s.Fills Γ' b x := by
  obtain ⟨i, ρ, e, k⟩ := exists_suffix l ((Fintype.equivFin ι b).2.trans_eq len.symm)
  obtain ⟨-, v, El, n, a, m⟩ := Walk.finds_cons.1 (f.suffix k)
  obtain ⟨-, _, _, n', -, m'⟩ := Walk.finds_cons.1 (f'.suffix k)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (n.symm.trans n'))
  obtain ⟨c, ec, rfl, rfl⟩ := walk_nxt n
  obtain rfl : c = b := (Fintype.equivFin ι).injective (Fin.ext (ec.trans e))
  exact ⟨i, ⟨a, m⟩, a, m'⟩
end

theorem full_openings (s : Slots X Y Dg ι) (flat : Flat s.dig p) (p0 : 0 ≤ p) (sub : ∀ b, s.El b ⊆ A)
    (full : ∀ Γ, Off A Γ₀ Γ → s.Q Γ → G Γ → ∀ b, ∃ x, s.Fills Γ b x)
    (pat : ∀ Γ Γ', Off A Γ₀ Γ → Off A Γ₀ Γ' → s.Q Γ → s.Q Γ' → s.SameCells Γ Γ' → G Γ → G Γ')
    {σ : ℝ} (hσ : σ = 6 * p * ∑ b, (#(s.El b) : ℝ)) :
    Lk (fun Γ => G Γ ∧ s.Q Γ) (block A χ) (fun Γ => (¬ G Γ ∧ s.Q Γ) ∧ Off A Γ₀ Γ) (min (√σ + σ) √(4 * σ)) := by
  have σ0 : 0 ≤ σ := hσ ▸ by positivity
  have s0 := Real.sqrt_nonneg σ
  have s2 := Real.sq_sqrt σ0
  have e4 : √(4 * σ) = 2 * √σ := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  suffices h : Lk (fun Γ => G Γ ∧ s.Q Γ) (block A χ) (fun Γ => (¬ G Γ ∧ s.Q Γ) ∧ Off A Γ₀ Γ) (√σ + σ) by
    rcases le_total (√σ) 1 with m | m
    · rwa [min_eq_left (by rw [e4]; nlinarith)]
    · exact (block_con χ A).lk.le (le_min (by linarith) (by rw [e4]; linarith))
  let kk : ℕ → ℝ := fun j => if h : j < Fintype.card ι then 6 * p * #(s.El ((Fintype.equivFin ι).symm ⟨j, h⟩)) else 0
  have k0 : ∀ j, 0 ≤ kk j := fun j => by simp only [kk]; split_ifs <;> positivity
  have tot : ∑ j ∈ range (Fintype.card ι), kk j = σ := by
    rw [hσ, mul_sum, ← (Fintype.equivFin ι).symm.sum_comp, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => dif_pos j.2
  have le : ∀ j Γ, 6 * p * s.walk.elig A (s.walk.pre j Γ) ≤ kk j := fun j Γ => by
    cases o : s.walk.pre j Γ with
    | none => simpa [Walk.elig] using k0 j
    | some l =>
      obtain rfl := (Walk.pre_some o).2
      simp only [kk, Walk.elig, Slots.walk, Option.bind_some]
      split_ifs
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card inter_subset_left) (by positivity)
      · simp
  refine (of_adj χ (C := fun Γ => (G Γ ∧ s.Q Γ) ∧ Off A Γ₀ Γ) (by positivity) fun v hv =>
    (s.walk.lose (fun x => (good_cellU (χ x)).adj) flat p0 (L := Fintype.card ι)
    (fun Γ a => walk_det a.1.2) (fun Γ a => ?_) hv).trans ?_).mono
      (fun Γ Γ' z a b => ⟨b, off_trans Subset.rfl (bat_off z) a.2⟩) fun _ a => a
  · obtain ⟨l, f, len⟩ := walk_full (full Γ a.2 a.1.2 a.1.1) _ le_rfl
    refine ⟨walk_det a.1.2, l, f, len.le, fun Γ' _ b f' => b.1.1 (pat Γ Γ' a.2 b.2 a.1.2 b.1.2 (fun c x => ?_) a.1.1)⟩
    obtain ⟨z, h, h'⟩ := walk_both f f' len c
    exact ⟨fun k => a.1.2 c z x h k ▸ h', fun k => b.1.2 c z x h' k ▸ h⟩
  rw [add_mul, sum_comm]
  simp only [← sum_mul]
  refine add_le_add (sqrt_wt σ0 fun Γ _ => tot ▸ sum_le_sum fun j _ => le j Γ) ?_
  rw [← tot, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Real.sqrt_sq (k0 j)]
  exact sqrt_wt (sq_nonneg _) fun Γ _ => pow_le_pow_left₀ (by positivity) (le j Γ) 2
theorem walks (k : Walk X Y Dg) (flat : Flat k.dig p) (p0 : 0 ≤ p) {Link : X → Prop} {L m : ℕ} (bd : k.Bounded Link L m)
    (g : List X → Prop) (hG : ∀ Γ, G Γ ↔ ∃ l, k.Finds Γ l ∧ k.nxt l = none ∧ g l) {Q : DB X Y → Prop}
    (hQ : ∀ Γ, Q Γ ↔ ¬ Collide k.dig (fun x x' => Link x ∧ Link x') Γ) {σ : ℝ} (hσ : σ = 6 * m * #A * p) :
    Lk (fun Γ => G Γ ∧ Q Γ) (block A χ) (fun Γ => ¬ G Γ ∧ Q Γ) (√σ + √L * σ) := by
  have σ0 : 0 ≤ σ := hσ ▸ by positivity
  have det : ∀ Γ, Q Γ → k.Det Γ := fun Γ q l v El x x' _ n a a' ⟨y, e, d⟩ ⟨y', e', d'⟩ => by_contra fun ne =>
    (hQ Γ).1 q ⟨x, x', y, y', ne, ⟨bd.link l v El n x a, bd.link l v El n x' a'⟩, e, e', d.trans d'.symm⟩
  have len : ∀ Γ l, k.Finds Γ l → l.length ≤ L := fun Γ l f => by
    cases f with
    | nil => exact Nat.zero_le _
    | cons a b _ _ => exact bd.len Γ _ a (by simp [b])
  have count : ∀ Γ, G Γ ∧ Q Γ → ∑ j ∈ range L, 6 * p * k.elig A (k.pre j Γ) ≤ σ := fun Γ a => by
    obtain ⟨l, f, n, -⟩ := (hG Γ).1 a.1
    have d := det Γ a.2
    have one : ∀ x l, k.Finds Γ l → ∑ j ∈ range (l.length + 1),
        (if x ∈ ((k.pre j Γ).bind k.nxt).elim ∅ Prod.snd then 1 else 0)
          = l.tails.countP fun l' => ∃ v El, k.nxt l' = some (v, El) ∧ x ∈ El := fun x l f => by
      have hd : ∀ l, k.Finds Γ l → (x ∈ ((k.pre l.length Γ).bind k.nxt).elim ∅ Prod.snd ↔
          ∃ v El, k.nxt l = some (v, El) ∧ x ∈ El) := fun l f => by
        rw [d.pre f, Option.bind_some]; rcases k.nxt l with _ | ⟨v, El⟩ <;> simp
      induction f with
      | nil =>
        have := hd [] .nil
        simp only [List.length_nil] at this
        simp only [List.length_nil, zero_add, sum_range_one, this, List.tails, List.countP_cons, List.countP_nil,
          decide_eq_true_eq]
      | cons a b c e ih =>
        rw [sum_range_succ, List.tails_cons, List.countP_cons, ← ih]
        simp only [hd _ (.cons a b c e), decide_eq_true_eq]
        rfl
    have : ∑ j ∈ range L, k.elig A (k.pre j Γ) ≤ m * #A := by
      refine (sum_le_sum_of_ne_zero (t := range (l.length + 1)) fun j _ z => mem_range.2 (by_contra fun lt => z ?_)).trans ?_
      · cases o : k.pre j Γ with
        | none => simp [Walk.elig]
        | some l' =>
          obtain ⟨f', e⟩ := Walk.pre_some o
          obtain ⟨i, ρ, e', s⟩ := exists_suffix l' (j := l.length) (by omega)
          obtain ⟨f2, _, _, n', -⟩ := Walk.finds_cons.1 (f'.suffix s)
          rw [d.uniq f2 f e', n] at n'
          cases n'
      · simp only [Walk.elig, inter_comm _ A, ← filter_mem_eq_inter, card_filter]
        rw [sum_comm, mul_comm, ← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun x _ => (le_of_eq (by convert one x l f)).trans (bd.few Γ l x f)
    rw [← mul_sum, ← Nat.cast_sum, hσ]
    have : ((∑ j ∈ range L, k.elig A (k.pre j Γ) : ℕ) : ℝ) ≤ m * #A := by exact_mod_cast this
    nlinarith [mul_le_mul_of_nonneg_left this p0]
  refine of_adj χ (by positivity) fun v hv => (k.lose (fun x => (good_cellU (χ x)).adj) flat p0 (L := L)
    (fun Γ a => det Γ a.2) (fun Γ a => ?_) hv).trans ?_
  · obtain ⟨l, f, n, gl⟩ := (hG Γ).1 a.1
    exact ⟨det Γ a.2, l, f, len Γ l f, fun Γ' _ b f' => b.1 ((hG Γ').2 ⟨l, f', n, gl⟩)⟩
  rw [add_mul, sum_comm]
  simp only [← sum_mul]
  refine add_le_add (sqrt_wt σ0 fun Γ z => count Γ (hv Γ z)) ?_
  have := Real.sum_sqrt_mul_sqrt_le (range L) (f := fun _ => 1) (fun _ => zero_le_one)
    (g := fun j => ∑ Γ, (6 * p * k.elig A (k.pre j Γ)) ^ 2 * ‖v Γ‖ ^ 2) fun _ => by positivity
  simp only [Real.sqrt_one, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one] at this
  rw [mul_assoc]
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [sum_comm, ← Real.sqrt_sq σ0]
  simp only [← sum_mul]
  exact sqrt_wt (sq_nonneg _) fun Γ z => (sum_sq_le_sq_sum_of_nonneg fun _ _ => by positivity).trans
    (pow_le_pow_left₀ (by positivity) (count Γ (hv Γ z)) 2)

end OracleKit

import MoulinUnaided.Proof.Whole.Channels.ComPlant
import MoulinUnaided.Whole.Commit.Store
open _root_.Common Moulin.Base Moulin.Engine MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.SeedLayer
noncomputable section
namespace MoulinUnaided.Whole.KeyStore
open Classical Finset
open MoulinUnaided.Whole.LatticeCommit (entryLaw entry_apply mean_key keyP matP rowP lawM_comKey in_matP in_rowP in_pos planted_holds mean_comKeys hiding_holds binding)
open _root_.Common (each)
open scoped ENNReal
variable {G : Setup}
attribute [local irreducible] elt poly co In pos

def Short (x : O) : Prop := In 64 x ∧ ∀ i < 256, 0 ≤ co x (64 * i) ∧ co x (64 * i) < p
theorem co_lifted (v : Fin 256 → ZMod p) (k : Fin 256) : co (lifted v) (64 * k) = (v k).val :=
  Base.co_poly_nth (d := 64) (fun k => ((v k).val : ℤ)) k
theorem short_lifted (v : Fin 256 → ZMod p) : Short (lifted v) :=
  ⟨Base.In_poly_nth (d := 64) (fun k => ((v k).val : ℤ)), fun i hi => by
    have e := co_lifted v ⟨i, hi⟩
    rw [show (64 * i) = 64 * ((⟨i, hi⟩ : Fin 256) : ℕ) from rfl, e]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩⟩
theorem lifted_short {x : O} (h : Short x) : lifted (fun k => (co x (64 * k) : ℤ)) = x := by
  refine Eq.trans ?_ (Base.poly_nth_co (d := 64) h.1)
  unfold lifted
  refine congrArg (fun v => poly 64 (nth v)) (funext fun k : Fin 256 => ?_)
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (h.2 k k.2).1 (h.2 k k.2).2
theorem short_entry {x : O} (h : x ∈ entryLaw.support) : Short x := by
  rw [PMF.mem_support_iff, entry_apply] at h
  exact (ite_ne_right_iff.1 h).1
theorem entry_short {x : O} (h : Short x) : entryLaw x = ((p : ℝ≥0∞) ^ 256)⁻¹ := by
  rw [entry_apply]; exact if_pos h
theorem cells_key (c : Cells) : cellsOf (keyOf c) = c := by
  funext g i k
  unfold cellsOf keyOf
  induction g using Fin.lastCases with
  | last => rw [Fin.snoc_last, co_lifted, Int.cast_natCast, ZMod.natCast_zmod_val]
  | cast g => rw [Fin.snoc_castSucc, co_lifted, Int.cast_natCast, ZMod.natCast_zmod_val]
theorem key_short {K : ComKey} (h1 : ∀ i g, Short (K.1 i g)) (h2 : ∀ i, Short (K.2 i)) : keyOf (cellsOf K) = K := by
  refine Prod.ext (funext fun i => funext fun g => ?_) (funext fun i => ?_)
  · refine Eq.trans ?_ (lifted_short (h1 i g))
    exact congrArg lifted (funext fun k => by unfold cellsOf; rw [Fin.snoc_castSucc])
  · refine Eq.trans ?_ (lifted_short (h2 i))
    exact congrArg lifted (funext fun k => by unfold cellsOf; rw [Fin.snoc_last])
theorem each_mem {β : Type} {n : ℕ} {P : Fin n → PMF β} {v : Fin n → β} (h : v ∈ (each n P).support) (i : Fin n) :
    v i ∈ (P i).support := by
  rw [PMF.mem_support_iff, Base.each_apply, prod_ne_zero_iff] at h
  exact h i (mem_univ i)
theorem elt_entry : End.eltP 64 (End.belowP p) = entryLaw := by
  rw [entryLaw, lawM_eq, lawOf_elt_eq]; rfl
theorem short_row {n : ℕ} {v : Fin n → O} (h : v ∈ (rowP n (End.belowP p)).support) (i : Fin n) : Short (v i) :=
  short_entry (elt_entry ▸ each_mem h i)
theorem key_cells {b : Prop} {k} (h : k ∈ (distM 0 (comKey b)).support) : keyOf (cellsOf k.1) = k.1 := by
  rw [lawM_comKey, keyP, PMF.mem_support_bind_iff] at h
  obtain ⟨A, hA, h⟩ := h
  have a (i g) : Short (A i g) := short_row (each_mem hA i) g
  split_ifs at h
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨s, hs, e, he, rfl⟩ := h
    have d : 64 ∣ 16384 := by norm_num
    refine key_short a fun i => ⟨in_pos (N := p) ((In_sum d _ _ fun j _ => (a i j).1.mul d (in_rowP hs j)).add d ?_),
      fun k hk => co_pos (by norm_num) _ (by omega)⟩
    split_ifs
    exacts [in_rowP he i, In_zero d]
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact key_short a (short_row ht)

theorem flat_of_const {β : Type} [Fintype β] [Nonempty β] (μ : PMF β) {v : ℝ≥0∞} (h : ∀ b, μ b = v) :
    μ = PMF.uniformOfFintype β := by
  have one : (Fintype.card β : ℝ≥0∞) * v = 1 := by
    rw [← μ.tsum_coe, tsum_fintype]; simp only [h, sum_const, card_univ, nsmul_eq_mul]
  ext b
  rw [h, PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm, one])
theorem key_mass (c : Cells) : mean (distM 0 (comKey False)) (fun k => if k.1 = keyOf c then 1 else 0) =
    ((((p : ℝ≥0∞) ^ 256)⁻¹) ^ 6) ^ 142 * (((p : ℝ≥0∞) ^ 256)⁻¹) ^ 142 := by
  generalize hm : ((p : ℝ≥0∞) ^ 256)⁻¹ = m
  have ent (v) : entryLaw (lifted v) = m := hm ▸ entry_short (short_lifted v)
  rw [mean_key fun K => if K = keyOf c then 1 else 0]
  have e (A : Fin 142 → Fin 6 → O) (b : Fin 142 → O) : (if (A, b) = keyOf c then (1 : ℝ≥0∞) else 0) =
      (if A = (keyOf c).1 then 1 else 0) * if b = (keyOf c).2 then 1 else 0 := by
    by_cases h1 : A = (keyOf c).1 <;> by_cases h2 : b = (keyOf c).2 <;> simp [h1, h2, Prod.ext_iff]
  simp only [e, mean_mul]
  have b : mean (each 142 fun _ => entryLaw) (fun b => if b = (keyOf c).2 then 1 else 0) = m ^ 142 := by
    refine Eq.trans (by congr!) ((mean_point _ (keyOf c).2).trans ?_)
    rw [Base.each_apply]; simp only [keyOf, ent, prod_const, card_univ, Fintype.card_fin]
  have a : mean (each 142 fun _ => each 6 fun _ => entryLaw) (fun A => if A = (keyOf c).1 then 1 else 0) = (m ^ 6) ^ 142 := by
    refine Eq.trans (by congr!) ((mean_point _ (keyOf c).1).trans ?_)
    rw [Base.each_apply]; simp only [Base.each_apply, keyOf, ent, prod_const, card_univ, Fintype.card_fin]
  simp only [b, mul_comm _ (m ^ 142), mean_mul, a]
theorem cells_law : (distM 0 (comKey False)).map (fun k => cellsOf k.1) = PMF.uniformOfFintype Cells := by
  refine flat_of_const _ fun c => Eq.trans ?_ (key_mass c)
  rw [← mean_point _ c, mean_map]
  refine mean_congr _ fun k hk => ?_
  by_cases h : k.1 = keyOf c
  · rw [if_pos h, if_pos (h ▸ cells_key c)]
  · rw [if_neg h, if_neg fun e : cellsOf k.1 = c => h (by rw [← e, key_cells hk])]
theorem mem_keys {n : ℕ} {k} (h : k ∈ (distM 0 (comKeys (G := G) n)).support) (j) :
    (k.1 j, k.2 j) ∈ (distM 0 (comKey (j ∈ G.C ∧ j.val < n))).support := by
  rw [lawM_eq, comKeys, lawOf_map, PMF.mem_support_map_iff] at h
  obtain ⟨v, hv, rfl⟩ := h
  rw [lawM_eq]
  exact (mem_support_family _).1 hv j
theorem keys_cells {n : ℕ} {k} (h : k ∈ (distM 0 (comKeys (G := G) n)).support) (j) : keyOf (cellsOf (k.1 j)) = k.1 j :=
  key_cells (mem_keys h j)

variable {D : Finset (Fin 256)}
theorem mean_rows (x : M Row) (g : Rows → ℝ≥0∞) : mean (distM 0 (rows x)) g =
    mean (distM 0 (comKeys (G := numbers univ) 0)) fun a => mean (distM 0 x) fun b => g (a, b) := by
  simp only [rows, lawM_bind, lawM_pure, mean_bind, mean_pure]
theorem mem_rows {x : M Row} {r} (h : r ∈ (distM 0 (rows x)).support) :
    r.1 ∈ (distM 0 (comKeys (G := numbers univ) 0)).support ∧ r.2 ∈ (distM 0 x).support := by
  simp only [rows, lawM_bind, lawM_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨ha, hb⟩
theorem mean_store (a b) (g : Store D G → ℝ≥0∞) : mean (distM 0 (store D a b)) g = mean (distM 0 a) fun x =>
    mean (each G.R fun i => distM 0 (rows (b i))) fun y => mean (distM 0 (rows (comKeys 256))) fun z => g ⟨x, y, z⟩ := by
  have e : distM 0 (each G.R fun i => rows (b i)) = each G.R fun i => distM 0 (rows (b i)) := by simp only [lawM_eq, Base.lawOf_each_eq]
  simp only [store, lawM_bind, lawM_pure, mean_bind, mean_pure, e]
theorem mem_store {a b k} (h : k ∈ (distM 0 (store (G := G) D a b)).support) : k.fixed ∈ (distM 0 a).support ∧
    (∀ i, k.blocks i ∈ (distM 0 (rows (b i))).support) ∧ k.spare ∈ (distM 0 (rows (comKeys 256))).support := by
  have e : distM 0 (each G.R fun i => rows (b i)) = each G.R fun i => distM 0 (rows (b i)) := by simp only [lawM_eq, Base.lawOf_each_eq]
  simp only [store, lawM_bind, lawM_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, e] at h
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
  exact ⟨hx, each_mem hy, hz⟩
theorem rows_bound {r : Rows} (h : r ∈ (distM 0 (rows (comKeys 256))).support) (c : Bool) : Bound (r.ring (G := G) c) := by
  intro j hj u x l o
  simp only [Rows.ring, if_pos hj] at o ⊢
  exact (planted_holds (numbers univ)).1 _ (mem_rows h).2 _ (mem_univ _) u x l o
theorem fixed_bound {b k} (h : k ∈ (distM 0 (store (G := G) D (comKeys 256) b)).support) (c : Bool) : Bound (k.ring (.inl c)) := by
  obtain ⟨h1, -, h3⟩ := mem_store h
  intro j hj u x l o
  by_cases on : Covered (G := G) D c (G.home j)
  · simp only [Store.ring, if_pos on] at o ⊢
    exact (planted_holds (numbers D)).1 _ h1 _ (on.1 j (mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl⟩, hj⟩)) u x l o
  · simp only [Store.ring, if_neg on] at o ⊢
    exact rows_bound h3 c j hj u x l o
theorem upTo_bound {D n k} (h : k ∈ (distM 0 (upTo (G := G) D n (comKeys 0))).support) :
    (∀ b, Bound (k.ring (.inl b))) ∧ ∀ i : Fin G.R, i.val < n → Bound (k.ring (.inr i)) := by
  refine ⟨fixed_bound h, fun i hi => ?_⟩
  have := (mem_store h).2.1 i
  rw [if_pos hi] at this
  exact rows_bound this false
theorem ring_cells {m : ℕ} {b : Fin G.R → M Row} (hb : ∀ i, ∃ n, b i = comKeys n) {k}
    (h : k ∈ (distM 0 (store (G := G) D (comKeys m) b)).support) (i j) : keyOf (cellsOf ((k.ring i).1 j)) = (k.ring i).1 j := by
  obtain ⟨h1, h2, h3⟩ := mem_store h
  have two {n : ℕ} {r : Rows} (hr : r ∈ (distM 0 (rows (comKeys n))).support) (c) :
      keyOf (cellsOf ((r.ring (G := G) c).1 j)) = (r.ring c).1 j := by
    simp only [Rows.ring]
    split_ifs
    exacts [keys_cells (mem_rows hr).2 _, keys_cells (mem_rows hr).1 _]
  rcases i with c | i
  · simp only [Store.ring]
    split_ifs
    exacts [keys_cells h1 _, two h3 c]
  · obtain ⟨n, e⟩ := hb i
    exact two (e ▸ h2 i) false

theorem place_inj (hG : G.Ok) (c : Bool) (ρ : ℕ) : Set.InjOn (place (G := G) c) (G.on ρ) := fun i hi j hj e => by
  refine (hG.2 ρ).1.injOn hi hj ?_
  have h1 := hG.1 i; have h2 := hG.1 j
  have := congrArg Fin.val e
  simp only [place, Fin.val_ofNat] at this
  split_ifs at this <;> omega
theorem places_le (hG : G.Ok) (c : Bool) (ρ : ℕ) (f : Fin 256 → ℝ≥0∞) (S : Finset (Fin 256))
    (h : ∀ j ∈ G.on ρ \ G.C, place c j ∈ S) : ∑ j ∈ G.on ρ \ G.C, f (place c j) ≤ ∑ x ∈ S, f x := by
  rw [← sum_image fun i hi j hj e => place_inj hG c ρ (mem_coe.2 (mem_sdiff.1 hi).1) (mem_coe.2 (mem_sdiff.1 hj).1) e]
  exact sum_le_sum_of_subset (image_subset_iff.2 h)
theorem rows_gap (hG : G.Ok) (r : Rows) (c ρ) :
    ∑ j ∈ G.on ρ \ G.C, ENNReal.ofReal (gap ((r.ring (G := G) c).1 j)) ≤ ∑ x, .ofReal (gap (r.1.1 x)) := by
  refine (sum_congr rfl fun j hj => ?_).trans_le (places_le hG c ρ (fun x => .ofReal (gap (r.1.1 x))) univ fun _ _ => mem_univ _)
  simp only [Rows.ring, if_neg (mem_sdiff.1 hj).2]
theorem ring_gap (hG : G.Ok) (k : Store D G) (i ρ) : ∑ j ∈ G.on ρ \ G.C, ENNReal.ofReal (gap ((k.ring (.inr i)).1 j)) ≤ k.gap :=
  (rows_gap hG (k.blocks i) false ρ).trans
    ((single_le_sum (f := fun n => ∑ x, ENNReal.ofReal (gap ((k.blocks n).1.1 x))) (fun _ _ => zero_le) (mem_univ i)).trans le_add_self)
theorem seat_le (hG : G.Ok) (k : Store D G) (i) {j : Party G} (hj : j ∉ G.C) : ENNReal.ofReal (gap ((k.ring (.inr i)).1 j)) ≤ k.gap :=
  (single_le_sum (f := fun j => ENNReal.ofReal (gap ((k.ring (.inr i)).1 j))) (fun _ _ => zero_le)
    (mem_sdiff.2 ⟨show j ∈ G.on (G.home j) from mem_filter.2 ⟨mem_univ _, rfl⟩, hj⟩)).trans (ring_gap hG k i (G.home j))
theorem lead_le (k : Store D G) (ρ) {h : Party G} (hh : h ∈ (honest (G.on ρ)).head?) :
    ENNReal.ofReal (gap ((k.ring (.inl false)).1 h)) ≤ k.gap := by
  have hm := mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? hh))
  have e : G.home h = ρ := (mem_filter.1 hm.1).2
  by_cases on : Covered (G := G) D false ρ
  · simp only [Store.ring, e, if_pos on]
    exact (single_le_sum (f := fun x => ENNReal.ofReal (gap (k.fixed.1 x))) (fun _ _ => zero_le)
      (mem_sdiff.2 ⟨mem_univ _, on.2 rfl h hh⟩)).trans (le_self_add.trans le_self_add)
  · simp only [Store.ring, e, if_neg on, Rows.ring, if_neg hm.2]
    exact (single_le_sum (f := fun x => ENNReal.ofReal (gap (k.spare.1.1 x))) (fun _ _ => zero_le) (mem_univ _)).trans
      (le_add_self.trans le_self_add)
theorem flat_gap (x : M Row) : mean (distM 0 (rows x)) (fun r => ∑ y, ENNReal.ofReal (gap (r.1.1 y))) ≤ 256 / 2 ^ 257 := by
  rw [mean_rows]
  simp only [mean_const, mean_sum]
  refine (sum_le_card_nsmul _ _ (1 / 2 ^ 257) fun j _ => ?_).trans_eq (by simp [div_eq_mul_inv])
  rw [mean_comKeys (G := numbers univ) 0 0 j (fun _ _ => .rfl) fun K => .ofReal (gap (K j)),
    eq_false fun h : j ∈ (numbers univ).C ∧ j.val < 0 => Nat.not_lt_zero _ h.2, ← lawM_comKey]
  simp only [Function.update_self, mean_const]
  exact hiding_holds
theorem fixed_gaps (b) : mean (distM 0 (store (G := G) D (comKeys 256) b)) (fun k => gaps k.fixed.1) ≤ 256 / 2 ^ 257 := by
  rw [mean_store]
  simp only [mean_const]
  exact_mod_cast (planted_holds (numbers D)).2
theorem store_gap (b) : mean (distM 0 (store (G := G) D (comKeys 256) b)) (·.gap) ≤ (G.R + 2) * 256 / 2 ^ 257 := by
  simp only [Store.gap, mean_add]
  have h2 : mean (distM 0 (store (G := G) D (comKeys 256) b)) (fun k => ∑ x, ENNReal.ofReal (gap (k.spare.1.1 x))) ≤ 256 / 2 ^ 257 := by
    rw [mean_store]; simp only [mean_const]; exact flat_gap _
  have h3 : mean (distM 0 (store (G := G) D (comKeys 256) b)) (fun k => ∑ n, ∑ x, ENNReal.ofReal (gap ((k.blocks n).1.1 x))) ≤
      G.R * (256 / 2 ^ 257) := by
    rw [mean_sum]
    refine (sum_le_card_nsmul _ _ (256 / 2 ^ 257) fun i _ => ?_).trans_eq (by simp)
    rw [mean_store]
    simp only [mean_const]
    rw [Base.mean_each_update _ i]
    simp only [Function.update_self, mean_const]
    exact flat_gap _
  refine (add_le_add (add_le_add (fixed_gaps b) h2) h3).trans_eq ?_
  rw [mul_div_assoc]; ring
theorem upTo_gap (D n) : mean (distM 0 (upTo (G := G) D n (comKeys 0))) (·.gap) ≤ (G.R + 2) * 256 / 2 ^ 257 := store_gap _
theorem stored : Stored := fun _ _ hG =>
  ⟨fun _ h i => i.rec (fixed_bound h) fun i => rows_bound ((mem_store h).2.1 i) false, ring_gap hG,
    fun k ρ _ hh => lead_le k ρ hh, store_gap _⟩
end MoulinUnaided.Whole.KeyStore

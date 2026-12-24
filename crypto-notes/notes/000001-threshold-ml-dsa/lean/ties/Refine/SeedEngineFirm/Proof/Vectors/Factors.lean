import Refine.SeedEngineFirm.Proof.Vectors.Narrow
import Refine.SeedEngine.Proof.Rings.Weights
/-! # Weights of holders and slots -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open Refine.SeedEngine.Batch.Words.Rings Refine.SeedEngine.Proof.Residue
variable {m : ℕ} {t : keys.Terms} {e : small.Small}

theorem ring_zeros_high (he : IsSmall e m) (x : U8) (l : Slice U8) (hx : x.val < 2 ^ m) (hl : ∀ a ∈ l.val, a.val < 2 ^ m) :
    bundle.ring_zeros e x l ⦃ r => ∀ c, m ≤ c → (nats r.val)[c]! = 0 ⦄ := by
  unfold bundle.ring_zeros bundle.ring_zeros_loop
  refine index_loop _ (fun _ (o : Eight) => ∀ c, m ≤ c → (nats o.val)[c]! = 0) _ _ _ _ (by simp) (inG_holds.2.2.2 e m he).1.1 ?_ ?_
  · intro i it it' o hi nx ho
    have hi : i.val < l.val.length := by simpa using hi
    simp only [bundle.ring_zeros_loop.body, nx, bind_tc_ok]
    refine spec_bind (g_lift he x hx) fun a ha => ?_
    step as ⟨u, hu⟩
    refine spec_bind (g_lift he u (hu ▸ hl _ (List.getElem_mem hi))) fun b hb => spec_bind (g_sub he ha hb) fun c hc => ?_
    exact spec_bind ((inG_holds.2.2.2 e m he).2.2.1 o c).1 fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'.1⟩
  · intro it it' o nx ho
    simp only [bundle.ring_zeros_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩

/-- The product of the differences from the element with the digits x, in the Galois ring. -/
def zerosG (t : keys.Terms) (a k but U x n : ℕ) : GR (degreeOf t) n :=
  (∏ u ∈ others a k but, (inG _ n x - inG _ n (slotNum t u))) * ∏ l ∈ SeedEngine.members U, (inG _ n x - inG _ n (l + 1))
theorem wide_zeros_spec (h : Valid t) (x : U8) (a b but : Usize) (U : U32) (hx : x.val < 2 ^ degreeOf t) (hs : a.val + b.val ≤ t.slots.val)
    (hU : U.val < 2 ^ t.n.val) :
    bundle.firm.wide_zeros t x (a, b) but U ⦃ r => IsG (degreeOf t) r (zerosG t a.val (a.val + b.val) but.val U.val x.val) ⦄ := by
  obtain ⟨n31, -, s16, -⟩ := valid_bounds h
  have big := @usize_big
  have fit := points_fit h
  unfold bundle.firm.wide_zeros
  step as ⟨list, hl⟩
  step as ⟨z, hz⟩
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U8 => o.val.length ≤ z.val ∧ (∀ y ∈ o.val, y.val < 2 ^ degreeOf t) ∧ ∀ n,
    ((nats o.val).map fun y => inG _ n x.val - inG _ n y).prod = ∏ u ∈ others a.val z.val but.val, (inG (degreeOf t) n x.val - inG _ n (slotNum t u)))
    ?_ fun o0 ⟨l0, b0, h0⟩ => ?_
  · unfold bundle.firm.wide_zeros_loop0
    refine index_loop _ (fun k (o : alloc.vec.Vec U8) => a.val ≤ k ∧ o.val.length ≤ k ∧ (∀ y ∈ o.val, y.val < 2 ^ degreeOf t) ∧ ∀ n,
      ((nats o.val).map fun y => inG _ n x.val - inG _ n y).prod = ∏ u ∈ others a.val k but.val, (inG (degreeOf t) n x.val - inG _ n (slotNum t u)))
      _ _ _ _ (by omega) ⟨le_rfl, by simp, by simp, by simp [others, nats]⟩ ?_ ?_
    · rintro u it it' o hu nx ⟨lo, g1, g2, g3⟩
      have e : others a.val (u.val + 1) but.val = if u.val = but.val then others a.val u.val but.val else insert u.val (others a.val u.val but.val) := by
        ext v
        split <;> simp [others] <;> omega
      simp only [bundle.firm.wide_zeros_loop0.body, nx, bind_tc_ok, e]
      show (if _ then _ else _) ⦃ _ ⦄
      by_cases ne : u = but
      · simpa [ne] using ⟨by rw [← ne]; omega, by rw [← ne]; omega, g2, ne ▸ g3⟩
      have ne' : ¬ u.val = but.val := fun c => ne (UScalar.eq_of_val_eq c)
      simp only [bne_iff_ne, ne_eq, ne, ne', not_false_eq_true, if_true, if_false]
      refine spec_bind (slot_val t u h (by omega)) fun v hv => ?_
      step as ⟨o', eo⟩
      refine ⟨_, rfl, by omega, by simp [eo]; omega, fun y hy => ?_, fun n => ?_⟩
      · rcases List.mem_append.1 (eo ▸ hy) with c | c
        · exact g2 y c
        · rw [List.mem_singleton.1 c, hv]; exact slotNum_lt h (by omega)
      · rw [eo, nats_append, List.map_append, List.prod_append, g3, Finset.prod_insert (by simp [others]), mul_comm]
        simp [nats, hv]
    · rintro it it' o nx ⟨-, g⟩
      simp only [bundle.firm.wide_zeros_loop0.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  have ll : list.val.length = (listed U.val).length := by rw [← hl, nats_length]
  have l32 := listed_le U.val
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U8 => nats o.val = nats o0.val ++ (listed U.val).map (· + 1)) ?_ fun o ho => ?_
  · unfold bundle.firm.wide_zeros_loop1
    refine index_loop _ (fun k (o : alloc.vec.Vec U8) => nats o.val = nats o0.val ++ ((listed U.val).take k).map (· + 1))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' o hi nx g
      have hi : i.val < (listed U.val).length := by simpa [ll] using hi
      have lt := listed_lt hU hi
      have lo : o.val.length ≤ z.val + 32 := by
        have := congrArg List.length g
        simp only [nats_length, List.length_append, List.length_map, List.length_take] at this
        omega
      simp only [bundle.firm.wide_zeros_loop1.body, nx, bind_tc_ok]
      refine spec_bind (cell_spec list i (ll ▸ hi)) fun l el => ?_
      have el : l.val = (listed U.val)[i.val] := by rw [el, ← nats_get, hl, getElem!_pos (listed U.val) _ hi]
      refine point_spec' l (by omega) fun y hy => ?_
      step as ⟨o', eo⟩
      refine ⟨_, rfl, ?_⟩
      rw [eo, nats_append, g, List.take_succ_eq_append_getElem hi, List.map_append, List.append_assoc, ← el]
      simp [nats, hy]
    · intro it it' o nx g
      simp only [bundle.firm.wide_zeros_loop1.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [vec_len_val, ll, List.take_length] at g⟩
  refine spec_bind (small_spec t h) fun e he => ?_
  have low : ∀ y ∈ o.deref.val, y.val < 2 ^ degreeOf t := fun y hy => by
    have : y.val ∈ nats o.val := List.mem_map_of_mem (by simpa using hy)
    rcases List.mem_append.1 (ho ▸ this) with c | c
    · obtain ⟨v, hv, e⟩ := List.mem_map.1 c
      exact e ▸ b0 v hv
    · obtain ⟨v, hv, e⟩ := List.mem_map.1 c
      have := Finset.mem_range.1 (members_subset hU (listed_toFinset U.val ▸ List.mem_toFinset.2 hv))
      omega
  obtain ⟨r, er, r1⟩ := spec_imp_exists (ring_zeros_high he x _ hx low)
  have r2 := ring_zeros_spec he x _ hx low
  rw [er, spec_ok] at r2 ⊢
  refine ⟨r1, fun n hn => ?_⟩
  rw [r2 n hn]
  beta_reduce
  rw [deref_val, ho, List.map_append, List.prod_append, h0, zerosG, hz, List.map_map, ← listed_toFinset,
    List.prod_toFinset _ (listed_nodup _)]
  rfl

theorem slot_digits (t : keys.Terms) (n s : ℕ) : digits (zetaL (degreeOf t) n) (slotNum t s) = slotZ t n s := by
  unfold slotNum slotZ; split <;> simp
theorem embed_zeros (h : Valid t) {n : ℕ} (h1 : 1 ≤ n) (a b but U x : ℕ) {w : Weights} (hw : w.l n = digits (zetaL (degreeOf t) n) x) :
    embedL (degree_of h).1 h1 (zerosG t a (a + b) but U x n) = (zerosAt t (a, b) (some but) U w).l n := by
  rw [zerosG, map_mul, map_prod, map_prod]
  simp only [map_sub, embedL_digits, slot_digits, ← hw]
  rfl
theorem elZ_embed (hm : Degree m) {n : ℕ} (h1 : 1 ≤ n) (a : Eight) : elZ m n a = embedL hm h1 (elG m n a) := (embedL_along hm h1 _).symm

theorem wide_indicator_spec (h : Valid t) (j a b s : Usize) (hj : j.val < t.n.val) (hs : a.val + b.val ≤ t.slots.val) (hl : s.val < t.slots.val) :
    bundle.firm.wide_indicator t j (a, b) s ⦃ r => IsWideFactor (degreeOf t) r (indicatorAt t (a.val, b.val) j.val s.val) ⦄ := by
  obtain ⟨n31, -⟩ := valid_bounds h
  have fit := points_fit h
  have hm := (degree_of h).1
  unfold bundle.firm.wide_indicator
  refine spec_bind (small_spec t h) fun e he => spec_bind (slot_val t s h hl) fun v hv => ?_
  refine spec_bind (wide_zeros_spec h v a b s 0#u32 (hv ▸ slotNum_lt h hl) hs (by simp)) fun under hu => ?_
  refine point_spec' j (by omega) fun x hx => spec_bind (wide_zeros_spec h x a b s 0#u32 (by omega) hs (by simp)) fun top ho => ?_
  refine spec_bind (g_inverse he (.of hu fun _ _ => rfl)) fun i hi => ?_
  refine spec_mono ((inG_holds.2.2.2 e _ he).2.2.1 top i).1 fun r hr => ⟨hr.1, fun n h1 h2 => ?_⟩
  have unit : IsUnit (zerosG t a.val (a.val + b.val) s.val 0 v.val n) := by
    rw [zerosG, members_zero, Finset.prod_empty, mul_one, hv]
    refine IsUnit.prod_iff.2 fun u hu => ?_
    simp only [others, Finset.mem_filter, Finset.mem_Ico, ne_eq, Option.some.injEq] at hu
    refine unit_inG hm (slotNum_lt h hl) (slotNum_lt h (by omega)) ?_
    unfold slotNum
    split_ifs <;> omega
  rw [elZ_embed hm h1, hr.2 n h2]
  beta_reduce
  rw [ho.2 n h2, hi n h2, map_mul, embed_zeros h h1 (w := holderAt (degreeOf t) j.val) _ _ _ _ _ (by rw [hx]; rfl)]
  refine congrArg (_ * ·) (inverse_eq ?_).symm
  rw [← embed_zeros h h1 (w := slotAt t s.val) _ _ _ _ v.val (by rw [hv, slot_digits]; rfl), ← map_mul]
  exact (congrArg _ (Ring.mul_inverse_cancel _ unit)).trans (map_one _)

theorem _root_.Refine.SeedEngineFirm.factors : Factors := by
  intro t j a b U h hj hs hU
  have fit := points_fit h
  refine ⟨fun c but => zeros_spec h c j a b but U hj hs hU, fun x but hx => ?_, fun s hl =>
    ⟨fun c => indicator_spec h c j a b s hj hs hl, wide_indicator_spec h j a b s hj hs hl, fun c hc => weight_spec h c U j s hj hU hl hc⟩⟩
  refine spec_mono (wide_zeros_spec h x a b but U (by omega) hs hU) fun r hr => ⟨hr.1, fun n h1 h2 => ?_⟩
  rw [elZ_embed (degree_of h).1 h1, hr.2 n h2, embed_zeros h h1 (w := holderAt (degreeOf t) j.val) _ _ _ _ _ (by rw [hx]; rfl)]

end Refine.SeedEngineFirm.Proof.Vectors

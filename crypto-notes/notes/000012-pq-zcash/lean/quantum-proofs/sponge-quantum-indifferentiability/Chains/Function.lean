import Chains.Model
import Indifferentiability.Tensor
/-! Runs with a uniform function, as runs on databases. -/
open Finset Matrix Classical SpongeIndiff
open QueryEngine (pm UniM)
noncomputable section
namespace ChainIndiff

variable {X Y A : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype A]
def size (D : X → Option Y) : ℕ := (univ.filter fun x => D x ≠ none).card
def rest (q : Option X) (D : X → Option Y) : X → Option Y := (q.map fun x => Function.update D x none).getD D
/-- The compression that leaves out the answers y without ok (D with x erased) y. -/
def parX (ok : (X → Option Y) → Y → Prop) (q : Option X) (D : X → Option Y) : Option (X → Option Y) :=
  q.bind fun x => (D x).bind fun y => if ok (Function.update D x none) y then some (Function.update D x none) else none
structure Call (A X Y : Type) where
  ad : A → Option X
  act : A → Y → A
  inj : ∀ a a' y, ad a = ad a' → act a y = act a' y → a = a'
  fix : ∀ a y, ad (act a y) = ad a
def Call.fn (Q : Call A X Y) (h : X → Y) (a : A) : A := ((Q.ad a).map fun x => Q.act a (h x)).getD a
structure Call.Reads (Q : Call A X Y) (lk : A → (X → Option Y) → Option A) : Prop where
  off : ∀ a D, Q.ad a = none → lk a D = some a
  has : ∀ a D x y, Q.ad a = some x → D x = some y → lk a D = some (Q.act a y)
  inj : ∀ a a₁ a' D, lk a D = some a' → lk a₁ D = some a' → a = a₁
  fix : ∀ a a' D, lk a D = some a' → Q.ad a' = Q.ad a
def Call.sw (Q : Call A X Y) (ok : (X → Option Y) → Y → Prop) : Matrix (A × (X → Option Y)) (A × (X → Option Y)) ℂ :=
  bk fun a => swp (parX ok (Q.ad a))
/-- The family f beside a uniform h, with every register compressed. -/
def packed (f : (X → Y) → A → ℂ) (z : A × (X → Option Y)) : ℂ :=
  ∑ h, (∏ x, swp (fun g : Option Y => g.map fun _ => none) (z.2 x) (some (h x))) * ((((√(Fintype.card (X → Y)))⁻¹ : ℝ) : ℂ) * f h z.1)
def Rel (ε : ℝ) (f : (X → Y) → A → ℂ) (ψ : A × (X → Option Y) → ℂ) : Prop := nm (packed f - ψ) ≤ ε
variable {ok : (X → Option Y) → Y → Prop} {q : Option X} {x : X} {D E : X → Option Y} {t : ℕ} {ε : ℝ} {f : (X → Y) → A → ℂ}
  {ψ ψ' : A × (X → Option Y) → ℂ}
theorem parX_iff : parX ok (some x) D = some E ↔ ∃ y, D x = some y ∧ E = Function.update D x none ∧ ok E y := by
  simp only [parX, Option.bind_some, Option.bind_eq_some_iff]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ ⟨rfl, h⟩, fun e => congrArg some e.1.symm⟩
  · exact ⟨nofun, fun e => absurd (e.1 ▸ e.2) h⟩
theorem parX_wf (ok : (X → Option Y) → Y → Prop) (q : Option X) : WF (parX ok q) := fun D E h => by
  obtain _ | x := q
  · rfl
  obtain ⟨y, -, rfl, -⟩ := parX_iff.1 h
  simp [parX]
theorem parX_rest (h : parX ok q D = some E) : rest q D = E ∧ rest q E = E := by
  obtain _ | x := q
  · cases h
  obtain ⟨y, -, rfl, -⟩ := parX_iff.1 h
  simp [rest]
theorem rest_size (q : Option X) (D : X → Option Y) : size (rest q D) ≤ size D ∧ size D ≤ size (rest q D) + 1 := by
  obtain _ | x := q
  · exact ⟨le_rfl, Nat.le_succ _⟩
  refine ⟨card_le_card fun u k => mem_filter.2 ⟨mem_univ _, fun e => (mem_filter.1 k).2 ?_⟩,
    (card_le_card (t := insert x _) fun u k => mem_insert.2 (or_iff_not_imp_left.2 fun h => mem_filter.2 ⟨mem_univ _, ?_⟩)).trans (card_insert_le _ _)⟩
  · by_cases h : u = x <;> simp [rest, h, e]
  · simpa [rest, h] using (mem_filter.1 k).2
theorem upd_back (n : D x = none) (y : Y) : Function.update (Function.update D x (some y)) x none = D := by
  rw [Function.update_idem, ← n, Function.update_eq_self]
theorem parX_kids (n : D x = none) : (kids (parX ok (some x)) D).card = (univ.filter (ok D)).card := by
  refine (card_nbij (fun y => Function.update D x (some y)) (fun y h => ?_) (fun y _ y' _ e => ?_) fun E h => ?_).symm
  · exact mem_coe.2 (mem_kids.2 (parX_iff.2 ⟨y, by simp, (upd_back n y).symm, by simpa using h⟩))
  · simpa using congrFun e x
  · obtain ⟨y, a, rfl, b⟩ := parX_iff.1 (mem_kids.1 (mem_coe.1 h))
    exact ⟨y, by simpa using b, by simp [← a]⟩
theorem Call.fn_ad (Q : Call A X Y) (h : X → Y) (a : A) : Q.ad (Q.fn h a) = Q.ad a := by
  unfold Call.fn; cases e : Q.ad a <;> simp [e, Q.fix]
theorem Call.fn_inj (Q : Call A X Y) (h : X → Y) : Function.Injective (Q.fn h) := fun a a' e => by
  have d : Q.ad a = Q.ad a' := by rw [← Q.fn_ad h, e, Q.fn_ad]
  unfold Call.fn at e
  rw [← d] at e
  cases k : Q.ad a <;> rw [k] at e
  exacts [e, Q.inj _ _ _ d e]
theorem one_wf : WF fun g : Option Y => g.map fun _ => none := fun b e h => by cases b <;> cases h; rfl
/-- Every register compressed, but for the one at q. -/
def pack (q : Option X) : Matrix (X → Option Y) (X → Y) ℂ := of fun D h => ∏ x,
  if q = some x then (if D x = some (h x) then 1 else 0) else swp (fun g : Option Y => g.map fun _ => none) (D x) (some (h x))
def raw (f : (X → Y) → A → ℂ) (z : A × (X → Y)) : ℂ := (((√(Fintype.card (X → Y)))⁻¹ : ℝ) : ℂ) * f z.2 z.1
theorem packed_eq (f : (X → Y) → A → ℂ) : packed f = bk (fun _ => pack none) *ᵥ raw f := by
  funext ⟨a, D⟩; rw [bk_mv]; simp [packed, pack, raw, mulVec, dotProduct]
theorem swp_pack (q : Option X) : swp (parX (fun _ _ => True) q) * pack q = (pack none : Matrix (X → Option Y) _ ℂ) := by
  obtain _ | x := q
  · exact Matrix.ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec]; exact swp_none _
  ext D h
  rw [show parX (fun _ _ => True) (some x) = fun D : X → Option Y => ((D x).map fun _ => none).map (Function.update D x) from
    funext fun D => by simp only [parX, Option.bind_some, if_true]; cases D x <;> rfl]
  simp only [Matrix.mul_apply, swp_site x (fun (_ : X → Option Y) (g : Option Y) => g.map fun _ => none) fun _ _ => rfl, ite_mul, zero_mul]
  rw [site_sum x D _ fun _ => Iff.rfl]
  simp only [pack, of_apply, prod_at x, Function.update_self, if_true, ite_mul, zero_mul, one_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    reduceCtorEq, if_false]
  congr 1
  exact prod_congr rfl fun u hu => by
    rw [if_neg fun e => (mem_erase.1 hu).1 (Option.some.inj e).symm, Function.update_of_ne (mem_erase.1 hu).1]
theorem pack_gram : Gram (fun _ => True) (pack none : Matrix (X → Option Y) _ ℂ) := fun h h' _ _ => by
  simp only [pack, of_apply, reduceCtorEq, if_false, star_prod, ← prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun x (g : Option Y) => star (swp (fun g : Option Y => g.map fun _ => none) g (some (h x))) *
    swp (fun g : Option Y => g.map fun _ => none) g (some (h' x))]
  simp only [swp_gram one_wf _ _ trivial trivial, Option.some.injEq, prod_boole, mem_univ, true_imp_iff, funext_iff]
theorem rel_init (i : A → ℂ) : Rel 0 (fun _ : X → Y => i) fun z => if z.2 = fun _ => none then i z.1 else 0 := by
  refine (congrArg nm (sub_eq_zero.2 (funext fun ⟨a, D⟩ => ?_))).trans_le nm_zero.le
  have n : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have k : kids (fun g : Option Y => g.map fun _ => none) none = univ.image some := by ext b; cases b <;> simp [mem_kids]
  have c : (kids (fun g : Option Y => g.map fun _ => none) none).card = Fintype.card Y := by
    rw [k, card_image_of_injective _ (Option.some_injective _), card_univ]
  have e : ∀ g : Option Y, ∑ y, swp (fun g : Option Y => g.map fun _ => none) g (some y) = if g = none then ((√(Fintype.card Y) : ℝ) : ℂ) else 0 := fun g => by
    have ne : (kids (fun g : Option Y => g.map fun _ => none) none).Nonempty := card_pos.1 (c ▸ Fintype.card_pos)
    have := congrFun (swp_swp one_wf fun b : Option Y => if b = none then 1 else 0) g
    rw [show swp (fun g : Option Y => g.map fun _ => none) *ᵥ (fun b => if b = none then 1 else 0) = fun b => swp (fun g : Option Y => g.map fun _ => none) b none
      by funext b; simp [mulVec, dotProduct]] at this
    simp only [swp_root one_wf ne, c, mulVec, dotProduct, Fintype.sum_option, Option.map_none, reduceCtorEq, if_false, mul_zero, zero_add,
      Option.map_some, if_true, ← sum_mul] at this
    have s : ((√(Fintype.card Y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 n).ne'
    rw [Complex.ofReal_inv, mul_inv_eq_iff_eq_mul₀ s] at this
    rw [this]; split_ifs <;> simp
  simp only [packed, ← sum_mul]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun x y => swp (fun g : Option Y => g.map fun _ => none) (D x) (some y)]
  simp only [e]
  split_ifs with d
  · have s : ∀ m : ℕ, √((Fintype.card Y ^ m : ℕ) : ℝ) = √(Fintype.card Y) ^ m := fun m => by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt n.le, Nat.cast_pow]
    simp only [d, if_true, prod_const, card_univ, Fintype.card_fun, s, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [mul_inv_cancel₀ (by positivity)]; simp
  · obtain ⟨x, h⟩ := Function.ne_iff.1 d
    rw [prod_eq_zero (mem_univ x) (if_neg h), zero_mul]
theorem Rel.mono (r : Rel ε f ψ) {ε' : ℝ} (c : ε ≤ ε') : Rel ε' f ψ := le_trans r c
theorem Rel.near (r : Rel ε f ψ) {ε' : ℝ} (h : nm (ψ - ψ') ≤ ε') : Rel (ε + ε') f ψ' := (nm_tri _ _ _).trans (add_le_add r h)
theorem rel_act (v : Matrix A A ℂ) : Rel (nm (lft v *ᵥ (packed f - ψ))) (fun h => v *ᵥ f h) (lft v *ᵥ ψ) := by
  have : raw (fun h => v *ᵥ f h) = lft v *ᵥ raw f := funext fun ⟨a, h⟩ => by
    rw [lft_mv]; simp [raw, mulVec, dotProduct, mul_sum, mul_left_comm]
  rw [Rel, packed_eq, this, mulVec_mulVec, bk_lft, ← mulVec_mulVec, ← packed_eq, ← mulVec_sub]
theorem Call.sw_con (Q : Call A X Y) (ok) : Con (fun _ => True) (Q.sw ok) := bk_con fun _ => swp_con (parX_wf _ _)
theorem Call.sw_sw (Q : Call A X Y) (ok) (u : A × (X → Option Y) → ℂ) : Q.sw ok *ᵥ (Q.sw ok *ᵥ u) = u := by
  funext ⟨a, i⟩; simp only [Call.sw, bk_mv]; exact congrFun (swp_swp (parX_wf _ _) _) i
/-- The compressed oracle is exact. -/
theorem Call.exact (Q : Call A X Y) {lk : A → (X → Option Y) → Option A} (l : Q.Reads lk) (f : (X → Y) → A → ℂ) :
    Q.sw (fun _ _ => True) *ᵥ (look lk *ᵥ (Q.sw (fun _ _ => True) *ᵥ packed f)) = packed fun h => pm (Q.fn h) *ᵥ f h := by
  have k : ∀ f, packed f = Q.sw (fun _ _ => True) *ᵥ (bk (fun a => pack (Q.ad a)) *ᵥ raw f) := fun f => by
    rw [packed_eq, mulVec_mulVec, Call.sw, bk_mul]; simp only [swp_pack]
  rw [k, k, Q.sw_sw, look_bk (T := fun _ => True) (lk := fun a h => some (Q.fn h a)) (fun _ _ => trivial) (fun a h D _ z => ?_)
    fun a h a' _ e => by rw [← Option.some.inj e, Q.fn_ad]]
  · congr 2; funext ⟨a, h⟩
    rw [look_mv]; simp [raw, pm, mulVec, dotProduct, mul_sum, eq_comm (a := a)]
  · rcases e : Q.ad a with _ | x
    · rw [l.off a D e, Call.fn, e]; rfl
    · have := prod_ne_zero_iff.1 z x (mem_univ x)
      rw [if_pos e] at this
      rw [l.has a D x (h x) e (by_contra fun n => this (if_neg n)), Call.fn, e]; rfl
theorem cl_size (ok : (X → Option Y) → Y → Prop) (q : Option X) : Cl (parX ok q) fun D => size (rest q D) ≤ t := fun D E h => by
  beta_reduce; rw [(parX_rest h).1, (parX_rest h).2]
theorem Rel.call {β : ℝ} (r : Rel ε f ψ) (n : nm ψ ≤ β) (o : On (fun z => size z.2 ≤ t) ψ) (Q : Call A X Y) {lk : A → (X → Option Y) → Option A}
    (l : Q.Reads lk) {ζ : ℝ} (z0 : 0 ≤ ζ) (z1 : ζ ≤ 1 / 2) (z : ∀ D, size D ≤ t → (1 - ζ) * Fintype.card Y ≤ (univ.filter (ok D)).card) :
    Rel (ε + 3 * √ζ * β) (fun h => pm (Q.fn h) *ᵥ f h) ((Q.sw ok * look lk * Q.sw ok) *ᵥ ψ) := by
  have nr : Near (fun z => size (rest (Q.ad z.1) z.2) ≤ t) (Q.sw ok) (Q.sw fun _ _ => True) (1.5 * √ζ) := bk_near (by positivity) fun a v p => by
    have := swp_near (fun D => D) (parX_wf ok (Q.ad a)) (parX_wf (fun _ _ => True) (Q.ad a)) (cl_size ok _) (fun _ _ _ _ e => e)
      (fun D E _ h => ?_) (fun D E s h k => ?_) z0 z1 v p
    · rwa [← mulVec_mulVec, ← mulVec_mulVec, pk_one, pk_one] at this
    · generalize Q.ad a = q at h
      obtain _ | x := q
      · cases h
      obtain ⟨y, a, b, -⟩ := parX_iff.1 h
      exact parX_iff.2 ⟨y, a, b, trivial⟩
    · generalize Q.ad a = q at s h k
      obtain ⟨D', k⟩ := k
      have k := mem_kids.1 k
      obtain _ | x := q
      · cases k
      obtain ⟨y, -, e, -⟩ := parX_iff.1 k
      have n : E x = none := by rw [e, Function.update_self]
      have d : rest (some x) D = E := by
        rcases g : parX (fun _ _ => True) (some x) D with _ | E' <;> rw [g] at h
        · rw [show D = E from h]; exact (parX_rest k).2
        · exact (parX_rest g).1.trans h
      refine ⟨E, by rw [(parX_rest k).2, ← d]; exact s, rfl, ?_⟩
      rw [parX_kids n, parX_kids n]
      simpa using z E (d ▸ s)
  have lc := look_con l.inj
  have tr : ∀ {B : Type} (v : B → ℂ), On (fun _ => True) v := fun _ _ _ => trivial
  have o1 : On (fun z => size (rest (Q.ad z.1) z.2) ≤ t) ψ := o.mono fun _ c => (rest_size _ _).1.trans c
  have o2 : On (fun z => size (rest (Q.ad z.1) z.2) ≤ t) (look lk *ᵥ (Q.sw ok *ᵥ ψ)) := look_keeps (fun a D a' c e => by rw [l.fix _ _ _ e]; exact c) _
    (bk_keeps (fun a => swp_keeps (parX_wf _ _) (cl_size ok _)) ψ o1)
  have b1 := (Q.sw_con (fun _ _ => True) _ (tr _)).trans ((lc _ (tr _)).trans ((nm_tri _ (Q.sw (fun _ _ => True) *ᵥ ψ) _).trans (add_le_add
    (show nm (Q.sw (fun _ _ => True) *ᵥ packed f - Q.sw (fun _ _ => True) *ᵥ ψ) ≤ ε by rw [← mulVec_sub]; exact (Q.sw_con _ _ (tr _)).trans r)
    ((nr.symm ψ o1).trans (mul_le_mul_of_nonneg_left n (by positivity))))))
  have b2 := (nr.symm _ o2).trans (mul_le_mul_of_nonneg_left ((lc _ (tr _)).trans ((Q.sw_con _ _ (tr _)).trans n)) (by positivity))
  rw [mulVec_sub, mulVec_sub, Q.exact l] at b1
  rw [Rel, ← mulVec_mulVec, ← mulVec_mulVec]
  linarith [(nm_tri _ _ _).trans (add_le_add b1 b2)]
theorem packed_inner (f : (X → Y) → A → ℂ) (a a' : A) :
    ∑ D, packed f (a, D) * star (packed f (a', D)) = (∑ h, f h a * star (f h a')) / Fintype.card (X → Y) := by
  simp only [packed_eq, bk_mv]
  rw [pack_gram.inner (fun _ _ => trivial) fun _ _ => trivial]
  simp only [raw, star_mul', Complex.star_def, Complex.conj_ofReal,
    mul_mul_mul_comm _ (f _ a), ← mul_sum]
  rw [← Complex.ofReal_mul, ← sq, QuantumRewinding.inv_sqrt_sq' (Nat.cast_nonneg _)]
  push_cast; rw [div_eq_inv_mul]

end ChainIndiff

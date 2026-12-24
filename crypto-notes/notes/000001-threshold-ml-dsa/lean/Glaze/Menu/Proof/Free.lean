import Glaze.Menu.Statement.Free
import Common.Tools.Product

/-! # Free places: the proof

The masks go one to one to themselves when each picked value is added, since a pick reads earlier masks only. After this
change the free values and the numbers `cm` are quotients and remainders, which go one to one to the product of their ranges. -/

noncomputable section

namespace Glaze.Menu

open Common Common.Subgaussian Finset

variable {Q₂ n : ℕ} [NeZero Q₂] {p ce : Fin n → ℕ} [∀ k, NeZero (p k)] {free : Fin n → Bool}

omit [∀ k, NeZero (p k)] in
theorem ce_pos (h : ∀ k, p k * ce k = Q₂) (k : Fin n) : 0 < ce k :=
  Nat.pos_of_ne_zero fun e => NeZero.ne Q₂ (by rw [← h k, e, mul_zero])

omit [NeZero Q₂] in
theorem ce_le (h : ∀ k, p k * ce k = Q₂) (k : Fin n) : ce k ≤ Q₂ :=
  h k ▸ Nat.le_mul_of_pos_left _ (NeZero.pos (p k))

omit [∀ k, NeZero (p k)] in
theorem quot_lt (h : ∀ k, p k * ce k = Q₂) (k : Fin n) (y : ZMod Q₂) : y.val / ce k < p k :=
  (Nat.div_lt_iff_lt_mul (ce_pos h k)).2 (by rw [h k]; exact y.val_lt)

theorem cm_free (h : ∀ k, p k * ce k = Q₂) (σ : Picks Q₂ p) (u : Fin n → ZMod Q₂) (k : Fin n) (hk : free k) :
    cm p ce free σ u k = ((u k).val % ce k : ℕ) := by
  have hd : p k ∣ (-(((u k).val / ce k : ℕ) : ZMod (p k))).val + (u k).val / ce k :=
    (ZMod.natCast_eq_zero_iff _ _).1 (by rw [Nat.cast_add, ZMod.natCast_zmod_val, neg_add_cancel])
  obtain ⟨t, ht⟩ := hd
  have h0 : ((ce k * ((-(((u k).val / ce k : ℕ) : ZMod (p k))).val + (u k).val / ce k) : ℕ) : ZMod Q₂) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 ⟨t, by rw [ht, ← h k]; ring⟩
  have hu : u k = (ce k : ZMod Q₂) * ((u k).val / ce k : ℕ) + ((u k).val % ce k : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]
  have e : (u k + ce k * (value p ce free σ u k).val : ZMod Q₂) = ((u k).val % ce k : ℕ) := by
    rw [value, if_pos hk]
    rw [Nat.cast_mul, Nat.cast_add] at h0
    linear_combination hu + h0
  rw [cm, e, ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.mod_lt _ (ce_pos h k)).trans_le (ce_le h k))]

/-- The masks with the picked values added. -/
def shifted (ce : Fin n → ℕ) (free : Fin n → Bool) (σ : Picks Q₂ p) (u : Fin n → ZMod Q₂) : Fin n → ZMod Q₂ :=
  fun k => if free k then u k else u k + ce k * (σ k u).val

omit [NeZero Q₂] [∀ k, NeZero (p k)] in
theorem shifted_injective {σ : Picks Q₂ p} (hσ : Earlier p σ) : Function.Injective (shifted ce free σ) := by
  intro u u' e
  have key : ∀ m : ℕ, ∀ k : Fin n, k.val < m → u k = u' k := by
    intro m
    induction m with
    | zero => exact fun _ hk => absurd hk (Nat.not_lt_zero _)
    | succ m ih =>
      intro k hk
      have hs := hσ k u u' fun i hi => ih i (lt_of_lt_of_le hi (Nat.lt_succ_iff.1 hk))
      have := congrFun e k
      simp only [shifted] at this
      split_ifs at this
      · exact this
      · rw [hs] at this; exact add_right_cancel this
  exact funext fun k => key _ k (Nat.lt_succ_self _)

/-- The number of values of `cm` at a place, less one. -/
abbrev top (Q₂ : ℕ) (ce : Fin n → ℕ) (free : Fin n → Bool) (k : Fin n) : ℕ := (if free k then ce k else Q₂) - 1

omit [∀ k, NeZero (p k)] in
theorem part_lt (h : ∀ k, p k * ce k = Q₂) (k : Fin n) (y : ZMod Q₂) :
    (if free k then y.val % ce k else y.val) < top Q₂ ce free k + 1 := by
  have := ce_pos h k
  have := Nat.mod_lt y.val this
  have := y.val_lt
  unfold top
  split_ifs <;> omega

/-- Quotients at free places, and remainders or whole numbers. -/
def split (h : ∀ k, p k * ce k = Q₂) (y : Fin n → ZMod Q₂) :
    FreeValues p free × ((k : Fin n) → Fin (top Q₂ ce free k + 1)) :=
  (fun k => -((y k).val / ce k : ℕ), fun k => ⟨_, part_lt h k (y k)⟩)

theorem split_bijective (h : ∀ k, p k * ce k = Q₂) : Function.Bijective (split (free := free) h) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun y y' e => funext fun k => ?_, ?_⟩
  · have e2 : (if free k then (y k).val % ce k else (y k).val) = if free k then (y' k).val % ce k else (y' k).val :=
      congrArg Fin.val (congrFun (congrArg Prod.snd e) k)
    apply ZMod.val_injective
    by_cases hk : free k
    · have e1 : (((y k).val / ce k : ℕ) : ZMod (p k)) = ((y' k).val / ce k : ℕ) :=
        neg_injective (congrFun (congrArg Prod.fst e) ⟨k, hk⟩)
      have e3 := congrArg ZMod.val e1
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (quot_lt h k _), Nat.mod_eq_of_lt (quot_lt h k _)] at e3
      rw [if_pos hk, if_pos hk] at e2
      rw [← Nat.div_add_mod (y k).val (ce k), ← Nat.div_add_mod (y' k).val (ce k), e3, e2]
    · rwa [if_neg hk, if_neg hk] at e2
  · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin]
    rw [← prod_subtype (univ.filter fun k => free k = true) (by simp) p, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    have := ce_pos h k
    have := NeZero.pos Q₂
    unfold top
    split_ifs
    · rw [Nat.sub_add_cancel (by omega), h k]
    · omega

omit [NeZero Q₂] in
theorem each_interval (m : Fin n → ℕ) :
    (each n fun k => interval 0 (m k)) = (unif ((k : Fin n) → Fin (m k + 1))).map fun x k => ((x k).val : ℤ) := by
  have : unif ((k : Fin n) → Fin (m k + 1)) = pi fun k => unif (Fin (m k + 1)) := by
    ext y
    simp only [pi_apply, unif_apply, Fintype.card_pi, Nat.cast_prod]
    exact ENNReal.prod_inv_distrib fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _)
  rw [this, ← pi_map (fun k => unif (Fin (m k + 1))) fun _ v => (v.val : ℤ), ← pi_eq_each]
  congr 1
  funext k
  simp only [interval, zero_add]
  rfl

theorem law (h : ∀ k, p k * ce k = Q₂) {σ : Picks Q₂ p} (hσ : Earlier p σ) :
    (unif (Fin n → ZMod Q₂)).map (fun u => ((fun k => value p ce free σ u k : FreeValues p free), cm p ce free σ u)) =
      (unif (FreeValues p free)).bind fun w => (each n fun k => interval 0 (top Q₂ ce free k)).map (w, ·) := by
  have hb := (split_bijective (free := free) h).comp
    (Finite.injective_iff_bijective.1 (shifted_injective (ce := ce) (free := free) hσ))
  have e : (fun u => ((fun k => value p ce free σ u k : FreeValues p free), cm p ce free σ u)) =
      (fun x => (x.1, fun k => ((x.2 k).val : ℤ))) ∘ Equiv.ofBijective _ hb := by
    funext u
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simp only [value, Function.comp, Equiv.ofBijective_apply, split, shifted, k.2, if_true]
    · simp only [Function.comp, Equiv.ofBijective_apply, split, shifted]
      by_cases hk : free k
      · rw [cm_free h σ u k hk, if_pos hk, if_pos hk]
      · rw [cm, value, if_neg hk, if_neg hk, if_neg hk]
  rw [e, ← PMF.map_comp, unif_map_equiv, unif_prod, PMF.map_bind, each_interval]
  simp only [PMF.map_comp]
  rfl

theorem freeClaim : FreeClaim := by
  intro Q₂ n _ p ce _ free h
  refine ⟨cm_free h, fun Ω V side σ view hσ => ?_⟩
  have step (ω : Ω) := congrArg (PMF.map fun x : FreeValues p free × (Fin n → ℤ) => (x.1, view ω x.2))
    (law (free := free) h (hσ ω))
  simp only [PMF.map_comp, PMF.map_bind] at step
  calc _ = side.bind fun ω => (unif (FreeValues p free)).bind fun w =>
          (each n fun k => interval 0 (top Q₂ ce free k)).bind fun c => PMF.pure (w, view ω c) :=
        congrArg side.bind (funext fun ω => step ω)
    _ = _ := PMF.bind_comm _ _ _

theorem interval_eq (m : ℕ) : interval 0 m = (unif (Fin (m + 1))).map fun v => (v.val : ℤ) := by
  simp only [interval, zero_add]
  rfl

theorem unif_val (m : ℕ) [NeZero m] : (unif (ZMod m)).map (fun y => (y.val : ℤ)) = interval 0 (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  exact (interval_eq k).symm

theorem Place.cm_free (π : Place) (h : π.p * π.ce = Q₂) (hπ : π.pick = none) (u : ZMod Q₂) :
    π.cm u = (u.val % π.ce : ℕ) := by
  have : NeZero π.p := ⟨fun e => NeZero.ne Q₂ (by rw [← h, e, zero_mul])⟩
  have := Menu.cm_free (n := 1) (p := fun _ => π.p) (ce := fun _ => π.ce) (free := fun _ => true) (fun _ => h) 0
    (fun _ => u) 0 rfl
  rw [← this, Place.cm, Place.value, hπ]
  rfl

theorem Place.real_eq (π : Place) (h : π.p * π.ce = Q₂) : π.real Q₂ = π.ideal Q₂ := by
  obtain ⟨p, ce, pick⟩ := π
  have hp : NeZero p := ⟨fun e => NeZero.ne Q₂ (by rw [← h]; simp [e])⟩
  have hc : NeZero ce := ⟨fun e => NeZero.ne Q₂ (by rw [← h]; simp [e])⟩
  cases pick with
  | some w =>
    have e : Place.real Q₂ ⟨p, ce, some w⟩ =
        ((unif (ZMod Q₂)).map (· + (ce : ZMod Q₂) * w.val)).map fun y => ((w.val : ℤ), (y.val : ℤ)) := by
      rw [PMF.map_comp]; rfl
    have e' : Place.ideal Q₂ ⟨p, ce, some w⟩ = (interval 0 (Q₂ - 1)).map fun c => ((w.val : ℤ), c) := rfl
    have e3 : (unif (ZMod Q₂)).map (· + (ce : ZMod Q₂) * w.val) = unif (ZMod Q₂) := unif_map_equiv (Equiv.addRight _)
    rw [e, e', e3, ← unif_val, PMF.map_comp]
    rfl
  | none =>
    have hq (u : ZMod Q₂) : u.val / ce < p := (Nat.div_lt_iff_lt_mul (NeZero.pos ce)).2 (by rw [show p * ce = Q₂ from h]; exact u.val_lt)
    let g : ZMod Q₂ → ZMod p × ZMod ce := fun u => (-(u.val / ce : ℕ), (u.val : ZMod ce))
    have hg : Function.Bijective g := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun y y' e => ?_, by simpa using h.symm⟩
      have e1 := congrArg ZMod.val (neg_injective (congrArg Prod.fst e))
      have e2 := congrArg ZMod.val (congrArg Prod.snd e)
      simp only [g, ZMod.val_natCast] at e1 e2
      rw [Nat.mod_eq_of_lt (hq _), Nat.mod_eq_of_lt (hq _)] at e1
      apply ZMod.val_injective
      rw [← Nat.div_add_mod y.val ce, ← Nat.div_add_mod y'.val ce, e1, e2]
    have e : Place.real Q₂ ⟨p, ce, none⟩ =
        ((unif (ZMod Q₂)).map (Equiv.ofBijective g hg)).map fun x => ((x.1.val : ℤ), (x.2.val : ℤ)) := by
      rw [PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun u => Prod.ext rfl ?_)
      exact (Place.cm_free ⟨p, ce, none⟩ h rfl u).trans (congrArg Nat.cast (ZMod.val_natCast ce u.val).symm)
    have e' : Place.ideal Q₂ ⟨p, ce, none⟩ = (interval 0 (p - 1)).bind fun w => (interval 0 (ce - 1)).map (w, ·) := rfl
    rw [e, e', unif_map_equiv, unif_prod, ← unif_val, ← unif_val, PMF.map_bind, PMF.bind_map]
    simp only [PMF.map_comp]
    rfl

theorem stepClaim : StepClaim := by
  intro Q₂ _ S place next h n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => intro s; simp only [run, Place.real_eq _ (h s), ih]

omit [NeZero Q₂] in
theorem ideal_show (π : Place) {β : Type} (g : Option ℤ × ℤ → PMF β) :
    (π.ideal Q₂).bind (fun d => g (if π.pick.isNone then some d.1 else none, d.2)) =
      if π.pick.isNone then (interval 0 (π.p - 1)).bind fun w => (interval 0 (π.ce - 1)).bind fun c => g (some w, c)
      else (interval 0 (Q₂ - 1)).bind fun c => g (none, c) := by
  obtain ⟨p, ce, pick⟩ := π
  cases pick with
  | none =>
    have e' : Place.ideal Q₂ ⟨p, ce, none⟩ = (interval 0 (p - 1)).bind fun w => (interval 0 (ce - 1)).map (w, ·) := rfl
    simp only [e', PMF.bind_bind, PMF.bind_map, Function.comp_def, Option.isNone_none, if_true]
  | some w =>
    have e' : Place.ideal Q₂ ⟨p, ce, some w⟩ = (interval 0 (Q₂ - 1)).map fun c => ((w.val : ℤ), c) := rfl
    simp only [e', PMF.bind_map, Function.comp_def, Option.isNone_some, Bool.false_eq_true, if_false]

theorem untilClaim : UntilClaim := by
  intro Q₂ _ S H place first shown kept π x n hπ hn h hb next after
  have hp (s : S) (a b : H) : (place (s, a)).p = (place (s, b)).p := by
    have hc : 0 < (place (s, b)).ce := Nat.pos_of_ne_zero fun e => NeZero.ne Q₂ (by rw [← h (s, b), e, mul_zero])
    exact Nat.eq_of_mul_eq_mul_right hc (by rw [h (s, b), ← (hb s a b).1, h (s, a)])
  have blind : ∀ n s a b, (run place next (Place.real Q₂) n (s, a)).map Prod.fst =
      (run place next (Place.real Q₂) n (s, b)).map Prod.fst := by
    intro n
    induction n with
    | zero => intro s a b; simp only [run]; exact (PMF.pure_map _ _).trans (PMF.pure_map Prod.fst (s, b)).symm
    | succ n ih =>
      have one (s : S) (a a₀ : H) : (run place next (Place.real Q₂) (n + 1) (s, a)).map Prod.fst =
          ((place (s, a)).ideal Q₂).bind fun d =>
            (fun y => (shown s y).bind fun s' => (run place next (Place.real Q₂) n (s', a₀)).map Prod.fst)
              (if (place (s, a)).pick.isNone then some d.1 else none, d.2) := by
        rw [← Place.real_eq _ (h _)]
        have e : run place next (Place.real Q₂) (n + 1) (s, a) = ((place (s, a)).real Q₂).bind fun d =>
            ((shown s (if (place (s, a)).pick.isNone then some d.1 else none, d.2)).map (·, kept (s, a) d)).bind
              (run place next (Place.real Q₂) n) := rfl
        simp only [e, PMF.map_bind, PMF.bind_map, Function.comp_def, ih _ _ a₀]
      intro s a b
      refine (one s a a).trans ((ideal_show _ fun y => (shown s y).bind fun s' =>
        (run place next (Place.real Q₂) n (s', a)).map Prod.fst).trans ?_)
      refine Eq.trans ?_ ((one s b a).trans (ideal_show _ fun y => (shown s y).bind fun s' =>
        (run place next (Place.real Q₂) n (s', a)).map Prod.fst)).symm
      rw [(hb s a b).1, (hb s a b).2, hp s a b]
  have aft (d : ℤ × ℤ) : after d = (first x.1 d.2).bind fun s' =>
      (run place next (Place.real Q₂) n (s', x.2)).map Prod.fst := by
    have e : after d = (((first x.1 d.2).map (·, kept x d)).bind (run place next (Place.real Q₂) n)).map Prod.fst := rfl
    simp only [e, PMF.map_bind, PMF.bind_map, Function.comp_def, blind n _ _ x.2]
  obtain ⟨p, ce, pick⟩ := π
  obtain rfl : pick = none := hn
  have e' : Place.ideal Q₂ ⟨p, ce, none⟩ = (interval 0 (p - 1)).bind fun w => (interval 0 (ce - 1)).map (w, ·) := rfl
  show (Place.real Q₂ ⟨p, ce, none⟩).bind (fun d => (after d).bind fun s => PMF.pure (d.1, s)) =
    (interval 0 (p - 1)).bind fun w => (Place.real Q₂ ⟨p, ce, none⟩).bind fun d => (after d).bind fun s => PMF.pure (w, s)
  simp only [Place.real_eq _ hπ, e', aft, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_const]

theorem Place.bits_free {p ce cut b : ℕ} (h : p * ce = Q₂) (h1 : ce ≤ 2 ^ b * 2 ^ cut) (h2 : 2 ^ (b - 1) * 2 ^ cut < ce) :
    Place.Bits Q₂ ⟨p, ce, none⟩ cut b := by
  have hc : 0 < ce := (Nat.zero_le _).trans_lt h2
  have hle : ce ≤ Q₂ := h ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun e => NeZero.ne Q₂ (by rw [← h, e, zero_mul]))
  refine ⟨fun u => ?_, ((2 ^ (b - 1) * 2 ^ cut : ℕ) : ZMod Q₂), ?_⟩
  · rw [Place.cm_free _ h rfl, Int.ediv_lt_iff_lt_mul (by positivity)]
    exact_mod_cast (Nat.mod_lt _ hc).trans_le h1
  · rw [Place.cm_free _ h rfl, ZMod.val_natCast, Nat.mod_eq_of_lt (h2.trans_le hle), Nat.mod_eq_of_lt h2,
      Int.le_ediv_iff_mul_le (by positivity)]
    exact_mod_cast le_rfl

theorem Place.bits_picked {p ce cut b : ℕ} (w : ZMod p) (h1 : Q₂ ≤ 2 ^ b * 2 ^ cut) (h2 : 2 ^ (b - 1) * 2 ^ cut < Q₂) :
    Place.Bits Q₂ ⟨p, ce, some w⟩ cut b := by
  refine ⟨fun u => ?_, ((2 ^ (b - 1) * 2 ^ cut : ℕ) : ZMod Q₂) - ce * w.val, ?_⟩
  · rw [Place.cm, Int.ediv_lt_iff_lt_mul (by positivity)]
    exact_mod_cast (ZMod.val_lt _).trans_le h1
  · rw [Place.cm, Place.value, Option.getD_some, sub_add_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt h2,
      Int.le_ediv_iff_mul_le (by positivity)]
    exact_mod_cast le_rfl

theorem freeLengths : FreeLengths := by
  have : NeZero (Samples.P * Samples.Q) := ⟨by norm_num⟩
  exact ⟨Place.bits_free rfl (by norm_num) (by norm_num), Place.bits_free (mul_comm _ _) (by norm_num) (by norm_num),
    fun w => Place.bits_picked w (by norm_num) (by norm_num), fun w => Place.bits_picked w (by norm_num) (by norm_num)⟩

end Glaze.Menu

end

import Indifferentiability.Tools
/-! Runs with a uniform permutation, as runs on records. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
noncomputable section
namespace SpongeIndiff
open QueryEngine.IdealPermModel (Rc Mt rows cols Val del H Nul V an tr tp gr wt Qx e0 up mt_ins mem_rows mem_cols)
open QuantumRewinding
open scoped InnerProductSpace

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A]
/-- The pair that a query at x, in direction b, finds with the answer y. -/
def pair (b : Bool) (x y : X) : X × X := if b then (y, x) else (x, y)
def val (b : Bool) (x : X) (D : Rc X) : Option X := least fun y => pair b x y ∈ D
/-- The record without the pair that the query finds. -/
def rest (q : Option (Bool × X)) (D : Rc X) : Rc X := (q.bind fun q => (val q.1 q.2 D).map fun y => D.erase (pair q.1 q.2 y)).getD D
/-- The compression of records that leaves out the answers y without ok C y. -/
def parX (ok : Rc X → X → Prop) (q : Option (Bool × X)) (D : Rc X) : Option (Rc X) :=
  q.bind fun q => (val q.1 q.2 D).bind fun y =>
    if Mt univ univ D ∧ ok (D.erase (pair q.1 q.2 y)) y then some (D.erase (pair q.1 q.2 y)) else none
def answer (π : Equiv.Perm X) (q : Bool × X) : X := if q.1 then π.symm q.2 else π q.2
/-- A query of a general form: the answer y at the address ad a takes a to act a y. -/
structure Call (A X : Type) where
  ad : A → Option (Bool × X)
  act : A → X → A
  inj : ∀ a a' y, ad a = ad a' → act a y = act a' y → a = a'
  fix : ∀ a y, ad (act a y) = ad a
def Call.real (Q : Call A X) (π : Equiv.Perm X) : Matrix A A ℂ := pm fun a => ((Q.ad a).map fun q => Q.act a (answer π q)).getD a
/-- lk reads the answer from a record that holds it. -/
structure Call.Reads (Q : Call A X) (lk : A → Rc X → Option A) : Prop where
  off : ∀ a D, Q.ad a = none → lk a D = some a
  has : ∀ a D q y, Q.ad a = some q → val q.1 q.2 D = some y → lk a D = some (Q.act a y)
  inj : ∀ a a₁ a' D, lk a D = some a' → lk a₁ D = some a' → a = a₁
  fix : ∀ a a' D, lk a D = some a' → Q.ad a' = Q.ad a
def Call.sw (Q : Call A X) (ok : Rc X → X → Prop) : Matrix (A × Rc X) (A × Rc X) ℂ := bk fun a => swp (parX ok (Q.ad a))
/-- The family f, beside a uniform π, is V of a harmonic vector of size at most t that is within ε of ψ. -/
def Rel (t : ℕ) (ε : ℝ) (f : Equiv.Perm X → A → ℂ) (ψ : A × Rc X → ℂ) : Prop :=
  ∃ h : A × Rc X → ℂ, Val t (WithLp.toLp 2 fun a => WithLp.toLp 2 fun D => h (a, D)) f ∧ nm (h - ψ) ≤ ε
variable {ok : Rc X → X → Prop} {q : Option (Bool × X)} {b : Bool} {x y : X} {D C : Rc X} {t : ℕ} {ε : ℝ}
  {f : Equiv.Perm X → A → ℂ} {ψ ψ' : A × Rc X → ℂ}
theorem val_mem (h : val b x D = some y) : pair b x y ∈ D := least_some (p := fun y => pair b x y ∈ D) h
theorem pair_uniq (m : Mt univ univ D) {y' : X} (h : pair b x y ∈ D) (h' : pair b x y' ∈ D) : y' = y := by
  cases b
  exacts [congrArg Prod.snd (m.2 _ h' _ h (Or.inl rfl)), congrArg Prod.fst (m.2 _ h' _ h (Or.inr rfl))]
theorem val_of (m : Mt univ univ D) (h : pair b x y ∈ D) : val b x D = some y :=
  least_uniq (p := fun y => pair b x y ∈ D) h fun _ h' => pair_uniq m h h'
theorem val_none : val b x D = none ↔ ∀ y, pair b x y ∉ D := least_none
theorem parX_iff : parX ok (some (b, x)) D = some C ↔ ∃ y, Mt univ univ D ∧ pair b x y ∈ D ∧ C = D.erase (pair b x y) ∧ ok C y := by
  simp only [parX, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq]
  exact ⟨fun ⟨y, a, c, d⟩ => ⟨y, c.1, val_mem a, d.symm, d ▸ c.2⟩, fun ⟨y, m, a, c, d⟩ => ⟨y, val_of m a, ⟨m, c ▸ d⟩, c.symm⟩⟩
theorem val_erase (m : Mt univ univ D) (h : pair b x y ∈ D) : val b x (D.erase (pair b x y)) = none :=
  val_none.2 fun _ k => (mem_erase.1 k).1 (by rw [pair_uniq m h (mem_erase.1 k).2])
theorem parX_val (h : parX ok (some (b, x)) D = some C) : val b x C = none ∧ val b x D ≠ none := by
  obtain ⟨y, m, a, rfl, -⟩ := parX_iff.1 h
  exact ⟨val_erase m a, by simp [val_of m a]⟩
theorem parX_wf (ok : Rc X → X → Prop) (q : Option (Bool × X)) : WF (parX ok q) := fun D C h => by
  obtain _ | ⟨b, x⟩ := q
  · rfl
  · simp [parX, (parX_val h).1]
theorem parX_rest (h : parX ok q D = some C) : rest q D = C ∧ rest q C = C := by
  obtain _ | ⟨b, x⟩ := q
  · exact nomatch h
  have := (parX_val h).1
  obtain ⟨y, m, a, rfl, -⟩ := parX_iff.1 h
  simp [rest, val_of m a, this]
theorem parX_mt (h : parX ok q D = some C) : Mt univ univ D ∧ Mt univ univ C := by
  obtain _ | ⟨b, x⟩ := q
  · exact nomatch h
  obtain ⟨y, m, a, rfl, -⟩ := parX_iff.1 h
  exact ⟨m, m.sub (erase_subset _ _)⟩
theorem rest_card (q : Option (Bool × X)) (D : Rc X) : (rest q D).card ≤ D.card ∧ D.card ≤ (rest q D).card + 1 := by
  obtain _ | ⟨b, x⟩ := q
  · simp [rest]
  cases h : val b x D with
  | none => simp [rest, h]
  | some y => simp only [rest, h, Option.bind_some, Option.map_some, Option.getD_some, ← card_erase_add_one (val_mem h)]; omega
theorem mt_pair (n : pair b x y ∉ C) : Mt univ univ (insert (pair b x y) C) ↔ Mt univ univ C ∧ val b x C = none ∧ val (!b) y C = none := by
  cases b <;> simp only [pair, val_none, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false] at * <;>
    simp [mt_ins n, mem_rows, mem_cols, and_comm]
theorem parX_ins (n : pair b x y ∉ C) : parX ok (some (b, x)) (insert (pair b x y) C) = some C ↔
    Mt univ univ (insert (pair b x y) C) ∧ ok C y :=
  parX_iff.trans ⟨fun ⟨_, m, a, _, d⟩ => ⟨m, pair_uniq m (mem_insert_self _ _) a ▸ d⟩,
    fun h => ⟨y, h.1, mem_insert_self _ _, (erase_insert n).symm, h.2⟩⟩
theorem kids_eq (m : Mt univ univ C) (n : val b x C = none) : kids (parX ok (some (b, x))) C
    = (univ.filter fun y => val (!b) y C = none ∧ ok C y).image fun y => insert (pair b x y) C := by
  ext D
  simp only [mem_kids, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨y, m', a, c, d⟩ := parX_iff.1 h
    obtain rfl : D = insert (pair b x y) C := by rw [c, insert_erase a]
    exact ⟨y, ⟨((mt_pair (val_none.1 n y)).1 m').2.2, d⟩, rfl⟩
  · rintro ⟨y, a, rfl⟩
    exact (parX_ins (val_none.1 n y)).2 ⟨(mt_pair (val_none.1 n y)).2 ⟨m, n, a.1⟩, a.2⟩
theorem ins_inj (n : val b x C = none) : Function.Injective fun y => insert (pair b x y) C := fun y y' e => by
  have := (mem_insert.1 (e.subset (mem_insert_self _ _))).resolve_right (val_none.1 n y)
  cases b <;> simpa [pair] using this
theorem free_card (m : Mt univ univ C) (b : Bool) : (univ.filter fun y => val b y C = none).card = Fintype.card X - C.card := by
  cases b
  · rw [← m.card.1, ← card_compl]; congr 1; ext; simp [val_none, pair, mem_rows]
  · rw [← m.card.2, ← card_compl]; congr 1; ext; simp [val_none, pair, mem_cols]
/-- The kids of C are the answers that are free and allowed. -/
theorem parX_kids (m : Mt univ univ C) (n : val b x C = none) :
    (kids (parX ok (some (b, x))) C).card = (univ.filter fun y => val (!b) y C = none ∧ ok C y).card := by
  rw [kids_eq m n, card_image_of_injective _ (ins_inj n)]
/-- The map of A when the answer is y. -/
def Call.mv (Q : Call A X) (y : X) (a : A) : A := if Q.ad a = none then a else Q.act a y
theorem Call.mv_ad (Q : Call A X) (y : X) (a : A) : Q.ad (Q.mv y a) = Q.ad a := by unfold Call.mv; split_ifs; exacts [rfl, Q.fix _ _]
theorem Call.mv_inj (Q : Call A X) (y : X) : Function.Injective (Q.mv y) := fun a a' e => by
  have k := (Q.mv_ad y a).symm.trans ((congrArg Q.ad e).trans (Q.mv_ad y a'))
  unfold Call.mv at e; rw [← k] at e; split_ifs at e; exacts [e, Q.inj _ _ _ k e]
theorem Call.real_ad (Q : Call A X) (π : Equiv.Perm X) (a : A) :
    Q.ad (((Q.ad a).map fun q => Q.act a (answer π q)).getD a) = Q.ad a := by
  cases h : Q.ad a <;> simp [h, Q.fix]
theorem Call.real_inj (Q : Call A X) (π : Equiv.Perm X) :
    Function.Injective fun a => ((Q.ad a).map fun q => Q.act a (answer π q)).getD a := fun a a' e => by
  have k := (Q.real_ad π a).symm.trans ((congrArg Q.ad e).trans (Q.real_ad π a'))
  beta_reduce at e; rw [← k] at e
  cases h : Q.ad a <;> simp only [h, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some] at e
  exacts [e, Q.inj _ _ _ k e]
theorem Call.real_uni (Q : Call A X) (π : Equiv.Perm X) : UniM (Q.real π) := QueryEngine.pm_uni (Q.real_inj π)
theorem rel_init (i : A → ℂ) : Rel 0 0 (fun _ : Equiv.Perm X => i) fun x => if x.2 = ∅ then i x.1 else 0 :=
  ⟨fun x => if x.2 = ∅ then i x.1 else 0, by
    convert QueryEngine.IdealPermModel.val0 (X := X) i using 1; ext w D; simp [QueryEngine.IdealPermModel.st0], by rw [sub_self, nm_zero]⟩
theorem Rel.mono (r : Rel t ε f ψ) {t' : ℕ} {ε' : ℝ} (a : t ≤ t') (c : ε ≤ ε') : Rel t' ε' f ψ :=
  let ⟨h, v, n⟩ := r; ⟨h, ⟨fun w => (v.on w).mono (by omega), v.nul, v.rep⟩, n.trans c⟩
theorem Rel.near (r : Rel t ε f ψ) {ε' : ℝ} (h : nm (ψ - ψ') ≤ ε') : Rel t (ε + ε') f ψ' :=
  let ⟨g, v, n⟩ := r; ⟨g, v, (nm_tri _ ψ _).trans (add_le_add n h)⟩
theorem Rel.act (r : Rel t ε f ψ) : ∃ d : A × Rc X → ℂ, nm d ≤ ε ∧ ∀ v : Matrix A A ℂ, Rel t (nm (lft v *ᵥ d)) (fun π => v *ᵥ f π) (lft v *ᵥ ψ) := by
  obtain ⟨h, a, n⟩ := r
  refine ⟨_, n, fun v => ⟨lft v *ᵥ h, by
    convert a.mx v using 1
    ext w D
    simp [QueryEngine.IdealPermModel.mx_ap, lft, mulVec, dotProduct, Fintype.sum_prod_type], by rw [← mulVec_sub]⟩⟩
theorem Rel.unit (r : Rel t ε f ψ) {v : Matrix A A ℂ} (u : UniM v) : Rel t ε (fun π => v *ᵥ f π) (lft v *ᵥ ψ) :=
  let ⟨_, n, k⟩ := r.act; (k v).mono le_rfl (((lft_gram u).con _ fun _ _ => trivial).trans n)
section slices
open QueryEngine.IdealPermModel
abbrev Harm (t : ℕ) (ψ : H X) : Prop := QueryEngine.IdealPermModel.On univ univ (· < t + 1) ψ ∧ Nul ψ
/-- Decompression is within δ of the exact rewriting on records that hold the point. -/
def Core (X : Type) [Fintype X] [DecidableEq X] (t : ℕ) (δ : ℝ) : Prop := ∀ (x : X) (ψ : H X), Harm t ψ → ∃ θ : Reg X (H X),
  (∀ y, QueryEngine.IdealPermModel.On (univ.erase x) (univ.erase y) (· < t + 1) (θ y) ∧ Nul (θ y) ∧
    V (univ.erase x) (univ.erase y) (θ y) = an (x, y) (V univ univ ψ)) ∧
  ‖QuantumRewinding.col (fun y => an (x, y)) ((1 - 2 * Qx x) ψ) - θ‖ ≤ δ * ‖ψ‖
abbrev parR : Option (Bool × X) → Rc X → Option (Rc X) := parX fun _ _ => True
def dc (q : Option (Bool × X)) (φ : H X) : H X := WithLp.toLp 2 (swp (parR q) *ᵥ φ.ofLp)
def trb (b : Bool) : H X →ₗ[ℂ] H X := if b then tr else 1
def cf (C : Rc X) : ℂ := (((√(Fintype.card X - C.card : ℕ))⁻¹ : ℝ) : ℂ)
variable {φ φ' : H X} {δ : ℝ}
theorem swp_dif {B : Type} [Fintype B] (par : B → Option B) (v : B → ℂ) (d : B) : (swp par *ᵥ v) d = v d -
    ∑ e, if (kids par e).Nonempty then (dif par e d : ℂ) * (v e - ((√(kids par e).card)⁻¹ : ℝ) * ∑ b ∈ kids par e, v b) else 0 := by
  simp only [swp, mulVec, dotProduct, of_apply, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true,
    sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  split_ifs
  · simp only [Complex.ofReal_mul, mul_assoc, ← mul_sum]
    congr 1
    simp [dif, sub_mul, apply_ite ((↑) : ℝ → ℂ), mul_sum]
  · simp
theorem kids_ne : (kids (parR (some (b, x))) C).Nonempty ↔ Mt univ univ C ∧ val b x C = none := by
  refine ⟨fun ⟨D, h⟩ => ⟨(parX_mt (mem_kids.1 h)).2, (parX_val (mem_kids.1 h)).1⟩, fun h => card_pos.1 ?_⟩
  simp only [parX_kids h.1 h.2, and_true, free_card h.1]
  rw [← free_card h.1 b]; exact card_pos.2 ⟨x, by simpa using h.2⟩
theorem dc_ap (a : Harm t φ) : dc (some (b, x)) φ D = (if Mt univ univ D ∧ val b x D = none then 0 else φ D)
    + ((parR (some (b, x)) D).map fun C => cf C * φ C).getD 0 := by
  have k : ∀ C, Mt univ univ C → val b x C = none → ∑ D ∈ kids (parR (some (b, x))) C, φ D = 0 := fun C m n => by
    rw [kids_eq m n, sum_image fun _ _ _ _ e => ins_inj n e]
    simp only [sum_filter]
    have : ∑ y, an (pair b x y) φ C = 0 := by
      cases b
      exacts [by simpa [pair] using congrArg (· C) (a.2.1 x), by simpa [pair] using congrArg (· C) (a.2.2 x)]
    refine (sum_congr rfl fun y _ => ?_).trans this
    rw [an_ap, if_neg (val_none.1 n y)]
    split_ifs with c
    exacts [rfl, (by_contra fun z => c (by simpa using ((mt_pair (val_none.1 n y)).1 (a.1 _ z).1).2.2) : φ _ = 0).symm]
  refine (swp_dif _ _ _).trans ?_
  rw [sum_congr rfl (g := fun e => (if D = e then (if Mt univ univ D ∧ val b x D = none then φ D else 0) else 0)
    - if parR (some (b, x)) D = some e then cf e * φ e else 0) fun e _ => ?_, sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _)]
  · cases h : parR (some (b, x)) D <;> simp <;> split_ifs <;> simp
  · by_cases c : Mt univ univ e ∧ val b x e = none
    · rw [if_pos (kids_ne.2 c), k e c.1 c.2, dif, parX_kids c.1 c.2]
      simp only [and_true, free_card c.1, mem_kids, cf]
      by_cases d : D = e
      · subst d; simp [c, parX]
      · split_ifs <;> simp
    · rw [if_neg (mt kids_ne.1 c), if_neg fun k => c ⟨(parX_mt k).2, (parX_val k).1⟩]
      split_ifs with d d'
      exacts [absurd (d ▸ d') c, by simp, by simp]
theorem dc_on (a : Harm t φ) (z : dc (some (b, x)) φ D ≠ 0) :
    Mt univ univ D ∧ val b x D ≠ none ∧ (rest (some (b, x)) D).card < t + 1 := by
  rw [dc_ap a] at z
  cases h : parR (some (b, x)) D with
  | none =>
    simp only [h, Option.map_none, Option.getD_none, add_zero, Ne, ite_eq_left_iff, not_forall] at z
    have := a.1 D z.2
    exact ⟨this.1, fun k => z.1 ⟨this.1, k⟩, (rest_card _ _).1.trans_lt this.2⟩
  | some C =>
    refine ⟨(parX_mt h).1, (parX_val h).2, ?_⟩
    by_cases c : φ C = 0
    · refine (rest_card _ _).1.trans_lt (a.1 D fun k => z ?_).2
      simp [h, c, k]
    · rw [(parX_rest h).1]; exact (a.1 C c).2
theorem val_tp : val true x D = val false x (tp D) := least_congr fun y => by simp [pair, mem_tp]
theorem parR_tp : parR (some (true, x)) D = (parR (some (false, x)) (tp D)).map tp := by
  simp only [parX, Option.bind_some, ← val_tp, mt_tp, and_true]
  cases val true x D with
  | none => rfl
  | some y =>
    simp only [Option.bind_some]
    split_ifs
    · simp only [Option.map_some, Option.some.injEq]; ext e; simp [mem_tp, pair, Prod.ext_iff, and_comm, tp_tp]
    · rfl
theorem Harm.trb (a : Harm t φ) (b : Bool) : Harm t (trb b φ) := by cases b; exacts [a, ⟨a.1.tr, a.2.tr⟩]
theorem trb_norm (b : Bool) (φ : H X) : ‖trb b φ‖ ^ 2 = ‖φ‖ ^ 2 := by cases b; exacts [rfl, tr_norm φ]
theorem dc_eq (a : Harm t φ) : dc (some (b, x)) φ = trb b ((1 - 2 * Qx x) (trb b φ)) := by
  have k : ∀ {φ : H X}, Harm t φ → dc (some (false, x)) φ = (1 - 2 * Qx x) φ := fun {φ} a => by
    ext D
    rw [dc_ap a, K_val a.1 a.2, PiLp.add_apply, PiLp.sub_apply, e0, pj_ap]
    congr 1
    · simp only [val_none, pair, mem_rows, not_exists, Bool.false_eq_true, if_false]; split_ifs <;> simp
    simp only [up, Module.End.mul_apply, pj_ap, r_adj, dg_ap]
    cases h : val false x D with
    | none => simp [parX, h, show ∀ y, (x, y) ∉ D from val_none.1 h]
    | some y =>
      by_cases m : Mt univ univ D
      · rw [if_pos m, one_y m (show (x, y) ∈ D from val_mem h)]
        simp [parX, h, m, pair, cf]
      · simp [parX, h, m]
  cases b
  · exact k a
  ext D
  show _ = (1 - 2 * Qx x) (SpongeIndiff.trb true φ) (tp D)
  rw [← k (a.trb true), dc_ap a, dc_ap (a.trb true), val_tp, parR_tp, mt_tp]
  have ta : ∀ D, SpongeIndiff.trb true φ D = φ (tp D) := fun _ => rfl
  simp [ta, tp_tp, Function.comp_def, cf, tp_card]
theorem V_trb (b : Bool) (φ : H X) (π : Equiv.Perm X) : V univ univ (trb b φ) (gr π) = V univ univ φ (gr (if b then π.symm else π)) := by
  cases b
  · rfl
  · exact (congrArg (· (gr π)) (V_tr rfl φ)).trans (congrArg (V univ univ φ ·) (tp_gr π))
theorem dc_V (a : Harm t φ) (π : Equiv.Perm X) : V univ univ (dc (some (b, x)) φ) (gr π) = V univ univ φ (gr π) := by
  have k : ∀ u : H X, V univ univ (up x u) = V univ univ (e0 x u) := fun u => by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← ((V_row x _).sub (V_row x _)).norm]
    exact sum_eq_zero fun y _ => by rw [map_sub, ← V_an (up_row' u), V_up]; simp
  rw [dc_eq a, V_trb, K_val (a.trb b).1 (a.trb b).2, map_add, map_sub, k, sub_add_cancel, V_trb]
  cases b <;> rfl
/-- The error of the decompression, answer by answer; it cancels between two vectors that agree at that answer. -/
theorem Core.err (c : Core X t δ) (h : 2 * t + 1 < Fintype.card X) (δ0 : 0 ≤ δ) (b : Bool) (x : X) : ∃ E : H X → X → H X,
    (∀ φ, Harm t φ → ∑ y, ‖E φ y‖ ^ 2 ≤ δ ^ 2 * ‖φ‖ ^ 2) ∧ ∀ φ φ' y, Harm t φ → Harm t φ' →
      (∀ π, answer π (b, x) = y → V univ univ φ (gr π) = V univ univ φ' (gr π)) →
      an (pair b x y) (dc (some (b, x)) φ) - an (pair b x y) (dc (some (b, x)) φ') = E φ y - E φ' y := by
  choose! θ p q using c x
  have ap : ∀ y u, an (pair b x y) (trb b u) = trb b (an (x, y) u) := fun y u => by cases b; exacts [rfl, an_tr _ _ _]
  refine ⟨fun φ y => trb b (an (x, y) ((1 - 2 * Qx x) (trb b φ)) - θ (trb b φ) y), fun φ a => ?_, fun φ φ' y a a' e => ?_⟩
  · have := pow_le_pow_left₀ (norm_nonneg _) (q _ (a.trb b)) 2
    rw [reg_norm, mul_pow, trb_norm] at this
    simpa only [trb_norm, PiLp.sub_apply, col_ap] using this
  have ec := er_card x
  have g : θ (trb b φ) y = θ (trb b φ') y := by
    obtain ⟨p1, p2, p3⟩ := p _ (a.trb b) y
    obtain ⟨p4, p5, p6⟩ := p _ (a'.trb b) y
    have := (iso (er_eq x y) (t := t) (by omega) _ le_rfl _ (p1.add (p4.smul (-1))) (p2.add (p5.smul _))).1
    rw [map_add, map_smul, p3, p6, show an (x, y) (V univ univ (trb b φ)) = an (x, y) (V univ univ (trb b φ')) by
      ext C
      rw [an_ap, an_ap]
      refine if_congr Iff.rfl rfl (sub_eq_zero.1 (by_contra fun z => ?_))
      rw [← PiLp.sub_apply, ← map_sub] at z
      obtain ⟨π, k⟩ := V_supp z
      have m : π x = y := mem_gr.1 (k ▸ mem_insert_self (x, y) C)
      rw [← k, map_sub, PiLp.sub_apply, V_trb, V_trb, e _ (by cases b <;> exact m), sub_self] at z
      exact z rfl, neg_smul, neg_smul, one_smul, one_smul, add_neg_cancel] at this
    exact add_neg_eq_zero.1 (by simpa using this)
  simp only [dc_eq a, dc_eq a', ap, g, ← map_sub, sub_sub_sub_cancel_right]
theorem row_norm (o : ∀ D, φ D ≠ 0 → Mt univ univ D ∧ val b x D ≠ none) : ∑ y, ‖an (pair b x y) φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  simp only [an_norm, pj_norm]
  rw [sum_comm, reg_norm]
  refine sum_congr rfl fun D _ => ?_
  by_cases z : φ D = 0
  · simp [z]
  obtain ⟨y, k⟩ := Option.ne_none_iff_exists'.1 (o D z).2
  rw [sum_eq_single y (fun y' _ n => if_neg fun c => n (pair_uniq (o D z).1 (val_mem k) c)) (by simp), if_pos (val_mem k)]
def sl (h : A × Rc X → ℂ) (a : A) : H X := WithLp.toLp 2 fun D => h (a, D)
theorem nm_sl (h : A × Rc X → ℂ) : nm h ^ 2 = ∑ a, ‖sl h a‖ ^ 2 := by simp only [nm_sq, Fintype.sum_prod_type, reg_norm, sl]
theorem dc_none : dc none φ = φ := congrArg (WithLp.toLp 2) (swp_none _)
theorem sw_ap (Q : Call A X) (h : A × Rc X → ℂ) (a D) : (Q.sw (fun _ _ => True) *ᵥ h) (a, D) = dc (Q.ad a) (sl h a) D := bk_mv _ _ _ _
theorem pm_ap {σ : A → A} (i : Function.Injective σ) (v : A → ℂ) (a : A) : (pm σ *ᵥ v) (σ a) = v a := by
  simp [pm, mulVec, dotProduct, i.eq_iff]
theorem look_ap {B : Type} [Fintype B] {lk : A → B → Option A} (i : ∀ a a₁ a' D, lk a D = some a' → lk a₁ D = some a' → a = a₁)
    {a a' : A} {D : B} (e : lk a D = some a') (w : A × B → ℂ) : (look lk *ᵥ w) (a', D) = w (a, D) := by
  simp only [look, pk, mulVec, dotProduct, of_apply]
  rw [sum_eq_single (a, D) (fun z _ n => ?_) (by simp)]
  · simp [e]
  rw [if_neg, zero_mul]
  intro k
  obtain ⟨a₁, k1, k2⟩ := Option.map_eq_some_iff.1 k
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 k2
  exact n (Prod.ext (i _ _ _ _ k1 e) rfl)
variable {h : A × Rc X → ℂ}
theorem val_nm (v : Val t (WithLp.toLp 2 (sl h)) f) {α : ℝ} (n : Av α f) (c : 2 * t + 1 < Fintype.card X) : nm h ≤ α := by
  refine (pow_le_pow_iff_left₀ (nm0 _) n.1 two_ne_zero).1 (((nm_sl h).trans (reg_norm (WithLp.toLp 2 (sl h))).symm).trans_le
    ((v.iso c le_rfl).1.trans ?_))
  have := v.prob fun _ => True
  rw [show QueryEngine.Eng.Th (fun _ => True) (WithLp.toLp 2 (sl h)) = WithLp.toLp 2 (sl h) by ext1 w; simp [QueryEngine.Eng.Th]] at this
  rw [← this, prob, div_le_iff₀ (by positivity), ← Fintype.card_perm]
  simpa only [if_true, ← nm_sq] using n.2
/-- One query to π against one query to the compressed oracle. -/
theorem cpo_step (v : Val t (WithLp.toLp 2 (sl h)) f) (c : Core X (t + 1) δ) (δ0 : 0 ≤ δ) (l : 2 * (t + 1) + 1 < Fintype.card X)
    (Q : Call A X) {lk : A → Rc X → Option A} (r : Q.Reads lk) : ∃ h', Val (t + 1) (WithLp.toLp 2 (sl h')) (fun π => Q.real π *ᵥ f π) ∧
      nm (Q.sw (fun _ _ => True) *ᵥ h' - look lk *ᵥ (Q.sw (fun _ _ => True) *ᵥ h)) ≤ δ * (nm h' + nm h) ∧
      On (fun z => Mt univ univ z.2 ∧ (rest (Q.ad z.1) z.2).card ≤ t) (look lk *ᵥ (Q.sw (fun _ _ => True) *ᵥ h)) := by
  have hm : ∀ a, Harm t (sl h a) := fun a => ⟨v.on a, v.nul a⟩
  have hm' : ∀ a, Harm (t + 1) (sl h a) := fun a => ⟨(v.on a).mono (by omega), v.nul a⟩
  set u := look lk *ᵥ (Q.sw (fun _ _ => True) *ᵥ h) with hu
  have u1 : ∀ a, Q.ad a = none → sl u a = sl h a := fun a e => by
    ext D; exact (look_ap r.inj (r.off a D e) _).trans (by rw [sw_ap, e, dc_none])
  have u2 : ∀ a b x y D, Q.ad a = some (b, x) → val b x D = some y → u (Q.act a y, D) = dc (some (b, x)) (sl h a) D :=
    fun a b x y D e k => (look_ap r.inj (r.has a D _ y e k) _).trans (by rw [sw_ap, e])
  have u3 : ∀ a b x D, Q.ad a = some (b, x) → u (a, D) ≠ 0 →
      Mt univ univ D ∧ val b x D ≠ none ∧ (rest (some (b, x)) D).card < t + 1 := fun a b x D e z => by
    obtain ⟨⟨a₁, D₁⟩, k, k'⟩ := mv_nz z
    obtain ⟨a₂, k1, k2⟩ := Option.map_eq_some_iff.1 (pk_nz k)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 k2
    rw [sw_ap, ← r.fix _ _ _ k1, e] at k'
    exact dc_on (hm _) k'
  have u4 : On (fun z => Mt univ univ z.2 ∧ (rest (Q.ad z.1) z.2).card ≤ t) u := fun ⟨a, D⟩ z => by
    obtain e | ⟨⟨b, x⟩, e⟩ := Option.eq_none_or_eq_some (Q.ad a)
    · have := v.on a D ((congrArg (· D) (u1 a e)).symm.trans_ne z)
      exact ⟨this.1, (rest_card _ _).1.trans (Nat.lt_succ_iff.1 this.2)⟩
    · exact ⟨(u3 _ _ _ _ e z).1, e ▸ Nat.lt_succ_iff.1 (u3 _ _ _ _ e z).2.2⟩
  have u5 : ∀ π a b x, Q.ad a = some (b, x) → V univ univ (sl u (Q.act a (answer π (b, x)))) (gr π) = V univ univ (sl h a) (gr π) :=
    fun π a b x e => by
    rw [← dc_V (b := b) (x := x) (hm a), V_ap, V_ap]
    refine sum_congr rfl fun D _ => if_ctx_congr Iff.rfl (fun k => congrArg _ ?_) fun _ => rfl
    cases g : val b x D with
    | none =>
      exact (by_contra fun z => (u3 _ b x D ((Q.fix _ _).trans e) z).2.1 g : u _ = 0).trans
        (by_contra fun z => (dc_on (hm a) z).2.1 g : dc _ _ D = 0).symm
    | some y =>
      have := mem_gr.1 (k.2 (val_mem g))
      obtain rfl : answer π (b, x) = y := by cases b; exacts [this, (Equiv.symm_apply_eq _).2 this.symm]
      exact u2 _ _ _ _ _ e g
  have ex : ∀ a, ∃ χ, Harm (t + 1) χ ∧ V univ univ χ = V univ univ (sl u a) ∧ (Q.ad a = none → χ = sl h a) := fun a => by
    by_cases e : Q.ad a = none
    · exact ⟨_, hm' a, by rw [u1 a e], fun _ => rfl⟩
    obtain ⟨χ, p⟩ := reach rfl (t + 1 + 1) (sl u a) fun D z => ⟨(u4 _ z).1, by
      have := (u4 _ z).2; have := (rest_card (Q.ad a) D).2; dsimp only at *; omega⟩
    exact ⟨χ, ⟨p.1, p.2.1⟩, p.2.2, fun k => absurd k e⟩
  choose χ c1 c2 c3 using ex
  refine ⟨fun z => χ z.1 z.2, ⟨fun a => (c1 a).1, fun a => (c1 a).2, fun π a' => ?_⟩, ?_, u4⟩
  · obtain ⟨a, rfl⟩ := Finite.injective_iff_surjective.1 (Q.real_inj π) a'
    rw [Call.real, pm_ap (Q.real_inj π), ← v.rep]
    show V univ univ (χ _) _ = V univ univ (sl h a) _
    obtain e | ⟨⟨b, x⟩, e⟩ := Option.eq_none_or_eq_some (Q.ad a) <;> simp only [e, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some, c2]
    exacts [by rw [u1 a e], u5 _ _ _ _ e]
  choose E e1 e2 using c.err l δ0
  let σ := fun y => Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (Q.mv_inj y))
  let Er := fun (q : Option (Bool × X)) (φ : H X) y => (q.map fun q => E q.1 q.2 φ y).getD 0
  have er : ∀ q φ, Harm (t + 1) φ → ∑ y, ‖Er q φ y‖ ^ 2 ≤ δ ^ 2 * ‖φ‖ ^ 2 := fun q φ a => by
    obtain _ | q := q
    exacts [by simp only [Er]; simp; positivity, e1 _ _ φ a]
  let x1 : Reg (A × X) (H X) := WithLp.toLp 2 fun z => Er (Q.ad z.1) (χ z.1) z.2
  let x2 : Reg (A × X) (H X) := WithLp.toLp 2 fun z => Er (Q.ad z.1) (sl h ((σ z.2).symm z.1)) z.2
  have n1 : ‖x1‖ ≤ δ * nm fun z : A × Rc X => χ z.1 z.2 := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg δ0 (nm0 _)) two_ne_zero, mul_pow, nm_sl, mul_sum, reg_norm,
      Fintype.sum_prod_type]
    exact sum_le_sum fun a _ => er (Q.ad a) (χ a) (c1 a)
  have n2 : ‖x2‖ ≤ δ * nm h := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg δ0 (nm0 _)) two_ne_zero, mul_pow, nm_sl, mul_sum, reg_norm,
      Fintype.sum_prod_type_right]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun a _ => er (Q.ad a) _ (hm' a))
    rw [sum_comm (f := fun a y => ‖Er (Q.ad a) (sl h a) y‖ ^ 2)]
    refine sum_congr rfl fun y _ => ((σ y).sum_comp _).symm.trans (sum_congr rfl fun a _ => ?_)
    simp only [x2, Equiv.symm_apply_apply]
    rw [show Q.ad (σ y a) = Q.ad a from Q.mv_ad y a]
  refine le_trans (le_of_eq ?_) ((norm_sub_le x1 x2).trans ((add_le_add n1 n2).trans_eq (mul_add _ _ _).symm))
  rw [← sq_eq_sq₀ (nm0 _) (norm_nonneg _), nm_sl, reg_norm (x1 - x2), Fintype.sum_prod_type]
  refine sum_congr rfl fun a' _ => ?_
  rw [show sl (Q.sw (fun _ _ => True) *ᵥ (fun z : A × Rc X => χ z.1 z.2) - u) a' = dc (Q.ad a') (χ a') - sl u a' by
    ext D; exact congrArg (· - u (a', D)) (sw_ap Q (fun z : A × Rc X => χ z.1 z.2) a' D)]
  obtain e | ⟨⟨b, x⟩, e⟩ := Option.eq_none_or_eq_some (Q.ad a')
  · simp [x1, x2, Er, e, dc_none, c3 a' e, u1 a' e]
  rw [e, ← row_norm (b := b) (x := x) fun D z => by
    by_cases k : u (a', D) = 0
    · exact (dc_on (c1 a') fun k' => z (by simp [k', sl, k])).imp_right And.left
    · exact (u3 _ _ _ _ e k).imp_right And.left]
  refine sum_congr rfl fun y _ => ?_
  obtain ⟨a, rfl⟩ := (σ y).surjective a'
  have ea : Q.ad a = some (b, x) := (Q.mv_ad y a).symm.trans e
  have sa : σ y a = Q.act a y := if_neg (by simp [ea])
  have := e2 b x (χ (σ y a)) (sl h a) y (c1 _) (hm' a) fun π k => by rw [c2, sa, ← k, u5 _ _ _ _ ea]
  simp only [x1, x2, PiLp.sub_apply, Equiv.symm_apply_apply, Er, e, Option.map_some, Option.getD_some, ← this, map_sub]
  congr 3
  ext C
  rw [an_ap, an_ap]
  refine if_congr Iff.rfl rfl ?_
  by_cases m : Mt univ univ (insert (pair b x y) C)
  · rw [sa]; exact u2 _ _ _ _ _ ea (val_of m (mem_insert_self _ _))
  · exact (by_contra fun z => m (u3 _ b x _ e z).1 : u _ = 0).trans (by_contra fun z => m (dc_on (hm a) z).1 : dc _ _ _ = 0).symm
theorem core_del (c : 2 * t + 1 < Fintype.card X) : Core X t (del (Fintype.card X) t) := fun _ _ a => (core c a.1 a.2).2
end slices
theorem Call.sw_con (Q : Call A X) (ok : Rc X → X → Prop) : Con (fun _ => True) (Q.sw ok) := bk_con fun _ => swp_con (parX_wf _ _)
theorem par_near {ζ : ℝ} (z0 : 0 ≤ ζ) (z1 : ζ ≤ 1 / 2) (z : ∀ C b, Mt univ univ C → C.card ≤ t →
      (1 - ζ) * (univ.filter fun y => val b y C = none).card ≤ (univ.filter fun y => val b y C = none ∧ ok C y).card)
    (q : Option (Bool × X)) :
    Near (fun D => Mt univ univ D ∧ (rest q D).card ≤ t) (swp (parX ok q)) (swp (parR q)) (1.5 * √ζ) := fun w o => by
  have := swp_near (fun b => b) (parX_wf ok q) (parX_wf (fun _ _ => True) q) (S := fun D => Mt univ univ D ∧ (rest q D).card ≤ t)
    (fun D C k => by simp [parX_mt k, parX_rest k]) (fun _ _ _ _ k => k) (fun D C _ k => ?_)
    (fun D C s k ne => ⟨C, ?_, rfl, ?_⟩) z0 z1 w o
  · rwa [← mulVec_mulVec, ← mulVec_mulVec, pk_one, pk_one] at this
  all_goals obtain _ | ⟨b, x⟩ := q
  · exact nomatch k
  · obtain ⟨y, p⟩ := parX_iff.1 k; exact parX_iff.2 ⟨y, p.1, p.2.1, p.2.2.1, trivial⟩
  · exact nomatch mem_kids.1 ne.choose_spec
  · cases p : parR (some (b, x)) D <;> simp only [p, Option.getD_none, Option.getD_some] at k <;> subst k
    exacts [s, ⟨(parX_mt p).2, by rw [(parX_rest p).2, ← (parX_rest p).1]; exact s.2⟩]
  · exact nomatch mem_kids.1 ne.choose_spec
  · have m := kids_ne.1 ne
    have : C.card ≤ t := by
      cases p : parR (some (b, x)) D <;> simp only [p, Option.getD_none, Option.getD_some] at k <;> subst k
      exacts [by simpa [rest, m.2] using s.2, (parX_rest p).1 ▸ s.2]
    simpa only [parX_kids m.1 m.2, and_true] using z C (!b) m.1 this
/-- One query, given the constant δ of the decompression. -/
theorem Rel.call' {δ α : ℝ} (r : Rel t ε f ψ) (n : Av α f) (h : 2 * (t + 1) + 1 < Fintype.card X) (c : Core X (t + 1) δ)
    (δ0 : 0 ≤ δ) (Q : Call A X) {lk : A → Rc X → Option A} (l : Q.Reads lk) {ζ : ℝ} (z0 : 0 ≤ ζ) (z1 : ζ ≤ 1 / 2)
    (z : ∀ C b, Mt univ univ C → C.card ≤ t →
      (1 - ζ) * (univ.filter fun y => val b y C = none).card ≤ (univ.filter fun y => val b y C = none ∧ ok C y).card) :
    Rel (t + 1) (ε + (2 * δ + 3 * √ζ) * α) (fun π => Q.real π *ᵥ f π) ((Q.sw ok * look lk * Q.sw ok) *ᵥ ψ) := by
  obtain ⟨g, v, e⟩ := r
  obtain ⟨g', v', a, o⟩ := cpo_step v c δ0 h Q l
  have n0 := val_nm v n (by omega)
  have n1 := val_nm v' (n.con fun π => (uni_gram (Q.real_uni π)).con _ fun _ _ => trivial) h
  have nr : Near (fun z => Mt univ univ z.2 ∧ (rest (Q.ad z.1) z.2).card ≤ t) (Q.sw ok) (Q.sw fun _ _ => True) (1.5 * √ζ) :=
    bk_near (by positivity) fun a => par_near z0 z1 z (Q.ad a)
  have lc := look_con l.inj
  have tr : ∀ {B : Type} (v : B → ℂ), On (fun _ => True) v := fun _ _ _ => trivial
  have og : On (fun z => Mt univ univ z.2 ∧ (rest (Q.ad z.1) z.2).card ≤ t) g := fun z k =>
    ⟨(v.on z.1 z.2 k).1, (rest_card _ _).1.trans (Nat.lt_succ_iff.1 (v.on z.1 z.2 k).2)⟩
  refine ⟨g', v', ?_⟩
  set K := Q.sw fun _ _ => True with hK
  have kk : K *ᵥ (K *ᵥ g') = g' := by
    ext ⟨a, D⟩; simp only [hK, Call.sw, bk_mv, show ∀ M : Matrix (Rc X) (Rc X) ℂ, ∀ w, (fun b => (M *ᵥ w) b) = M *ᵥ w from fun _ _ => rfl,
      swp_swp (parX_wf _ _)]
  have b1 : nm (g' - K *ᵥ (look lk *ᵥ (K *ᵥ g))) ≤ δ * (2 * α) := by
    rw [← congrArg (· - _) kk, ← mulVec_sub]
    exact (Q.sw_con _ _ (tr _)).trans (a.trans (mul_le_mul_of_nonneg_left (by linarith) δ0))
  have b2 := (nr.symm _ o).trans (mul_le_mul_of_nonneg_left ((lc _ (tr _)).trans ((Q.sw_con _ _ (tr _)).trans n0)) (by positivity))
  have b3 : nm (Q.sw ok *ᵥ (look lk *ᵥ (K *ᵥ g)) - Q.sw ok *ᵥ (look lk *ᵥ (Q.sw ok *ᵥ ψ))) ≤ 1.5 * √ζ * α + ε := by
    rw [← mulVec_sub, ← mulVec_sub]
    refine (Q.sw_con _ _ (tr _)).trans ((lc _ (tr _)).trans ((nm_tri _ (Q.sw ok *ᵥ g) _).trans (add_le_add
      ((nr.symm _ og).trans (mul_le_mul_of_nonneg_left n0 (by positivity))) ?_)))
    rw [← mulVec_sub]; exact (Q.sw_con _ _ (tr _)).trans e
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  linarith [nm_tri g' (K *ᵥ (look lk *ᵥ (K *ᵥ g))) (Q.sw ok *ᵥ (look lk *ᵥ (Q.sw ok *ᵥ ψ))),
    nm_tri (K *ᵥ (look lk *ᵥ (K *ᵥ g))) (Q.sw ok *ᵥ (look lk *ᵥ (K *ᵥ g))) (Q.sw ok *ᵥ (look lk *ᵥ (Q.sw ok *ᵥ ψ)))]
/-- One query, with Lemma 14: on records of size at most t, ok leaves out at most a ζ fraction of the free answers. -/
theorem Rel.call {α : ℝ} (r : Rel t ε f ψ) (n : Av α f) (h : 2 * (t + 1) + 1 < Fintype.card X) (Q : Call A X)
    {lk : A → Rc X → Option A} (l : Q.Reads lk) {ζ : ℝ} (z0 : 0 ≤ ζ) (z1 : ζ ≤ 1 / 2)
    (z : ∀ C b, Mt univ univ C → C.card ≤ t →
      (1 - ζ) * (univ.filter fun y => val b y C = none).card ≤ (univ.filter fun y => val b y C = none ∧ ok C y).card) :
    Rel (t + 1) (ε + (2 * del (Fintype.card X) (t + 1) + 3 * √ζ) * α) (fun π => Q.real π *ᵥ f π) ((Q.sw ok * look lk * Q.sw ok) *ᵥ ψ) :=
  r.call' n h (core_del h) (QueryEngine.IdealPermModel.del0 _ _) Q l z0 z1 z
/-- An exact purification on records. -/
theorem Rel.pure {α : ℝ} (r : Rel t ε f ψ) (n : Av α f) (h : 2 * t + 1 < Fintype.card X) : ∃ g : A × Rc X → ℂ,
    (∀ a a', ∑ D, g (a, D) * star (g (a', D)) = (∑ π, f π a * star (f π a')) / Fintype.card (Equiv.Perm X)) ∧
    nm (g - ψ) ≤ ε + t / (Fintype.card X - 2 * t) / 2 * α := by
  open QueryEngine.IdealPermModel in
  obtain ⟨g, v, e⟩ := r
  let K : Submodule ℂ (H X) :=
    { carrier := {φ | Harm t φ}
      add_mem' := fun a b => ⟨a.1.add b.1, a.2.add b.2⟩
      zero_mem' := ⟨fun _ z => absurd rfl z, by simp, by simp⟩
      smul_mem' := fun c _ a => ⟨a.1.smul c, a.2.smul c⟩ }
  let J : K →ₗ[ℂ] H X := V univ univ ∘ₗ K.subtype
  have s := (pos_gram' (E := K) (F := H X) J).sym
  obtain ⟨G, p⟩ := exists_fn s fun σ => ((√σ : ℝ) : ℂ)
  set η : ℝ := t / (Fintype.card X - 2 * t) with hη
  have sp : ∀ i, 1 ≤ el s i ∧ el s i ≤ 1 + η := fun i => by
    have := iso (t := t) rfl (by rw [card_univ]; omega) _ le_rfl _ (eb s i).2.1 (eb s i).2.2
    rw [show ‖(eb s i : H X)‖ ^ 2 = 1 from eb_norm s i, mul_one, card_univ] at this
    rwa [el_eq, ev_gram']
  have gg : G * G = J† ∘ₗ J := (eb s).toBasis.ext fun i => by
    rw [OrthonormalBasis.coe_toBasis, Module.End.mul_apply, p _ _ (eb_eig s i), map_smul, p _ _ (eb_eig s i), eb_eig s i, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [(sp i).1])]
  have η0 : 0 ≤ η := div_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast (by omega)))
  have cl : ∀ u : K, ‖G u - u‖ ^ 2 ≤ (η / 2) ^ 2 * ‖u‖ ^ 2 := fun u => by
    have q : IsFn (J† ∘ₗ J) (fun σ => ((√σ - 1 : ℝ) : ℂ)) (G - 1) := fun σ w k => by
      rw [LinearMap.sub_apply, p σ w k]; simp [sub_smul]
    refine (q.norm s u).trans_le ?_
    rw [← sum_co s, mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (co_nonneg _ _ _)
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have := Real.one_le_sqrt.2 (sp i).1
    have : √(el s i) ≤ 1 + η / 2 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [(sp i).2]⟩
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  let u : A → K := fun a => ⟨sl g a, v.on a, v.nul a⟩
  refine ⟨fun z => (G (u z.1) : H X) z.2, fun a a' => ?_, (nm_tri _ g _).trans (add_comm ε _ ▸ add_le_add ?_ e)⟩
  · have k : ⟪G (u a'), G (u a)⟫_ℂ = ⟪J (u a'), J (u a)⟫_ℂ := by
      rw [QueryEngine.fn_sym s p, ← Module.End.mul_apply, gg, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    refine Eq.trans ?_ (k.trans ?_)
    · simp [Submodule.coe_inner, PiLp.inner_apply]
    rw [PiLp.inner_apply, ← sum_subset (subset_univ (univ.image gr)) fun π _ n => by
      rw [show J (u a) π = 0 from by_contra fun z => n (mem_image.2 ((V_supp z).imp fun σ e => ⟨mem_univ σ, e⟩)), inner_zero_right],
      sum_image fun σ _ σ' _ e => Equiv.ext fun x => (mem_gr (e := (x, σ' x))).1 (e ▸ mem_gr.2 rfl), sum_div]
    refine sum_congr rfl fun π _ => ?_
    rw [show J (u a) (gr π) = _ from v.rep π a, show J (u a') (gr π) = _ from v.rep π a', Fintype.card_perm, RCLike.inner_apply, map_mul,
      Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, ← sq, QueryEngine.IdealPermModel.wt, inv_sqrt_sq' (Nat.cast_nonneg _), div_eq_inv_mul]
    simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (val_nm v n h) (by positivity))
  rw [← pow_le_pow_iff_left₀ (nm0 _) (mul_nonneg (by positivity) (nm0 _)) two_ne_zero, mul_pow, nm_sl, nm_sl, mul_sum]
  exact sum_le_sum fun a _ => cl (u a)

end SpongeIndiff

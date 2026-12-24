import Indifferentiability.Isometry
/-! Proposition 20: one primitive query. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
noncomputable section
namespace SpongeIndiff
open QueryEngine.IdealPermModel (Rc Mt)

variable {R C : Type} [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {ℓ : ℕ} [NeZero ℓ]
/-- The simulator's compression and lookup when F is held in the cells. -/
def parS (q : Addr R C) (i : Ideal R C ℓ) : Option (Ideal R C ℓ) :=
  match case (Kof i.2) i.1 q with
  | .node w κ _ => (parK w (some κ) i.2).map (i.1, ·)
  | .const _ => none
  | .fwd x => (parF x i.1).map (·, i.2)
  | .bwd y => (parB y i.1).map (·, i.2)
def valS (q : Addr R C) (i : Ideal R C ℓ) : Option (R × C) :=
  match case (Kof i.2) i.1 q with
  | .node w _ m => (i.2 w).map fun c => (m + c.1, (c.2 c.1).getD 0)
  | .const y => some y
  | .fwd x => some ((i.1 x).getD 0)
  | .bwd y => some ((least (i.1 · = some y)).getD 0)
/-- The lookup of the intermediate oracle; an empty cell on the tree removes the state. -/
def valH (ℓ : ℕ) : Addr R C → Rc (R × C) → Option (R × C)
  | none, _ => some 0
  | some (b, x), D => (val b x D).elim (if b = false ∧ Rooted ℓ D x then none else some 0) some
/-- The compression when the least match is α, and the string that is read. -/
def parA : Addr R C → Option (Str R ℓ × R) → Ideal R C ℓ → Option (Ideal R C ℓ)
  | none, _, _ => none
  | some (false, x), some (w, ρ), i => (parK (w.push (x.1 + ρ)) (some x.2) i.2).map (i.1, ·)
  | some (false, x), none, i => if x.2 = 0 then (parK (.one x.1) (some x.2) i.2).map (i.1, ·) else (parF x i.1).map (·, i.2)
  | some (true, y), some (w, _), i => w.up.bind fun v => (parK v (some y.2) i.2).map (i.1, ·)
  | some (true, y), none, i => (parB y i.1).map (·, i.2)
def tgt : Addr R C → Option (Str R ℓ × R) → Option (Str R ℓ)
  | some (false, x), some (w, ρ) => some (w.push (x.1 + ρ))
  | some (false, x), none => if x.2 = 0 then some (.one x.1) else none
  | some (true, _), some (w, _) => w.up
  | _, _ => none
def ovB (q : Addr R C) (α : Option (Str R ℓ × R)) : Str R ℓ → Option Bool :=
  (tgt q α).elim (ovA α) fun w => Function.update (ovA α) w (some true)
variable {q : Addr R C} {α : Option (Str R ℓ × R)} {i e : Ideal R C ℓ} {D E : Rc (R × C)} {t : ℕ} {x y s : R × C} {w : Str R ℓ} {ρ m : R}
  {v : List R} {ov : Str R ℓ → Option Bool}
theorem parS_eq (q : Addr R C) (i : Ideal R C ℓ) : parS q i = parA q (hit (Kof i.2) q) i := by
  unfold parS case
  generalize hit (Kof i.2) q = α
  obtain _ | ⟨_ | _, x⟩ := q <;> obtain _ | ⟨w, ρ⟩ := α <;> simp only [parA]
  · by_cases h : x.2 = 0 <;> simp [h]
  · by_cases h : ∃ x' x'', x' ≠ x'' ∧ i.1 x' = some x ∧ i.1 x'' = some x
    · rw [if_pos h, parB, if_pos h]; rfl
    · rw [if_neg h]
  · cases w.up <;> rfl
theorem hit_congr {K K' : KTab R C ℓ} {b : Bool} (h : ∀ p, K p = some x.2 ↔ K' p = some x.2) : hit K (some (b, x)) = hit K' (some (b, x)) := by
  cases b <;> simp only [hit, h]
theorem parK_hit {κ : C} {i e : Str R ℓ → Cell R C} (h : parK w (some κ) i = some e) (p : Str R ℓ × R) :
    Kof i p = some κ ↔ Kof e p = some κ := by
  simp only [parK, parC, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨_, ⟨c, h1, κ', h2, h3⟩, rfl⟩ := h
  split_ifs at h3 with n
  obtain rfl := Option.some.inj h3
  by_cases a : p.1 = w
  · by_cases b : p.2 = c.1
    · simp only [Kof, a, b, h1, Function.update_self, Option.bind_some, h2]; simpa using n
    · simp [Kof, a, h1, Function.update_of_ne b]
  · simp [Kof, Function.update_of_ne a]
theorem parA_hit (h : parA q α i = some e) : hit (Kof i.2) q = hit (Kof e.2) q := by
  obtain _ | ⟨_ | _, x⟩ := q <;> obtain _ | ⟨w, ρ⟩ := α <;> simp only [parA, reduceCtorEq] at h
  · split_ifs at h <;> obtain ⟨a, k, rfl⟩ := Option.map_eq_some_iff.1 h
    exacts [hit_congr (parK_hit k), rfl]
  · obtain ⟨a, k, rfl⟩ := Option.map_eq_some_iff.1 h; exact hit_congr (parK_hit k)
  · obtain ⟨a, k, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, k, rfl⟩ := Option.map_eq_some_iff.1 h; exact hit_congr (parK_hit k)
theorem parA_wf (q : Addr R C) (α : Option (Str R ℓ × R)) : WF (parA q α) := by
  obtain _ | ⟨_ | _, x⟩ := q <;> obtain _ | ⟨w, ρ⟩ := α
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · by_cases h : x.2 = 0
    · intro b e; simp only [parA, if_pos h]; exact wf_right (parK_wf _ _) b e
    · intro b e; simp only [parA, if_neg h]; exact wf_left (parF_wf _) b e
  · exact wf_right (parK_wf _ _)
  · exact wf_left (parB_wf _)
  · intro b e; simp only [parA]; cases w.up
    exacts [fun _ => rfl, wf_right (parK_wf _ _) b e]
theorem parS_wf (q : Addr R C) : WF (parS q : Ideal R C ℓ → _) := fun b e h => by
  rw [parS_eq] at h ⊢; rw [← parA_hit h]; exact parA_wf _ _ b e h
theorem kof_pair (g : GTab R C ℓ) (w : Str R ℓ) (ρ : R) (κ : C) : Kof (fun w => io (g w)) (w, ρ) = some κ ↔ g w = some (ρ, κ) := by
  rcases h : g w with _ | ⟨a, b⟩
  · simp [Kof, io, h]
  · by_cases c : ρ = a
    · simp [Kof, io, h, c]
    · simp [Kof, io, h, Function.update_of_ne c, Ne.symm c]
theorem hitD_fwd (h : hitD (some (false, x)) D = some (w, ρ)) : x.2 ≠ 0 ∧ w.1.length < ℓ ∧ node D w.1 = some (ρ, x.2) := by
  simp only [hitD, hit] at h
  split_ifs at h with c
  exact ⟨c, (least_some h).1, (kof_pair _ _ _ _).1 (least_some h).2⟩
theorem hitD_off (n : x.2 ≠ 0) (h : hitD (ℓ := ℓ) (some (false, x)) D = none) : ¬ Rooted ℓ D x := fun ⟨u, s, a, b, c⟩ => by
  simp only [hitD, hit, if_neg n] at h
  obtain _ | ⟨m, u⟩ := u
  · obtain rfl := Option.some.inj b; exact n c.symm
  · exact least_none.1 h (⟨m :: u, by simp, a.le⟩, s.1) ⟨a, (kof_pair _ _ _ _).2 (by rw [← c]; exact b)⟩
theorem hitD_bwd (h : hitD (some (true, y)) D = some (w, ρ)) : node D w.1 = some y := by
  simp only [hitD, hit, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, h, rfl, -⟩ := h
  have := least_some h
  exact (kof_pair _ _ _ _).1 this
theorem hitD_bnone (h : hitD (ℓ := ℓ) (some (true, y)) D = none) (w : Str R ℓ) : node D w.1 ≠ some y := fun k => by
  simp only [hitD, hit, Option.map_eq_none_iff] at h
  exact least_none.1 h w ((kof_pair _ _ _ _).2 k)
/-- The query does not change which node matches. -/
theorem hitD_keep (c : CF ℓ D) (h : parH q D = some E) : hitD (ℓ := ℓ) q D = hitD q E := by
  obtain _ | ⟨_ | _, x⟩ := q
  · rfl
  · by_cases z : x.2 = 0
    · simp [hitD, hit, z]
    have c' := (cf_cl _ _ _ h).1 c
    simp only [hitD, hit, if_neg z]
    refine least_congr fun ⟨w, ρ⟩ => and_congr_right fun l => ?_
    rw [kof_pair, kof_pair]
    have k : node D w.1 = some (ρ, x.2) ∨ node E w.1 = some (ρ, x.2) → node D w.1 = node E w.1 := fun n =>
      node_keep c l h n rfl l.le fun e => by simpa using congrArg List.length e
    exact ⟨fun n => (k (Or.inl n)).symm.trans n, fun n => (k (Or.inr n)).trans n⟩
  · exact hit_congr fun ⟨w, ρ⟩ => by rw [kof_pair, kof_pair]; exact (node_keep_inv c h w.2.2).congr_left
theorem cl_node (l : v.length < ℓ) : Cl (parH (some (false, s + (m, 0))))
    fun D => CF ℓ D ∧ (rest (some (false, s + (m, 0))) D).card ≤ t ∧ node D v = some s := fun D E h => by
  have k : CF ℓ D → node D v = some s ∨ node E v = some s → node D v = node E v := fun c n =>
    node_keep c l h n (by simp) l.le fun e => by simpa using congrArg List.length e
  beta_reduce
  rw [(parX_rest h).1, (parX_rest h).2, ← cf_cl _ _ _ h]
  exact and_congr_right fun c => and_congr_right fun _ => ⟨fun n => (k c (Or.inl n)).symm.trans n, fun n => (k c (Or.inr n)).trans n⟩
theorem TG_con (ov : Str R ℓ → Option Bool) : Con (fun x => PC x.2) (TG ov : Matrix (Ideal R C ℓ) _ ℂ) := bk_con fun _ => (TT_gram ov).con
theorem unf_keeps (S : Rc (R × C) → Prop) : Keeps S (fun x => PC x.2) (pk fun D => some (unf ℓ D)) :=
  keeps_of fun D _ _ z => Option.some.inj (pk_nz z) ▸ unf_pc D
theorem cl_G (w : Str R ℓ) : Cl (parG w) fun g : GTab R C ℓ => PC g ∧ ∀ u, w.up = some u → g u ≠ none := fun g g' a => by
  simp only [parG, Option.map_eq_some_iff] at a
  obtain ⟨o, a, rfl⟩ := a
  split_ifs at a with n
  obtain ⟨y, a', rfl⟩ := Option.map_eq_some_iff.1 a
  have ne : ∀ u, w.up = some u → u ≠ w := fun u a b => by
    have := congrArg List.length (up_iff.1 a)
    have := List.length_pos_iff.2 w.2.1
    rw [b] at *; simp at *; omega
  refine ⟨fun ⟨c, d⟩ => ⟨fun u u' b f => ?_, fun u b => by rw [Function.update_of_ne (ne u b)]; exact d u b⟩,
    fun ⟨c, d⟩ => ⟨fun u u' b f => ?_, fun u b => by have := d u b; rwa [Function.update_of_ne (ne u b)] at this⟩⟩
  · have uw : u ≠ w := fun k => f (k ▸ Function.update_self _ _ _)
    rw [Function.update_of_ne uw] at f
    rw [Function.update_of_ne fun k : u' = w => n ⟨u, k ▸ b, f⟩]; exact c u u' b f
  · by_cases k : u' = w
    · rw [k, a']; simp
    by_cases uw : u = w
    · have := d u' (uw ▸ b); rwa [Function.update_of_ne k] at this
    · have := c u u' b (by rwa [Function.update_of_ne uw]); rwa [Function.update_of_ne k] at this
/-- Decompressing the cell of w = m :: v turns U' into U there. -/
theorem T_node (z : zeta C t ≤ 1 / 2) (l : v.length < ℓ) (e : w.1 = m :: v) (h : ov w = none) (p : ∀ u, w.up = some u → ov u ≠ none) :
    Near (fun D => CF ℓ D ∧ (rest (some (false, s + (m, 0))) D).card ≤ t ∧ node D v = some s) (T ov : Matrix (Ideal R C ℓ) _ ℂ)
      (T (Function.update ov w (some false)) * swp (parH (some (false, s + (m, 0))))) (1.5 * √(zeta C t)) := by
  have k : Keeps (fun D => CF ℓ D ∧ (rest (some (false, s + (m, 0))) D).card ≤ t ∧ node D v = some s)
      (fun x => PC x.2 ∧ ∀ u, w.up = some u → x.2 u ≠ none) (pk fun D => some (unf ℓ D)) := keeps_of fun D _ c z =>
    Option.some.inj (pk_nz z) ▸ ⟨unf_pc D, fun u a => by
      rw [up_iff, e] at a; show node D u.1 ≠ none; rw [← a, List.tail_cons, c.2.2]; simp⟩
  have g := cl_G (C := C) w
  have := (file_node (s := s) z l e).symm.left ((TG_con (Function.update ov w (some false))).mono fun _ c => c.1)
    ((bk_keeps fun _ => swp_keeps (parG_wf w) g).mul k) (k.mul (swp_keeps (parX_wf _ _) (cl_node l)))
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, TG, bk_mul, TT_G h p] at this
theorem two_le (z : zeta C t ≤ 1 / 2) : 2 ≤ Fintype.card C := by
  have p : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  rw [zeta, div_le_iff₀ p] at z
  have : (2 : ℝ) ≤ Fintype.card C := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  exact_mod_cast this
theorem K_T {S : Rc (R × C) → Prop} {M : Matrix _ _ ℂ} {c : ℝ} (c2 : 2 ≤ Fintype.card C) (κ : C) (s : ∀ D, S D → Mt univ univ D)
    (h : Near S (T ov : Matrix (Ideal R C ℓ) _ ℂ) (T (Function.update ov w (some false)) * M) c) :
    Near S (swp (fun i : Ideal R C ℓ => (parK w (some κ) i.2).map (i.1, ·)) * T ov) (T (Function.update ov w (some true)) * M)
      (1.5 * (√(Fintype.card C))⁻¹ + c) := by
  rw [swp_bk fun _ => parK w (some κ)]
  refine ((bk_near (T := fun _ => True) (by positivity) fun _ => K_near c2 w κ).right (by positivity) (fun _ _ _ _ => trivial)
    ((T_gram ov).con.mono s)).trans ?_
  have := h.left' (bk_con fun _ : OTab R C => swp_con (parK_wf w (none : Option C)))
  rwa [T, T, ← Matrix.mul_assoc _ _ M, ← Matrix.mul_assoc _ (TG (Function.update _ _ _)), TG, TG, bk_mul _ fun _ => TT (Function.update _ _ _),
    K_TT (Function.update_self _ _ _), Function.update_idem] at this
theorem O_T {S : Rc (R × C) → Prop} {M : Matrix _ _ ℂ} {c : ℝ} {p : OTab R C → Option (OTab R C)}
    (h : Near S (pk (fun D => some (unf ℓ D)) * M) (lft (swp p) * pk fun D => some (unf ℓ D)) c) :
    Near S (swp (fun i : Ideal R C ℓ => (p i.1).map (·, i.2)) * T ov) (T ov * M) c := by
  have := h.symm.left (TG_con ov) ((lft_keeps _ _).mul (unf_keeps S)) ((unf_keeps fun _ => True).mul fun _ _ _ _ => trivial)
  rwa [swp_lft, T, ← Matrix.mul_assoc, TG, ← bk_lft, Matrix.mul_assoc, Matrix.mul_assoc, ← TG]
theorem fix_mv {B : Type} [Fintype B] {par : B → Option B} {S : B → Prop} {v : B → ℂ} (o : On S v)
    (h : ∀ b, S b → par b = none ∧ ∀ e, par e ≠ some b) : swp par *ᵥ v = v := by
  rw [← pk_one v, mulVec_mulVec, pk_one]
  refine (mv_congr o fun b b' s => ?_).trans (pk_one v)
  rw [mul_pk, Option.elim, swp_fix (h b s).1 (h b s).2]; simp [pk, eq_comm]
/-- Step 3, the compressions. -/
theorem step_A (z : zeta C t ≤ 1 / 2) (q : Addr R C) (α : Option (Str R ℓ × R)) :
    Near (fun D => (CF ℓ D ∧ (rest q D).card ≤ t) ∧ hitD q D = α) (swp (parA q α) * T (ovA α)) (T (ovB q α) * swp (parH q))
      (1.5 * (√(Fintype.card C))⁻¹ + 1.5 * √(zeta C t)) := by
  have p1 : 0 ≤ 1.5 * (√(Fintype.card C))⁻¹ := by positivity
  have p2 : 0 ≤ 1.5 * √(zeta C t) := by positivity
  have tr : ∀ {S : Rc (R × C) → Prop} {q : Addr R C} ov, (∀ D, S D → parH q D = none ∧ ∀ E, parH q E ≠ some D) →
      Near S (T ov : Matrix (Ideal R C ℓ) _ ℂ) (T ov * swp (parH q)) 0 := fun ov h => .of_eq fun v o => by
    rw [← mulVec_mulVec, fix_mv o h]
  have nn : ∀ {S : Rc (R × C) → Prop} (M : Matrix (Ideal R C ℓ) _ ℂ), Near S (swp (fun _ => none) * M) M 0 := fun M => .of_eq fun v o => by
    rw [← mulVec_mulVec, swp_none]
  obtain _ | ⟨_ | _, x⟩ := q
  · exact ((nn _).trans (tr _ fun D _ => ⟨rfl, fun E h => by simp [parH, parX] at h⟩)).mono (fun _ h => h) (by linarith)
  · obtain _ | ⟨w, ρ⟩ := α
    · by_cases h : x.2 = 0
      · have e : (0 : R × C) + (x.1, 0) = x := Prod.ext (by simp) (by simp [h])
        have := K_T (two_le z) x.2 (fun D c => c.1.1) (T_node (ℓ := ℓ) (w := .one x.1) (ov := ovA none) (s := 0) z (v := []) NeZero.one_le rfl rfl
          fun u a => by simp [Str.up, Str.one] at a)
        rw [e] at this
        rw [show parA (some (false, x)) none = _ from funext fun i => if_pos h, ovB, tgt, if_pos h]
        exact this.mono (fun D c => ⟨c.1.1, c.1.2, rfl⟩) le_rfl
      · rw [show parA (some (false, x)) none = _ from funext fun i => if_neg h, ovB, tgt, if_neg h]
        exact (O_T (ov := ovA none) (file_fwd (ℓ := ℓ) (x := x) z)).mono (fun D c => ⟨c.1.1, c.1.2, hitD_off h c.2⟩) (le_add_of_nonneg_left p1)
    · by_cases l : w.1.length < ℓ
      swap; · intro v o; rw [show v = 0 from funext fun D => by_contra fun k => l (hitD_fwd (o D k).2).2.1]; simp [nm_zero]
      have := K_T (two_le z) x.2 (fun D c => c.1.1) (T_node (ov := ovA (some (w, ρ))) (s := (ρ, x.2)) z l (push_val l (x.1 + ρ))
        (if_neg fun k => by simpa [push_val l] using congrArg (·.1.length) (Option.some.inj k)) fun u a => by
          rw [up_iff, push_val l] at a; simp [ovA, show w = u from Subtype.ext a])
      rw [add_back (ρ, x.2) x rfl] at this
      exact this.mono (fun D c => ⟨c.1.1, c.1.2, (hitD_fwd c.2).2.2⟩) le_rfl
  · obtain _ | ⟨w, ρ⟩ := α
    · exact (O_T (ov := ovA none) (file_bwd (y := x) z)).mono (fun D c => ⟨c.1.1, c.1.2, hitD_bnone c.2⟩) (le_add_of_nonneg_left p1)
    have fx : ∀ D, (CF ℓ D ∧ (rest (some (true, x)) D).card ≤ t) ∧ hitD (some (true, x)) D = some (w, ρ) →
        parH (some (true, x)) D = none ∧ ∀ E, parH (some (true, x)) E ≠ some D := fun D c => by
      have a := hitD_bwd c.2
      rw [w.eq_cons] at a
      obtain ⟨s, b, -⟩ := Option.bind_eq_some_iff.1 a
      exact (inv_node c.1.1 (by have := w.2.2; rw [w.eq_cons] at this; exact this) b a).2
    rcases u : w.up with _ | v
    · rw [show parA (some (true, x)) (some (w, ρ)) = fun _ => none from funext fun i => by simp [parA, u], ovB, tgt, u]
      exact ((nn _).trans (tr (ovA (some (w, ρ))) fx)).mono (fun _ h => h) (by linarith)
    have n : ovA (some (w, ρ)) v = none := if_neg fun k => by
      have := congrArg List.length (up_iff.1 u)
      have := List.length_pos_iff.2 w.2.1
      rw [show w = v from Option.some.inj k] at *; simp at *; omega
    rw [show parA (some (true, x)) (some (w, ρ)) = fun i => (parK v (some x.2) i.2).map (i.1, ·) from funext fun i => by simp [parA, u], ovB, tgt, u]
    exact (K_T (w := v) (ov := ovA (some (w, ρ))) (two_le z) x.2 (fun D c => c.1.1.1) (Near.trans (.of_eq fun φ o => mv_congr o fun D i c => by
      rw [T_ap, T_ap, TT_int n _ ⟨w, u, by show node D w.1 ≠ none; rw [hitD_bwd c.2]; simp⟩]) (tr _ fx))).mono (fun _ h => h) (by linarith)
theorem Tt_mv (ov : Option (Str R ℓ × R) → Str R ℓ → Option Bool) {φ : Rc (R × C) → ℂ} (o : On (hitD q · = α) φ) :
    Tt ov q *ᵥ φ = cut (fun i : Ideal R C ℓ => hit (Kof i.2) q = α) (T (ov α) *ᵥ φ) := by
  funext i
  simp only [cut, mulVec, dotProduct, Tt, of_apply]
  split_ifs with c
  · exact sum_congr rfl fun D _ => by by_cases z : φ D = 0; exacts [by simp [z], by rw [o D z, if_pos c]]
  · exact sum_eq_zero fun D _ => by by_cases z : φ D = 0; exacts [by simp [z], by rw [o D z, if_neg c, zero_mul]]
theorem cl_rest (q : Addr R C) : Cl (parH q) fun D => CF ℓ D ∧ (rest q D).card ≤ t := fun D E h => by
  beta_reduce; rw [(parX_rest h).1, (parX_rest h).2, cf_cl _ _ _ h]
theorem step_S (z : zeta C t ≤ 1 / 2) (q : Addr R C) : Near (fun D => CF ℓ D ∧ (rest q D).card ≤ t)
    (swp (parS q) * Tt ovA q : Matrix (Ideal R C ℓ) _ ℂ) (Tt (ovB q) q * swp (parH q)) (1.5 * (√(Fintype.card C))⁻¹ + 1.5 * √(zeta C t)) := by
  have cA : ∀ α β, Cl (parA q β) fun i : Ideal R C ℓ => hit (Kof i.2) q = α := fun α β i e h => by beta_reduce; rw [parA_hit h]
  have cS : ∀ α, Cl (parS q) fun i : Ideal R C ℓ => hit (Kof i.2) q = α := fun α i e h => cA α _ i e (parS_eq q i ▸ h)
  have cH : ∀ α, Cl (parH q) fun D => (CF ℓ D ∧ (rest q D).card ≤ t) ∧ hitD (ℓ := ℓ) q D = α := fun α D E h => by
    beta_reduce; rw [← show _ ∧ _ ↔ _ ∧ _ from cl_rest q D E h]; exact and_congr_right fun c => by rw [hitD_keep c.1 h]
  have kT : ∀ ov α, Keeps (fun D => (CF ℓ D ∧ (rest q D).card ≤ t) ∧ hitD q D = α) (fun i : Ideal R C ℓ => hit (Kof i.2) q = α) (Tt ov q) :=
    fun ov α => keeps_of fun D i c n => (ite_ne_right_iff.1 n).1.trans c.2
  refine near_blocks (hitD q) (fun i => hit (Kof i.2) q) (by positivity) (fun α => (swp_keeps (parS_wf q) (cS α)).mul (kT _ α))
    (fun α => (kT _ α).mul (swp_keeps (parX_wf _ _) (cH α))) fun α φ o => le_trans ?_ (step_A z q α φ o)
  rw [← mulVec_mulVec, ← mulVec_mulVec, Tt_mv _ (o.mono fun _ c => c.2), Tt_mv _ ((swp_keeps (parX_wf _ _) (cH α) φ o).mono fun _ c => c.2),
    swp_congr (parS_wf q) (parA_wf q α) (cS α) (cA α α) (fun i c => by rw [parS_eq, c]) (v := cut _ _) fun i z => by_contra fun n => z (if_neg n),
    swp_cut (parA_wf q α) (cA α α), mulVec_mulVec, mulVec_mulVec]
  refine le_trans (le_of_eq (congrArg nm ?_)) (nm_cut (fun i => hit (Kof i.2) q = α) _)
  funext i; simp only [cut, Pi.sub_apply]; split_ifs <;> simp
/-- Step 3, the lookups. -/
theorem step_val (c : CF ℓ D) (z : Tt (ovB q) q i D ≠ 0) : valS q i = valH ℓ q D := by
  obtain ⟨h, z⟩ := ite_ne_right_iff.1 z
  rw [T_ap] at z
  obtain ⟨o, z⟩ := ite_ne_right_iff.1 z
  have k : ∀ w, tgt q (hitD q D) = some w → ∀ m : R, ((i.2 w).map fun c => (m + c.1, (c.2 c.1).getD 0))
      = (node D w.1).map fun s => (m + s.1, s.2) := fun w a m => by
    rw [TT_iota (by simp [ovB, a]) z]
    show (io (node D w.1)).map _ = _
    cases node D w.1 <;> simp [io]
  have f : ∀ x, Rooted ℓ D x → valH ℓ (some (false, x)) D = (val false x D).map fun s => (0 + s.1, s.2) := fun x r => by
    simp only [valH, r]; cases val false x D <;> simp
  unfold valS case
  rw [h]
  generalize hα : hitD q D = α at k
  obtain _ | ⟨_ | _, x⟩ := q
  · rfl
  · obtain _ | ⟨w, ρ⟩ := α
    · by_cases n : x.2 = 0
      · simp only [if_pos n]
        rw [k _ (if_pos n), f x ⟨[], 0, NeZero.one_le, rfl, n.symm⟩]
        simp only [Str.one, node, Option.bind_some, show (0 : R × C) + (x.1, 0) = x from Prod.ext (by simp) (by simp [n])]
      · have r := hitD_off n hα
        simp only [if_neg n, o, unf, valH, r, if_false, and_false]; cases val false x D <;> rfl
    · obtain ⟨-, l, a⟩ := hitD_fwd hα
      simp only
      rw [k _ rfl, f x ⟨_, _, l, a, rfl⟩, push_val l, node, a, Option.bind_some, add_back (ρ, x.2) x rfl]
  · obtain _ | ⟨w, ρ⟩ := α
    · have a := off_bwd c (hitD_bnone hα)
      rw [← o] at a
      simp only [a]
      rw [if_neg fun ⟨u, u', n, b, b'⟩ => n (congrArg Prod.fst (c.1.2 _ b _ b' (Or.inr rfl)))]
      simp only [valH, val, pair, if_true, a]
      cases least fun u => (u, x) ∈ D <;> simp
    · have a := hitD_bwd hα
      rw [w.eq_cons] at a
      obtain ⟨s, b, -⟩ := Option.bind_eq_some_iff.1 a
      have d := (inv_node c (by have := w.2.2; rw [w.eq_cons] at this; exact this) b a).1
      simp only [valH, d, Option.elim]
      rcases u : w.up with _ | v
      · rw [up_none.1 u] at b; obtain rfl := Option.some.inj b; simp
      · simp only
        rw [k v u, ← up_iff.1 u, b]; simp [Prod.ext_iff, add_comm]
variable {A : Type} [Fintype A] (Q : Call A (R × C))
def SX : Matrix (A × Ideal R C ℓ) (A × Ideal R C ℓ) ℂ :=
  bk (fun a => swp (parS (Q.ad a))) * look (fun a i => (valS (Q.ad a) i).map (Q.act a)) * bk fun a => swp (parS (Q.ad a))
def lkH (ℓ : ℕ) (a : A) (D : Rc (R × C)) : Option A := (valH ℓ (Q.ad a) D).map (Q.act a)
def HX (ℓ : ℕ) : Matrix (A × Rc (R × C)) (A × Rc (R × C)) ℂ := Q.sw Fresh * look (lkH Q ℓ) * Q.sw Fresh
def TA : Matrix (A × Ideal R C ℓ) (A × Rc (R × C)) ℂ := bk fun _ => T fun _ => none
theorem act_inj {B : Type} (f : Addr R C → B → Option (R × C)) (a a₁ a' : A) (b : B) (h : (f (Q.ad a) b).map (Q.act a) = some a')
    (k : (f (Q.ad a₁) b).map (Q.act a₁) = some a') : a = a₁ := by
  obtain ⟨y, h', rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨y', k', e⟩ := Option.map_eq_some_iff.1 k
  have : Q.ad a = Q.ad a₁ := by rw [← Q.fix a y, ← e, Q.fix]
  rw [← this, h'] at k'
  exact Q.inj _ _ y this (Option.some.inj k' ▸ e.symm)
theorem lkH_fix {a a' : A} (h : lkH Q ℓ a D = some a') : Q.ad a' = Q.ad a := by
  obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact Q.fix _ _
theorem SX_con : Con (fun _ => True) (SX Q : Matrix (A × Ideal R C ℓ) _ ℂ) :=
  ((bk_con fun _ => swp_con (parS_wf _)).mul' (look_con (act_inj Q valS))).mul' (bk_con fun _ => swp_con (parS_wf _))
theorem lkH_reads (z : ∀ a, Q.ad a = none → Q.act a 0 = a) : Q.Reads (lkH Q ℓ) :=
  ⟨fun a D h => by simp [lkH, h, valH, z a h], fun a D q y h k => by simp [lkH, h, valH, k], act_inj Q (valH ℓ), fun _ _ _ => lkH_fix Q⟩
theorem sw_con : Con (fun _ => True) (Q.sw Fresh) := bk_con fun _ => swp_con (parX_wf _ _)
theorem lkH_con : Con (fun _ => True) (look (lkH Q ℓ)) := look_con (act_inj Q (valH ℓ))
theorem HX_con : Con (fun _ => True) (HX Q ℓ) := ((sw_con Q).mul' (lkH_con Q)).mul' (sw_con Q)
theorem sw_keeps : Keeps (fun x => CF ℓ x.2 ∧ (rest (Q.ad x.1) x.2).card ≤ t) (fun x => CF ℓ x.2 ∧ (rest (Q.ad x.1) x.2).card ≤ t) (Q.sw Fresh) :=
  bk_keeps fun _ => swp_keeps (parX_wf _ _) (cl_rest _)
theorem lkH_keeps : Keeps (fun x => CF ℓ x.2 ∧ (rest (Q.ad x.1) x.2).card ≤ t) (fun x => CF ℓ x.2 ∧ (rest (Q.ad x.1) x.2).card ≤ t)
    (look (lkH Q ℓ)) := look_keeps fun _ _ _ c h => by rw [lkH_fix Q h]; exact c
theorem HX_keeps : Keeps (fun x => CF ℓ x.2 ∧ x.2.card ≤ t) (fun x => CF ℓ x.2 ∧ x.2.card ≤ t + 1) (HX Q ℓ) := fun v o =>
  ((((sw_keeps Q).mul (lkH_keeps Q)).mul (sw_keeps Q)) v (o.mono fun _ c => ⟨c.1, (rest_card _ _).1.trans c.2⟩)).mono fun _ c =>
    ⟨c.1, (rest_card _ _).2.trans (Nat.succ_le_succ c.2)⟩
theorem prim_step (z : zeta C t ≤ 1 / 2) : Near (fun x => CF ℓ x.2 ∧ x.2.card ≤ t) (SX Q * TA : Matrix (A × Ideal R C ℓ) _ ℂ) (TA * HX Q ℓ)
    (6 * √2 * (√(Fintype.card C))⁻¹ * √(t + 1) + 3 * (√(Fintype.card C))⁻¹ + 3 * √(zeta C t)) := fun v o => by
  have a := fun v (o : On (fun x : A × Rc (R × C) => CF ℓ x.2 ∧ x.2.card ≤ t + 1) v) =>
    bk_near (by positivity) (fun a => find_node (ℓ := ℓ) (Q.ad a)) v o
  have b := fun v (o : On (fun x : A × Rc (R × C) => CF ℓ x.2 ∧ (rest (Q.ad x.1) x.2).card ≤ t) v) =>
    bk_near (by positivity) (fun a => step_S (ℓ := ℓ) z (Q.ad a)) v o
  simp only [← bk_mul, ← mulVec_mulVec] at b
  have cs : Con (fun _ => True) (bk fun a => swp (parS (ℓ := ℓ) (Q.ad a))) := bk_con fun _ => swp_con (parS_wf _)
  have ss : ∀ u, bk (fun a => swp (parS (ℓ := ℓ) (Q.ad a))) *ᵥ (bk (fun a => swp (parS (Q.ad a))) *ᵥ u) = u := fun u => by
    funext ⟨a, i⟩; simp only [bk_mv]; exact congrFun (swp_swp (parS_wf _) _) i
  have hh : ∀ u, Q.sw Fresh *ᵥ (Q.sw Fresh *ᵥ u) = u := fun u => by
    funext ⟨a, i⟩; simp only [Call.sw, bk_mv]; exact congrFun (swp_swp (parX_wf _ _) _) i
  have o1 : On (fun x : A × Rc (R × C) => CF ℓ x.2 ∧ (rest (Q.ad x.1) x.2).card ≤ t) v := o.mono fun _ c => ⟨c.1, (rest_card _ _).1.trans c.2⟩
  have o2 := sw_keeps Q _ o1
  have o3 := sw_keeps Q _ (lkH_keeps Q _ o2)
  have n : nm (HX Q ℓ *ᵥ v) ≤ nm v := HX_con Q v fun _ _ => trivial
  have a1 := a v (o.mono fun _ c => ⟨c.1, c.2.trans (Nat.le_succ _)⟩)
  have a2 := (a _ (HX_keeps Q v o)).trans (mul_le_mul_of_nonneg_left n (by positivity))
  have b1 := b v o1
  have b2 := b _ o3
  have l := look_bk (lk := lkH Q ℓ) (lk' := fun a i => (valS (Q.ad a) i).map (Q.act a)) (M := fun a => Tt (ovB (Q.ad a)) (Q.ad a)) o2
    (fun a D i c z => by rw [step_val c.1 z, lkH]) fun a D a' _ h => by rw [lkH_fix Q h]
  have c1 := (SX_con Q _ fun _ _ => trivial).trans a1
  have c2 := ((cs.mul' (look_con (act_inj Q valS))) _ fun _ _ => trivial).trans b1
  have c3 := (cs _ fun _ _ => trivial).trans b2
  simp only [SX, HX, TA, mulVec_sub, ← mulVec_mulVec] at c1 c2 c3 a2 n ⊢
  rw [show bk (fun a => swp (parH (Q.ad a))) = Q.sw Fresh from rfl] at c2 c3
  rw [ss, hh, nm_rev] at c3
  rw [l] at c2
  rw [nm_rev] at a2
  have c4 := mul_le_mul_of_nonneg_left n (show 0 ≤ 1.5 * (√(Fintype.card C))⁻¹ + 1.5 * √(zeta C t) by positivity)
  refine (nm_tri _ _ _).trans ((add_le_add c1 ((nm_tri _ _ _).trans (add_le_add c2 ((nm_tri _ _ _).trans (add_le_add (c3.trans c4) a2))))).trans_eq ?_)
  push_cast; ring

end SpongeIndiff

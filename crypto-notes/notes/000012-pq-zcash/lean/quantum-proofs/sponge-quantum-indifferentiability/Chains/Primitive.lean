import Chains.Isometry
import Indifferentiability.Primitive
/-! One primitive query. -/
open Finset Matrix Classical SpongeIndiff
open QueryEngine (pm UniM)
noncomputable section
namespace ChainIndiff

variable {M X R C : Type} [Fintype X] [DecidableEq X] [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {c : Chain M X C}
def parS (q : Option X) (i : Ideal c R) : Option (Ideal c R) :=
  match case (Kof i.2) q with
  | .node w κ => (parK w.1 κ i.2).map (i.1, ·)
  | .free x => (parF x i.1).map (·, i.2)
  | _ => none
def valS (q : Option X) (i : Ideal c R) : Option (R × C) :=
  match case (Kof i.2) q with
  | .off => some 0
  | .ask w => (i.2 w.1).map (·.getD 0)
  | .node w _ => (i.2 w.1).map (·.getD 0)
  | .free x => some ((i.1 x).getD 0)
def valH (c : Chain M X C) : Option X → DB X R C → Option (R × C)
  | none, _ => some 0
  | some x, D => (D x).elim (if Reached c D x then none else some 0) some
/-- The case when the search has found α, its compression, and ι at the string that it reads. -/
def caseA : Option X → Option c.Inn → Case c
  | none, _ => .off
  | some x, α => (least (Starts (c := c) x)).elim (α.elim (.free x) fun v =>
      ((least fun e : c.Str × C => Fits x v e.1 e.2).map fun e => reading e.1 (some e.2)).getD .off) (reading · none)
def parOf : Case c → Ideal c R → Option (Ideal c R)
  | .node w κ, i => (parK w.1 κ i.2).map (i.1, ·)
  | .free x, i => (parF x i.1).map (·, i.2)
  | _, _ => none
def ovOf (ov : c.Str → Option Bool) : Case c → c.Str → Option Bool
  | .ask w => Function.update ov w.1 (some true)
  | .node w _ => Function.update ov w.1 (some true)
  | _ => ov
def ovB (q : Option X) (α : Option c.Inn) : c.Str → Option Bool := ovOf (ovA α) (caseA q α)
section one
variable {q : Option X} {α : Option c.Inn} {i e : Ideal c R} {D E : DB X R C} {t : ℕ} {x : X} {s : R × C} {w w' : c.Str} {v v' : c.Inn} {κ κ' : C}
  {ov : c.Str → Option Bool}
theorem case_eq (K : c.Inn → Option (R × C)) (q : Option X) : case K q = caseA q (found K q) := by
  obtain _ | x := q
  · rfl
  simp only [case, caseA, found, Option.bind_some]
  rcases h : least (Starts (c := c) x) with _ | w
  · rw [if_neg fun ⟨w, k⟩ => least_none.1 h w k]; cases hit K x <;> rfl
  · rfl
theorem parS_eq (q : Option X) (i : Ideal c R) : parS q i = parOf (caseA q (found (Kof i.2) q)) i := by
  rw [parS, case_eq]; cases caseA q (found (Kof i.2) q) <;> rfl
theorem inn_ne (v : c.Inn) : v.1.1 ≠ [] := fun e => c.ne (e ▸ v.1.2)
theorem Fits.slot (a : Fits x v w κ) (b : Fits x v' w' κ') : κ = κ' := by
  obtain ⟨m, k⟩ := str_cons w
  obtain ⟨m', k'⟩ := str_cons w'
  exact c.slot m _ _ m' _ _ (k ▸ w.2) (a.1 ▸ inn_ne v) a.2.1 (k' ▸ w'.2) (b.1 ▸ inn_ne v') b.2.1 (k ▸ k' ▸ a.2.2.trans b.2.2.symm)
theorem Fits.uniq (a : Fits x v w κ) (b : Fits x v w' κ') : w = w' := by
  obtain rfl := a.slot b
  obtain ⟨m, k⟩ := str_cons w
  obtain ⟨m', k'⟩ := str_cons w'
  rw [a.1] at k; rw [b.1] at k'
  exact Subtype.ext (by rw [k, k', c.block m m' _ κ (k ▸ w.2) (k' ▸ w'.2) (inn_ne v) a.2.1 (k ▸ k' ▸ a.2.2.trans b.2.2.symm)])
theorem case_start (h : ∃ w : c.Str, Starts x w) (α : Option c.Inn) : ∃ w : c.Str, Starts x w ∧ caseA (some x) α = reading w none := by
  rcases k : least (Starts (c := c) x) with _ | w
  · exact absurd h.choose_spec (least_none.1 k _)
  · exact ⟨w, least_some k, by simp only [caseA, k]; rfl⟩
theorem case_fit (h : ¬ ∃ w : c.Str, Starts x w) (a : Fits x v w κ) : caseA (some x) (some v) = reading w (some κ) := by
  simp only [caseA, least_none.2 (not_exists.1 h), Option.elim,
    least_uniq (p := fun e : c.Str × C => Fits x v e.1 e.2) (b := (w, κ)) a fun e k => Prod.ext (k.uniq a) (k.slot a)]; rfl
theorem case_unfit (h : ¬ ∃ w : c.Str, Starts x w) (a : ¬ ∃ w κ, Fits x v w κ) : caseA (some x) (some v) = .off := by
  simp only [caseA, least_none.2 (not_exists.1 h), Option.elim, (least_none (p := fun e : c.Str × C => Fits x v e.1 e.2)).2 fun e k => a ⟨_, _, k⟩]; rfl
theorem case_free (h : ¬ ∃ w : c.Str, Starts x w) : caseA (c := c) (some x) none = .free x := by
  simp only [caseA, least_none.2 (not_exists.1 h)]; rfl
theorem parK_keep {i e : c.Str → Cell R C} (h : parK w (some κ) i = some e) (v : c.Inn) (y : R × C) (k : y.2 = κ) :
    Kof i v = some y ↔ Kof e v = some y := by
  simp only [parK, parC, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨_, ⟨_, h1, y', rfl, h3⟩, rfl⟩ := h
  split_ifs at h3 with n
  obtain rfl := Option.some.inj h3
  by_cases a : v.1 = w
  · simp only [Kof, a, h1, Function.update_self, Option.join_some, reduceCtorEq, iff_false]
    exact fun e => n (by rw [Option.some.inj e, k])
  · simp only [Kof, Function.update_of_ne a]
theorem parA_hit (h : parOf (caseA q α) i = some e) : found (Kof i.2) q = found (Kof e.2) q := by
  obtain _ | x := q
  · rfl
  by_cases st : ∃ w : c.Str, Starts x w
  · simp only [found, Option.bind_some, if_pos st]
  simp only [found, Option.bind_some, if_neg st]
  obtain _ | v := α
  · rw [case_free st] at h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  by_cases f : ∃ w κ, Fits x v w κ
  swap; · rw [case_unfit st f] at h; cases h
  obtain ⟨w, κ, f⟩ := f
  rw [case_fit st f, reading] at h
  split_ifs at h
  · cases h
  obtain ⟨_, k, rfl⟩ := Option.map_eq_some_iff.1 h
  exact least_congr fun u => exists_congr fun w' => exists_congr fun y => and_congr_left fun g => parK_keep k u y (g.slot f)
theorem parOf_wf (k : Case c) : WF (parOf k : Ideal c R → _) := by
  cases k
  exacts [fun _ _ _ => rfl, fun _ _ _ => rfl, wf_right (parK_wf _ _), wf_left (parF_wf _)]
theorem parS_wf (q : Option X) : WF (parS q : Ideal c R → _) := fun b e h => by
  rw [parS_eq] at h ⊢; rw [← parA_hit h]; exact parOf_wf _ b e h
theorem hitD_some (h : hitD (some x) D = some v) : (¬ ∃ w : c.Str, Starts x w) ∧ ∃ w y, node c D v.1.1 = some y ∧ Fits x v w y.2 := by
  simp only [hitD, found, Option.bind_some] at h
  split_ifs at h with n
  have := least_some h
  exact ⟨n, this⟩
theorem hitD_off (k : CF c D) (n : ¬ ∃ w : c.Str, Starts x w) (h : hitD (c := c) (some x) D = none) : ¬ Reached c D x := fun ⟨u, l, s, a, b⟩ => by
  simp only [hitD, found, Option.bind_some, if_neg n] at h
  rcases open_tail (c := c) ⟨u, l⟩ with e | o
  · simp only at e
    rw [e] at a; obtain rfl := Option.some.inj a
    exact n ⟨⟨u, l⟩, e, b⟩
  · exact least_none.1 h ⟨⟨_, o.1⟩, o.2⟩ ⟨⟨u, l⟩, s, a, rfl, k.ne (Or.inr o) (fun e => c.ne (e ▸ o.1)) a, b⟩
/-- The query does not change which node matches. -/
theorem hitD_keep (k : CF c D) (h : parH c q D = some E) : hitD (c := c) q D = hitD q E := by
  obtain _ | x := q
  · rfl
  simp only [hitD, found, Option.bind_some]
  refine if_congr Iff.rfl rfl (least_congr fun v => exists_congr fun w => exists_congr fun y => and_congr_left fun ⟨a, _, b⟩ => ?_)
  subst b
  have g : node c D v.1.1 = some y ∨ node c E v.1.1 = some y → node c D v.1.1 = node c E v.1.1 := fun n =>
    node_keep k h (a.symm ▸ n) (Or.inr v.1.2) (a ▸ tail_ne w)
  exact ⟨fun n => (g (Or.inl n)).symm.trans n, fun n => (g (Or.inr n)).trans n⟩
theorem TG_con (ov : c.Str → Option Bool) : Con (fun x => PC x.2) (TG ov : Matrix (Ideal c R) _ ℂ) := bk_con fun _ => (TT_gram ov).con
theorem unf_keeps (S : DB X R C → Prop) : Keeps S (fun x => PC x.2) (pk fun D => some (unf c D)) :=
  keeps_of fun D _ _ z => Option.some.inj (pk_nz z) ▸ unf_pc D
/-- Decompressing the cell of w turns U' into U there. -/
theorem T_node (z : zeta C t ≤ 1 / 2) (h : ov w = none) (p : ∀ u : c.Str, w.1.tail = u.1 → ov u ≠ none) :
    Near (fun D => CF c D ∧ size (rest (some (c.x w.1 s.2)) D) ≤ t ∧ node c D w.1.tail = some s) (T ov : Matrix (Ideal c R) _ ℂ)
      (T (Function.update ov w (some false)) * swp (parH c (some (c.x w.1 s.2)))) (1.5 * √(zeta C t)) := by
  have k : Keeps (fun D => CF c D ∧ size (rest (some (c.x w.1 s.2)) D) ≤ t ∧ node c D w.1.tail = some s)
      (fun x => PC x.2 ∧ ∀ u : c.Str, w.1.tail = u.1 → x.2 u ≠ none) (pk fun D => some (unf c D)) := keeps_of fun D _ g z =>
    Option.some.inj (pk_nz z) ▸ ⟨unf_pc D, fun u a => by show node c D u.1 ≠ none; rw [← a, g.2.2]; simp⟩
  have := (file_node (w := w) (s := s) z).symm.left ((TG_con (Function.update ov w (some false))).mono fun _ c => c.1)
    ((bk_keeps fun _ => swp_keeps (parG_wf w) (cl_G w)).mul k) (k.mul (swp_keeps (parX_wf _ _) cl_node))
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, TG, bk_mul, TT_G h p] at this
theorem read_T {S : DB X R C → Prop} {N : Matrix _ _ ℂ} {d : ℝ} (c2 : 2 ≤ Fintype.card C) (κ : Option C)
    (h : Near S (T ov : Matrix (Ideal c R) _ ℂ) (T (Function.update ov w (some false)) * N) d) :
    Near S (swp (parOf (reading w κ)) * T ov) (T (ovOf ov (reading w κ)) * N) (1.5 * (√(Fintype.card C))⁻¹ + d) := by
  unfold reading
  split_ifs with n
  · rw [T, T, TG, TG, TT_input n] at h
    exact (Near.trans (.of_eq fun v _ => by rw [← mulVec_mulVec]; exact swp_none _) h).mono (fun _ k => k) (by
      rw [zero_add]; exact le_add_of_nonneg_left (by positivity))
  rw [show parOf (.node ⟨w, n⟩ κ) = fun i : Ideal c R => (parK w κ i.2).map (i.1, ·) from rfl, swp_bk fun _ => parK w κ]
  have k : Near (fun _ => True) (swp (parK w κ : (c.Str → Cell R C) → _)) (swp (parK w none)) (1.5 * (√(Fintype.card C))⁻¹) := by
    cases κ
    exacts [Near.mono (.of_eq fun _ _ => rfl) (fun _ k => k) (by positivity), K_near c2 w _]
  refine ((bk_near (T := fun _ => True) (by positivity) fun _ => k).right (by positivity) (fun _ _ _ _ => trivial)
    ((T_gram ov).con.mono fun _ _ => trivial)).trans ?_
  have := h.left' (bk_con fun _ : DB X R C => swp_con (parK_wf w (none : Option C)))
  rwa [T, T, ← Matrix.mul_assoc _ _ N, ← Matrix.mul_assoc _ (TG (Function.update _ _ _)), TG, TG, bk_mul _ fun _ => TT (Function.update _ _ _),
    K_TT (Function.update_self _ _ _) n, Function.update_idem] at this
/-- Step 3, the compressions. -/
theorem step_A (z : zeta C t ≤ 1 / 2) (q : Option X) (α : Option c.Inn) :
    Near (fun D : DB X R C => (CF c D ∧ size (rest q D) ≤ t) ∧ hitD q D = α) (swp (parOf (caseA q α)) * T (ovA α)) (T (ovB q α) * swp (parH c q))
      (1.5 * (√(Fintype.card C))⁻¹ + 1.5 * √(zeta C t)) := by
  have no : ∀ {S : DB X R C → Prop} {A B : Matrix (Ideal c R) _ ℂ} {d}, (∀ D, ¬ S D) → Near S A B d := fun h v o => by
    rw [show v = 0 from funext fun D => by_contra fun k => h D (o D k)]; simp [nm_zero]
  obtain _ | x := q
  · refine Near.mono (.of_eq fun v _ => ?_) (fun _ h => h) (by positivity)
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (swp_none _).trans (congrArg _ (swp_none _).symm)
  by_cases st : ∃ w : c.Str, Starts x w
  · obtain _ | v := α
    swap; · exact no fun D h => (hitD_some h.2).1 st
    obtain ⟨w, ⟨a, rfl⟩, e⟩ := case_start st none
    rw [ovB, e]
    exact (read_T (two_le z) none (T_node (s := 0) z rfl fun u b => absurd u.2 (by rw [← b, a]; exact c.ne))).mono
      (fun D h => ⟨h.1.1, h.1.2, by rw [a]; rfl⟩) le_rfl
  obtain _ | v := α
  · rw [ovB, case_free st]
    have := (file_free (c := c) (R := R) (x := x) z).symm.left (TG_con (ovA none)) ((lft_keeps _ _).mul (unf_keeps _))
      ((unf_keeps fun _ => True).mul fun _ _ _ _ => trivial)
    rw [show parOf (.free x) = fun i : Ideal c R => (parF x i.1).map (·, i.2) from rfl, swp_lft, T, ← Matrix.mul_assoc, TG, ← bk_lft,
      Matrix.mul_assoc, ← TG]
    rw [← Matrix.mul_assoc _ _ (swp _)] at this
    exact this.mono (fun D h => ⟨h.1.1, h.1.2, hitD_off h.1.1 st h.2⟩) (le_add_of_nonneg_left (by positivity))
  by_cases f : ∃ w κ, Fits x v w κ
  swap; · exact no fun D h => let ⟨w, y, _, g⟩ := (hitD_some h.2).2; f ⟨w, _, g⟩
  obtain ⟨w, κ, f⟩ := f
  rw [ovB, case_fit st f]
  obtain ⟨a, k0, rfl⟩ := f
  refine read_T (two_le z) _ ?_
  have n : ovA (some v) w = none := if_neg fun k => tail_ne w (a.trans (congrArg Subtype.val (Option.some.inj k)))
  have p : ∀ u : c.Str, w.1.tail = u.1 → ovA (some v) u ≠ none := fun u b => by simp [ovA, show v.1 = u from Subtype.ext (a.symm.trans b)]
  have iv : ∀ {ov : c.Str → Option Bool}, ov v.1 = some true → ∀ D y (i : Ideal c R), node c D v.1.1 = y → T ov i D ≠ 0 →
      (i.2 v.1).join = y := fun h D y i b k => by
    rw [T_ap] at k
    rw [TT_iota (Or.inl h) (ite_ne_right_iff.1 k).2]
    show (io (node c D v.1.1)).join = y
    rw [b]; cases y <;> rfl
  have cl : ∀ y, Cl (parH c (some (c.x w.1 κ))) fun D : DB X R C => ((CF c D ∧ size (rest (some (c.x w.1 κ)) D) ≤ t) ∧
      hitD (some (c.x w.1 κ)) D = some v) ∧ node c D v.1.1 = y := fun y D E h => by
    beta_reduce
    rw [(parX_rest h).1, (parX_rest h).2, ← cf_cl _ _ _ h]
    refine ⟨fun g => ?_, fun g => ?_⟩
    · obtain ⟨-, w', y', b, f'⟩ := hitD_some g.1.2
      obtain rfl := f'.slot ⟨a, k0, rfl⟩
      exact ⟨⟨g.1.1, hitD_keep g.1.1.1 h ▸ g.1.2⟩, node_keep g.1.1.1 h (Or.inl (a ▸ b)) (Or.inr v.1.2) (a ▸ tail_ne w) ▸ g.2⟩
    · obtain ⟨-, w', y', b, f'⟩ := hitD_some g.1.2
      obtain rfl := f'.slot ⟨a, k0, rfl⟩
      exact ⟨⟨g.1.1, (hitD_keep g.1.1.1 h).trans g.1.2⟩, (node_keep g.1.1.1 h (Or.inr (a ▸ b)) (Or.inr v.1.2) (a ▸ tail_ne w)).trans g.2⟩
  have vw : v.1 ≠ w := fun k => tail_ne w (a.trans (congrArg Subtype.val k))
  refine near_blocks (fun D => node c D v.1.1) (fun i => (i.2 v.1).join) (by positivity)
    (fun y => keeps_of fun D i g k => iv (by simp [ovA]) D y i g.2 k)
    (fun y => Keeps.mul (keeps_of fun D i g k => iv (by simp [ovA, Function.update_of_ne vw]) D y i g.2 k) (swp_keeps (parX_wf _ _) (cl y))) fun y => ?_
  by_cases g : ∃ s, y = some s ∧ s.2 = κ
  · obtain ⟨s, rfl, rfl⟩ := g
    exact (T_node z n p).mono (fun D h => ⟨h.1.1.1, h.1.1.2, a ▸ h.2⟩) le_rfl
  · exact no fun D h => let ⟨w', y', b, f'⟩ := (hitD_some h.1.2).2; g ⟨y', h.2.symm.trans b, f'.slot ⟨a, k0, rfl⟩⟩
theorem Tt_mv (ov : Option c.Inn → c.Str → Option Bool) {φ : DB X R C → ℂ} (o : On (hitD q · = α) φ) :
    Tt ov q *ᵥ φ = cut (fun i : Ideal c R => found (Kof i.2) q = α) (T (ov α) *ᵥ φ) := by
  funext i
  simp only [cut, mulVec, dotProduct, Tt, of_apply]
  split_ifs with k
  · exact sum_congr rfl fun D _ => by by_cases z : φ D = 0; exacts [by simp [z], by rw [o D z, if_pos k]]
  · exact sum_eq_zero fun D _ => by by_cases z : φ D = 0; exacts [by simp [z], by rw [o D z, if_neg k, zero_mul]]
theorem cl_rest (q : Option X) : Cl (parH c q : DB X R C → _) fun D => CF c D ∧ size (rest q D) ≤ t := fun D E h => by
  beta_reduce; rw [(parX_rest h).1, (parX_rest h).2, cf_cl _ _ _ h]
theorem step_S (z : zeta C t ≤ 1 / 2) (q : Option X) : Near (fun D => CF c D ∧ size (rest q D) ≤ t)
    (swp (parS q) * Tt ovA q : Matrix (Ideal c R) _ ℂ) (Tt (ovB q) q * swp (parH c q)) (1.5 * (√(Fintype.card C))⁻¹ + 1.5 * √(zeta C t)) := by
  have cA : ∀ α β, Cl (parOf (caseA q β)) fun i : Ideal c R => found (Kof i.2) q = α := fun α β i e h => by beta_reduce; rw [parA_hit h]
  have cS : ∀ α, Cl (parS q) fun i : Ideal c R => found (Kof i.2) q = α := fun α i e h => cA α _ i e (parS_eq q i ▸ h)
  have cH : ∀ α, Cl (parH c q) fun D : DB X R C => (CF c D ∧ size (rest q D) ≤ t) ∧ hitD (c := c) q D = α := fun α D E h => by
    beta_reduce; rw [← show _ ∧ _ ↔ _ ∧ _ from cl_rest q D E h]; exact and_congr_right fun k => by rw [hitD_keep k.1 h]
  have kT : ∀ ov α, Keeps (fun D => (CF c D ∧ size (rest q D) ≤ t) ∧ hitD q D = α) (fun i : Ideal c R => found (Kof i.2) q = α) (Tt ov q) :=
    fun ov α => keeps_of fun D i k n => (ite_ne_right_iff.1 n).1.trans k.2
  refine near_blocks (hitD q) (fun i => found (Kof i.2) q) (by positivity) (fun α => (swp_keeps (parS_wf q) (cS α)).mul (kT _ α))
    (fun α => (kT _ α).mul (swp_keeps (parX_wf _ _) (cH α))) fun α φ o => le_trans ?_ (step_A z q α φ o)
  rw [← mulVec_mulVec, ← mulVec_mulVec, Tt_mv _ (o.mono fun _ c => c.2), Tt_mv _ ((swp_keeps (parX_wf _ _) (cH α) φ o).mono fun _ c => c.2),
    swp_congr (parS_wf q) (parOf_wf (caseA q α)) (cS α) (cA α α) (fun i c => by rw [parS_eq, c]) (v := cut _ _) fun i z => by_contra fun n => z (if_neg n),
    swp_cut (parOf_wf _) (cA α α), mulVec_mulVec, mulVec_mulVec]
  refine le_trans (le_of_eq (congrArg nm ?_)) (nm_cut (fun i => found (Kof i.2) q = α) _)
  funext i; simp only [cut, Pi.sub_apply]; split_ifs <;> simp
/-- Step 3, the lookups. -/
theorem step_val (k : CF c D) (z : Tt (ovB q) q i D ≠ 0) : valS q i = valH c q D := by
  obtain ⟨h, z⟩ := ite_ne_right_iff.1 z
  rw [T_ap] at z
  obtain ⟨o, z⟩ := ite_ne_right_iff.1 z
  obtain _ | x := q
  · rfl
  have g : ∀ (w : c.Str) κ s, caseA (some x) (hitD (some x) D) = reading w κ → node c D w.1.tail = some s → c.x w.1 s.2 = x →
      valS (some x) i = valH c (some x) D := fun w κ s e a b => by
    rw [ovB, e] at z
    have d : (i.2 w).map (·.getD 0) = D x := by
      rw [TT_iota (Or.inl (by unfold reading; split_ifs <;> exact Function.update_self _ _ _)) z]
      show (io (node c D w.1)).map _ = _
      rw [node_eq, a, Option.bind_some, b]; cases D x <;> rfl
    rw [valS, case_eq, h, e, valH, if_pos ⟨w.1, w.2, s, a, b⟩]
    unfold reading
    split_ifs <;> simp only [d] <;> cases D x <;> rfl
  by_cases st : ∃ w : c.Str, Starts x w
  · obtain ⟨w, ⟨a, b⟩, e⟩ := case_start st (hitD (some x) D)
    exact g w none 0 e (by rw [a]; rfl) b
  rcases e : hitD (c := c) (some x) D with _ | v
  · have r := hitD_off k st e
    rw [valS, case_eq, h, e, case_free st, valH, if_neg r]
    simp only [o, (unf_off r).2]; cases D x <;> rfl
  · obtain ⟨-, w, y, a, f⟩ := hitD_some e
    exact g w _ y (e ▸ case_fit st f) (f.1 ▸ a) f.2.2
end one
variable {A : Type} [Fintype A] (Q : Call A X (R × C)) {t : ℕ}
def SX : Matrix (A × Ideal c R) (A × Ideal c R) ℂ :=
  bk (fun a => swp (parS (Q.ad a))) * look (fun a i => (valS (Q.ad a) i).map (Q.act a)) * bk fun a => swp (parS (Q.ad a))
def lkH (c : Chain M X C) (a : A) (D : DB X R C) : Option A := (valH c (Q.ad a) D).map (Q.act a)
def HX (c : Chain M X C) : Matrix (A × DB X R C) (A × DB X R C) ℂ := Q.sw (Fresh c) * look (lkH Q c) * Q.sw (Fresh c)
def TA : Matrix (A × Ideal c R) (A × DB X R C) ℂ := bk fun _ => T fun _ => none
theorem act_inj {B : Type} (f : Option X → B → Option (R × C)) (a a₁ a' : A) (b : B) (h : (f (Q.ad a) b).map (Q.act a) = some a')
    (k : (f (Q.ad a₁) b).map (Q.act a₁) = some a') : a = a₁ := by
  obtain ⟨y, h', rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨y', k', e⟩ := Option.map_eq_some_iff.1 k
  have : Q.ad a = Q.ad a₁ := by rw [← Q.fix a y, ← e, Q.fix]
  rw [← this, h'] at k'
  exact Q.inj _ _ y this (Option.some.inj k' ▸ e.symm)
theorem lkH_fix {a a' : A} {D : DB X R C} (h : lkH Q c a D = some a') : Q.ad a' = Q.ad a := by
  obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact Q.fix _ _
theorem SX_con : Con (fun _ => True) (SX Q : Matrix (A × Ideal c R) _ ℂ) :=
  ((bk_con fun _ => swp_con (parS_wf _)).mul' (look_con (act_inj Q valS))).mul' (bk_con fun _ => swp_con (parS_wf _))
theorem lkH_reads (z : ∀ a, Q.ad a = none → Q.act a 0 = a) : Q.Reads (lkH Q c) :=
  ⟨fun a D h => by simp [lkH, h, valH, z a h], fun a D q y h k => by simp [lkH, h, valH, k], act_inj Q (valH c), fun _ _ _ => lkH_fix Q⟩
theorem sw_con : Con (fun _ => True) (Q.sw (Fresh c)) := Q.sw_con _
theorem lkH_con : Con (fun _ => True) (look (lkH Q c)) := look_con (act_inj Q (valH c))
theorem HX_con : Con (fun _ => True) (HX Q c) := ((sw_con Q).mul' (lkH_con Q)).mul' (sw_con Q)
theorem sw_keeps : Keeps (fun x => CF c x.2 ∧ size (rest (Q.ad x.1) x.2) ≤ t) (fun x => CF c x.2 ∧ size (rest (Q.ad x.1) x.2) ≤ t) (Q.sw (Fresh c)) :=
  bk_keeps fun _ => swp_keeps (parX_wf _ _) (cl_rest _)
theorem lkH_keeps : Keeps (fun x => CF c x.2 ∧ size (rest (Q.ad x.1) x.2) ≤ t) (fun x => CF c x.2 ∧ size (rest (Q.ad x.1) x.2) ≤ t)
    (look (lkH Q c)) := look_keeps fun _ _ _ k h => by rw [lkH_fix Q h]; exact k
theorem HX_keeps : Keeps (fun x => CF c x.2 ∧ size x.2 ≤ t) (fun x => CF c x.2 ∧ size x.2 ≤ t + 1) (HX Q c) := fun v o =>
  ((((sw_keeps Q).mul (lkH_keeps Q)).mul (sw_keeps Q)) v (o.mono fun _ k => ⟨k.1, (rest_size _ _).1.trans k.2⟩)).mono fun _ k =>
    ⟨k.1, (rest_size _ _).2.trans (Nat.succ_le_succ k.2)⟩
theorem prim_step (z : zeta C t ≤ 1 / 2) : Near (fun x => CF c x.2 ∧ size x.2 ≤ t) (SX Q * TA : Matrix (A × Ideal c R) _ ℂ) (TA * HX Q c)
    (6 * √2 * (√(Fintype.card C))⁻¹ * √(t + 1) + 3 * (√(Fintype.card C))⁻¹ + 3 * √(zeta C t)) := fun v o => by
  have a := fun v (o : On (fun x : A × DB X R C => CF c x.2 ∧ size x.2 ≤ t + 1) v) =>
    bk_near (by positivity) (fun a => find_node (c := c) (Q.ad a)) v o
  have b := fun v (o : On (fun x : A × DB X R C => CF c x.2 ∧ size (rest (Q.ad x.1) x.2) ≤ t) v) =>
    bk_near (by positivity) (fun a => step_S (c := c) z (Q.ad a)) v o
  simp only [← bk_mul, ← mulVec_mulVec] at b
  have cs : Con (fun _ => True) (bk fun a => swp (parS (c := c) (R := R) (Q.ad a))) := bk_con fun _ => swp_con (parS_wf _)
  have ss : ∀ u, bk (fun a => swp (parS (c := c) (R := R) (Q.ad a))) *ᵥ (bk (fun a => swp (parS (Q.ad a))) *ᵥ u) = u := fun u => by
    funext ⟨a, i⟩; simp only [bk_mv]; exact congrFun (swp_swp (parS_wf _) _) i
  have o1 : On (fun x : A × DB X R C => CF c x.2 ∧ size (rest (Q.ad x.1) x.2) ≤ t) v := o.mono fun _ k => ⟨k.1, (rest_size _ _).1.trans k.2⟩
  have o2 := sw_keeps Q _ o1
  have o3 := sw_keeps Q _ (lkH_keeps Q _ o2)
  have n : nm (HX Q c *ᵥ v) ≤ nm v := HX_con Q v fun _ _ => trivial
  have a1 := a v (o.mono fun _ k => ⟨k.1, k.2.trans (Nat.le_succ _)⟩)
  have a2 := (a _ (HX_keeps Q v o)).trans (mul_le_mul_of_nonneg_left n (by positivity))
  have b1 := b v o1
  have b2 := b _ o3
  have l := look_bk (lk := lkH Q c) (lk' := fun a i => (valS (Q.ad a) i).map (Q.act a)) (M := fun a => Tt (ovB (Q.ad a)) (Q.ad a)) o2
    (fun a D i k z => by rw [step_val k.1 z, lkH]) fun a D a' _ h => by rw [lkH_fix Q h]
  have c1 := (SX_con Q _ fun _ _ => trivial).trans a1
  have c2 := ((cs.mul' (look_con (act_inj Q valS))) _ fun _ _ => trivial).trans b1
  have c3 := (cs _ fun _ _ => trivial).trans b2
  simp only [SX, HX, TA, mulVec_sub, ← mulVec_mulVec] at c1 c2 c3 a2 n ⊢
  rw [show bk (fun a => swp (parH c (Q.ad a))) = Q.sw (Fresh c) from rfl] at c2 c3
  rw [ss, Q.sw_sw, nm_rev] at c3
  rw [l] at c2
  rw [nm_rev] at a2
  have c4 := mul_le_mul_of_nonneg_left n (show 0 ≤ 1.5 * (√(Fintype.card C))⁻¹ + 1.5 * √(zeta C t) by positivity)
  refine (nm_tri _ _ _).trans ((add_le_add c1 ((nm_tri _ _ _).trans (add_le_add c2 ((nm_tri _ _ _).trans (add_le_add (c3.trans c4) a2))))).trans_eq ?_)
  push_cast; ring

end ChainIndiff

import Aggregate.Proof.Wp
/-! The steps that all bounds share: the hop to a planted table, the forger and the player. -/
noncomputable section
namespace Aggregate
open Classical Common Function Form
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
  (M : F.Machine U) (aim : (Fin U → Γ.PK) → Place) (users : Fin U → Prop)

/-- The mean of `f` over honest runs on tables from `table`. -/
def onTables (table : (Fin U → Γ.PK) → PMF D.Table)
    (f : (Fin U → Γ.PK × Γ.SK) → D.Table → F.Salt → F.Run U → ℝ≥0∞) : ℝ≥0∞ :=
  wp (each U fun _ => Γ.keygen) fun keys => ∑' T, table (pub keys) T * ∑' s₀, unif F.Salt s₀ *
    wp (play M keys T s₀) (f keys T s₀)
/-- The same in the world with the trapdoor at `aim`. -/
def inWorld (f : (Fin U → Γ.PK × Γ.SK) → D.Trapdoor × D.Table → F.Salt → F.Run U → ℝ≥0∞) : ℝ≥0∞ :=
  wp (each U fun _ => Γ.keygen) fun keys => ∑' z, D.world z * ∑' s₀, unif F.Salt s₀ *
    wp (play M keys (D.shift (aim (pub keys)) z.2) s₀) (f keys z s₀)

theorem onTables_mono (table) {f g} (h : ∀ k T s r, f k T s r ≤ g k T s r) : onTables M table f ≤ onTables M table g :=
  wp_mono _ fun _ => ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ENNReal.tsum_le_tsum fun _ =>
    mul_le_mul_right (wp_mono _ fun _ => h _ _ _ _) _) _
theorem onTables_add (table) (f g) :
    onTables M table (fun k T s r => f k T s r + g k T s r) = onTables M table f + onTables M table g := by
  simp only [onTables, wp_add, mul_add, ENNReal.tsum_add]
theorem onTables_sum {ι : Type} (t : Finset ι) (table) (f : ι → (Fin U → Γ.PK × Γ.SK) → D.Table → F.Salt → F.Run U → ℝ≥0∞) :
    onTables M table (fun k T s r => ∑ i ∈ t, f i k T s r) = ∑ i ∈ t, onTables M table (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [onTables, wp_const]
  | insert i t hi ih => simp only [Finset.sum_insert hi, onTables_add, ih]
theorem leaves_map {α β : Type} (p : Closed α) (g : α → β) (P : β → Prop) (h : ∀ a, P (g a)) :
    Leaves P (p.bind fun a => .ret (g a)) := by
  induction p with
  | ret a => exact h a
  | draw μ k ih => exact ih
  | ask x k ih => exact x.elim
theorem inWorld_mono {f g} (h : ∀ k z s r, z ∈ D.world.support →
      (r.accepted → F.admitted (D.shift (aim (pub k)) z.2) r.view.lists r.sub) → f k z s r ≤ g k z s r) :
    inWorld M aim f ≤ inWorld M aim g :=
  wp_mono _ fun k => ENNReal.tsum_le_tsum fun z => by
    by_cases hz : z ∈ D.world.support
    · exact mul_le_mul_right (ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (wp_leaves
        (P := fun r => r.accepted → F.admitted (D.shift (aim (pub k)) z.2) r.view.lists r.sub)
        (leaves_map _ _ _ fun _ h => h.2) fun _ hr => h _ _ _ _ hz hr) _) _
    · simp [(D.world.apply_eq_zero_iff z).2 hz]
theorem inWorld_add (f g) :
    inWorld M aim (fun k z s r => f k z s r + g k z s r) = inWorld M aim f + inWorld M aim g := by
  simp only [inWorld, wp_add, mul_add, ENNReal.tsum_add]
theorem inWorld_sum {ι : Type} (t : Finset ι)
    (f : ι → (Fin U → Γ.PK × Γ.SK) → D.Trapdoor × D.Table → F.Salt → F.Run U → ℝ≥0∞) :
    inWorld M aim (fun k z s r => ∑ i ∈ t, f i k z s r) = ∑ i ∈ t, inWorld M aim (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [inWorld, wp_const]
  | insert i t hi ih => simp only [Finset.sum_insert hi, inWorld_add, ih]

theorem advantage_eq : advantage M = (onTables M (fun _ => unif D.Table) fun k _ _ r =>
    ind (∃ u e, r.Forges (pub k) u e)).toReal := by
  simp [advantage, chance_eq, onTables]
theorem failure_eq (table) (bad) : Form.failure M table bad = (onTables M table fun _ T s r =>
    ind (r.accepted ∧ bad (F.stmt T s r.sub) r.wit)).toReal := by
  simp only [Form.failure, chance_eq, onTables, bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw]
theorem onTables_le_one (table) {f} (h : ∀ k T s r, f k T s r ≤ 1) : onTables M table f ≤ 1 :=
  (onTables_mono M table h).trans (by simp only [onTables, wp_const, PMF.tsum_coe, mul_one, le_refl])
theorem inWorld_le_one {f} (h : ∀ k z s r, f k z s r ≤ 1) : inWorld M aim f ≤ 1 :=
  (inWorld_mono M aim (g := fun _ _ _ _ => 1) fun _ _ _ _ _ _ => h _ _ _ _).trans
    (by simp [inWorld, wp_const, PMF.tsum_coe, ENNReal.tsum_mul_right])
theorem onTables_world (f) : onTables M (fun pk => D.world.map fun z => D.shift (aim pk) z.2) f =
    inWorld M aim fun k z => f k (D.shift (aim (pub k)) z.2) := by
  unfold onTables inWorld
  refine congrArg _ (funext fun k => ?_)
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun z => ?_
  rw [tsum_eq_single (D.shift (aim (pub k)) z.2) fun T hT => by simp [hT]]
  simp

/-- The event that the tester decides. -/
def Hit (good : F.Stmt → F.proof.Wit → Prop) (pk : Fin U → Γ.PK) (T : D.Table) (s : F.Salt) (r : F.Run U) : Prop :=
  (r.target aim users pk).isSome ∧ good (F.stmt T s r.sub) r.wit

/-- The hop from a uniform table to the planted one. -/
theorem hop (good) : (onTables M (fun _ => unif D.Table) fun k T s r => ind (Hit aim users good (pub k) T s r)).toReal ≤
    D.gap (tester M aim users good) + (inWorld M aim fun k z s r =>
      ind (Hit aim users good (pub k) (D.shift (aim (pub k)) z.2) s r)).toReal := by
  have h1 : chance (do tester M aim users good (← sample (unif D.Table))) =
      (onTables M (fun _ => unif D.Table) fun k T s r => ind (Hit aim users good (pub k) T s r)).toReal := by
    rw [chance_eq]; congr 1
    simp only [tester, bind_eq, sample_bind, wp_draw, wp_bind, pure_eq, wp_ret, ← wp_tsum, onTables, Hit]
    refine congrArg _ (funext fun k => ?_)
    exact unif_perm (D.shift (aim (pub k))) fun T => ∑' s, unif F.Salt s * wp (play M k T s) fun r =>
      ind ((r.target aim users (pub k)).isSome ∧ good (F.stmt T s r.sub) r.wit)
  have h2 : chance (do tester M aim users good (← sample D.world).2) = (inWorld M aim fun k z s r =>
      ind (Hit aim users good (pub k) (D.shift (aim (pub k)) z.2) s r)).toReal := by
    rw [chance_eq]; congr 1
    simp only [tester, bind_eq, sample_bind, wp_draw, wp_bind, pure_eq, wp_ret, ← wp_tsum, inWorld, Hit]
  rw [DigestScheme.gap, h1, h2]
  linarith [neg_abs_le ((inWorld M aim fun k z s r =>
      ind (Hit aim users good (pub k) (D.shift (aim (pub k)) z.2) s r)).toReal -
    (onTables M (fun _ => unif D.Table) fun k T s r => ind (Hit aim users good (pub k) T s r)).toReal)]

theorem target_spec {r : F.Run U} {pk} {y} (h : r.target aim users pk = some y) :
    users y.1 ∧ r.Forges pk y.1 y.2 ∧ F.place r.sub y.2 = aim pk := by
  simpa using List.find?_some h
theorem target_isSome {r : F.Run U} {pk} {u e} (hu : users u) (h : r.Forges pk u e) (hp : F.place r.sub e = aim pk) :
    (r.target aim users pk).isSome := by
  refine List.find?_isSome.2 ⟨(u, e), List.pair_mem_product.2 ⟨List.mem_finRange u, h.2.1⟩, ?_⟩
  simpa using ⟨hu, h, hp⟩

/-- The target is a pair of key `u`, and the trapdoor decodes a valid signature for it. -/
def Decodes (u : Fin U) (pk : Fin U → Γ.PK) (K : D.Trapdoor) (T : D.Table) (r : F.Run U) : Prop :=
  ∃ e, r.target aim users pk = some (u, e) ∧ Valid Γ e.1 e.2 (decoded K T r.sub r.wit e)
/-- The outer relation holds, and the trapdoor decodes no valid signature for the target. -/
def Refuted (pk : Fin U → Γ.PK) (K : D.Trapdoor) (T : D.Table) (s : F.Salt) (r : F.Run U) : Prop :=
  ∃ y, r.target aim users pk = some y ∧ F.proof.rel (F.stmt T s r.sub) r.wit ∧
    ¬ Valid Γ y.2.1 y.2.2 (decoded K T r.sub r.wit y.2)

theorem host_bad (sk) (u : Fin U) (sign salt) (x : F.Call U) (v : F.View U) (hv : u ∈ v.corrupt) :
    Leaves (fun r => u ∈ r.2.corrupt) (host (Q := Empty) (R := fun _ => Unit) sk sign salt x v) := by
  cases x with
  | sign i m => exact leaves_map _ _ _ fun _ => hv
  | corrupt i => exact List.mem_cons_of_mem _ hv
  | register l =>
    simp only [host]
    split
    · exact hv
    · exact leaves_map _ _ _ fun _ => hv

/-- The forger wins whenever its target decodes. -/
theorem forger_wins [Inhabited Γ.Sig] (u : Fin U) :
    (inWorld M aim fun k z _ r => ind (Decodes aim users u (pub k) z.1 (D.shift (aim (pub k)) z.2) r)).toReal ≤
      Γ.euf .closed (forger M aim users u) := by
  have : Γ.euf .closed (forger M aim users u) = chance _ := rfl
  rw [this, chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  rw [inWorld, ← wp_each_update _ u]
  simp only [forger, bind_eq, pure_eq, wp_bind, serve_bind, serve_inside, inside_closed, wp_ret, sample_bind,
    serve_draw, wp_draw, serve_ret]
  refine wp_mono _ fun k => wp_mono _ fun made => ?_
  have hp : pub (update made u (k.1, (made u).2)) = pub (update made u k) := by
    funext i; by_cases hi : i = u <;> simp [pub, hi]
  simp only [hp]
  refine ENNReal.tsum_le_tsum fun z => mul_le_mul_right (ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _) _
  simp only [play, bind_eq, pure_eq, wp_bind, wp_ret, serve_bind, serve_ret, hp, serve_serve]
  refine serve_le (Rel := fun v (t : F.View U × List (Bytes × Option Γ.Sig)) => v = t.1 ∧
      ∀ m ∈ t.2.map Prod.fst, (u, m) ∈ v.signed) (Bad := fun v => u ∈ v.corrupt)
    (fun x v hv => host_bad _ u _ _ x v hv) ?_ _ ?_ ?_ _ _ ⟨rfl, by simp⟩
  · rintro x v ⟨_, log⟩ ⟨rfl, hl⟩ g g' h0 hg
    cases x with
    | sign i m =>
      by_cases hi : i = u
      · subst hi
        simp only [host, behind, bind_eq, pure_eq, wp_bind, wp_ret, if_true, serve_bind, serve_call,
          SigScheme.oracle, map_eq, serve_ret, update_self]
        refine wp_mono _ fun a => hg _ _ _ ⟨rfl, ?_⟩
        simp only [List.map_cons, List.mem_cons]
        rintro m' (rfl | h)
        · exact .inl rfl
        · exact .inr (hl _ h)
      · simp only [host, behind, bind_eq, pure_eq, wp_bind, wp_ret, inside_closed, hi, if_false, serve_bind,
          serve_inside, serve_ret, update_of_ne hi]
        exact wp_mono _ fun a => hg _ _ _ ⟨rfl, fun m' h => List.mem_cons_of_mem _ (hl _ h)⟩
    | corrupt i =>
      by_cases hi : i = u
      · subst hi
        exact (h0 _ _ List.mem_cons_self).le.trans zero_le
      · simp only [host, behind, pure_eq, serve_ret, ret_bind, wp_ret, update_of_ne hi]
        exact hg _ _ _ ⟨rfl, hl⟩
    | register l =>
      simp only [host, behind]
      split
      · exact hg _ _ _ ⟨rfl, hl⟩
      · simp only [bind_eq, pure_eq, sample_bind, serve_draw, serve_ret, draw_bind, ret_bind, wp_draw, wp_ret]
        exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right
          (hg _ ⟨v.signed, v.corrupt, (l, a) :: v.lists⟩ (_, log) ⟨rfl, hl⟩) _
  · rintro a v hv
    refine ind_false ?_
    rintro ⟨e, he, -⟩
    exact (target_spec aim users he).2.1.2.2.2.1 hv
  · rintro a v ⟨_, log⟩ ⟨rfl, hl⟩
    by_cases hd : Decodes aim users u (pub (update made u k)) z.1 (D.shift (aim (pub (update made u k))) z.2)
      ⟨a.1, a.2.1 ∧ F.admitted (D.shift (aim (pub (update made u k))) z.2) v.lists a.1, a.2.2, v⟩
    · obtain ⟨e, he, hv⟩ := hd
      have hf := (target_spec aim users he).2.1
      have h1 : e.1 = k.1 := by simpa [pub] using hf.2.2.1
      simp only [he, Option.elim]
      refine (ind_le_one _).trans ((wp_const _ 1).ge.trans (wp_leaves (P := id) (h1 ▸ hv) fun b hb => ?_))
      exact (ind_true ⟨hb, fun hm => hf.2.2.2.2 (hl _ hm)⟩).ge
    · exact (ind_false hd).le.trans zero_le

/-- The player wins whenever the target is refuted. -/
theorem player_wins : (inWorld M aim fun k z s r =>
    ind (Refuted aim users (pub k) z.1 (D.shift (aim (pub k)) z.2) s r)).toReal ≤ inner (player M aim users) := by
  rw [Form.inner, Player.wins, chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  simp only [inWorld, player, bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw, serve_bind, serve_ret]
  refine wp_mono _ fun keys => ENNReal.tsum_le_tsum fun z => mul_le_mul_right
    (ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _) _
  simp only [play, bind_eq, pure_eq, wp_bind, wp_ret, serve_bind, serve_ret, serve_serve]
  refine serve_le (Rel := fun v (t : F.View U × List (F.List' × F.Salt)) => v = t.1 ∧ t.2 = v.lists)
    (Bad := fun _ => False) (fun _ _ h => h.elim) ?_ _ (fun _ _ h => h.elim) ?_ _ _ ⟨rfl, rfl⟩
  · rintro x v ⟨_, log⟩ ⟨rfl, hl⟩ g g' - hg
    cases x with
    | sign i m =>
      simp only [host, behind, bind_eq, pure_eq, wp_bind, wp_ret, inside_closed, serve_bind, serve_inside, serve_ret]
      exact wp_mono _ fun a => hg _ _ _ ⟨rfl, hl⟩
    | corrupt i => exact hg _ _ _ ⟨rfl, hl⟩
    | register l =>
      simp only [host, behind]
      split
      · exact hg _ _ _ ⟨rfl, hl⟩
      · simp only [bind_eq, pure_eq, sample_bind, serve_bind, serve_call, map_eq, serve_ret, draw_bind, ret_bind,
          wp_draw, wp_ret]
        exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (hg _ _ (_, _) ⟨rfl, congrArg _ hl⟩) _
  · rintro a v ⟨_, log⟩ ⟨rfl, hl⟩
    refine ind_mono ?_
    rintro ⟨y, hy, hr, hv⟩
    obtain ⟨-, hf, hp⟩ := target_spec aim users hy
    cases hl
    exact ⟨⟨a.1, a.2.2, y.2⟩, by simp only [hy, Option.map_some, Option.mem_def], ⟨hf.1.2, hr, hf.2.1⟩, hp, hv⟩

/-! ## Players -/
section Players
variable {Out Out' : Type} (Z : F.Player (Option Out))
/-- The mean of `f` at the end of a player's run. -/
def atEnd (f : F.Held → Option Out → ℝ≥0∞) : ℝ≥0∞ :=
  wp Z.names fun a => ∑' z, D.world z * ∑' s₀, unif F.Salt s₀ *
    wp ((Z.plays a.2 z.1 (D.shift a.1 z.2) s₀).serve
      (fun l lists => (fun s => (s, (l, s) :: lists)) <$> sample (unif F.Salt)) []) fun r =>
        f ⟨a.1, z.1, D.shift a.1 z.2, s₀, r.2⟩ r.1
omit [Fintype Place]
theorem wins_eq (win) : Z.wins win = (atEnd Z fun h o => ind (∃ y ∈ o, win h y)).toReal := by
  simp only [Player.wins, chance_eq, atEnd, bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw]
theorem atEnd_map (g : D.Trapdoor → D.Table → Out → Out') (f) :
    atEnd (Z.map g) f = atEnd Z fun h o => f h (o.map (g h.trapdoor h.table)) := by
  simp only [atEnd, Player.map, map_eq, serve_bind, serve_ret, wp_bind, wp_ret]
theorem atEnd_mono {f g} (h : ∀ (h : F.Held) o, (∃ T₀, (h.trapdoor, T₀) ∈ D.world.support ∧
    h.table = D.shift h.place T₀) → f h o ≤ g h o) : atEnd Z f ≤ atEnd Z g :=
  wp_mono _ fun _ => ENNReal.tsum_le_tsum fun z => by
    by_cases hz : z ∈ D.world.support
    · exact mul_le_mul_right (ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (wp_mono _ fun _ =>
        h _ _ ⟨z.2, hz, rfl⟩) _) _
    · simp [(D.world.apply_eq_zero_iff z).2 hz]
theorem atEnd_add (f g) : atEnd Z (fun h o => f h o + g h o) = atEnd Z f + atEnd Z g := by
  simp only [atEnd, wp_add, mul_add, ENNReal.tsum_add]
theorem atEnd_ne_top (f : F.Held → Option Out → Prop) : atEnd Z (fun h o => ind (f h o)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((atEnd_mono Z (g := fun _ _ => 1) fun _ _ _ => ind_le_one _).trans
    (by simp only [atEnd, wp_const, PMF.tsum_coe, mul_one, le_refl]))
theorem wins_map (g : D.Trapdoor → D.Table → Out → Out') (win) :
    (Z.map g).wins win = Z.wins fun h y => win h (g h.trapdoor h.table y) := by
  simp only [wins_eq, atEnd_map, Option.mem_def, Option.map_eq_some_iff]
  congr 4
  funext h o
  exact congrArg _ (propext ⟨fun ⟨_, ⟨y, h1, h2⟩, h3⟩ => ⟨y, h1, h2 ▸ h3⟩, fun ⟨y, h1, h3⟩ => ⟨_, ⟨y, h1, rfl⟩, h3⟩⟩)
theorem wins_le_add {w w₁ w₂ : F.Held → Out → Prop} (h : ∀ (h : F.Held) y, (∃ T₀, (h.trapdoor, T₀) ∈ D.world.support ∧
    h.table = D.shift h.place T₀) → w h y → w₁ h y ∨ w₂ h y) : Z.wins w ≤ Z.wins w₁ + Z.wins w₂ := by
  simp only [wins_eq]
  rw [← ENNReal.toReal_add (atEnd_ne_top _ _) (atEnd_ne_top _ _), ← atEnd_add]
  refine ENNReal.toReal_mono ?_ (atEnd_mono Z fun k o hk => ?_)
  · rw [atEnd_add]; exact ENNReal.add_ne_top.2 ⟨atEnd_ne_top _ _, atEnd_ne_top _ _⟩
  · by_cases hw : ∃ y ∈ o, w k y
    · obtain ⟨y, hy, hw⟩ := hw
      rcases h k y hk hw with h1 | h1
      · exact (ind_mono fun _ => ⟨y, hy, h1⟩).trans le_self_add
      · exact (ind_mono fun _ => ⟨y, hy, h1⟩).trans le_add_self
    · exact (ind_false hw).le.trans zero_le
theorem wins_mono {w w' : F.Held → Out → Prop} (h : ∀ (h : F.Held) y, (∃ T₀, (h.trapdoor, T₀) ∈ D.world.support ∧
    h.table = D.shift h.place T₀) → w h y → w' h y) : Z.wins w ≤ Z.wins w' := by
  simp only [wins_eq]
  exact ENNReal.toReal_mono (atEnd_ne_top _ _) (atEnd_mono Z fun k o hk => ind_mono fun ⟨y, hy, hw⟩ => ⟨y, hy, h k y hk hw⟩)
theorem wide_eq (narrow) : D.wide narrow = (∑' z, D.world z * ind (¬ narrow z.1 z.2)).toReal := by
  simp only [DigestScheme.wide, chance_eq, bind_eq, pure_eq, sample_bind, wp_draw, wp_ret]
theorem wide_top : D.wide ⊤ = 0 := by simp [wide_eq, ind]
theorem wins_wide (narrow : D.Trapdoor → D.Table → Prop) :
    Z.wins (fun h _ => ¬ narrow h.trapdoor ((D.shift h.place).symm h.table)) ≤ D.wide narrow := by
  have h1 : atEnd Z (fun h _ => ind (¬ narrow h.trapdoor ((D.shift h.place).symm h.table))) =
      ∑' z, D.world z * ind (¬ narrow z.1 z.2) := by
    simp only [atEnd, Equiv.symm_apply_apply, wp_const, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [wins_eq, wide_eq, ← h1]
  exact ENNReal.toReal_mono (atEnd_ne_top _ _) (atEnd_mono Z fun _ _ _ => ind_mono fun ⟨_, _, h⟩ => h)
theorem inWorld_wide (narrow : D.Trapdoor → D.Table → Prop) :
    (inWorld M aim fun _ z _ _ => ind (¬ narrow z.1 z.2)).toReal = D.wide narrow := by
  simp only [wide_eq, inWorld, wp_const, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end Players
end Aggregate

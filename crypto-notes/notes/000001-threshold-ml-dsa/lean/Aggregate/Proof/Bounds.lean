import Aggregate.Proof.Extract
import Aggregate.Statement.Inner
/-! The bounds, from the shared steps. -/
noncomputable section
namespace Aggregate.Proof
open Classical Common Function Form
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Γ : Scheme} [Inhabited Γ.Sig] {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
  (M : F.Machine U)

theorem ne_top {a : ℝ≥0∞} (h : a ≤ 1) : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
theorem real_le {ι : Type} [Fintype ι] {a b : ℝ≥0∞} {c : ι → ℝ≥0∞} (h : a ≤ b + ∑ i, c i) (hb : b ≤ 1)
    (hc : ∀ i, c i ≤ 1) : a.toReal ≤ b.toReal + ∑ i, (c i).toReal := by
  have hs : ∑ i, c i ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => ne_top (hc i)
  rw [← ENNReal.toReal_sum fun i _ => ne_top (hc i), ← ENNReal.toReal_add (ne_top hb) hs]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne_top hb, hs⟩) h
theorem ind_le {ι : Type} [Fintype ι] {P B : Prop} {C : ι → Prop} (h : P → B ∨ ∃ i, C i) :
    ind P ≤ ind B + ∑ i, ind (C i) := by
  by_cases hP : P
  · rcases h hP with hB | ⟨i, hi⟩
    · exact (ind_mono fun _ => hB).trans le_self_add
    · exact ((ind_mono fun _ => hi).trans
        (Finset.single_le_sum (f := fun i => ind (C i)) (fun _ _ => zero_le) (Finset.mem_univ i))).trans le_add_self
  · exact (ind_false hP).le.trans zero_le

/-- A win is a failure of the proof system or a hit of one tester. -/
theorem split {ι : Type} [Fintype ι] (aim : ι → (Fin U → Γ.PK) → Place) (users : ι → Fin U → Prop) (good)
    (h : ∀ (r : F.Run U) pk u e, r.Forges pk u e → ∃ i, users i u ∧ F.place r.sub e = aim i pk) :
    advantage M ≤ Form.failure M (fun _ => unif D.Table) (fun x w => ¬ good x w) + ∑ i, (onTables M
      (fun _ => unif D.Table) fun k T s r => ind (Hit (aim i) (users i) good (pub k) T s r)).toReal := by
  rw [advantage_eq, failure_eq]
  refine real_le ?_ (onTables_le_one _ _ fun _ _ _ _ => ind_le_one _)
    fun _ => onTables_le_one _ _ fun _ _ _ _ => ind_le_one _
  rw [← onTables_sum, ← onTables_add]
  refine onTables_mono _ _ fun k T s r => ind_le ?_
  rintro ⟨u, e, hf⟩
  by_cases hg : good (F.stmt T s r.sub) r.wit
  · obtain ⟨i, hu, hp⟩ := h r _ u e hf
    exact .inr ⟨i, target_isSome _ _ hu hf hp, hg⟩
  · exact .inl ⟨hf.1, hg⟩

/-- In the planted world a hit decodes for one of the keys `key j`, or shows the event `B`. -/
theorem hit_le {ι : Type} [Fintype ι] (aim) (users : Fin U → Prop) (good) (key : ι → Fin U)
    (hk : ∀ u, users u → ∃ j, key j = u) (B : (Fin U → Γ.PK) → D.Trapdoor → D.Table → F.Salt → F.Run U → Prop)
    (hB : ∀ pk z s r y, z ∈ D.world.support → let T := D.shift (aim pk) z.2
      (r.accepted → F.admitted T r.view.lists r.sub) → r.target aim users pk = some y → good (F.stmt T s r.sub) r.wit →
      ¬ Valid Γ y.2.1 y.2.2 (decoded z.1 T r.sub r.wit y.2) → B pk z.1 T s r) :
    (onTables M (fun _ => unif D.Table) fun k T s r => ind (Hit aim users good (pub k) T s r)).toReal ≤
      D.gap (tester M aim users good) + ∑ j, Γ.euf .closed (forger M aim users (key j)) +
      (inWorld M aim fun k z s r => ind (B (pub k) z.1 (D.shift (aim (pub k)) z.2) s r)).toReal := by
  refine (hop M aim users good).trans ?_
  rw [add_assoc, add_comm (∑ j, _)]
  refine add_le_add_right (le_trans (real_le (c := fun j => inWorld M aim fun k z _ r =>
      ind (Decodes aim users (key j) (pub k) z.1 (D.shift (aim (pub k)) z.2) r)) ?_
    (inWorld_le_one _ _ fun _ _ _ _ => ind_le_one _) fun _ => inWorld_le_one _ _ fun _ _ _ _ => ind_le_one _)
    (add_le_add_right (Finset.sum_le_sum fun j _ => forger_wins M aim users (key j)) _)) _
  rw [← inWorld_sum, ← inWorld_add]
  refine inWorld_mono _ _ fun k z s r hz ha => ind_le ?_
  rintro ⟨ht, hg⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
  by_cases hv : Valid Γ y.2.1 y.2.2 (decoded z.1 (D.shift (aim (pub k)) z.2) r.sub r.wit y.2)
  · obtain ⟨j, hj⟩ := hk _ (target_spec aim users hy).1
    exact .inr ⟨j, y.2, hj ▸ hy, hv⟩
  · exact .inl (hB _ z s r y hz ha hy hg hv)

theorem twoLayer : TwoLayer Γ Place D F U M := by
  intro addr hp aim
  refine (split M aim (fun u => (· = u)) F.proof.rel fun r pk u e hf => ⟨u, rfl, by rw [hp, hf.2.2.1]⟩).trans
    (add_le_add_right (Finset.sum_le_sum fun u _ => ?_) _)
  refine (hit_le M (aim u) (· = u) _ (fun _ : Unit => u) (fun _ h => ⟨(), h.symm⟩) (Refuted (aim u) (· = u))
    fun pk z s r y _ _ hy hg hv => ⟨y, hy, hg, hv⟩).trans ?_
  simpa using player_wins M (aim u) (· = u)

theorem byPosition : ByPosition Γ Place D F U M := by
  refine (split M (fun α _ => α) (fun _ => ⊤) F.proof.rel fun r pk u e _ => ⟨_, trivial, rfl⟩).trans
    (add_le_add_right (Finset.sum_le_sum fun α _ => ?_) _)
  exact (hit_le M (fun _ => α) ⊤ _ id (fun u _ => ⟨u, rfl⟩) (Refuted (fun _ => α) ⊤)
    fun pk z s r y _ _ hy hg hv => ⟨y, hy, hg, hv⟩).trans (add_le_add_right (player_wins M _ _) _)

omit [Inhabited Γ.Sig] [Fintype Place] in
theorem no_opening {narrow} (hb : D.Binds narrow) {K T₀ o w e} (hz : (K, T₀) ∈ D.world.support) (hn : narrow K T₀)
    (h1 : F.place o e ∈ F.cover o e)
    (h2 : (F.cover o e).card ≤ D.limit) (hv : ¬ Valid Γ e.1 e.2 (decoded K (D.shift (F.place o e) T₀) o w e)) {X}
    (hX : D.Opens (D.shift (F.place o e) T₀) (F.cover o e) (F.digest o w e) X) :
    ¬ Valid Γ e.1 e.2 (F.unpack e.1 e.2 (X (F.place o e))) := by
  rwa [decoded, hb K T₀ _ _ _ X hz hn h1 h2 hX] at hv

omit [Inhabited Γ.Sig] [Fintype Place] in
theorem meaning : Meaning Γ Place D F := by
  intro L Z narrow hb hf
  rw [Form.inner, Layers.unsound, wins_map]
  refine (wins_le_add Z (w₂ := fun h y => _ ∨ y.Passes h ∧ L.Collides (L.clash h.public y) ∨
    y.Passes h ∧ L.Misfolds (L.fold h.public y))
    fun h y ⟨T₀, hz, hT⟩ ⟨hy, hp, hv⟩ => ?_).trans (add_le_add (wins_wide Z narrow) ((wins_le_add Z
      fun _ _ _ h => h).trans (add_le_add_right (wins_le_add Z fun _ _ _ h => h) _)))
  by_cases hn : narrow h.trapdoor T₀
  swap
  · exact .inl (by rwa [hT, Equiv.symm_apply_apply])
  obtain ⟨h1, h2, h3, h4 | h4⟩ := hf h y hy
  · refine .inr (.inl ⟨h4, fun ⟨X, hX, hV⟩ => ?_⟩)
    have := hV _ h1
    rw [h3] at this
    rw [hT, ← hp] at hv hX
    exact no_opening hb hz hn h1 h2 hv hX this
  · exact .inr (.inr (h4.imp (⟨hy, ·⟩) (⟨hy, ·⟩)))

omit [Fintype Place] [Inhabited Γ.Sig] in
theorem false_of_won {L : F.Layers} (hf : L.Faithful) {narrow} (hb : D.Binds narrow) {h : F.Held} {y T₀}
    (hz : (h.trapdoor, T₀) ∈ D.world.support) (hT : h.table = D.shift h.place T₀) (hn : narrow h.trapdoor T₀)
    (hw : F.Won h y) : let x := (L.below y).1; ¬ ∃ X, D.Opens h.table x.places x.digest X ∧
      ∀ β ∈ x.places, Valid Γ (x.signer β).1 (x.signer β).2 (F.unpack (x.signer β).1 (x.signer β).2 (X β)) := by
  rintro x ⟨X, hX, hV⟩
  obtain ⟨hy, hp, hv⟩ := hw
  obtain ⟨h1, h2, h3, -⟩ := hf h y hy
  have := hV _ h1
  rw [h3] at this
  rw [hT, ← hp] at hv hX
  exact no_opening hb hz hn h1 h2 hv hX this
omit [Fintype Place] [Inhabited Γ.Sig] in
theorem splits : Splits Γ Place D F := by
  intro L Z hf
  have e : inner Z = Z.wins F.Won := rfl
  have le (w : F.Held → F.Candidate → Prop) : Z.wins (fun h y => F.Won h y ∧ w h y) ≤ Z.wins F.Won :=
    wins_mono Z fun _ _ _ h => h.1
  have three (a b c x : ℝ) (ha : a ≤ x) (hb : b ≤ x) (hc : c ≤ x) : a + (b + c) ≤ 3 * x := by linarith
  simp only [e, Layers.decided, Layers.cases]
  refine ⟨(wins_le_add Z (w₂ := fun h y => (F.Won h y ∧ L.Collides (L.clash h.public y)) ∨
    F.Won h y ∧ L.Misfolds (L.fold h.public y)) fun h y _ hw => ?_).trans
    (add_le_add_right (wins_le_add Z fun _ _ _ h => h) _), three _ _ _ _ (le _) (le _) (le _), fun narrow hb => ?_⟩
  · exact (hf h y hw.1).2.2.2.imp (⟨hw, ·⟩) (·.imp (⟨hw, ·⟩) (⟨hw, ·⟩))
  · rw [Layers.unsound, wins_map]
    refine (wins_le_add Z fun h y ⟨T₀, hz, hT⟩ ⟨hw, ha⟩ => ?_).trans (add_le_add_left (wins_wide Z narrow) _)
    by_cases hn : narrow h.trapdoor T₀
    · exact .inr ⟨ha, false_of_won hf hb hz hT hn hw⟩
    · exact .inl (by rwa [hT, Equiv.symm_apply_apply])

omit [Fintype Place] [Inhabited Γ.Sig] in
theorem priced {L : F.Layers} (hf : L.Faithful) {narrow} (hb : D.Binds narrow) {bad : F.Held → F.Candidate → Prop}
    (h : ∀ h y, y.Passes h → (let x := (L.below y).1; (L.accepts h.public x (L.below y).2 ∧ ¬ ∃ X,
      D.Opens h.table x.places x.digest X ∧ ∀ β ∈ x.places,
        Valid Γ (x.signer β).1 (x.signer β).2 (F.unpack (x.signer β).1 (x.signer β).2 (X β))) ∨
      L.Collides (L.clash h.public y) ∨ L.Misfolds (L.fold h.public y)) → bad h y) (Z) :
    inner Z ≤ D.wide narrow + Z.wins fun h y => F.Won h y ∧ bad h y := by
  have e : inner Z = Z.wins F.Won := rfl
  rw [e]
  refine (wins_le_add Z fun k y ⟨T₀, hz, hT⟩ hw => ?_).trans (add_le_add_left (wins_wide Z narrow) _)
  by_cases hn : narrow k.trapdoor T₀
  · exact .inr ⟨hw, h k y hw.1 ((hf k y hw.1).2.2.2.imp_left (⟨·, false_of_won hf hb hz hT hn hw⟩))⟩
  · exact .inl (by rwa [hT, Equiv.symm_apply_apply])

theorem flatDigest : FlatDigest Γ Place D F U M := by
  intro addr hp hd narrow hb hf aim
  refine (split M aim (fun u => (· = u)) ⊤ fun r pk u e hf => ⟨u, rfl, by rw [hp, hf.2.2.1]⟩).trans ?_
  have h0 : Form.failure M (fun _ => unif D.Table) (fun x w => ¬ (⊤ : F.Stmt → F.proof.Wit → Prop) x w) = 0 := by
    rw [failure_eq]
    simp [onTables, ind, wp_const]
  rw [h0, zero_add]
  refine Finset.sum_le_sum fun u _ => (hit_le M (aim u) (· = u) _ (fun _ : Unit => u) (fun _ h => ⟨(), h.symm⟩)
    (fun pk K T s r => (r.accepted ∧ ∀ w, ¬ F.proof.rel (F.stmt T s r.sub) w) ∨
      ¬ narrow K ((D.shift (aim u pk)).symm T)) ?_).trans ?_
  · intro pk z s r y hz T ha hy _ hv
    obtain ⟨-, hy, hpl⟩ := target_spec _ _ hy
    by_cases hn : narrow z.1 z.2
    · refine .inl ⟨hy.1, fun w hw => ?_⟩
      obtain ⟨h1, h2, X, hX, hV⟩ := hf T s _ _ w _ (ha hy.1) hw hy.2.1
      simp only [T, ← hpl] at hX hv
      exact no_opening hb hz hn h1 h2 hv (hd _ w _ _ ▸ hX) hV
    · exact .inr (by rwa [Equiv.symm_apply_apply])
  · rw [unsound, failure_eq, onTables_world, ← inWorld_wide M (aim u) narrow, Finset.univ_unique, Finset.sum_singleton,
      ← ENNReal.toReal_add (ne_top (inWorld_le_one _ _ fun _ _ _ _ => ind_le_one _))
        (ne_top (inWorld_le_one _ _ fun _ _ _ _ => ind_le_one _)), ← inWorld_add]
    refine add_le_add_right (ENNReal.toReal_mono ?_ (inWorld_mono _ _ fun k z s r _ _ => ?_)) _
    · rw [inWorld_add]
      exact ENNReal.add_ne_top.2 ⟨ne_top (inWorld_le_one _ _ fun _ _ _ _ => ind_le_one _),
        ne_top (inWorld_le_one _ _ fun _ _ _ _ => ind_le_one _)⟩
    · rw [Equiv.symm_apply_apply, ← Finset.sum_singleton (fun _ : Unit => ind (¬ narrow z.1 z.2)) ()]
      exact ind_le (C := fun _ : Unit => ¬ narrow z.1 z.2) fun h => h.imp_right fun h => ⟨(), h⟩

omit [Inhabited Γ.Sig] in
/-- No test tells two distributions on one point apart. -/
theorem gap_zero (D : DigestScheme Place) (T₀ : D.Table) (h : ∀ T, T = T₀) (test) : D.gap test = 0 := by
  have : ∀ T, test T = test T₀ := fun T => congrArg _ (h T)
  simp only [DigestScheme.gap, chance_eq, bind_eq, sample_bind, wp_draw, this, ENNReal.tsum_mul_right, PMF.tsum_coe,
    sub_self, abs_zero]

theorem flat {F : Form Γ (noDigest Γ.Sig)} (M : F.Machine U) : Flat Γ F U M := by
  intro hf
  refine (split M (fun _ _ => ()) (fun u => (· = u)) F.proof.rel fun r pk u e _ => ⟨u, rfl, rfl⟩).trans
    (add_le_add_right (Finset.sum_le_sum fun u _ => ?_) _)
  refine (hit_le M (fun _ => ()) (· = u) _ (fun _ : Unit => u) (fun _ h => ⟨(), h.symm⟩) (fun _ _ _ _ _ => False)
    ?_).trans ?_
  · intro pk z s r y _ T ha hy hg hv
    obtain ⟨-, hy, -⟩ := target_spec _ _ hy
    obtain ⟨-, -, X, hX, hV⟩ := hf T s _ _ _ _ (ha hy.1) hg hy.2.1
    exact hv (show Valid Γ _ _ (F.unpack _ _ (F.digest _ _ _)) from (show X () = _ from hX) ▸ hV)
  · have : (noDigest Γ.Sig).gap (tester M (fun _ => ()) (· = u) F.proof.rel) = 0 := by
      exact gap_zero _ (fun _ => ()) (fun _ => rfl) _
    simp [this, inWorld, ind, wp_const]

omit [Inhabited Γ.Sig] in
theorem extraction : Extraction Γ Place D F U := fun A n _ h hn =>
  (failure_le A _ _).trans (h n _ (prover_calls hn _))
omit [Inhabited Γ.Sig] in
theorem soundness : Soundness Γ Place D F U := fun A n _ _ h hn =>
  (failure_le A _ _).trans (h n _ (prover_calls hn _))

theorem counts : Counts Γ Place D F U M := by
  refine fun aim users n => ⟨fun h u pk => ?_, fun h z K T s => ?_⟩
  · unfold forger
    simp only [bind_eq, sample_bind]
    refine calls_mono (calls_bind (b := n + 0) (calls_inside _ _) fun made z s => calls_bind (b := 0)
      (play_calls h (fun i m => ?_) fun _ _ => trivial) fun _ => trivial) (by omega)
    split_ifs
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact calls_mono (calls_inside _ _) (Nat.zero_le _)
  · exact calls_bind (b := 0) (play_calls h (fun _ _ => calls_inside _ _) fun _ => ⟨le_rfl, fun _ => trivial⟩)
      fun _ => trivial
end Aggregate.Proof

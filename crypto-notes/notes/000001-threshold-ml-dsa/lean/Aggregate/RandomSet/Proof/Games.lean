import Aggregate.RandomSet.Proof.Sets
import Aggregate.Proof.Bounds
/-! The hop, the forger and the player, for a random set. -/
noncomputable section
namespace Aggregate.RandomSet.Proof
open Classical Common Function Form Finset Aggregate.Proof
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
  (M : F.Machine U) (addr : Γ.PK → Place) (coin : PMF Bool)

theorem target_spec {r : F.Run U} {P pk y} (h : target r P pk = some y) : r.Forges pk y.1 y.2 ∧ Alone P r.sub y.2 := by
  simpa using List.find?_some h
theorem target_isSome {r : F.Run U} {P pk u e} (h : r.Forges pk u e) (ha : Alone P r.sub e) : (target r P pk).isSome := by
  refine List.find?_isSome.2 ⟨(u, e), List.pair_mem_product.2 ⟨List.mem_finRange u, h.2.1⟩, ?_⟩
  simpa using ⟨h, ha⟩
theorem play_mono {keys T s} {f g : F.Run U → ℝ≥0∞} (h : ∀ r, (r.accepted → F.admitted T r.view.lists r.sub) → f r ≤ g r) :
    wp (play M keys T s) f ≤ wp (play M keys T s) g :=
  wp_leaves (P := fun r => r.accepted → F.admitted T r.view.lists r.sub) (leaves_map _ _ _ fun _ h => h.2) h

/-- The mean of the value at the set that the keys give. -/
def overSets (f : (Fin U → Γ.PK × Γ.SK) → Finset Place → ℝ≥0∞) : ℝ≥0∞ :=
  wp (each U fun _ => Γ.keygen) fun keys => mean (picks addr coin (pub keys)) (f keys)
/-- The chance of an event in a run on the table planted at the set. -/
def planted (E : D.Trapdoor → D.Table → F.Salt → F.Run U → Prop) (keys : Fin U → Γ.PK × Γ.SK) (P : Finset Place) : ℝ≥0∞ :=
  mean D.world fun z => mean (unif F.Salt) fun s => wp (play M keys (shifts D P z.2) s) fun r => ind (E z.1 (shifts D P z.2) s r)
theorem planted_le (E keys P) : planted M E keys P ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => wp_le_one _ fun _ => ind_le_one _
theorem overSets_le {f} (h : ∀ k P, f k P ≤ 1) : overSets (U := U) addr coin f ≤ 1 :=
  wp_le_one _ fun _ => mean_le_one _ (h _)

/-- The events: a target with a witness, a target of key u that decodes, and a target that does not. -/
def Hit (pk : Fin U → Γ.PK) (P : Finset Place) (T : D.Table) (s : F.Salt) (r : F.Run U) : Prop :=
  (target r P pk).isSome ∧ F.proof.rel (F.stmt T s r.sub) r.wit
@[inherit_doc Hit] def Decodes (u : Fin U) (pk : Fin U → Γ.PK) (P : Finset Place) (K : D.Trapdoor) (T : D.Table)
    (r : F.Run U) : Prop := ∃ e, target r P pk = some (u, e) ∧ Valid Γ e.1 e.2 (decoded K T r.sub r.wit e)
@[inherit_doc Hit] def Refuted (pk : Fin U → Γ.PK) (P : Finset Place) (K : D.Trapdoor) (T : D.Table) (s : F.Salt)
    (r : F.Run U) : Prop := ∃ y, target r P pk = some y ∧ F.proof.rel (F.stmt T s r.sub) r.wit ∧
      ¬ Valid Γ y.2.1 y.2.2 (decoded K T r.sub r.wit y.2)
/-- The chance of a hit on uniform tables. -/
def plain : ℝ≥0∞ := overSets addr coin fun k P => mean (unif D.Table) fun T => mean (unif F.Salt) fun s =>
  wp (play M k T s) fun r => ind (Hit (pub k) P T s r)

/-- On uniform tables the run does not depend on the set. -/
theorem forged_le {W : ℕ} (h : Covers F addr W) : coin true * coin false ^ (min W U - 1) * onTables M
    (fun _ => unif D.Table) (fun k T s r => ind ((∃ u e, r.Forges (pub k) u e) ∧ F.proof.rel (F.stmt T s r.sub) r.wit)) ≤
      plain M addr coin := by
  have mul : ∀ {α : Type} (p : Closed α) (c : ℝ≥0∞) (f : α → ℝ≥0∞), c * wp p f = wp p fun a => c * f a := fun p c f => by
    simpa using (wp_tsum (ι := Unit) p (fun _ => c) fun _ => f).symm
  rw [onTables, mul]
  refine wp_mono _ fun k => ?_
  rw [mean_comm]
  refine (mean_mul (unif D.Table) _ _).ge.trans (mean_mono _ fun T _ => ?_)
  rw [mean_comm]
  refine (mean_mul (unif F.Salt) _ _).ge.trans (mean_mono _ fun s _ => ?_)
  rw [mul, mean, ← wp_tsum]
  refine play_mono M fun r ha => ?_
  by_cases hw : (∃ u e, r.Forges (pub k) u e) ∧ F.proof.rel (F.stmt T s r.sub) r.wit
  · obtain ⟨⟨u, e, hf⟩, hr⟩ := hw
    obtain ⟨⟨K, -⟩, -⟩ := D.world.support_nonempty
    obtain ⟨h1, h2⟩ := h.2 ⟨F.place r.sub e, K, T, s, r.view.lists⟩ ⟨r.sub, r.wit, e⟩ ⟨ha hf.1, hr, hf.2.1⟩
    have := alone_ge coin (l := List.ofFn fun u => addr (pub k u)) (by
      rw [h.1, hf.2.2.1]; exact List.mem_ofFn.2 ⟨u, rfl⟩) h1 h2
    rw [List.length_ofFn] at this
    exact (mul_le_of_le_one_right zero_le (ind_le_one _)).trans (this.trans
      (mean_mono _ fun P _ => ind_mono fun hP => ⟨target_isSome hf hP, hr⟩))
  · rw [ind_false hw, mul_zero]; exact zero_le

theorem hop : (plain M addr coin).toReal ≤ D.gap (tester M addr coin) +
    (overSets addr coin fun k P => planted M (fun _ => Hit (pub k) P) k P).toReal := by
  have h1 : chance (do tester M addr coin (← sample (unif D.Table))) = (plain M addr coin).toReal := by
    rw [chance_eq]; congr 1
    simp only [tester, bind_eq, sample_bind, wp_draw, wp_bind, pure_eq, wp_ret, ← wp_tsum, plain, overSets, Hit]
    refine congrArg _ (funext fun k => (mean_comm (unif D.Table) (picks addr coin (pub k)) _).trans
      (congrArg _ (funext fun P => ?_)))
    exact unif_perm (shifts D P) fun T => ∑' s, unif F.Salt s * wp (play M k T s) fun r =>
      ind ((target r P (pub k)).isSome ∧ F.proof.rel (F.stmt T s r.sub) r.wit)
  have h2 : chance (do tester M addr coin (← sample D.world).2) =
      (overSets addr coin fun k P => planted M (fun _ => Hit (pub k) P) k P).toReal := by
    rw [chance_eq]; congr 1
    simp only [tester, bind_eq, sample_bind, wp_draw, wp_bind, pure_eq, wp_ret, ← wp_tsum, overSets, planted, Hit]
    exact congrArg _ (funext fun k => mean_comm D.world (picks addr coin (pub k)) _)
  rw [DigestScheme.gap, h1, h2]
  linarith [neg_abs_le ((overSets addr coin fun k P => planted M (fun _ => Hit (pub k) P) k P).toReal -
    (plain M addr coin).toReal)]

theorem hit_le : overSets addr coin (fun k P => planted M (fun _ => Hit (pub k) P) k P) ≤
    overSets addr coin (fun k P => planted M (Refuted (pub k) P) k P) +
      ∑ u, overSets addr coin fun k P => planted M (fun K T _ => Decodes u (pub k) P K T) k P := by
  simp only [overSets, planted, ← wp_sum, ← wp_add, ← mean_sum, ← mean_add]
  refine wp_mono _ fun k => mean_mono _ fun P _ => mean_mono _ fun z _ => mean_mono _ fun s _ => wp_mono _ fun r =>
    ind_le fun ⟨ht, hr⟩ => ?_
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
  exact (Classical.em _).symm.imp (fun hv => ⟨y, hy, hr, hv⟩) fun hv => ⟨y.1, y.2, hy, hv⟩

theorem player_wins : (overSets addr coin fun k P => planted M (Refuted (pub k) P) k P).toReal ≤
    inner (player M addr coin) := by
  rw [inner, Player.wins, chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  simp only [overSets, planted, player, bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw, serve_bind, serve_ret]
  refine wp_mono _ fun keys => mean_mono _ fun P _ => mean_mono _ fun z _ => mean_mono _ fun s _ => ?_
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
    obtain ⟨hf, hp⟩ := target_spec hy
    cases hl
    exact ⟨⟨a.1, a.2.2, y.2⟩, by simp only [hy, Option.map_some, Option.mem_def], ⟨hf.1.2, hr, hf.2.1⟩, hp, hv⟩

/-- A target of key u has its address in the set. -/
theorem decodes_le (hp : ∀ o e, F.place o e = addr e.1) (u : Fin U) :
    overSets addr coin (fun k P => planted M (fun K T _ => Decodes u (pub k) P K T) k P) ≤
      coin true * overSets addr coin fun k P => planted M (fun K T _ => Decodes u (pub k) (insert (addr (pub k u)) P) K T)
        k (insert (addr (pub k u)) P) := by
  have := wp_tsum (ι := Unit) (each U fun _ => Γ.keygen) (fun _ => coin true) fun _ k => mean (picks addr coin (pub k))
    fun P => planted M (fun K T _ => Decodes u (pub k) (insert (addr (pub k u)) P) K T) k (insert (addr (pub k u)) P)
  simp only [tsum_fintype, univ_unique, sum_singleton] at this
  rw [overSets, overSets, ← this]
  refine wp_mono _ fun k => le_trans (mean_mono _ fun P _ => ?_) (mean_mem coin (List.mem_ofFn.2 ⟨u, rfl⟩)
    fun P => planted M (fun K T _ => Decodes u (pub k) P K T) k P).le
  by_cases h : addr (pub k u) ∈ P
  · rw [ind_pos h, one_mul]
  · refine (mean_le _ fun z _ => mean_le _ fun s _ => (wp_mono _ fun r => (ind_false ?_).le).trans (wp_const _ 0).le).trans
      zero_le
    rintro ⟨e, he, -⟩
    obtain ⟨hf, ha⟩ := target_spec he
    exact h ((show e.1 = pub k u from hf.2.2.1) ▸ hp r.sub e ▸ ha.1)

theorem forger_wins [Inhabited Γ.Sig] (u : Fin U) : (overSets addr coin fun k P => planted M (fun K T _ =>
    Decodes u (pub k) (insert (addr (pub k u)) P) K T) k (insert (addr (pub k u)) P)).toReal ≤
      Γ.euf .closed (forger M addr coin u) := by
  have : Γ.euf .closed (forger M addr coin u) = chance _ := rfl
  rw [this, chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  rw [overSets, ← wp_each_update _ u]
  simp only [forger, bind_eq, pure_eq, wp_bind, serve_bind, serve_inside, inside_closed, wp_ret, sample_bind,
    serve_draw, wp_draw, serve_ret, planted]
  refine wp_mono _ fun k => wp_mono _ fun made => ?_
  have hp : pub (update made u (k.1, (made u).2)) = pub (update made u k) := by
    funext i; by_cases hi : i = u <;> simp [pub, hi]
  have hu : pub (update made u k) u = k.1 := by simp [pub]
  simp only [hp, hu]
  refine mean_mono _ fun P _ => mean_mono _ fun z _ => mean_mono _ fun s _ => ?_
  generalize insert (addr k.1) P = P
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
    exact (target_spec he).1.2.2.2.1 hv
  · rintro a v ⟨_, log⟩ ⟨rfl, hl⟩
    by_cases hd : Decodes u (pub (update made u k)) P z.1 (shifts D P z.2)
      ⟨a.1, a.2.1 ∧ F.admitted (shifts D P z.2) v.lists a.1, a.2.2, v⟩
    · obtain ⟨e, he, hv⟩ := hd
      have hf := (target_spec he).1
      have h1 : e.1 = k.1 := by simpa [pub] using hf.2.2.1
      simp only [he, Option.elim]
      refine (ind_le_one _).trans ((wp_const _ 1).ge.trans (wp_leaves (P := id) (h1 ▸ hv) fun b hb => ?_))
      exact (ind_true ⟨hb, fun hm => hf.2.2.2.2 (hl _ hm)⟩).ge
    · exact (ind_false hd).le.trans zero_le
end Aggregate.RandomSet.Proof

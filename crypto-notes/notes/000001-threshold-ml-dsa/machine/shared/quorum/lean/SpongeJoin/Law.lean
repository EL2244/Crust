import SpongeJoin.Box
import SpongeJoin.LawA
import Moulin.JFar
import Moulin.JBudget
/-! The laws of the tables. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open Perm (mlkemAt tables)
attribute [local irreducible] Perm.points

theorem tables_mass : tables.mass = 1 := prodF_mass _ (fun _ => y_mass) _
theorem tblLaw_E (d : Dist Pad) (E : Env) (f : Tbl → Rat) : (tblLaw d E).E f = d.E fun pad => tables.E fun τ => f (plantT E pad τ) := by
  simp only [tblLaw, E_bind, E_map]
theorem tables_mix (f : Tbl → Rat) : (tables.E fun τ => tables.E fun j => f (mixJ τ j)) = tables.E f := prodF_mix y_mass _ JPt _ f
theorem tpt_of_A {p : XQ} (h : p ∈ (univ Rho).flatMap ptsA) : p.1 = .shake128 ∧ TPt p := by
  obtain ⟨ρ, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨n, a, b, c, d⟩ := mem_ptsA.1 h
  refine ⟨b, fun x m => ?_, .inl ⟨b, by rw [c, List.length_append, rhoBytes_len]; exact (by decide : 32 + 2 < 1800), d⟩⟩
  rcases List.mem_append.1 (c ▸ m) with m | m
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    exact Nat.mod_lt _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    omega
theorem known_A (E : Env) (pad : Pad) {p : XQ} (h : p.1 = .shake128) : (known E pad p).isSome ↔ p ∈ (univ Rho).flatMap ptsA :=
  (known_iff E pad p).trans (or_iff_left fun m => by
    obtain ⟨c, -, m⟩ := List.mem_flatMap.1 m
    exact nomatch h.symm.trans (mem_pts.1 m).1)
theorem answerT_plant (E : Env) (pad : Pad) (τ : Tbl) :
    (fun p => (answer id E pad p).elim .inl fun p => if TPt p then .inl (τ p) else .inr p) = answerT E (plantT E pad τ) := funext fun p => by
  unfold answerT plantT answer
  by_cases c : p.1 = .shake128
  · have a := known_A E pad c
    have b := known_A E (fun _ => []) c
    rw [if_pos c]
    cases k : known E pad p with
    | some y => rw [if_pos (tpt_of_A (a.1 (by rw [k]; rfl))).2]; rfl
    | none =>
      rw [k] at a
      rw [Option.not_isSome_iff_eq_none.1 fun z => Bool.false_ne_true (a.2 (b.1 z))]
      rfl
  · have e : known E (fun _ => []) p = known E pad p := by
      obtain ⟨d, x, i⟩ := p
      cases d <;> first | rfl | exact absurd rfl c
    rw [if_neg c, e]
    cases k : known E pad p with
    | none => rfl
    | some y =>
      rw [if_neg fun t => ?_]
      · rfl
      · obtain ⟨d, x, i⟩ := p
        obtain ⟨rfl, l, -⟩ := t.2.resolve_left fun z => c z.1
        have := answer_h id E pad (x := x) (by dsimp only at l; omega) i
        rw [answer_inl id E pad k] at this
        cases this
theorem onto_trT {α : Type} (E : Env) (pad : Tbl) (T : Orc α) : onto askP (tr (answerT E pad) T) = onto (askE E pad) T := by
  induction T with
  | ret a => rfl
  | coin d k ih => exact congrArg _ (funext ih)
  | ask p k ih =>
    cases e : answerT E pad p with
    | inl y => rw [tr_inl e, ih]; simp only [onto, askE, e, Sum.elim_inl, Prog.bind]
    | inr z => rw [tr_inr e]; simp only [onto, askE, e, Sum.elim_inr, ih]
theorem plus_le {β : Type} {d : Dist β} {f g : β → Rat} {a c : Rat} (c0 : 0 ≤ c) (h : ∀ x, f x ≤ a * g x + c) : d.E f ≤ a * d.E g + c := by
  rw [← E_mul_left]
  exact Rat.le_trans (E_mono _ h) (Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)))
attribute [local irreducible] envLaw goodPads padLaw tables tblLaw
theorem env_pt {α : Type} (T : Orc α) {n : Nat} (hT : T.Budget (fun _ => 1) n) (g : α → Rat) (hg : Test g) {V : Env → Tbl → Rat}
    (h : ∀ E pad, runP (onto (askE E pad) T) g ≤ V E pad) : (T.run (lazy (univ Y)) []).E (fun r => g r.1) ≤
      fac n * (envLaw.E fun E => (tblLaw goodPads E).E fun pad => V E pad) + 1 / 2 ^ 278 := by
  have c0 : (0 : Rat) ≤ 1 / 2 ^ 279 := by decide +kernel
  have f0 : 0 ≤ fac n := by unfold fac; split; decide +kernel; exact Rat.pow_nonneg (by decide +kernel)
  rw [show (1 / 2 ^ 278 : Rat) = 1 / 2 ^ 279 + 1 / 2 ^ 279 by decide +kernel, ← Rat.add_assoc]
  refine Rat.le_trans (env_le id (fun _ _ h => h) T g hg) (Rat.add_le_add_right.2 (plus_le c0 fun E => ?_))
  rw [tblLaw_E]
  refine plus_le c0 fun pad => ?_
  rw [fill_table univY_ne (fun _ _ => 0) (fun _ => TPt.mem), ← tables_eq]
  refine plus_le c0 fun τ => Rat.le_trans ?_ (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left (h E _) f0))
  have b : Budget (fun _ => 1) (tr (answerT E (plantT E pad τ)) T) n := budget_tr (fun _ _ _ => Nat.le_refl 1) hT
  rw [tr_tr, answerT_plant, ← onto_trT, fac]
  split
  · next c => exact Rat.le_trans (blocks_far _ c b hg) (Rat.add_le_add_left.2 (by decide +kernel))
  · exact Rat.le_trans (blocks_le _ _ b g fun a => (hg a).1) (Rat.le_trans (le_of_eq' (Rat.add_zero _).symm) (Rat.add_le_add_left.2 c0))
theorem fed_of {E τ} (h : (tblLaw goodPads E).Supp τ) : Fed E τ := by
  unfold tblLaw at h
  obtain ⟨pad, a, h⟩ := supp_bind h
  obtain ⟨σ, -, rfl⟩ := supp_map h
  refine ⟨pad, a, funext fun p => ?_⟩
  unfold plantT
  split
  · cases known E pad p <;> rfl
  · rfl
theorem answerT_mix (E : Env) (τ j : Tbl) : answerT E (mixJ τ j) = answerT E τ := funext fun p => by
  unfold answerT mixJ
  split
  · next c => rw [if_neg c.not_J]
  · rfl
theorem mix_plant (E : Env) (pad : Pad) (τ j : Tbl) : mixJ (plantT E pad τ) j = plantT E pad (mixJ τ j) := funext fun p => by
  simp only [mixJ, plantT]
  by_cases c : JPt p
  · rw [if_pos c, if_pos c, if_neg fun z => nomatch z.symm.trans c.1]
  · rw [if_neg c, if_neg c]
theorem mix_law (d : Dist Pad) (E : Env) (f : Tbl → Rat) : ((tblLaw d E).E fun τ => tables.E fun j => f (mixJ τ j)) = (tblLaw d E).E f := by
  simp only [tblLaw_E, mix_plant]
  exact E_congr _ fun pad => tables_mix fun τ => f (plantT E pad τ)
theorem good_leT (E : Env) {f : Tbl → Rat} (h : ∀ x, 0 ≤ f x) : (tblLaw goodPads E).E f ≤ (tblLaw padLaw E).E f := by
  rw [tblLaw_E, tblLaw_E]
  exact good_le fun _ => E_nonneg _ fun _ => h _
theorem plant_law (f : Tbl → Rat) : (envLaw.E fun E => (tblLaw padLaw E).E f) = tables.E f := by
  generalize e : (univ Rho).flatMap ptsA = l
  have a := env_eq id (fun _ _ h => h) (Vecs.askAll l) fun ys => tables.E fun τ => f (put l ys τ)
  rw [askAll_fresh l (e ▸ nodup_ptsA) [] fun _ _ => rfl] at a
  rw [tables_eq, prodF_put (mass_unif univY_ne) _ fun p m => (tpt_of_A (e ▸ m)).2.mem, ← tables_eq]
  refine Eq.trans (E_congr _ fun E => ?_) a.symm
  rw [tblLaw_E]
  refine E_congr _ fun pad => ?_
  have k : ∀ p ∈ l, ∃ y, known E pad p = some y := fun p m => Option.isSome_iff_exists.1 ((known_iff E pad p).2 (.inl (e ▸ m)))
  rw [tr_askAll_inl (F := fun p => (known E pad p).getD fun _ => 0) l fun p m => by
    obtain ⟨y, z⟩ := k p m
    rw [answer_inl id E pad z, z]; rfl]
  simp only [Prog.run, E_pure, put_map]
  refine E_congr _ fun τ => congrArg f (funext fun p => ?_)
  unfold plantT
  by_cases m : p ∈ l
  · obtain ⟨y, z⟩ := k p m
    rw [if_pos m, if_pos (tpt_of_A (e ▸ m)).1, z]; rfl
  · rw [if_neg m]
    split
    · next c => rw [Option.not_isSome_iff_eq_none.1 fun z => m (e ▸ (known_A E pad c).1 z)]; rfl
    · rfl
attribute [local irreducible] Fips.matA Pf.matA Gives in
theorem matA_known {E : Env} {pad : Pad} (hE : envLaw.Supp E) (hp : goodPads.Supp pad) (τ : Tbl) (ρ : Rho) :
    Pf.matA (fun p => (answer id E pad p).elim id τ) (rhoBytes ρ) = E.xa ρ := (Prog.gives_matA _ _).unique (gives_of_tr τ (tr_matA id hE hp ρ))
/-- The matrices are read back from the planted streams. -/
theorem envOf_plant {E : Env} {pad : Pad} (hE : envLaw.Supp E) (hp : goodPads.Supp pad) (τ : Tbl) : envOf (plantT E pad τ) E = E := by
  have k : ∀ x j, plantT E pad τ (.shake128, x, j) = (answer id E pad (.shake128, x, j)).elim id τ := fun x j => by
    unfold plantT answer
    rw [if_pos rfl]
    cases known E pad (.shake128, x, j) <;> rfl
  have e : (fun ρ => Pf.matA (plantT E pad τ) (rhoBytes ρ)) = E.xa := funext fun ρ => by
    rw [← matA_known hE hp τ]
    simp only [Pf.matA, Lang.stream, k]
  rw [envOf, e]
theorem envOf_fed {E : Env} {τ : Tbl} (hE : envLaw.Supp E) (h : Fed E τ) : envOf τ E = E :=
  h.elim fun _ a => a.2 ▸ envOf_plant hE a.1 τ
theorem good_near {g : Pad → Rat} (h : ∀ x, -1 ≤ g x) : goodPads.E g ≤ padLaw.E g + 1 / 2 ^ 279 := by
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 pad_bad)
  unfold goodPads Dist.Pr
  rw [E_restrict, ← E_add]
  refine E_mono _ fun x => ?_
  have := h x
  by_cases c : x.Good
  · simp only [c, decide_true, if_true, not_true, decide_false, ind_false]; grind
  · simp only [c, decide_false, Bool.false_eq_true, if_false, not_false_iff, decide_true, ind_true]; grind
theorem envLaw_E (g : Env → Rat) : envLaw.E g = (unifT Sb).E fun sb => xaLaw.E fun xa => g ⟨xa, sb⟩ := by
  unfold envLaw
  simp only [E_bind, E_map]
  rw [E_comm]
theorem read_law (f : Env → Tbl → Rat) (h : ∀ E O, -1 ≤ f E O) :
    (envLaw.E fun E => (tblLaw goodPads E).E (f E)) ≤ (tables.E fun O => envLaw.E fun E => f (envOf O E) O) + 1 / 2 ^ 279 := by
  have s : (unifT Sb).mass = 1 := @PF.unifT_mass _ _ ⟨fun _ _ => 0⟩
  have p : ∀ xa sb sb' pad, plantT ⟨xa, sb⟩ pad = plantT ⟨xa, sb'⟩ pad := fun xa sb sb' pad => funext fun τ => funext fun ⟨d, x, i⟩ => by
    cases d <;> rfl
  have e : (tables.E fun O => envLaw.E fun E => f (envOf O E) O) = envLaw.E fun E => (tblLaw padLaw E).E fun O => f (envOf O E) O := by
    rw [E_comm, envLaw_E, envLaw_E]
    refine E_congr _ fun sb => ?_
    have := plant_law fun O => f (envOf O ⟨fun _ _ _ => 0, sb⟩) O
    simp only [envLaw_E, tblLaw_E, p _ _ sb, E_one s] at this
    simp only [tblLaw_E, envOf] at this ⊢
    rw [E_one PF.xaLaw_mass, this]
  rw [e, ← Rat.one_mul (envLaw.E fun E => (tblLaw padLaw E).E _)]
  refine Rat.le_trans (le_of_eq' (E_congr_supp fun E hE => E_congr_supp (g := fun O => f (envOf O E) O) fun O m => by rw [envOf_fed hE (fed_of m)]))
    (plus_le (by decide +kernel) fun E => ?_)
  rw [tblLaw_E, tblLaw_E, Rat.one_mul]
  exact good_near fun pad => Rat.le_trans (le_of_eq' (E_one tables_mass _).symm) (E_mono _ fun _ => h ..)
end Threshold.Moulin.Ora

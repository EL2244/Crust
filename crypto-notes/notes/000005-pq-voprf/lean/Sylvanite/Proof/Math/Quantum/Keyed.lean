import Sylvanite.Proof.Math.Quantum.O2hLaw
/-! Hashes keyed with long-lived secrets are a private random function. -/
open ENNReal Filter
namespace Sylvanite.Quantum
open Privacy Sylvanite.Comp
set_option linter.unusedSectionVars false

section Reindex
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} [DecidableEq Q] [DecidableEq Q']
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]

theorem unif_map_equiv {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : A ≃ B) :
    (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype B := by
  ext b; rw [map_equiv_apply]; simp [Fintype.card_congr e]

/-- A random oracle read along an injection is a random oracle. -/
theorem out_reindex {ι : Q → Q'} (hι : Function.Injective ι) (ε : ∀ q, R' (ι q) ≃ R q)
    (c : Comp Q R α) : Sylvanite.out (unif R) c [] =
      Sylvanite.out (unif R') (c.subst fun q => ε q <$> ask (ι q)) [] := by
  rw [Sylvanite.out, Sylvanite.out, run_subst]
  refine run_fst_eq (fun L L' => ∀ q, Log.get L q = (Log.get L' (ι q)).map (ε q)) ?_ c (by simp)
  intro q L L' h
  rw [run_map, run_ask]
  cases e : Log.get L' (ι q) with
  | some r =>
    rw [ro_of_some _ e, ro_of_some _ ((h q).trans (by rw [e]; rfl)), PMF.pure_map]
    exact .pure ⟨rfl, h⟩
  | none =>
    rw [ro_of_none _ e, ro_of_none _ ((h q).trans (by rw [e]; rfl)), PMF.map_comp,
      unif, ← unif_map_equiv (ε q), PMF.map_comp]
    refine .of_map _ _ _ fun r _ => ⟨rfl, fun x => ?_⟩
    by_cases hx : x = q
    · subst hx; simp
    · simp only [Function.comp]
      rw [Log.get_cons_ne hx, Log.get_cons_ne (hι.ne hx), h]

end Reindex

variable {Q J I A K α : Type} {R : Q → Type} {Out : I → Type} [DecidableEq Q] [DecidableEq J]
  [DecidableEq I] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ i, Fintype (Out i)]
  [∀ i, Nonempty (Out i)] {M : Reg Q}

/-- The hash function beside a table indexed by a secret's name and an input. -/
abbrev KeyR (R : Q → Type) (J : Type) (Out : I → Type) : Q ⊕ J × I → Type :=
  SumR R fun p => Out p.2

instance : ∀ y, Fintype (KeyR R J Out y) := by rintro (q | q) <;> infer_instance
instance : ∀ y, Nonempty (KeyR R J Out y) := by rintro (q | q) <;> infer_instance

/-- How a secret and an input are hashed. -/
structure Keying (R : Q → Type) (Out : I → Type) (A K : Type) where
  ins : I → A → Q
  e : ∀ i a, R (ins i a) ≃ Out i
  π : A → K
  inj : ∀ i a i' a', ins i a = ins i' a' → i = i' ∧ π a = π a'

variable (k : Keying R Out A K)

def hashL (q : Q) : Comp (Q ⊕ J × I) (KeyR R J Out) (R q) := ask (R := KeyR R J Out) (.inl q)

/-- The table is read from the hash function under the secrets `a`. -/
def Keying.read (a : J → A) : ∀ y, Comp Q R (KeyR R J Out y)
  | .inl q => ask q
  | .inr p => k.e p.2 (a p.1) <$> ask (k.ins p.2 (a p.1))

variable [Fintype J] [Fintype A] [Nonempty A]

/-- The real world: uniform secrets and one random oracle. -/
noncomputable def Keying.real (c : Prog R M (Q ⊕ J × I) (KeyR R J Out) α) : PMF α :=
  (PMF.uniformOfFintype (J → A)).bind fun a =>
    Sylvanite.out (unif R) ((den hashL c).subst (k.read a)) []

/-- The ideal world: the table is independent of the hash function. -/
noncomputable def keyIdeal (c : Prog R M (Q ⊕ J × I) (KeyR R J Out) α) : PMF α :=
  Sylvanite.out (unif (KeyR R J Out)) (den hashL c) []

namespace Keying

/-- The inputs that hold a secret. -/
def pts (a : J → A) : Set Q := {q | ∃ p : J × I, k.ins p.2 (a p.1) = q}

open Classical in
noncomputable def ι (a : J → A) (q : Q) : Σ y, KeyR R J Out y ≃ R q :=
  if h : q ∈ k.pts a then
    ⟨.inr h.choose, (k.e _ _).symm.trans (Equiv.cast (congrArg R h.choose_spec))⟩
  else ⟨.inl q, .refl _⟩

/-- The hash function patched with the table. -/
noncomputable def patched (a : J → A) (H : ∀ y, KeyR R J Out y) : ∀ y, KeyR R J Out y
  | .inl q => (k.ι a q).2 (H _)
  | .inr p => H (.inr p)

theorem ι_of_not {a : J → A} {q} (h : q ∉ k.pts a) : k.ι a q = ⟨.inl q, .refl _⟩ := dif_neg h

theorem ι_ins {a : J → A} (ha : Function.Injective (k.π ∘ a)) (p : J × I) :
    k.ι a (k.ins p.2 (a p.1)) = ⟨.inr p, (k.e _ _).symm⟩ := by
  have h : k.ins p.2 (a p.1) ∈ k.pts a := ⟨p, rfl⟩
  rw [ι, dif_pos h]
  have key : ∀ (p' : J × I) (e : k.ins p'.2 (a p'.1) = k.ins p.2 (a p.1)),
      (⟨.inr p', (k.e _ _).symm.trans (Equiv.cast (congrArg R e))⟩ :
        Σ y, KeyR R J Out y ≃ R (k.ins p.2 (a p.1))) = ⟨.inr p, (k.e _ _).symm⟩ := by
    intro p' e
    obtain rfl : p' = p := Prod.ext (ha (k.inj _ _ _ _ e).2) (k.inj _ _ _ _ e).1
    rfl
  exact key _ h.choose_spec

theorem ι_inj (a : J → A) : Function.Injective fun q => (k.ι a q).1 := by
  intro q q' e
  by_cases h : q ∈ k.pts a <;> by_cases h' : q' ∈ k.pts a <;>
    simp only [ι, h, h', dif_pos, dif_neg, not_false_iff, Sum.inr.injEq, Sum.inl.injEq,
      reduceCtorEq] at e
  · rw [← h.choose_spec, ← h'.choose_spec, e]
  · exact e

theorem mean_real {a : J → A} (ha : Function.Injective (k.π ∘ a))
    (c : Comp (Q ⊕ J × I) (KeyR R J Out) α) {g : α → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) :
    Mean (fun H => Ex (c.eval (k.patched a H)) g)
      (Ex (Sylvanite.out (unif R) (c.subst (k.read a)) []) g) := by
  rw [out_reindex (k.ι_inj a) fun q => (k.ι a q).2]
  refine (mean_out _ hg []).congr fun H => ?_
  rw [Log.overlay_nil, subst_subst, eval_subst_of]
  rintro (q | p)
  · simp [read, patched, PMF.pure_map]
  · simp only [read, patched, subst_map, subst_ask, eval_map, eval_ask, PMF.pure_map]
    have key : ∀ x : Σ y, KeyR R J Out y ≃ R (k.ins p.2 (a p.1)), x = ⟨.inr p, (k.e _ _).symm⟩ →
        k.e p.2 (a p.1) (x.2 (H x.1)) = H (.inr p) := by rintro _ rfl; simp
    rw [key _ (k.ι_ins ha p)]

variable {lam : ℝ≥0∞} (hl : ∀ x, Pr (PMF.uniformOfFintype A) (k.π · = x) ≤ lam)
include hl

theorem pr_coord (j : J) (f : (J → A) → K) (hf : ∀ a v, f (Function.update a j v) = f a) :
    Pr (PMF.uniformOfFintype (J → A)) (fun a => k.π (a j) = f a) ≤ lam :=
  Bets.Pr_uniform_le_of_update j _ fun a => by simpa [hf] using hl (f a)

theorem pr_pts (q : Q) :
    Pr (PMF.uniformOfFintype (J → A)) (fun a => q ∈ k.pts a) ≤ Fintype.card J * lam := by
  by_cases h : ∃ i v, k.ins i v = q
  · obtain ⟨i, v, rfl⟩ := h
    refine (Pr_mono _ (F := fun a => ∃ j, k.π (a j) = k.π v)
      fun a _ ⟨p, hp⟩ => ⟨p.1, (k.inj _ _ _ _ hp).2⟩).trans ((Pr_exists_le _ _).trans ?_)
    simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset J) _ lam fun j _ =>
      k.pr_coord hl j (fun _ => k.π v) fun _ _ => rfl
  · rw [pr_eq_zero fun a _ ⟨p, hp⟩ => h ⟨_, _, hp⟩]; exact zero_le

theorem pr_not_inj : Pr (PMF.uniformOfFintype (J → A)) (fun a => ¬ Function.Injective (k.π ∘ a))
    ≤ Fintype.card J ^ 2 * lam := by
  refine (Pr_mono _ (F := fun a => ∃ p : J × J, p.1 ≠ p.2 ∧ k.π (a p.1) = k.π (a p.2))
    fun a _ h => ?_).trans ((Pr_exists_le _ _).trans ?_)
  · by_contra hn
    exact h fun j j' e => by_contra fun ne => hn ⟨(j, j'), ne, e⟩
  · have := Finset.sum_le_card_nsmul Finset.univ (fun p : J × J => Pr (PMF.uniformOfFintype (J → A))
      fun a => p.1 ≠ p.2 ∧ k.π (a p.1) = k.π (a p.2)) lam fun p _ => by
        by_cases e : p.1 = p.2
        · rw [pr_eq_zero fun a _ h => h.1 e]; exact zero_le
        · exact (Pr_mono _ fun a _ h => h.2).trans (k.pr_coord hl p.1 (fun a => k.π (a p.2))
            fun a v => by rw [Function.update_of_ne (Ne.symm e)])
    simpa [sq] using this

variable {c : Prog R M (Q ⊕ J × I) (KeyR R J Out) α} {T : ℕ}
  (hc : c.Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) T)
include hc

theorem rt_fixed (H : ∀ y, KeyR R J Out y) {g : α → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) :
    let p := Ex (PMF.uniformOfFintype (J → A)) fun a => Ex ((den hashL c).eval (k.patched a H)) g
    let p' := Ex ((den hashL c).eval H) g
    let d := 2 * T * rt (Fintype.card J * lam)
    rt p ≤ rt p' + d ∧ rt p' ≤ rt p + d := by
  classical
  intro p p' d
  have h := fun a : J → A => o2h_eval (hash := hashL) (hq := Sum.getLeft?) (S := k.pts a)
    (G' := k.patched a H) (H' := H) (fun _ => rfl) (fun _ => rfl)
    (fun q h => by simp only [patched]; rw [k.ι_of_not h]; rfl)
    (by
      rintro (q | p) h
      · simp only [patched]; rw [k.ι_of_not fun hq => h ⟨q, hq, rfl⟩]; rfl
      · rfl)
    (hc.mono_weight (by rintro ((_ | _) | _ | _) <;> simp [wHash, isQuery, weight])) hg
  have hb : Ex (PMF.uniformOfFintype (J → A)) (fun a =>
      Pr ((den hashL (extractor Sum.getLeft? T c)).eval H) fun o => ∃ x ∈ k.pts a, o = some x) ≤
      Fintype.card J * lam := by
    simp only [pr_eq_ex]
    rw [Hidden.ex_comm]
    refine ex_le_of_le _ fun o _ => ?_
    rw [← pr_eq_ex]
    rcases o with _ | q
    · rw [pr_eq_zero (by simp)]; exact zero_le
    · simpa using k.pr_pts (J := J) hl q
  have e : p' = Ex (PMF.uniformOfFintype (J → A)) fun _ => p' := (ex_const ..).symm
  rw [e]
  exact ⟨(rt_Ex_le_mul _ fun a _ => (h a).1).trans (by unfold d; gcongr; exact rt_mono hb),
    (rt_Ex_le_mul _ fun a _ => (h a).2).trans (by unfold d; gcongr; exact rt_mono hb)⟩

omit hl hc in
open Classical in
theorem mean_good (c : Comp (Q ⊕ J × I) (KeyR R J Out) α) {g : α → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) :
    Mean (fun H => Ex (PMF.uniformOfFintype (J → A)) fun a =>
        if Function.Injective (k.π ∘ a) then Ex (c.eval (k.patched a H)) g else 0)
      (Ex (PMF.uniformOfFintype (J → A)) fun a => if Function.Injective (k.π ∘ a) then
        Ex (Sylvanite.out (unif R) (c.subst (k.read a)) []) g else 0) := by
  unfold Mean
  simp only [Hidden.ex_comm (window _ _)]
  refine tendsto_ex _ (fun D a => ex_le_of_le _ fun H _ => ?_) fun a => ?_
  · split_ifs
    · exact ex_le_of_le _ fun x _ => hg x
    · exact zero_le
  · split_ifs with h
    · exact k.mean_real h c hg
    · simp [ex_const]

omit hc in
open Classical in
theorem good_le {u : (J → A) → ℝ≥0∞} (hu : ∀ a, u a ≤ 1) :
    let v := Ex (PMF.uniformOfFintype (J → A)) fun a =>
      if Function.Injective (k.π ∘ a) then u a else 0
    v ≤ Ex (PMF.uniformOfFintype (J → A)) u ∧
      Ex (PMF.uniformOfFintype (J → A)) u ≤ v + Fintype.card J ^ 2 * lam := by
  refine ⟨ex_mono _ fun a _ => by split_ifs <;> simp, ?_⟩
  refine le_trans ?_ (add_le_add_right (k.pr_not_inj hl) _)
  rw [pr_eq_ex, ← ex_add]
  exact ex_mono _ fun a _ => by by_cases h : Function.Injective (k.π ∘ a) <;> simp [h, hu]

/-- The real and the ideal world are close in probability. -/
theorem close : Close (rt 2 * (2 * T * rt (Fintype.card J * lam)) + Fintype.card J ^ 2 * lam)
    (k.real c) (keyIdeal c) := by
  classical
  refine Close.of_le fun E => ?_
  let g : α → ℝ≥0∞ := fun x => if E x then 1 else 0
  have hg : ∀ x, g x ≤ 1 := fun x => by unfold g; split_ifs <;> simp
  have le1 : ∀ p : PMF α, Ex p g ≤ 1 := fun p => ex_le_of_le p fun a _ => hg a
  have m := k.mean_good (den hashL c) hg
  have m' : Mean (fun H => Ex ((den hashL c).eval H) g) (Ex (keyIdeal c) g) := by
    simpa only [Log.overlay_nil, keyIdeal] using mean_out (den hashL c) hg []
  rw [pr_eq_ex, pr_eq_ex, real, ex_bind, ← add_assoc]
  refine (k.good_le hl fun a => le1 _).2.trans (add_le_add_left (m.le_add m' fun H => ?_) _)
  refine (k.good_le hl fun a => le1 _).1.trans ?_
  rw [← ex_bind, ← pr_eq_ex, ← pr_eq_ex]
  refine (close_of_rt (fun g hg => ?_) E).1
  rw [ex_bind]
  exact k.rt_fixed hl hc H hg

end Keying
end Sylvanite.Quantum

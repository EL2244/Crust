import Moulin.JPtDef
import Oracle.Route
import Oracle.Octets
import Model.PE.Hist
/-! Groups of points that read one answer, and parts of a uniform value. -/
namespace Threshold.Moulin.Blk
open Skel Skel.Prog Skel.Dist E2E MM Classical

section
variable {X A G B α : Type} [DecidableEq X] [DecidableEq G] {uA : List A} {uB : List B}
theorem look_zip_map (l : List X) (f : X → A) (τ : Table X A) (x : X) :
    look (l.zip (l.map f) ++ τ) x = if x ∈ l then some (f x) else look τ x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.cons_append, look, ih, List.mem_cons]
    by_cases h : a = x
    · subst h; simp
    · have : ¬ x = a := fun e => h e.symm
      simp [h, this]
theorem groups_dom (hA : uA ≠ []) (grp : X → G) (rd : X → B → A) {F : Rat} (hF : 1 ≤ F)
    (h : ∀ x, ∃ l : List X, l.Nodup ∧ (∀ z, z ∈ l ↔ grp z = grp x) ∧
      Skel.Dom F (iid (unif uA) l.length) ((unif uB).map fun b => l.map (rd · b)))
    (T : Prog X A α) (n : Nat) (hT : Budget (fun _ => 1) T n) (τ : Table X A) (τ' : Table G B)
    (hτ : ∀ x, look τ x = (look τ' (grp x)).map (rd x)) (g : α → Rat) (hg : ∀ a, 0 ≤ g a) :
    (T.run (lazy uA) τ).E (fun r => g r.1) ≤
      F ^ n * ((onto (fun x => .ask (grp x) fun b => .ret (rd x b)) T).run (lazy uB) τ').E fun r => g r.1 := by
  induction T generalizing n τ τ' with
  | ret a =>
    simp only [onto, run, E_pure]
    have := Rat.mul_le_mul_of_nonneg_right (one_le_pow hF n) (hg a)
    rwa [Rat.one_mul] at this
  | coin d k ih =>
    simp only [onto, run, E_bind]
    rw [← E_mul_left]
    exact E_mono_supp fun b hb => ih b n (hT b hb) τ τ' hτ
  | ask x k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := hT.1; omega⟩
    cases e : look τ' (grp x) with
    | some b =>
      have e' : look τ x = some (rd x b) := by rw [hτ, e]; rfl
      simp only [onto, Prog.bind, run, E_bind]
      rw [E_lazy_some e', E_lazy_some e]
      exact Rat.le_trans (ih _ m (hT.2 _) τ τ' hτ)
        (Rat.mul_le_mul_of_nonneg_right (pow_le_pow_right hF (Nat.le_succ m)) (E_nonneg _ fun r => hg _))
    | none =>
      obtain ⟨l, hn, hl, hd⟩ := h x
      rw [Orc.fill_fresh hA l hn (.ask x k) τ (fun z hz => by rw [hτ, (hl z).1 hz, e]; rfl) g]
      refine Rat.le_trans (hd _ fun ys => E_nonneg _ fun r => hg _) ?_
      rw [E_map]
      simp only [onto, Prog.bind, run, E_bind]
      rw [E_lazy_none e, Rat.pow_succ, Rat.mul_comm (F ^ m), Rat.mul_assoc, ← E_mul_left _ (F ^ m)]
      refine Rat.mul_le_mul_of_nonneg_left (E_mono _ fun b => ?_) (Rat.le_trans zero_le_one' hF)
      rw [E_lazy_some (y := rd x b) (by rw [look_zip_map, if_pos ((hl x).2 rfl)])]
      refine ih _ m (hT.2 _) _ _ fun z => ?_
      rw [look_zip_map]
      simp only [look]
      by_cases c : grp x = grp z
      · rw [if_pos ((hl z).2 c.symm), if_pos c]; rfl
      · rw [if_neg fun a => c ((hl z).1 a).symm, if_neg c]; exact hτ z
end

section
variable {B Z J A : Type} [FinT B] [FinT Z] [Nonempty Z]
/-- A part of a uniform value can be drawn again. -/
theorem resample (get : B → Z) (put : B → Z → B) (h1 : ∀ b z, put (put b z) (get b) = b) (h2 : ∀ b z, get (put b z) = z)
    (G : B → Rat) : (unifT B).E G = (unifT B).E fun b => (unifT Z).E fun z => G (put b z) := by
  have inv : ∀ x : B × Z, (put (put x.1 x.2) (get x.1), get (put x.1 x.2)) = x := fun x => Prod.ext (h1 ..) (h2 ..)
  have a := PF.unifT_inj (fun x : B × Z => (put x.1 x.2, get x.1))
    (fun x y e => by rw [← inv x, ← inv y, (Prod.mk.inj e).1, (Prod.mk.inj e).2]) fun x => G x.1
  rw [PE.unifT_prod, PE.unifT_prod] at a
  rw [a]
  exact E_congr _ fun b => (PF.E_one PF.unifT_mass _).symm
theorem dom_parts [Nonempty B] (get : J → B → Z) (put : J → B → Z → B) (ρ : Z → A) (d : Dist A) {F : Rat} (hF : 0 ≤ F)
    (hd : Skel.Dom F d ((unifT Z).map ρ)) (l : List J) (hn : l.Nodup)
    (h1 : ∀ j b z, put j (put j b z) (get j b) = b) (h2 : ∀ j ∈ l, ∀ b z, get j (put j b z) = z)
    (h3 : ∀ j ∈ l, ∀ i ∈ l, i ≠ j → ∀ b z, get i (put j b z) = get i b) :
    Skel.Dom (F ^ l.length) (iid d l.length) ((unifT B).map fun b => l.map fun j => ρ (get j b)) := by
  induction l with
  | nil =>
    intro g _
    simp only [List.length_nil, iid, E_pure, E_map, List.map_nil, Rat.pow_zero, Rat.one_mul]
    exact le_of_eq' (PF.E_one PF.unifT_mass _).symm
  | cons j l ih =>
    intro g hg
    have hn' := List.nodup_cons.1 hn
    have ih := ih hn'.2 (fun i hi => h2 i (List.mem_cons_of_mem _ hi))
      fun i hi i' hi' => h3 i (List.mem_cons_of_mem _ hi) i' (List.mem_cons_of_mem _ hi')
    have e : ∀ b z, (ρ (get j (put j b z)) :: l.map fun i => ρ (get i (put j b z))) = ρ z :: l.map fun i => ρ (get i b) := fun b z => by
      rw [h2 j List.mem_cons_self, List.map_congr_left fun i hi =>
        congrArg ρ (h3 j List.mem_cons_self i (List.mem_cons_of_mem _ hi) (fun c => hn'.1 (c ▸ hi)) b z)]
    simp only [List.length_cons, iid, E_bind, E_map, List.map_cons]
    rw [resample (get j) (put j) (h1 j) (h2 j List.mem_cons_self)]
    simp only [e]
    rw [E_comm (unifT B), Rat.pow_succ, Rat.mul_comm (F ^ l.length), Rat.mul_assoc, ← E_mul_left _ (F ^ l.length)]
    refine Rat.le_trans (E_mono _ fun y => ih (fun ys => g (y :: ys)) fun _ => hg _) ?_
    have k := hd (fun y => F ^ l.length * ((unifT B).map fun b => l.map fun j => ρ (get j b)).E fun ys => g (y :: ys))
      fun y => Rat.mul_nonneg (Rat.pow_nonneg hF) (E_nonneg _ fun _ => hg _)
    simpa only [E_map] using k
/-- Each value has c preimages or more. -/
theorem dom_count [FinT A] [Nonempty A] (ρ : Z → A) (c : Nat) {F : Rat} (h0 : 0 ≤ F) (hc : ∀ a, c ≤ cnt fun z => ρ z = a)
    (hF : (card Z : Rat) ≤ F * c * (card A : Nat)) : Skel.Dom F (unifT A) ((unifT Z).map ρ) := by
  refine dom_iff.2 fun a => ?_
  have e1 : (unifT A).pmf a = ((card A : Nat) : Rat)⁻¹ := Orc.unifT_point a
  have e2 : ((unifT Z).map ρ).pmf a = (cnt (fun z => ρ z = a) : Rat) / (card Z : Rat) := by
    rw [← PF.Pr_unifT, pmf, E_map]
    exact E_congr _ fun z => by by_cases h : ρ z = a <;> simp [h]
  have pA : (0 : Rat) < (card A : Nat) := by exact_mod_cast card_pos
  have pZ : (0 : Rat) < (card Z : Nat) := by exact_mod_cast card_pos
  have k : (c : Rat) ≤ (cnt fun z => ρ z = a : Nat) := by exact_mod_cast hc a
  have k1 := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left k h0) (Rat.le_of_lt pA)
  have k2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hF k1)
    (Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt pA)) (inv_nonneg' (Rat.le_of_lt pZ)))
  have a0 : ((card A : Nat) : Rat) ≠ 0 := by grind
  have z0 : ((card Z : Nat) : Rat) ≠ 0 := by grind
  rw [e1, e2]
  generalize ((card A : Nat) : Rat) = x at *
  generalize ((card Z : Nat) : Rat) = y at *
  generalize ((cnt fun z => ρ z = a : Nat) : Rat) = w at *
  have s1 : y * (x⁻¹ * y⁻¹) = x⁻¹ := by grind
  have s2 : F * w * x * (x⁻¹ * y⁻¹) = F * (w / y) := by grind
  rwa [s1, s2] at k2
end

section
variable {ι κ κ' α : Type}
/-- f with the values z at the places e. -/
noncomputable def fput (e : κ → ι) (f : ι → α) (z : κ → α) : ι → α := fun x => if h : ∃ k, e k = x then z (choose h) else f x
theorem fput_put (e : κ → ι) (f : ι → α) (z : κ → α) : fput e (fput e f z) (f ∘ e) = f := funext fun x => by
  by_cases h : ∃ k, e k = x
  · simp only [fput, dif_pos h]; exact congrArg f (choose_spec h)
  · simp only [fput, dif_neg h]
theorem fput_get {e : κ → ι} (he : ∀ k k', e k = e k' → k = k') (f : ι → α) (z : κ → α) : fput e f z ∘ e = z := funext fun k => by
  have h : ∃ k', e k' = e k := ⟨k, rfl⟩
  simp only [Function.comp, fput, dif_pos h]
  exact congrArg z (he _ _ (choose_spec h))
theorem fput_other {e : κ → ι} {e' : κ' → ι} (h : ∀ k k', e k ≠ e' k') (f : ι → α) (z : κ → α) : fput e f z ∘ e' = f ∘ e' :=
  funext fun k' => dif_neg fun ⟨k, c⟩ => h k k' c
end

theorem pow_near {x : Rat} (hx : 0 ≤ x) (n : Nat) (h : 2 * (n : Rat) * x ≤ 1) : (1 + x) ^ n ≤ 1 + 2 * n * x := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    have c : ((n + 1 : Nat) : Rat) = n + 1 := by simp
    rw [c] at h ⊢
    have h' : 2 * (n : Rat) * x ≤ 1 := by grind
    have a := Rat.mul_le_mul_of_nonneg_right (ih h') (show 0 ≤ 1 + x by grind)
    have b := Rat.mul_le_mul_of_nonneg_right h' hx
    rw [Rat.pow_succ]
    grind
end Threshold.Moulin.Blk

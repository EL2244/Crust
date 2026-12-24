import Aggregate.Outer.Proof.Opening.Frame
import Aggregate.Outer.Proof.Opening.Weights
import Aggregate.Outer.Proof.Opening.Word
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

namespace LevelProof

variable {E : Type} [Field E] [CharP E 2]

theorem add_eq_zero_iff_eq' {a b : E} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (a + b) + b := by ring
      _ = b := by rw [h, zero_add]
  · rintro rfl
    exact CharTwo.add_self_eq_zero a

theorem ok_facts {q nz n : ℕ} {κ : ℚ} {l : Lv} (hok : l.Ok q nz n κ) : l.k ≤ 2 ^ n ∧ 1 ≤ l.A := by
  obtain ⟨-, hk, -, -, -, hJ, -⟩ := hok
  refine ⟨hk, ?_⟩
  by_contra hA
  have h0 : l.A - 1 = 0 := by omega
  rw [h0] at hJ
  simp at hJ

noncomputable def endTuple (n k : ℕ) (T o : ℕ → E) : Fin (cols 0) → E[X] :=
  fun _ => encP n T + overP n k o

omit [CharP E 2] in
theorem endTuple_eval (n k : ℕ) (T o : ℕ → E) (t : Fin (cols 0)) (z : E) :
    (endTuple n k T o t).eval z = enc n T z + above n k o z := by
  simp only [endTuple, eval_add, eval_encP, eval_overP]

variable {nz : ℕ}

theorem next_gap {cm : ℕ → E} {om0 : (ℕ → E) → E} {n : ℕ} {l : Lv} (hk : l.k ≤ 2 ^ n)
    {f : ℕ → ℕ → E} (st : St E nz) (o : ℕ → E) (pt hv : Fin nz → E × E)
    (xh : Fin l.t → Fin (2 ^ (n + l.rate))) (γ : Fin nz → E) (δ : Fin l.t → E) {n' c : ℕ}
    (hn : n' + (c + 1) = n) (W : Fin (cols (c + 1)) → E[X]) :
    value (runW om0 n' (c + 1) (st.next cm n l f o pt hv xh γ δ)) W +
        (st.next cm n l f o pt hv xh γ δ).claim =
      (value (runW om0 n 0 st) (endTuple n l.k (tableOf n' W) o) + st.claim) +
        ∑ s, γ s * (sumAt (st.old s) (endTuple n l.k (tableOf n' W) o) + st.V s) +
        ∑ h, δ h * ((encP n (tableOf n' W) + overP n l.k o).eval (cm (xh h)) +
          ∑ j ∈ range (2 ^ l.k), cj l.k st.cf (cm (xh h)) j * f (xh h) j) := by
  set T := tableOf n' W
  have hmer : (st.next cm n l f o pt hv xh γ δ).mer = [] := rfl
  rw [value_start n' (c + 1) _ hmer W, hn]
  have hout : (st.next cm n l f o pt hv xh γ δ).out =
      ((st.merge γ).close n l.k o).out ++ List.ofFn fun h => (n, δ h, cm (xh h)) := rfl
  have hro : (st.next cm n l f o pt hv xh γ δ).ro = st.ro := rfl
  rw [hout, hro, tableValue_queries]
  have hcl := value_close (om0 := om0) hk (st.merge γ) T o
  rw [value_merge] at hcl
  have hro' : (st.merge γ).ro = st.ro := rfl
  rw [hro'] at hcl
  have hclaim : (st.next cm n l f o pt hv xh γ δ).claim = ((st.merge γ).close n l.k o).claim +
      ∑ h, δ h * (above n l.k o (cm (xh h)) +
        ∑ j ∈ range (2 ^ l.k), cj l.k st.cf (cm (xh h)) j * f (xh h) j) := rfl
  have hmc : (st.merge γ).claim = st.claim + ∑ s, γ s * st.V s := rfl
  rw [hmc] at hcl
  rw [hclaim]
  simp only [eval_add, eval_encP, eval_overP]
  have e1 : ∑ h, δ h * (enc n T (cm (xh h)) + above n l.k o (cm (xh h)) +
      ∑ j ∈ range (2 ^ l.k), cj l.k st.cf (cm (xh h)) j * f (xh h) j) =
      ∑ h, δ h * enc n T (cm (xh h)) + ∑ h, δ h * (above n l.k o (cm (xh h)) +
        ∑ j ∈ range (2 ^ l.k), cj l.k st.cf (cm (xh h)) j * f (xh h) j) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h _ => ?_; ring
  have e2 : ∑ s, γ s * (sumAt (st.old s) (endTuple n l.k T o) + st.V s) =
      ∑ s, γ s * sumAt (st.old s) (endTuple n l.k T o) + ∑ s, γ s * st.V s := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => ?_; ring
  rw [e1, e2]
  have hP : (fun _ : Fin (cols 0) => encP n T + overP n l.k o) = endTuple n l.k T o := rfl
  rw [hP] at hcl
  linear_combination (-1 : E) * hcl

theorem last_gap {om0 : (ℕ → E) → E} {n k : ℕ} (hk : k ≤ 2 ^ n) (st : St E nz) (G o : ℕ → E)
    (γ : Fin nz → E) :
    ¬ InvE om0 n G n ((st.merge γ).close n k o) ↔
      (value (runW om0 n 0 st) (endTuple n k G o) + st.claim) +
        ∑ s, γ s * (sumAt (st.old s) (endTuple n k G o) + st.V s) = 0 := by
  have hcl := value_close (om0 := om0) hk (st.merge γ) G o
  rw [value_merge] at hcl
  have hro : (st.merge γ).ro = st.ro := rfl
  have hmc : (st.merge γ).claim = st.claim + ∑ s, γ s * st.V s := rfl
  rw [hro, hmc] at hcl
  have hP : (fun _ : Fin (cols 0) => encP n G + overP n k o) = endTuple n k G o := rfl
  rw [hP] at hcl
  unfold InvE
  have hro2 : ((st.merge γ).close n k o).ro = st.ro := rfl
  rw [hro2, gcur_start, not_not, ← add_eq_zero_iff_eq']
  rw [← hcl]
  have e2 : ∑ s, γ s * (sumAt (st.old s) (endTuple n k G o) + st.V s) =
      ∑ s, γ s * sumAt (st.old s) (endTuple n k G o) + ∑ s, γ s * st.V s := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => ?_; ring
  rw [e2]
  constructor <;> intro h <;> linear_combination h

end LevelProof

variable {E : Type} [Field E] [Fintype E] [CharP E 2] {nz n : ℕ} {κ : ℚ} {l : Lv} {cm : ℕ → E}
  {om0 : (ℕ → E) → E} {f : ℕ → ℕ → E}

theorem round_index (hok : l.Ok (Fintype.card E) nz n κ) {st : St E nz}
    (hM : InvM cm om0 n l f 0 st) {l' : Lv} {n' c : ℕ} (hn : n' + l'.k = n) (hc : c + 1 = l'.k)
    (g : ℕ → ℕ → E) (o : ℕ → E) {pt : Fin nz → E × E} (hg : GoodAt cm n' l' g c [] pt)
    (hd : Distinct pt) (hv : Fin nz → E × E) :
    chance {d : (Fin l.t → Fin (2 ^ (n + l.rate))) × (Fin nz → E) × (Fin l.t → E) |
      ¬ InvF cm om0 n' l' g c (st.next cm n l f o pt hv d.1 d.2.1 d.2.2)} ≤
      l.indexLine (Fintype.card E) n := by
  classical
  obtain ⟨hk, hA⟩ := LevelProof.ok_facts hok
  set q := Fintype.card E
  have hq : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  have hline0 : (0 : ℚ) ≤ (((l.A + l.k - 2 : ℕ) : ℚ) / ((2 ^ (n + l.rate) : ℕ) : ℚ)) ^ l.t := by
    positivity
  have hn1 : n' + (c + 1) = n := by rw [hc]; exact hn
  by_cases hW : ∃ W ∈ listAt cm n' l' g (c + 1) [],
      Near (T := cols c) pt (fun s => (hv s).1) (fun s => (hv s).2) W
  swap
  ·
    have hempty : {d : (Fin l.t → Fin (2 ^ (n + l.rate))) × (Fin nz → E) × (Fin l.t → E) |
        ¬ InvF cm om0 n' l' g c (st.next cm n l f o pt hv d.1 d.2.1 d.2.2)} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      refine ⟨fun x hx => by simp [St.next, St.close] at hx, hg, hd, fun W hWl hWn => ?_⟩
      exact absurd ⟨W, hWl, hWn⟩ hW
    rw [hempty, chance_empty]
    unfold Lv.indexLine
    linarith
  obtain ⟨W, hWl, hWn⟩ := hW
  have huniq : ∀ W₂ ∈ listAt cm n' l' g (c + 1) [],
      Near (T := cols c) pt (fun s => (hv s).1) (fun s => (hv s).2) W₂ → W₂ = W := by
    intro W₂ h₂ hn₂
    by_contra hne
    exact hg.2 ⟨_, _, W₂, h₂, W, hWl, hne, hn₂, hWn⟩
  set P := LevelProof.endTuple n l.k (tableOf n' W) o with hPdef
  set g₀ := value (runW om0 n 0 st) P + st.claim
  set gs : Fin nz → E := fun s => sumAt (st.old s) P + st.V s
  set gq : (Fin l.t → Fin (2 ^ (n + l.rate))) → Fin l.t → E := fun xh h =>
    (encP n (tableOf n' W) + overP n l.k o).eval (cm (xh h)) +
      ∑ j ∈ range (2 ^ l.k), cj l.k st.cf (cm (xh h)) j * f (xh h) j
  set V : (Fin l.t → Fin (2 ^ (n + l.rate))) → Set ((Fin nz → E) × (Fin l.t → E)) :=
    fun xh => {e | g₀ + ∑ s, e.1 s * gs s + ∑ h, e.2 h * gq xh h = 0}
  have hsub : {d : (Fin l.t → Fin (2 ^ (n + l.rate))) × (Fin nz → E) × (Fin l.t → E) |
      ¬ InvF cm om0 n' l' g c (st.next cm n l f o pt hv d.1 d.2.1 d.2.2)} ⊆
      {d | d.2 ∈ V d.1} := by
    intro d hd'
    simp only [Set.mem_ofPred_eq] at hd' ⊢
    have hbad : ∃ W₂ ∈ listAt cm n' l' g (c + 1) [],
        Near (T := cols c) pt (fun s => (hv s).1) (fun s => (hv s).2) W₂ ∧
          value (runW om0 n' (c + 1) (st.next cm n l f o pt hv d.1 d.2.1 d.2.2)) W₂ =
            (st.next cm n l f o pt hv d.1 d.2.1 d.2.2).claim := by
      by_contra hno
      exact hd' ⟨fun x hx => by simp [St.next, St.close] at hx, hg, hd,
        fun W₂ h₂ hn₂ hv₂ => hno ⟨W₂, h₂, hn₂, hv₂⟩⟩
    obtain ⟨W₂, h₂, hn₂, hv₂⟩ := hbad
    rw [huniq W₂ h₂ hn₂] at hv₂
    have hgap := LevelProof.next_gap (cm := cm) (om0 := om0) (f := f) hk st o pt hv d.1 d.2.1 d.2.2 hn1 W
    rw [(LevelProof.add_eq_zero_iff_eq').2 hv₂] at hgap
    show g₀ + ∑ s, d.2.1 s * gs s + ∑ h, d.2.2 h * gq d.1 h = 0
    rw [hgap]
  refine le_trans (chance_mono hsub) ?_
  by_cases hP : P ∈ listAt cm n l f 0 st.cf
  ·
    have hcoef : g₀ ≠ 0 ∨ ∃ s, gs s ≠ 0 := by
      rcases hM.2 P hP with h | ⟨s, h⟩
      · left; intro h0; exact h ((LevelProof.add_eq_zero_iff_eq').1 h0)
      · right; refine ⟨s, fun h0 => h ((LevelProof.add_eq_zero_iff_eq').1 h0)⟩
    have hV : ∀ xh, chance (V xh) ≤ 1 / (q : ℚ) := by
      intro xh
      refine chance_affine_two g₀ gs (gq xh) ?_
      rcases hcoef with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    refine le_trans (chance_snd_le V hq hV) ?_
    unfold Lv.indexLine
    linarith
  ·
    set U : Set (Fin (2 ^ (n + l.rate))) := {x | ∀ t : Fin (cols 0),
      (P t).eval (pts cm (l.rows n) x) = word cm f (l.rows n) l.k 0 st.cf t x}
    have hdeg : ∀ t : Fin (cols 0), (P t).natDegree ≤ l.deg n := fun t =>
      natDegree_encP_add_overP hk _ _
    have hU : U.ncard ≤ l.A + l.k - 2 := by
      have : ¬ l.thr 0 ≤ U.ncard := fun h => hP ⟨hdeg, h⟩
      unfold Lv.thr at this
      omega
    have hrow : ∀ xh : Fin l.t → Fin (2 ^ (n + l.rate)), xh ∉ {xh | ∀ h, xh h ∈ U} →
        chance (V xh) ≤ 1 / (q : ℚ) := by
      intro xh hx
      simp only [Set.mem_ofPred_eq, not_forall] at hx
      obtain ⟨h, hh⟩ := hx
      refine chance_affine_two g₀ gs (gq xh) (Or.inr (Or.inr ⟨h, fun h0 => hh fun t => ?_⟩))
      have e := (LevelProof.add_eq_zero_iff_eq').1 h0
      exact e.trans (word_end (cm := cm) (f := f) st.cf t (xh h)).symm
    have hN : 0 < 2 ^ (n + l.rate) := by positivity
    calc chance {d : (Fin l.t → Fin (2 ^ (n + l.rate))) × (Fin nz → E) × (Fin l.t → E) |
          d.2 ∈ V d.1}
        ≤ chance {d : (Fin l.t → Fin (2 ^ (n + l.rate))) × (Fin nz → E) × (Fin l.t → E) |
          d.1 ∈ {xh | ∀ h, xh h ∈ U} ∨ d.2 ∈ V d.1} :=
          chance_mono fun d h => Or.inr h
      _ ≤ (((l.A + l.k - 2 : ℕ) : ℚ) / ((2 ^ (n + l.rate) : ℕ) : ℚ)) ^ l.t + 1 / (q : ℚ) :=
          chance_fst_or_snd_le _ V (chance_rows hN U hU) hq hrow
      _ = l.indexLine q n := rfl

theorem round_last (hok : l.Ok (Fintype.card E) nz n κ) {st : St E nz}
    (hM : InvM cm om0 n l f 0 st) (G o : ℕ → E) :
    chance {d : (Fin l.t → Fin (2 ^ (n + l.rate))) × (Fin nz → E) |
      RowsOk cm n l f st.cf G o d.1 ∧ ¬ InvE om0 n G n ((st.merge d.2).close n l.k o)} ≤
      l.indexLine (Fintype.card E) n := by
  classical
  obtain ⟨hk, hA⟩ := LevelProof.ok_facts hok
  set q := Fintype.card E
  have hq : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  have hline0 : (0 : ℚ) ≤ (((l.A + l.k - 2 : ℕ) : ℚ) / ((2 ^ (n + l.rate) : ℕ) : ℚ)) ^ l.t := by
    positivity
  set P := LevelProof.endTuple n l.k G o with hPdef
  have hc0 : ∀ x : E, cj l.k st.cf x 0 ≠ 0 := cj_zero_ne hM.1 l.k
  have hdeg : ∀ t : Fin (cols 0), (P t).natDegree ≤ l.deg n := fun t =>
    natDegree_encP_add_overP hk _ _
  obtain ⟨U, hUdef⟩ : ∃ U : Set (Fin (2 ^ (n + l.rate))), U = {x | ∀ t : Fin (cols 0),
      (P t).eval (pts cm (l.rows n) x) = word cm f (l.rows n) l.k 0 st.cf t x} := ⟨_, rfl⟩
  have hrows : ∀ xh : Fin l.t → Fin (2 ^ (n + l.rate)), RowsOk cm n l f st.cf G o xh →
      ∀ h, xh h ∈ U := by
    intro xh hr h
    rw [hUdef]
    intro t
    have e := (row_solved_iff (k := l.k) (c := cj l.k st.cf (cm (xh h))) (row := f (xh h))
      (a := enc n G (cm (xh h)) + above n l.k o (cm (xh h))) (hc0 _)).1 (hr h)
    exact ((LevelProof.endTuple_eval n l.k G o t (cm (xh h))).trans e.symm).trans
      (word_end (cm := cm) (f := f) st.cf t (xh h)).symm
  have hgap : ∀ γ : Fin nz → E, ¬ InvE om0 n G n ((st.merge γ).close n l.k o) ↔
      (value (runW om0 n 0 st) P + st.claim) + ∑ s, γ s * (sumAt (st.old s) P + st.V s) = 0 :=
    fun γ => LevelProof.last_gap hk st G o γ
  have hcases : P ∈ listAt cm n l f 0 st.cf ∨ U.ncard ≤ l.A + l.k - 2 := by
    by_cases hP : P ∈ listAt cm n l f 0 st.cf
    · exact Or.inl hP
    · right
      have : ¬ l.thr 0 ≤ U.ncard := fun h => hP ⟨hdeg, by rw [hUdef] at h; exact h⟩
      unfold Lv.thr at this
      omega
  have hcoef : P ∈ listAt cm n l f 0 st.cf →
      (value (runW om0 n 0 st) P + st.claim ≠ 0 ∨ ∃ s, sumAt (st.old s) P + st.V s ≠ 0) := by
    intro hP
    rcases hM.2 P hP with h | ⟨s, h⟩
    · left; intro h0; exact h ((LevelProof.add_eq_zero_iff_eq').1 h0)
    · right; exact ⟨s, fun h0 => h ((LevelProof.add_eq_zero_iff_eq').1 h0)⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : E, g₀ = value (runW om0 n 0 st) P + st.claim := ⟨_, rfl⟩
  obtain ⟨gs, hgs⟩ : ∃ gs : Fin nz → E, gs = fun s => sumAt (st.old s) P + st.V s := ⟨_, rfl⟩
  have hgap' : ∀ γ : Fin nz → E, ¬ InvE om0 n G n ((st.merge γ).close n l.k o) →
      g₀ + ∑ s, γ s * gs s = 0 := fun γ h => by rw [hg₀, hgs]; exact (hgap γ).1 h
  rcases hcases with hP | hU
  · have hc : g₀ ≠ 0 ∨ ∃ s, gs s ≠ 0 := by
      rcases hcoef hP with h | ⟨s, h⟩
      · exact Or.inl (hg₀ ▸ h)
      · exact Or.inr ⟨s, by rw [hgs]; exact h⟩
    have hV : ∀ _xh : Fin l.t → Fin (2 ^ (n + l.rate)),
        chance {γ : Fin nz → E | g₀ + ∑ s, γ s * gs s = 0} ≤ 1 / (q : ℚ) :=
      fun _ => chance_affine g₀ gs hc
    calc chance {d : (Fin l.t → Fin (2 ^ (n + l.rate))) × (Fin nz → E) |
          RowsOk cm n l f st.cf G o d.1 ∧ ¬ InvE om0 n G n ((st.merge d.2).close n l.k o)}
        ≤ chance {d : (Fin l.t → Fin (2 ^ (n + l.rate))) × (Fin nz → E) |
          d.2 ∈ (fun _ : Fin l.t → Fin (2 ^ (n + l.rate)) =>
            {γ : Fin nz → E | g₀ + ∑ s, γ s * gs s = 0}) d.1} :=
          chance_mono fun d h => hgap' d.2 h.2
      _ ≤ 1 / (q : ℚ) := chance_snd_le (fun _ : Fin l.t → Fin (2 ^ (n + l.rate)) =>
            {γ : Fin nz → E | g₀ + ∑ s, γ s * gs s = 0}) hq hV
      _ ≤ l.indexLine q n := by unfold Lv.indexLine; linarith
  · have hN : 0 < 2 ^ (n + l.rate) := by positivity
    calc chance {d : (Fin l.t → Fin (2 ^ (n + l.rate))) × (Fin nz → E) |
          RowsOk cm n l f st.cf G o d.1 ∧ ¬ InvE om0 n G n ((st.merge d.2).close n l.k o)}
        ≤ chance {d : (Fin l.t → Fin (2 ^ (n + l.rate))) × (Fin nz → E) |
          d.1 ∈ {xh : Fin l.t → Fin (2 ^ (n + l.rate)) | ∀ h, xh h ∈ U}} :=
          chance_mono fun d h => hrows d.1 h.1
      _ = chance {xh : Fin l.t → Fin (2 ^ (n + l.rate)) | ∀ h, xh h ∈ U} := chance_fst _
      _ ≤ (((l.A + l.k - 2 : ℕ) : ℚ) / ((2 ^ (n + l.rate) : ℕ) : ℚ)) ^ l.t := chance_rows hN U hU
      _ ≤ l.indexLine q n := by unfold Lv.indexLine; linarith

end Aggregate.Iop

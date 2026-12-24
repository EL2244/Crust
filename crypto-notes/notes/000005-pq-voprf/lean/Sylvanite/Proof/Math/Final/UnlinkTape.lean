import Sylvanite.Proof.Math.Final.ClientTools
import Sylvanite.Proof.Math.Oracle.Hidden
import Sylvanite.Spec.Final.Unlink
/-! Values drawn early and used once are values drawn when they are used. -/
open ENNReal
namespace Sylvanite.Final.Cl
open Model Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G σ ε τ α β : Type} {RG : G → Type}

theorem serve_kernel {H : ∀ q, R q} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ) (κ : σ → PMF ε)
    {h : ∀ q, σ → Comp Q R (RG q × σ)} {h' : ∀ q, σ × ε → Comp Q R (RG q × σ × ε)}
    (step : ∀ q s, ((h q s).eval H).bind (fun o => (κ o.2).map fun x => (o.1, o.2, x)) =
      (κ s).bind fun x => (h' q (s, x)).eval H) (A : M.Adv G RG α) (s : σ) :
    ((M.at H e t).run (serve (M := M) h A s)).bind (fun o => (κ o.2).map fun x => (o.1, o.2, x)) =
      (κ s).bind fun x => (M.at H e t).run (serve (M := M) h' A (s, x)) := by
  have := run_kernel (h := exec (M := M.at H e t) fun q s => hon (h q s))
    (h' := exec (M := M.at H e t) fun q s => hon (h' q s))
    (fun s => (κ s.1).map fun x => ((s.1, x), s.2)) (fun _ => True) (by simp) ?_ A (s, t) trivial
  · have := congrArg (PMF.map fun o => (o.1, o.2.1)) this
    simp only [serve_at H e t, serve_eq_drive, at_run]
    simp only [run_drive (M := M.at H e t)]
    simpa [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def] using this
  · rintro (q | q) ⟨s, u⟩ -
    · simp only [exec, PMF.bind_map, PMF.map_comp, Function.comp_def]
      exact PMF.bind_comm ..
    · have := congrArg (PMF.map fun o => (o.1, o.2, u)) (step q s)
      have e1 : ∀ {σ : Type} (h : ∀ q, σ → Comp Q R (RG q × σ)) s,
          exec (M := M.at H e t) (fun q s => hon (h q s)) (.inr q) (s, u) =
            ((h q s).eval H).map fun o => (o.1, o.2, u) := fun h s =>
        (congrArg _ (at_hon' H e t (h q s) u)).trans (PMF.map_comp ..)
      simp only [PMF.bind_map, Function.comp_def, e1]
      simpa [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def] using this

variable {ι : Type} (D : PMF β) (F : ι → PMF β)

/-- One value for each index, independently. -/
noncomputable def indep : List ι → PMF (List β)
  | [] => PMF.pure []
  | a :: l => (F a).bind fun x => (indep l).map (x :: ·)

theorem indep_append (l : List ι) (a n) : indep F (l ++ List.replicate n a) =
    (indep F l).bind fun u => (draws (F a) n).map (u ++ ·) := by
  induction l with
  | nil =>
    simp only [indep, List.nil_append, PMF.pure_bind]
    refine .trans ?_ (PMF.map_id _).symm
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, indep, ih, draws]
  | cons b l ih => simp [indep, ih, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

theorem length_draws {n} {l : List β} (h : l ∈ (draws D n).support) :
    l.length = n ∧ ∀ x ∈ l, x ∈ D.support := by
  induction n generalizing l with
  | zero => simp [draws] at h; simp [h]
  | succ n ih =>
    simp only [draws, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨x, mx, u, mu, rfl⟩ := h
    exact ⟨by simp [(ih mu).1], by simpa using ⟨by simpa using mx, by simpa using (ih mu).2⟩⟩

/-- Takes entry `j` and puts a fresh value in its place. -/
noncomputable def take (j : ℕ) (l : List β) : PMF (β × List β) :=
  match l[j]? with
  | some x => D.map fun y => (x, l.set j y)
  | none => D.map (·, l)

theorem take_succ (j x l) : take D (j + 1) (x :: l) = (take D j l).map fun o => (o.1, x :: o.2) := by
  simp only [take, List.getElem?_cons_succ]
  cases l[j]? <;> simp [PMF.map_comp, Function.comp_def]

theorem indep_take (l : List ι) (j) (h : ∀ a, l[j]? = some a → F a = D) :
    (indep F l).bind (take D j) = D.bind fun x => (indep F l).map (x, ·) := by
  induction l generalizing j with
  | nil => simp [indep, take, PMF.pure_map]; rfl
  | cons a l ih =>
    cases j with
    | zero =>
      simp only [indep, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
        h a rfl]
      congr; funext x
      exact PMF.bind_comm ..
    | succ j =>
      simp only [indep, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
        take_succ]
      conv_rhs => rw [PMF.bind_comm]
      congr; funext x
      have := congrArg (PMF.map fun o => (o.1, x :: o.2)) (ih j h)
      simpa [PMF.map_bind, PMF.map_comp, Function.comp_def] using this

noncomputable def takes : List ℕ → List β → PMF (List β × List β)
  | [], l => PMF.pure ([], l)
  | j :: js, l => (take D j l).bind fun o => (takes js o.2).map fun r => (o.1 :: r.1, r.2)

theorem indep_takes (l : List ι) (js : List ℕ) (h : ∀ j ∈ js, ∀ a, l[j]? = some a → F a = D) :
    (indep F l).bind (takes D js) = (draws D js.length).bind fun xs => (indep F l).map (xs, ·) := by
  induction js with
  | nil => simp [takes, draws]; rfl
  | cons j js ih =>
    have : (indep F l).bind (takes D (j :: js)) = ((indep F l).bind (take D j)).bind fun o =>
      (takes D js o.2).map fun r => (o.1 :: r.1, r.2) := by rw [PMF.bind_bind]; rfl
    rw [this, indep_take D F l j (h j (by simp))]
    simp only [List.length_cons, draws, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr; funext x
    have := congrArg (PMF.map fun r => (x :: r.1, r.2)) (ih fun i hi => h i (by simp [hi]))
    simpa [PMF.map_bind, PMF.map_comp, Function.comp_def] using this

theorem getElem?_flat {n} (hn : 0 < n) (l : List ι) (p) :
    (l.flatMap (List.replicate n))[p]? = l[p / n]? := by
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.getElem?_append, List.length_replicate]
    split_ifs with c
    · simp [c, Nat.div_eq_of_lt c]
    · rw [ih, Nat.div_eq_sub_div hn (not_lt.1 c)]; rfl

variable {D}

theorem mem_take {j l x} (h : l[j]? = some x) {o} (m : o ∈ (take D j l).support) :
    o.1 = x ∧ o.2.length = l.length ∧ ∀ i, i ≠ j → o.2[i]? = l[i]? := by
  simp only [take, h, PMF.mem_support_map_iff] at m
  obtain ⟨y, -, rfl⟩ := m
  exact ⟨rfl, by simp, fun i hi => List.getElem?_set_ne hi.symm⟩

theorem mem_takes {js : List ℕ} (nd : js.Nodup) {l : List β} (f : ℕ → β)
    (h : ∀ j ∈ js, l[j]? = some (f j)) {o} (m : o ∈ (takes D js l).support) :
    o.1 = js.map f ∧ o.2.length = l.length ∧ ∀ i ∉ js, o.2[i]? = l[i]? := by
  induction js generalizing l o with
  | nil => simp [takes] at m; simp [m]
  | cons j js ih =>
    simp only [takes, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at m
    obtain ⟨a, ma, r, mr, rfl⟩ := m
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    obtain ⟨a1, a2, a3⟩ := mem_take (h j (by simp)) ma
    obtain ⟨r1, r2, r3⟩ := ih n2 (fun i hi => (a3 i fun e => n1 (e ▸ hi)).trans (h i (by simp [hi]))) mr
    refine ⟨by simp [a1, r1], r2.trans a2, fun i hi => ?_⟩
    simp only [List.mem_cons, not_or] at hi
    exact (r3 i hi.2).trans (a3 i hi.1)

theorem pick_perm {j js p} (m : p ∈ (pick j js).support) : (p.1 :: p.2).Perm (j :: js) := by
  simp only [pick, shuffled, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at m
  obtain ⟨i, -, _, ⟨φ, -, rfl⟩, rfl⟩ := m
  refine .trans (.cons _ ?_) (List.getElem_cons_eraseIdx_perm (l := j :: js) i.2)
  exact (Equiv.Perm.ofFn_comp_perm φ fun k => ((j :: js).eraseIdx i)[k]).trans (by simp)

theorem pick_le {j js} (nd : (j :: js).Nodup) (a : ℕ) :
    Pr (pick j js) (·.1 = a) ≤ ((js.length + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have : (pick j js).map Prod.fst =
      (PMF.uniformOfFintype (Fin (js.length + 1))).map fun i => (j :: js)[i] := by
    simp only [pick, PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr; funext i; exact PMF.map_const ..
  rw [← Pr_map (f := Prod.fst) (E := (· = a)), this, Pr_map]
  refine (Sylvanite.Hidden.pr_unif_unique fun i i' e e' => ?_).trans (by simp)
  exact Fin.ext ((List.Nodup.getElem_inj_iff nd).1 (e.trans e'.symm))

end Sylvanite.Final.Cl

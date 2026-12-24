import MoulinCores.Proof.Wire.Pads.Message
import Common.LowBits.Proof.Prog

/-! # Sums of signed pads, drawn pair by pair or one sum at a time -/
noncomputable section
namespace OutsideTables.Wire.Pads
open Common Common.KeyOnly SeedEngine SeedEngine.Proof Finset Function Classical
open MoulinCores (Under coupled_maps coupled_seq)
open MoulinCores.Wire.Pads (ro_eq mean_unif_update coupled_of_law)
open Common.LowBits (fixed_bind fixed_call fixed_pure)
open scoped ENNReal
attribute [-instance] instDecidableEqSum

/-- Places, each with its parties, its group of values and its senders. -/
structure Places where
  Pl : Type
  H : Pl → Type
  M : Pl → Type
  [fin : ∀ z, Fintype (H z)] [order : ∀ z, LinearOrder (H z)] [group : ∀ z, AddCommGroup (M z)] [vals : ∀ z, Fintype (M z)]
  O : (z : Pl) → Finset (H z)
attribute [instance] Places.fin Places.order Places.group Places.vals

variable (S : Places) {Z α β : Type} (V : Z → Type) (ν : (z : Z) → PMF (V z))
abbrev Z' (Z : Type) := Z ⊕ (z : S.Pl) × Sym2 (S.H z)
abbrev V' : Z' S Z → Type := Two V fun c => S.M c.1
def ν' : (z : Z' S Z) → PMF (V' S V z) | .inl z => ν z | .inr c => unif (S.M c.1)
abbrev Mask := (z : S.Pl) × S.H z
abbrev Masked (Z : Type) := Z ⊕ Mask S
abbrev Masked.Val : Masked S Z → Type := Two V fun c => S.M c.1
variable {S V}
def up (z : Z) : Prog (Z' S Z) (V' S V) (V z) := call (R := V' S V) (.inl z)
/-- Reads the pads of some pairs. -/
def readList (z : S.Pl) : List (Sym2 (S.H z)) → Prog (Z' S Z) (V' S V) (Sym2 (S.H z) → S.M z)
  | [] => pure 0
  | s :: ss => do let v : S.M z ← call (R := V' S V) (.inr ⟨z, s⟩); let w ← readList z ss; pure (update w s v)
/-- The table after these reads, where `ω` gives the new values. -/
def fill (z : S.Pl) (ω : Sym2 (S.H z) → S.M z) : List (Sym2 (S.H z)) → Tab (V' S V) → Tab (V' S V)
  | [], T => T
  | s :: ss, T => fill z ω ss (update T (.inr ⟨z, s⟩) (some ((T (.inr ⟨z, s⟩)).getD (ω s))))
theorem fill_other (z : S.Pl) (ω) (ss : List (Sym2 (S.H z))) (T : Tab (V' S V)) {y : Z' S Z} (h : ∀ s ∈ ss, y ≠ .inr ⟨z, s⟩) :
    fill z ω ss T y = T y := by
  induction ss generalizing T with
  | nil => rfl
  | cons s ss ih => rw [fill, ih _ fun s' m => h s' (List.mem_cons_of_mem _ m), update_of_ne (h s List.mem_cons_self)]
theorem fill_cell (z : S.Pl) (ω) (ss : List (Sym2 (S.H z))) (T : Tab (V' S V)) (s : Sym2 (S.H z)) :
    fill z ω ss T (.inr ⟨z, s⟩) = if s ∈ ss then some ((T (.inr ⟨z, s⟩)).getD (ω s)) else T (.inr ⟨z, s⟩) := by
  induction ss generalizing T with
  | nil => rfl
  | cons s' ss ih =>
    rw [fill, ih]
    by_cases e : s = s'
    · subst e; simp
    · rw [update_of_ne (by simpa using e)]; simp [e]
theorem fill_congr (z : S.Pl) {ω ω'} (ss : List (Sym2 (S.H z))) (T : Tab (V' S V)) (h : ∀ s, T (.inr ⟨z, s⟩) = none → ω s = ω' s) :
    fill z ω ss T = fill z ω' ss T := by
  funext y
  by_cases e : ∃ s, y = .inr ⟨z, s⟩
  · obtain ⟨s, rfl⟩ := e
    rw [fill_cell, fill_cell]
    rcases k : T (.inr ⟨z, s⟩) with _ | v
    · rw [h s k]
    · rfl
  · rw [fill_other, fill_other] <;> exact fun s _ k => e ⟨s, k⟩
/-- The values that these reads give. -/
def got (z : S.Pl) (ω : Sym2 (S.H z) → S.M z) (ss : List (Sym2 (S.H z))) (T : Tab (V' S V)) (s : Sym2 (S.H z)) : S.M z :=
  if s ∈ ss then (T (.inr ⟨z, s⟩)).getD (ω s) else 0
theorem read_law (z : S.Pl) (ss : List (Sym2 (S.H z))) (T : Tab (V' S V)) :
    lawWith (ro (ν' S V ν)) (readList z ss) T = (unif (Sym2 (S.H z) → S.M z)).map fun ω => (got z ω ss T, fill z ω ss T) := by
  induction ss generalizing T with
  | nil => exact ext_mean fun g => by rw [mean_map]; exact (mean_pure _ _).trans (mean_const _ _).symm
  | cons s ss ih =>
    refine ext_mean fun g => ?_
    have step (v : S.M z) (T₁ : Tab (V' S V)) (e : T₁ = update T (.inr ⟨z, s⟩) (some v)) (ω : Sym2 (S.H z) → S.M z)
        (hv : (T (.inr ⟨z, s⟩)).getD (ω s) = v) (ω' : Sym2 (S.H z) → S.M z) (h : ∀ s', s' ≠ s → ω' s' = ω s') :
        (update (got z ω' ss T₁) s v, fill z ω' ss T₁) = (got z ω (s :: ss) T, fill z ω (s :: ss) T) := by
      refine Prod.ext (funext fun s' => ?_) ?_
      · by_cases k : s' = s
        · subst k; simp [got, hv]
        · simp only [update_of_ne k, got, e, List.mem_cons, k, false_or, h s' k]
          rw [update_of_ne (by simpa using k)]
      · rw [fill, hv, ← e]
        refine fill_congr z ss T₁ fun s' k => h s' ?_
        rintro rfl; simp [e] at k
    rw [readList, mean_lawWith_call_seq, ro_eq, mean_map, mean_map]
    simp only [mean_lawWith_seq, ih, mean_map, mean_lawWith_pure]
    rcases k : T (.inr ⟨z, s⟩) with _ | v
    · refine Eq.trans ?_ (mean_unif_update s fun ω => g (got z ω (s :: ss) T, fill z ω (s :: ss) T))
      refine mean_congr _ fun v _ => mean_congr _ fun ω _ => congrArg g (step v _ rfl _ (by simp [k]) ω fun s' e => ?_)
      rw [update_of_ne e]
    · rw [Option.elim_some, mean_pure]
      exact mean_congr _ fun ω _ => congrArg g (step v _ rfl ω (by simp [k]) ω fun _ _ => rfl)
theorem fixed_read (g : (y : Z' S Z) → V' S V y) (z : S.Pl) (ss : List (Sym2 (S.H z))) :
    fixed g (readList z ss) = .pure fun s => if s ∈ ss then g (.inr ⟨z, s⟩) else 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [readList, fixed_bind, fixed_call, fixed_pure, ih, PMF.pure_bind]
    refine congrArg _ (funext fun s' => ?_)
    by_cases e : s' = s
    · subst e; simp
    · simp [update_of_ne e, e]

/-! ## One sum at a time -/
/-- The signed pads of `j` with the other senders. -/
def pad {z : S.Pl} (w : Sym2 (S.H z) → S.M z) (j : S.H z) : S.M z := ∑ i ∈ (S.O z).erase j, signed j i (w s(j, i))
def pairs {z : S.Pl} (j : S.H z) : List (Sym2 (S.H z)) := univ.toList.filter fun s => @decide (j ∈ s) (propDecidable _)
theorem mem_pairs {z : S.Pl} {j : S.H z} {s : Sym2 (S.H z)} : s ∈ pairs j ↔ j ∈ s := by simp [pairs]
theorem pad_congr {z : S.Pl} {w w' : Sym2 (S.H z) → S.M z} {j : S.H z} (h : ∀ s, j ∈ s → w s = w' s) : pad w j = pad w' j :=
  sum_congr rfl fun i _ => by rw [h _ (Sym2.mem_mk_left _ _)]
/-- A sender reads its own pads. -/
def few : (x : Masked S Z) → Prog (Z' S Z) (V' S V) (Masked.Val S V x)
  | .inl z => up z
  | .inr x => if x.2 ∈ S.O x.1 then (pad · x.2) <$> readList x.1 (pairs x.2) else pure 0
variable (S) in
abbrev Given := (z : S.Pl) → S.H z → Option (S.M z)
def Given.put (G : Given S) (x : Mask S) (v : S.M x.1) : Given S := update G x.1 (update (G x.1) x.2 (some v))
/-- The sum of a sender is uniform, unless all others have theirs. -/
def give (x : Mask S) (G : Given S) : PMF (S.M x.1 × Given S) :=
  if x.2 ∈ S.O x.1 then match G x.1 x.2 with
    | some v => .pure (v, G)
    | none => (unif (S.M x.1)).map fun u =>
      let v := if ∀ i ∈ (S.O x.1).erase x.2, G x.1 i ≠ none then -∑ i ∈ (S.O x.1).erase x.2, (G x.1 i).getD 0 else u
      (v, G.put x v)
  else .pure (0, G)
def giving : (x : Masked S Z) → Given S → Prog Z V (Masked.Val S V x × Given S)
  | .inl z, G => (·, G) <$> call z
  | .inr x, G => sample (give x G)

structure Rel (T' : Tab (V' S V)) (u : Given S × Tab V) : Prop where
  inl : ∀ z, T' (.inl z) = u.2 z
  cells : ∀ z s, T' (.inr ⟨z, s⟩) ≠ none → ∃ i ∈ s, u.1 z i ≠ none
  given : ∀ z i v, u.1 z i = some v → (∀ e, i ∈ e → T' (.inr ⟨z, e⟩) ≠ none) ∧ v = pad (fun e => (T' (.inr ⟨z, e⟩)).getD 0) i
theorem Rel.put {T' : Tab (V' S V)} {G : Given S} {T : Tab V} (h : Rel T' (G, T)) {z : S.Pl} (j : S.H z) (ω : Sym2 (S.H z) → S.M z) :
    Rel (fill z ω (pairs j) T') (G.put ⟨z, j⟩ (pad (got z ω (pairs j) T') j), T) := by
  refine ⟨fun y => (fill_other _ _ _ _ (by simp)).trans (h.inl y), fun z' s e => ?_, fun z' i v e => ?_⟩
  · by_cases k : z' = z
    · subst k
      rw [fill_cell] at e
      simp only [Given.put, update_self]
      split_ifs at e with m
      · exact ⟨j, mem_pairs.1 m, by simp⟩
      · obtain ⟨i, hi, w⟩ := h.cells _ s e
        refine ⟨i, hi, ?_⟩
        by_cases a : i = j
        · subst a; simp
        · rwa [update_of_ne a]
    · rw [fill_other _ _ _ _ (by simp [k])] at e
      simp only [Given.put, update_of_ne k]; exact h.cells z' s e
  · by_cases k : z' = z
    · subst k
      simp only [Given.put, update_self] at e
      by_cases a : i = j
      · subst a
        rw [update_self, Option.some.injEq] at e
        refine ⟨fun s m => by simp [fill_cell, mem_pairs, m], e.symm.trans (pad_congr fun s m => by simp [got, fill_cell, mem_pairs, m])⟩
      · rw [update_of_ne a] at e
        obtain ⟨a₁, a₂⟩ := h.given _ i v e
        have same (s) (m : i ∈ s) : fill z' ω (pairs j) T' (.inr ⟨z', s⟩) = T' (.inr ⟨z', s⟩) := by
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (a₁ s m)
          rw [fill_cell, hv]; simp
        exact ⟨fun s m => by rw [same s m]; exact a₁ s m, a₂.trans (pad_congr fun s m => by rw [same s m])⟩
    · simp only [Given.put, update_of_ne k] at e
      have same (s) : fill z ω (pairs j) T' (.inr ⟨z', s⟩) = T' (.inr ⟨z', s⟩) := fill_other _ _ _ _ (by simp [k])
      simp only [same]
      exact h.given z' i v e

/-- With one pad still to draw, the sum is uniform. -/
theorem pad_law {z : S.Pl} {j i₀ : S.H z} (hi : i₀ ∈ (S.O z).erase j) (old : Sym2 (S.H z) → Option (S.M z)) (fresh : old s(j, i₀) = none)
    (g : S.M z → ℝ≥0∞) : mean (unif (Sym2 (S.H z) → S.M z)) (fun ω => g (pad (fun s => (old s).getD (ω s)) j)) = mean (unif (S.M z)) g := by
  have moves (δ : S.M z) (ω : Sym2 (S.H z) → S.M z) : pad (fun s => (old s).getD ((ω + Pi.single s(j, i₀) (signed j i₀ δ) : Sym2 _ → S.M z) s)) j =
      pad (fun s => (old s).getD (ω s)) j + δ := by
    have one (i) (_ : i ∈ (S.O z).erase j) : signed j i ((old s(j, i)).getD ((ω + Pi.single s(j, i₀) (signed j i₀ δ) : Sym2 _ → S.M z) s(j, i))) =
        signed j i ((old s(j, i)).getD (ω s(j, i))) + if i = i₀ then δ else 0 := by
      by_cases a : i = i₀
      · subst a; simp [fresh, Pad.signed_add, Pad.signed_signed]
      · rw [if_neg a, add_zero, Pi.add_apply, Pi.single_eq_of_ne fun k => a (Sym2.congr_right.1 k), add_zero]
    rw [pad, sum_congr rfl one, sum_add_distrib, sum_ite_eq', if_pos hi]; rfl
  have one (δ : S.M z) : mean (unif (Sym2 (S.H z) → S.M z)) (fun ω => g (pad (fun s => (old s).getD (ω s)) j)) =
      mean (unif (Sym2 (S.H z) → S.M z)) fun ω => g (pad (fun s => (old s).getD (ω s)) j + δ) := by
    rw [← mean_unif_equiv (Equiv.addRight (Pi.single s(j, i₀) (signed j i₀ δ)))]
    exact mean_congr _ fun ω _ => congrArg g (moves δ ω)
  rw [← mean_const (unif (S.M z)) (mean _ _), mean_congr _ fun δ _ => one δ, mean_comm, ← mean_const (unif (Sym2 (S.H z) → S.M z)) (mean (unif (S.M z)) g)]
  exact mean_congr _ fun ω _ => mean_unif_equiv (Equiv.addLeft _) g

theorem few_sim : MoulinCores.Sim Rel (fun x T' => lawWith (ro (ν' S V ν)) (few x) T') (under (ro ν) (giving (S := S))) := by
  rintro x T' ⟨G, T⟩ h
  rcases x with y | ⟨z, j⟩
  · simp only [few, up, under, giving, lawWith_call, lawWith_map]
    rw [ro_eq, ro_eq, h.inl y, PMF.map_comp, PMF.map_comp]
    refine coupled_maps _ fun v _ => ⟨rfl, fun y' => ?_, fun z s e => h.cells z s (by simpa using e), fun z i v' e => ?_⟩
    · by_cases e : y' = y
      · subst e; simp
      · simp only [comp]; rw [update_of_ne e, update_of_ne (by simpa using e), h.inl y']
    · simpa using h.given z i v' e
  · simp only [few, under, giving, lawWith_sample, give]
    by_cases hj : j ∈ S.O z
    swap
    · rw [if_neg hj, if_neg hj, PMF.pure_map, PMF.pure_map]; exact Coupled.pure ⟨rfl, h⟩
    rw [if_pos hj, if_pos hj, lawWith_map, read_law, PMF.map_comp]
    rcases e : G z j with _ | v
    · dsimp only
      rw [PMF.map_comp, PMF.map_comp]
      refine Coupled.map ((coupled_of_law (fun ω => pad (got z ω (pairs j) T') j)
        (fun u => if ∀ i ∈ (S.O z).erase j, G z i ≠ none then -∑ i ∈ (S.O z).erase j, (G z i).getD 0 else u) fun g => ?_).mono
        (fun ω u k => ⟨k, ?_⟩) le_rfl le_rfl)
      · rw [mean_congr _ fun ω _ => congrArg g (pad_congr (w' := fun s => (T' (.inr ⟨z, s⟩)).getD (ω s)) fun s m => if_pos (mem_pairs.2 m))]
        split_ifs with all
        · rw [mean_const]
          refine (mean_congr _ fun ω _ => congrArg g ?_).trans (mean_const _ _)
          have each (i) (hi : i ∈ (S.O z).erase j) := h.given z i _ (Option.ne_none_iff_exists'.1 (all i hi)).choose_spec
          have zero := Pad.sum_signed (A := S.M z) (S.O z) fun s => (T' (.inr ⟨z, s⟩)).getD (ω s)
          rw [← add_sum_erase _ _ hj] at zero
          refine (eq_neg_of_add_eq_zero_left zero).trans (congrArg _ (sum_congr rfl fun i hi => ?_))
          rw [(Option.ne_none_iff_exists'.1 (all i hi)).choose_spec, Option.getD_some, (each i hi).2]
          refine pad_congr (w := fun s => (T' (.inr ⟨z, s⟩)).getD (ω s)) fun s m => ?_
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((each i hi).1 s m)
          simp only [hv, Option.getD_some]
        · push Not at all
          obtain ⟨i, hi, none'⟩ := all
          refine pad_law hi _ ?_ g
          by_contra c
          obtain ⟨i', m, n⟩ := h.cells z _ c
          rcases Sym2.mem_iff.1 m with rfl | rfl
          exacts [n e, n none']
      · have := h.put j ω
        rw [k] at this
        exact this
    · dsimp only
      obtain ⟨a₁, a₂⟩ := h.given z j v e
      rw [PMF.pure_map, PMF.pure_map]
      have same (ω) : (pad (got z ω (pairs j) T') j, fill z ω (pairs j) T') = (v, T') := by
        refine Prod.ext (a₂.trans (pad_congr fun s m => ?_)).symm (funext fun y => ?_)
        · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (a₁ s m)
          simp [got, mem_pairs, m, hw]
        · by_cases k : ∃ s ∈ pairs j, y = .inr ⟨z, s⟩
          · obtain ⟨s, m, rfl⟩ := k
            obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (a₁ s (mem_pairs.1 m))
            dsimp only; rw [fill_cell, if_pos m, hw]; rfl
          · exact fill_other _ _ _ _ fun s m e => k ⟨s, m, e⟩
      simp only [comp_def, same]
      intro F F' _ hF
      rw [mean_map, mean_const, mean_pure, one_mul, add_zero]
      exact hF _ _ ⟨rfl, h⟩

/-- **Pads read pair by pair give sums that are uniform, or that complete zero.** -/
theorem masks (q : Prog (Masked S Z) (Masked.Val S V) Prop) :
    lazy (ν' S V ν) (q.via few) (fun _ => none) True ≤ lazy ν (Prod.fst <$> q.serve giving fun _ _ => none) (fun _ => none) True := by
  have := (few_sim ν).under (s := fun _ => none) (t := (fun _ _ => none, fun _ => none))
    ⟨fun _ => rfl, fun _ _ e => (e rfl).elim, fun _ _ _ e => by cases e⟩ Prop q ind ind_le_one
  rw [← lawWith_via] at this
  rw [← mean_ind_true, ← mean_ind_true, lazy_eq_lawWith, lazy_eq_lawWith, mean_map, mean_map]
  refine this.trans (le_of_eq ?_)
  exact ((mean_lawWith_map (h := ro ν) _ _ _ _).trans (mean_lawWith_serve (ro ν) giving q _ _ fun r => ind r.1.1)).symm

end OutsideTables.Wire.Pads

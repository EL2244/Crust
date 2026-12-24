import LargeFew.Proof.Wire.Halt
import Common.Tools.Coupled
import Common.KeyOnly.Proof.Whole
import Common.LowBits.Proof.Prog

/-! # Boards on cells: fixing some cells, couplings along the rules, and reads of families of cells -/
noncomputable section
namespace LargeFew.Wire.Fresh
open Common Function Classical
open scoped ENNReal

section Score
variable {Z X σ τ ρ α : Type} {V : Z → Type} {Y : X → Type} (ν : (z : Z) → PMF (V z))
/-- The chance that the caller returns True beside the board. -/
def score (h : (x : X) → σ → Prog Z V (Y x × σ)) (s : σ) (D : Prog X Y Prop) : ℝ≥0∞ :=
  mean (lawWith (under (ro ν) h) D (s, fun _ => none)) fun r => ind r.1
theorem lazy_true (p : Prog Z V Prop) : lazy ν p (fun _ => none) True = mean (lawWith (ro ν) p fun _ => none) fun r => ind r.1 := by
  rw [lazy_eq_lawWith, ← mean_ind_true, mean_map]; rfl
theorem score_eq (h : (x : X) → σ → Prog Z V (Y x × σ)) (s : σ) (D : Prog X Y Prop) :
    score ν h s D = lazy ν (Prod.fst <$> D.serve h s) (fun _ => none) True := by
  rw [lazy_true, mean_lawWith_map, mean_lawWith_serve]; rfl
/-- The table with one more value. -/
def put (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
theorem put_self (T : Tab V) (z : Z) (v : V z) : put T z v z = some v := update_self ..
theorem put_ne {T : Tab V} {z z' : Z} {v : V z} (h : z' ≠ z) : put T z v z' = T z' := update_of_ne h ..
theorem ro_one (z : Z) (T : Tab V) : ro ν z T = (ν z).map fun v => ((T z).getD v, put T z ((T z).getD v)) := by
  cases e : T z with
  | none => exact ro_none ν e
  | some v =>
    have : put T z v = T := by rw [put, ← e, update_eq_self]
    rw [ro_some ν e]; exact ext_mean fun φ => by simp [this]
/-- The cells outside F hold the values of g. -/
def pin (F : Z → Prop) (g : (z : Z) → V z) (z : Z) : Prog Z V (V z) := if F z then call z else pure (g z)
def keep (F : Z → Prop) (z : Z) (U : Tab V) : Prog Z V (V z × Tab V) := if F z then sample (ro ν z U) else (·, U) <$> call z
theorem lazy_keep (F : Z → Prop) (p : Prog Z V Prop) :
    lazy ν p (fun _ => none) True = lazy ν (Prod.fst <$> p.serve (keep ν F) fun _ => none) (fun _ => none) True := by
  have := lawWith_abs (h := under (ro ν) (keep ν F)) (h' := ro ν) (fun s : Tab V × Tab V => fun z => if F z then s.1 z else s.2 z) (by
    rintro z ⟨U, T⟩
    by_cases c : F z
    · simp only [under, keep, if_pos c, lawWith_sample, PMF.map_comp]
      cases e : U z with
      | some v => rw [ro_some ν e, ro_some ν (v := v) (by simp [c, e]), PMF.pure_map]; rfl
      | none =>
        rw [ro_none ν e, ro_none ν (by simp [c, e]), PMF.map_comp]
        congr 1; funext v; refine Prod.ext rfl (funext fun z' => ?_)
        by_cases q : z' = z
        · subst q; simp [c]
        · simp [update_of_ne q]
    · simp only [under, keep, if_neg c, _root_.Common.lawWith_map, lawWith_call, PMF.map_comp]
      cases e : T z with
      | some v => rw [ro_some ν e, ro_some ν (v := v) (by simp [c, e]), PMF.pure_map]; rfl
      | none =>
        rw [ro_none ν e, ro_none ν (by simp [c, e]), PMF.map_comp]
        congr 1; funext v; refine Prod.ext rfl (funext fun z' => ?_)
        by_cases q : z' = z
        · subst q; simp [c]
        · simp [update_of_ne q]) p (fun _ => none, fun _ => none)
  rw [lazy_true, lazy_true, mean_lawWith_map, mean_lawWith_serve]
  simp only [ite_self] at this
  rw [← this, mean_map]
theorem fixed_keep (F : Z → Prop) (g : (z : Z) → V z) (p : Prog Z V α) (U : Tab V) :
    fixed g (p.serve (keep ν F) U) = lawWith (ro ν) (p.via (pin F g)) U := by
  induction p generalizing U with
  | ret a => rfl
  | draw l k ih => simp only [Prog.serve, Prog.via, fixed, lawWith, ih]
  | ask z k ih =>
    rw [Prog.serve, Prog.via, ← Prog.bind_eq, ← Prog.bind_eq, LowBits.fixed_bind, lawWith_seq]
    simp only [ih]
    congr 1
    by_cases c : F z
    · rw [keep, pin, if_pos c, if_pos c, LowBits.fixed_sample, lawWith_call]
    · rw [keep, pin, if_neg c, if_neg c, LowBits.fixed_map, LowBits.fixed_call, PMF.pure_map, lawWith_pure]
theorem lazy_le_of_pin [∀ z, Countable (V z)] (F F' : Z → Prop) (p p' : Prog Z V Prop)
    (h : ∀ g, lazy ν (p.via (pin F g)) (fun _ => none) True ≤ lazy ν (p'.via (pin F' g)) (fun _ => none) True) :
    lazy ν p (fun _ => none) True ≤ lazy ν p' (fun _ => none) True := by
  have e (F g) (p : Prog Z V Prop) : fixed g (Prod.fst <$> p.serve (keep ν F) fun _ => none) True = lazy ν (p.via (pin F g)) (fun _ => none) True := by
    rw [LowBits.fixed_map, fixed_keep, lazy_eq_lawWith]; rfl
  have z : (PMF.pure False : PMF Prop) True = 0 := by simp
  have := KeyOnly.Whole.lift ν (Prod.fst <$> p.serve (keep ν F) fun _ => none) (Prod.fst <$> p'.serve (keep ν F') fun _ => none) (pure False) (pure False) 1 0
    fun g => by rw [e, e]; simpa [LowBits.fixed_pure, z] using h g
  rw [lazy_keep ν F p, lazy_keep ν F' p']
  have z' : lazy ν (pure False) (fun _ => none) True = 0 := z
  simpa [z'] using this
theorem score_le_of_pin [∀ z, Countable (V z)] (F F' : Z → Prop) {h : (x : X) → σ → Prog Z V (Y x × σ)} {h' : (x : X) → τ → Prog Z V (Y x × τ)} {s t D}
    (e : ∀ g, score ν (fun x s => (h x s).via (pin F g)) s D ≤ score ν (fun x s => (h' x s).via (pin F' g)) t D) : score ν h s D ≤ score ν h' t D := by
  rw [score_eq, score_eq]
  refine lazy_le_of_pin ν F F' _ _ fun g => ?_
  have := e g
  rw [score_eq, score_eq] at this
  simpa only [via_map, via_serve] using this
theorem via_none (g : (z : Z) → V z) (p : Prog Z V α) (T : Tab V) : lawWith (ro ν) (p.via (pin (fun _ => False) g)) T = (fixed g p).map (·, T) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, T) a).symm
  | draw l k ih => simp only [Prog.via, fixed, lawWith, ih, PMF.map_bind]
  | ask z k ih => rw [Prog.via, pin, if_neg id]; exact ih _

/-- Two hosts that give equal replies along the rules. -/
theorem sim {P : ρ → X → Prop} {after : ρ → (x : X) → Y x → ρ} {h : (x : X) → σ → PMF (Y x × σ)} {h' : (x : X) → τ → PMF (Y x × τ)} (Rel : ρ → σ → τ → Prop)
    (step : ∀ B x s t, P B x → Rel B s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel (after B x r.1) r.2 r'.2) 1 0 (h x s) (h' x t))
    {D : Prog X Y Prop} {B s t} (fair : Fair P (fun _ _ => True) after D B) (rel : Rel B s t) :
    mean (lawWith h D s) (fun r => ind r.1) ≤ mean (lawWith h' D t) fun r => ind r.1 := by
  induction D generalizing B s t with
  | ret a => simp [lawWith]
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b hb => ih b (fair b hb) rel
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    have := step B x s t fair.1 rel (fun r => mean (lawWith h (k r.1) r.2) fun r => ind r.1) (fun r => mean (lawWith h' (k r.1) r.2) fun r => ind r.1)
      (fun _ => mean_ind_le_one ..) (by rintro ⟨a, s'⟩ ⟨a', t'⟩ ⟨rfl, e⟩; exact ih a (fair.2 a trivial) e)
    simpa using this
/-- Boards whose steps have one law under each fixed table. -/
theorem score_le_fixed [∀ z, Countable (V z)] {P : ρ → X → Prop} {after : ρ → (x : X) → Y x → ρ} {h : (x : X) → σ → Prog Z V (Y x × σ)}
    {h' : (x : X) → τ → Prog Z V (Y x × τ)} (Rel : ((z : Z) → V z) → ρ → σ → τ → Prop)
    (step : ∀ g B x s t, P B x → Rel g B s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel g (after B x r.1) r.2 r'.2) 1 0 (fixed g (h x s)) (fixed g (h' x t)))
    {D : Prog X Y Prop} {B s t} (fair : Fair P (fun _ _ => True) after D B) (rel : ∀ g, Rel g B s t) : score ν h s D ≤ score ν h' t D := by
  refine score_le_of_pin ν (fun _ => False) (fun _ => False) fun g => sim (fun B s t => Rel g B s.1 t.1) (fun B x s t a r => ?_) fair (rel g)
  simp only [under, via_none, PMF.map_comp]
  exact Coupled.map (step g B x s.1 t.1 a r)
end Score

/-! ## Uniform draws -/
section Draws
variable {α β γ : Type}
theorem of_maps {Rel : β → γ → Prop} (q : PMF α) {f : α → β} {f' : α → γ} (h : ∀ a, Rel (f a) (f' a)) : Coupled Rel 1 0 (q.map f) (q.map f') :=
  Coupled.map ((Coupled.refl q).mono (by rintro a _ rfl; exact h a) le_rfl le_rfl)
theorem cbind {α' β' : Type} {Rel : α → β → Prop} {Rel₂ : α' → β' → Prop} {p p'} {f : α → PMF α'} {f' : β → PMF β'} (c : Coupled Rel 1 0 p p')
    (c₂ : ∀ a b, Rel a b → Coupled Rel₂ 1 0 (f a) (f' b)) : Coupled Rel₂ 1 0 (p.bind f) (p'.bind f') := by simpa using c.bind c₂
/-- A map that is onto up to a shift keeps the uniform law. -/
theorem unif_affine {G A : Type} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Fintype A] (L : G →+ A) (onto : Surjective L) (c : A) :
    (unif G).map (fun x => c + L x) = unif A := by
  obtain ⟨s, hs⟩ := onto.hasRightInverse
  let e : G × A ≃ G × A :=
    ⟨fun y => (y.1 + s (y.2 - c - L y.1), y.2 - c - L y.1), fun y => (y.1 - s y.2, y.2 + c + L (y.1 - s y.2)), fun y => by simp only [add_sub_cancel_right]; refine Prod.ext rfl ?_; dsimp only; abel, fun y => by
      have : y.2 + c + L (y.1 - s y.2) - c - L (y.1 - s y.2) = y.2 := by abel
      simp only [this, sub_add_cancel]⟩
  refine ext_mean fun φ => ?_
  have a := mean_unif_equiv e fun y => φ (c + L y.1)
  simp only [mean_unif_prod, mean_const, e, Equiv.coe_fn_mk, map_add, hs _] at a
  rw [mean_map, ← a]
  simp
theorem couple_map [Fintype α] [Nonempty α] {q : PMF β} (f : α → β) (h : (unif α).map f = q) : Coupled (fun a b => b = f a) 1 0 (unif α) q := by
  have := of_maps (Rel := fun a b => b = f a) (unif α) (f := id) (f' := f) fun _ => rfl
  rwa [PMF.map_id, h] at this
theorem couple_map' [Fintype β] [Nonempty β] {q : PMF α} (f : β → α) (h : (unif β).map f = q) : Coupled (fun a b => a = f b) 1 0 q (unif β) := by
  have := of_maps (Rel := fun a b => a = f b) (unif β) (f := f) (f' := id) fun _ => rfl
  rwa [PMF.map_id, h] at this
theorem couple_affine {G A : Type} [AddCommGroup G] [AddCommGroup A] {i : Fintype G} {i' : Fintype A} {n : Nonempty G} {n' : Nonempty A} (L : G →+ A)
    (onto : Surjective L) (c : A) : Coupled (fun a b => b = c + L a) 1 0 (@unif G i n) (@unif A i' n') := couple_map _ (unif_affine L onto c)
theorem couple_equiv {i : Fintype α} {i' : Fintype β} {n : Nonempty α} {n' : Nonempty β} (e : α ≃ β) :
    Coupled (fun a b => b = e a) 1 0 (@unif α i n) (@unif β i' n') := couple_map _ (unif_map_equiv e)
end Draws

/-! ## Families of cells -/
section Reads
variable {K : Type} {Ix A : K → Type} [∀ k, AddCommGroup (A k)] [∀ k, Fintype (A k)]
abbrev Val (A : K → Type) : (k : K) × Ix k → Type := fun z => A z.1
abbrev law : (z : (k : K) × Ix k) → PMF (Val A z) := fun z => unif (A z.1)
/-- Reads the cells of the kind k at the indexes that meet P. -/
def reads (k : K) {I : Type} [Fintype I] (P : I → Prop) (ix : I → Ix k) : Prog ((k : K) × Ix k) (Val A) (I → A k) :=
  (fun f i => f (Fintype.equivFin I i)) <$> each (Fintype.card I) fun n => let i := (Fintype.equivFin I).symm n
    if P i then call (R := Val A) ⟨k, ix i⟩ else pure 0
/-- The values that the reads give, where f holds the new draws. -/
def got {k : K} {I : Type} (T : Tab (Val (Ix := Ix) A)) (P : I → Prop) (ix : I → Ix k) (f : I → A k) (i : I) : A k :=
  if P i then (T ⟨k, ix i⟩).getD (f i) else 0
/-- The table after the reads. -/
def Filled {k : K} {I : Type} (T : Tab (Val (Ix := Ix) A)) (P : I → Prop) (ix : I → Ix k) (y : I → A k) (T' : Tab (Val (Ix := Ix) A)) : Prop :=
  (∀ i, P i → T' ⟨k, ix i⟩ = some (y i)) ∧ ∀ z, (∀ i, P i → z ≠ ⟨k, ix i⟩) → T' z = T z
theorem each_law (k : K) {n : ℕ} (P : Fin n → Prop) (ix : Fin n → Ix k) (inj : ∀ i j, P i → P j → ix i = ix j → i = j) (T : Tab (Val (Ix := Ix) A)) :
    ∃ fill : (Fin n → A k) → Tab (Val A), lawWith (ro law) (each n fun i => if P i then call (R := Val A) ⟨k, ix i⟩ else pure 0) T =
      (unif (Fin n → A k)).map (fun f => (got T P ix f, fill f)) ∧ ∀ f, Filled T P ix (got T P ix f) (fill f) := by
  induction n generalizing T with
  | zero =>
    refine ⟨fun _ => T, ?_, fun f => ⟨fun i => i.elim0, fun _ _ => rfl⟩⟩
    refine ext_mean fun φ => ?_
    simp only [each_zero, lawWith_pure, mean_pure, mean_map]
    rw [show (fun f : Fin 0 → A k => φ (got T P ix f, T)) = fun _ => φ (Fin.elim0, T) from funext fun f => by congr 2; exact Subsingleton.elim .., mean_const]
  | succ n ih =>
    let T₁ (a : A k) : Tab (Val (Ix := Ix) A) := if P 0 then put T ⟨k, ix 0⟩ ((T ⟨k, ix 0⟩).getD a) else T
    choose fill h₁ h₂ using fun a => ih (fun i => P i.succ) (fun i => ix i.succ) (fun i j a b e => Fin.succ_injective _ (inj _ _ a b e)) (T₁ a)
    have same (a) (i : Fin n) (hi : P i.succ) : T₁ a ⟨k, ix i.succ⟩ = T ⟨k, ix i.succ⟩ := by
      simp only [T₁]; split_ifs with c
      · exact put_ne fun e => Fin.succ_ne_zero i (inj _ _ hi c (by simpa using e))
      · rfl
    have cons (f : Fin (n + 1) → A k) : got T P ix f = Fin.cons (α := fun _ => A k) (got T P ix f 0) (got (T₁ (f 0)) (fun i => P i.succ) (fun i => ix i.succ) (Fin.tail f)) := by
      funext i; refine Fin.cases rfl (fun i => ?_) i
      simp only [Fin.cons_succ, got, Fin.tail]
      split_ifs with c; exacts [by rw [same _ _ c], rfl]
    refine ⟨fun f => fill (f 0) (Fin.tail f), ?_, fun f => ⟨fun i hi => ?_, fun z hz => ?_⟩⟩
    · have first : lawWith (ro law) (if P 0 then call (R := Val A) ⟨k, ix 0⟩ else pure 0) T =
          (unif (A k)).map fun a => ((if P 0 then (T ⟨k, ix 0⟩).getD a else 0 : A k), T₁ a) := by
        by_cases c : P 0
        · simp only [T₁, if_pos c, lawWith_call, ro_one]
        · simp only [T₁, if_neg c, lawWith_pure]; exact ext_mean fun φ => by simp
      refine ext_mean fun φ => ?_
      rw [each_succ, mean_lawWith_seq, first, mean_map, mean_map, ← mean_unif_congr (Fin.consEquiv fun _ => A k), mean_unif_prod]
      refine mean_congr _ fun a _ => ?_
      rw [mean_lawWith_seq, h₁, mean_map]
      refine mean_congr _ fun f _ => ?_
      rw [mean_lawWith_pure, cons]
      simp [got, Fin.consEquiv]
    · refine Fin.cases (fun hi => ?_) (fun i hi => ?_) i hi
      · refine ((h₂ _ _).2 _ fun i hi' e => Fin.succ_ne_zero i (inj _ _ hi' hi (by simpa using e.symm))).trans ?_
        simp only [T₁, got, if_pos hi, put_self]
      · refine ((h₂ _ _).1 i hi).trans ?_
        rw [cons f, Fin.cons_succ]
    · refine ((h₂ _ _).2 z fun i => hz i.succ).trans ?_
      simp only [T₁]; split_ifs with c
      exacts [put_ne (hz 0 c), rfl]
theorem reads_law (k : K) {I : Type} [Fintype I] (P : I → Prop) (ix : I → Ix k) (inj : ∀ i j, P i → P j → ix i = ix j → i = j) (T : Tab (Val (Ix := Ix) A)) :
    ∃ fill : (I → A k) → Tab (Val A), lawWith (ro law) (reads k P ix) T = (unif (I → A k)).map (fun f => (got T P ix f, fill f)) ∧
      ∀ f, Filled T P ix (got T P ix f) (fill f) := by
  let e := Fintype.equivFin I
  obtain ⟨fill, h₁, h₂⟩ := each_law k (fun n => P (e.symm n)) (fun n => ix (e.symm n)) (fun i j a b c => e.symm.injective (inj _ _ a b c)) T
  refine ⟨fun f => fill (f ∘ e.symm), ?_, fun f => ⟨fun i hi => ?_, fun z hz => (h₂ _).2 z fun n => hz _⟩⟩
  · refine ext_mean fun φ => ?_
    rw [reads, mean_lawWith_map, h₁, mean_map, mean_map, ← mean_unif_congr (Equiv.arrowCongr e (Equiv.refl (A k)))]
    refine mean_congr _ fun f _ => ?_
    congr 2
    funext i
    obtain ⟨n, rfl⟩ := e.symm.surjective i
    simp only [e, Equiv.apply_symm_apply]; rfl
  · obtain ⟨n, rfl⟩ := e.symm.surjective i
    exact (h₂ (f ∘ e.symm)).1 n hi
theorem fixed_reads (g : (z : (k : K) × Ix k) → Val A z) (k : K) {I : Type} [Fintype I] (P : I → Prop) (ix : I → Ix k) :
    fixed g (reads k P ix) = .pure fun i => if P i then g ⟨k, ix i⟩ else 0 := by
  have e {n : ℕ} (v : Fin n → A k) : each n (fun i => (PMF.pure (v i) : PMF _)) = .pure v := by
    induction n with
    | zero => exact congrArg PMF.pure (Subsingleton.elim ..)
    | succ n ih => rw [each_succ]; simp only [bind, pure, ih, PMF.pure_bind]; exact congrArg _ (Fin.cons_self_tail v)
  simp only [reads, LowBits.fixed_map, LowBits.fixed_each, apply_ite (fixed g), LowBits.fixed_call, LowBits.fixed_pure, ← apply_ite PMF.pure, e, PMF.pure_map]
  congr 1; funext i; rw [Equiv.symm_apply_apply]
theorem reads_in (F : K → Prop) (g) {k : K} (c : F k) {I : Type} [Fintype I] (P : I → Prop) (ix : I → Ix k) :
    (reads (A := A) k P ix).via (pin (fun z => F z.1) g) = reads k P ix := by
  simp only [reads, via_map, via_each, via_ite, via_call, via_pure, pin, if_pos c]
theorem reads_out (F : K → Prop) (g) {k : K} (c : ¬ F k) {I : Type} [Fintype I] (P : I → Prop) (ix : I → Ix k) :
    (reads (A := A) k P ix).via (pin (fun z => F z.1) g) = pure fun i => if P i then g ⟨k, ix i⟩ else 0 := by
  simp only [reads, via_map, via_each, via_ite, via_call, via_pure, pin, if_neg c, ← apply_ite pure, each_pure, map_pure]
  congr 1; funext i; rw [Equiv.symm_apply_apply]
end Reads

end LargeFew.Wire.Fresh

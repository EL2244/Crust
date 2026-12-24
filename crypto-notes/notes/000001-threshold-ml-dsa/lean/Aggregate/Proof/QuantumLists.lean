import Aggregate.Statement.QuantumLists
import Aggregate.Proof.QuantumBuiltCounts
/-! # The named program on the short register -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Aggregate.Quantum
open Classical Common Function Matrix _root_.Quantum
open _root_.Quantum.Extract (DB db empty Within onDB onOwn part look measuring)
variable {C Y Q α β : Type} [Fintype C] [LinearOrder C] [Fintype Y] {S : Regs} {A : Q → Type} {s : ℕ}

/-! ## The size of the register -/
/-- The entries of a short database as a list of s places. -/
def entries (D : Short C Y s) (i : Fin s) : Option (C × Y) :=
  ((Finset.univ.filter fun c => D.1 c ≠ none).toList[i.1]?).bind fun c => (D.1 c).map (c, ·)
theorem mem_entries (D : Short C Y s) (c : C) (y : Y) : D.1 c = some y ↔ ∃ i, entries D i = some (c, y) := by
  constructor
  · intro h
    have m : c ∈ (Finset.univ.filter fun c => D.1 c ≠ none).toList := by simp [h]
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem m
    refine ⟨⟨i, hi.trans_le ((Finset.length_toList _).trans_le D.2)⟩, ?_⟩
    simp [entries, List.getElem?_eq_getElem hi, e, h]
  · rintro ⟨i, h⟩
    obtain ⟨c', -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y', h, e⟩ := Option.map_eq_some_iff.1 h
    cases e; exact h
theorem card_short : Fintype.card (Short C Y s) ≤ (Fintype.card C * Fintype.card Y + 1) ^ s := by
  refine (Fintype.card_le_of_injective entries fun D D' e => Subtype.ext (funext fun c => Option.ext fun y => ?_)).trans_eq ?_
  · rw [mem_entries, mem_entries, e]
  · simp

/-! ## Vectors on the short register -/
theorem widen_injective : Injective (widen (C := C) (Y := Y) (S := S) s) := fun z z' e => by
  obtain ⟨h1, h2, h3, h4⟩ : z.1 = z'.1 ∧ z.2.1 = z'.2.1 ∧ z.2.2.1 = z'.2.2.1 ∧ z.2.2.2.1 = z'.2.2.2.1 := by
    simpa only [widen, Prod.mk.injEq] using e
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Subtype.ext h4)))
theorem mem_range_widen {z : (Extract.regs S C Y).Basis} (h : (Finset.univ.filter fun c => db z c ≠ none).card ≤ s) :
    z ∈ Set.range (widen s) := ⟨(z.1, z.2.1, z.2.2.1, ⟨z.2.2.2, h⟩), rfl⟩
theorem sum_widen {M : Type} [AddCommMonoid M] (g : (Extract.regs S C Y).Basis → M) (h : ∀ z ∉ Set.range (widen s), g z = 0) :
    ∑ z, g (widen s z) = ∑ z, g z := Fintype.sum_of_injective _ widen_injective _ g h fun _ => rfl
variable {φ : (Extract.regs S C Y).Basis → ℂ} {m : ℕ}
theorem zero_outside (u : Within m φ) (le : m ≤ s) : ∀ z ∉ Set.range (widen s), φ z = 0 := fun z hz =>
  by_contra fun h => hz (mem_range_widen ((u z h).trans le))
theorem mass_widen (u : Within m φ) (le : m ≤ s) : mass (S := shortRegs C Y S s) (φ ∘ widen s) = mass φ :=
  sum_widen (fun z => ‖φ z‖ ^ 2) fun z hz => by rw [zero_outside u le z hz]; simp

/-! ## One operation -/
section Step
variable {n : ℕ} (op : Fin (n + 1) → Matrix (Extract.regs S C Y).Basis (Extract.regs S C Y).Basis ℂ)
/-- The operation keeps the basis state z in the short register. -/
def Stays (z : (shortRegs C Y S s).Basis) : Prop := ∀ i z', op i z' (widen s z) ≠ 0 → z' ∈ Set.range (widen s)
/-- The operation on the short register. -/
def cut (s : ℕ) : Fin (n + 1 + 1) → Matrix (shortRegs C Y S s).Basis (shortRegs C Y S s).Basis ℂ :=
  Fin.cons (diagonal fun z => if Stays op z then 0 else 1) fun i =>
    (op i).submatrix (widen s) (widen s) * diagonal fun z => if Stays op z then 1 else 0
theorem shorten_act (k : Fin (n + 1) → Tree (Extract.regs S C Y) Q A α) :
    shorten s (.act n op k) = .act (n + 1) (cut op s) (Fin.cons (shorten s (k 0)) fun i => shorten s (k i)) := by
  rw [shorten]; unfold cut Stays; congr!
variable {op}
theorem cut_keeps (h : ∑ i, (op i)ᴴ * op i = 1) : ∑ i, (cut op s i)ᴴ * cut op s i = 1 := by
  ext z z'
  have key (hz : Stays op z') : ∑ i, ∑ y, star (op i (widen s y) (widen s z)) * op i (widen s y) (widen s z') =
      if z = z' then 1 else 0 := by
    have e := congrFun (congrFun h (widen s z)) (widen s z')
    simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, one_apply, widen_injective.eq_iff] at e
    rw [← e]
    refine Finset.sum_congr rfl fun i _ => sum_widen (fun y => star (op i y (widen s z)) * op i y (widen s z')) fun y hy => ?_
    rw [not_not.1 (mt (hz i y) hy), mul_zero]
  have e (i y z) : cut op s (Fin.succ i) y z = if Stays op z then op i (widen s y) (widen s z) else 0 := by
    simp only [cut, Fin.cons_succ, mul_diagonal, submatrix_apply, mul_ite, mul_one, mul_zero]
  have e₀ : (cut op s 0)ᴴ * cut op s 0 = diagonal fun z => if Stays op z then 0 else 1 := by
    simp only [cut, Fin.cons_zero, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1; funext z; by_cases h : Stays op z <;> simp [h]
  rw [Fin.sum_univ_succ, Matrix.add_apply, e₀]
  simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, e, diagonal_apply, one_apply]
  by_cases hz : Stays op z <;> by_cases hz' : Stays op z'
  · simp only [hz, hz', if_true, key hz', ite_self, zero_add]; congr
  · simp [hz, hz', show z ≠ z' from fun e => hz' (e ▸ hz)]
  · simp [hz, hz', show z ≠ z' from fun e => hz (e ▸ hz')]
  · simp [hz, hz']
/-- A set of basis states that the operation keeps in the short register. -/
theorem stays_of {P : (Extract.regs S C Y).Basis → Prop}
    (keeps : ∀ φ i, (∀ z, φ z ≠ 0 → P z) → Within s (op i *ᵥ φ)) {z : (shortRegs C Y S s).Basis} (hz : P (widen s z)) :
    Stays op z := fun i z' h => by
  have w (y) (hy : (Pi.single (widen s z) 1 : (Extract.regs S C Y).Basis → ℂ) y ≠ 0) : P y := by
    obtain rfl : y = widen s z := by_contra fun e => hy (Pi.single_eq_of_ne e _)
    exact hz
  exact mem_range_widen (keeps _ i w z' (by simpa using h))
variable (u : Within s φ) (st : ∀ z, φ (widen s z) ≠ 0 → Stays op z)
include u st in
theorem within_op (i : Fin (n + 1)) : Within s (op i *ᵥ φ) := fun z' hz => by
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨z, rfl⟩ := mem_range_widen (u y (right_ne_zero_of_mul hy))
  obtain ⟨x, rfl⟩ := st z (right_ne_zero_of_mul hy) i z' (left_ne_zero_of_mul hy)
  exact x.2.2.2.2
include st in
theorem cut_zero : cut op s 0 *ᵥ (φ ∘ widen s) = 0 := funext fun z => by
  simp only [cut, Fin.cons_zero, mulVec_diagonal, Function.comp_apply, Pi.zero_apply]
  by_cases h : φ (widen s z) = 0
  · rw [h, mul_zero]
  · rw [if_pos (st z h), zero_mul]
include u st in
theorem cut_succ (i : Fin (n + 1)) : cut op s i.succ *ᵥ (φ ∘ widen s) = (op i *ᵥ φ) ∘ widen s := funext fun z => by
  have e : (diagonal fun z => if Stays op z then (1 : ℂ) else 0) *ᵥ (φ ∘ widen s) = φ ∘ widen s := funext fun z => by
    rw [mulVec_diagonal]
    by_cases h : φ (widen s z) = 0
    · simp [h]
    · rw [if_pos (st z h), one_mul]
  simp only [cut, Fin.cons_succ, ← mulVec_mulVec, e]
  exact sum_widen (fun y => op i (widen s z) y * φ y) fun y hy => by rw [zero_outside u le_rfl y hy, mul_zero]
include u st in
theorem born_cut (h : ∑ i, (op i)ᴴ * op i = 1) (hφ : φ ≠ 0) :
    born (S := shortRegs C Y S s) (cut op s) (φ ∘ widen s) = (born op φ).map Fin.succ := by
  have hφ' : φ ∘ widen s ≠ 0 := fun e => hφ (mass_eq_zero.1 (by rw [← mass_widen u le_rfl, e, mass_zero]))
  ext o
  rw [born_apply ((cut_keeps h).trans (Extract.one_eq _ _)) hφ', PMF.map_apply]
  refine Fin.cases ?_ (fun i => ?_) o
  · rw [cut_zero st, mass_zero]
    simp [(Fin.succ_ne_zero _).symm]
  · rw [cut_succ u st, mass_widen (within_op u st i) le_rfl, mass_widen u le_rfl, ← born_apply (h.trans (Extract.one_eq _ _)) hφ]
    exact ((tsum_eq_single i fun j hj => if_neg fun e => hj (Fin.succ_injective _ e).symm).trans (if_pos rfl)).symm
end Step

/-! ## Whole trees -/
theorem caps_shorten {B : Tree (Extract.regs S C Y) Q A α} {o} {ok : Prog Q A S.V → Prop} {t e h}
    (hB : Tree.Caps (S := Extract.regs S C Y) o ok B t e h) : Tree.Caps (S := shortRegs C Y S s) o ok (shorten s B) t e h := by
  induction B generalizing t e h with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hB b hb)
  | ask x k ih => exact ⟨hB.1, fun r => ih r (hB.2 r)⟩
  | act n op k ih =>
    rw [shorten_act]
    exact ⟨(cut_keeps (hB.1.trans (Extract.one_eq _ _))).trans (Extract.one_eq _ _),
      Fin.cases (ih 0 (hB.2 0)) fun i => ih i (hB.2 i)⟩
  | layer l f k ih => exact ⟨hB.1, hB.2.1, hB.2.2.1, ih hB.2.2.2⟩
variable (s) in
/-- On the run from φ, each operation keeps the norm, meets a short vector and passes the test. -/
def Lives : Tree (Extract.regs S C Y) Q A α → ((Extract.regs S C Y).Basis → ℂ) → Prop
  | .ret _, _ => True
  | .draw p k, φ => ∀ b ∈ p.support, Lives (k b) φ
  | .ask _ k, φ => ∀ r, Lives (k r) φ
  | .act _ op k, φ => ∑ i, (op i)ᴴ * op i = 1 ∧ Within s φ ∧ (∀ z, φ (widen s z) ≠ 0 → Stays op z) ∧
      ∀ i, Lives (k i) (op i *ᵥ φ)
  | .layer l _ k, φ => ∀ v, Lives k (shift l v φ)
theorem Lives.zero {B : Tree (Extract.regs S C Y) Q A α} (hB : Lives s B φ) : Lives s B 0 := by
  induction B generalizing φ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hB b hb)
  | ask x k ih => exact fun r => ih r (hB r)
  | act n op k ih =>
    exact ⟨hB.1, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun i => by rw [mulVec_zero]; exact ih i (hB.2.2.2 i)⟩
  | layer l f k ih => exact fun v => ih (hB v)
theorem Lives.alike {B : Tree (Extract.regs S C Y) Q A α} (hB : Lives s B φ) :
    Alike (B.shadow φ) ((shorten s B).shadow (φ ∘ widen s)) := by
  induction B generalizing φ with
  | ret a => exact .refl _
  | draw p k ih => exact .draw p fun b hb => ih b (hB b hb)
  | ask x k ih => exact .ask x fun r => ih r (hB r)
  | act n op k ih =>
    obtain ⟨h, u, st, hk⟩ := hB
    rw [shorten_act, Tree.shadow, Tree.shadow]
    by_cases hφ : φ = 0
    · subst hφ
      rw [show (0 : (Extract.regs S C Y).Basis → ℂ) ∘ widen s = 0 from rfl, born_zero, born_zero]
      refine (Alike.sure _ _).trans (.trans ?_ (Alike.sure _ _).symm)
      simp only [mulVec_zero]
      exact ih 0 (hk 0).zero
    · rw [born_cut u st h hφ]
      refine .map _ _ fun i _ => ?_
      rw [cut_succ u st]
      exact ih i (hk i)
  | layer l f k ih => exact Alike.bind_right _ fun v => ih (hB v)
variable (s) in
/-- From databases of at most m entries, each operation keeps the norm and leads to databases of at most s entries. -/
def Slim : Tree (Extract.regs S C Y) Q A α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, m => ∀ b ∈ p.support, Slim (k b) m
  | .ask _ k, m => ∀ r, Slim (k r) m
  | .act _ op k, m => ∑ i, (op i)ᴴ * op i = 1 ∧ m ≤ s ∧
      ∃ m' ≤ s, (∀ φ i, Within m φ → Within m' (op i *ᵥ φ)) ∧ ∀ i, Slim (k i) m'
  | .layer _ _ k, m => Slim k m
theorem Slim.lives {B : Tree (Extract.regs S C Y) Q A α} (hB : Slim s B m) (u : Within m φ) : Lives s B φ := by
  induction B generalizing m φ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hB b hb) u
  | ask x k ih => exact fun r => ih r (hB r) u
  | act n op k ih =>
    obtain ⟨h, le, m', le', keeps, hk⟩ := hB
    exact ⟨h, fun z hz => (u z hz).trans le, fun z hz => stays_of (fun φ i w y hy => (keeps φ i w y hy).trans le') (u _ hz),
      fun i => ih i (hk i) (keeps φ i u)⟩
  | layer l f k ih => exact fun v => ih hB fun z hz => u (shiftPerm (S := Extract.regs S C Y) l v z) hz
theorem alike_shorten {B : Tree (Extract.regs S C Y) Q A α} (hB : Slim s B m) (u : Within m φ) :
    Alike (B.shadow φ) ((shorten s B).shadow (φ ∘ widen s)) := (hB.lives u).alike

variable {V W : Type} [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] {K : ℕ}
theorem slim_measuring {B : Type} [Fintype B] [Nonempty B]
    {op : B → Matrix (Extract.regs S C Y).Basis (Extract.regs S C Y).Basis ℂ} {k : B → Tree (Extract.regs S C Y) Q A α} {m' : ℕ}
    (h : ∑ b, (op b)ᴴ * op b = 1) (le : m ≤ m') (le' : m' ≤ s) (keeps : ∀ φ b, Within m φ → Within m' (op b *ᵥ φ))
    (hk : ∀ b, Slim s (k b) m') : Slim s (measuring op k) m :=
  ⟨(Equiv.sum_comp _ fun b => (op b)ᴴ * op b).trans h, le.trans le', m', le', fun φ _ => keeps φ _, fun _ => hk _⟩
theorem slim_named (out : α → (C → Option V) → DB C V → β) {ok : Prog Q A V → Prop} {p : Program C V W K Q A α}
    {q d n t e : ℕ} (hp : Spends ok p q d n t e) (R : C → Option V) (L : Finset C) (le : m + q + n ≤ s) :
    Slim s (named out p R L) m := by
  induction p generalizing q d n t e m R L with
  | ret a =>
    exact slim_measuring ((Extract.find_keeps id).trans (Extract.one_eq _ _)) le_rfl (by omega) (fun _ _ u => u.part _)
      fun _ => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) R L le
  | ask x k ih =>
    cases x with
    | inl x => exact fun r => ih r (hp.2 r) R L le
    | inr c =>
      have : 1 ≤ n := hp.1
      exact slim_measuring ((Extract.look_keeps L c).trans (Extract.one_eq _ _)) m.le_succ (by omega)
        (fun _ v u => u.look L c v) fun _ => ih _ (hp.2 _) _ _ (by simp; omega)
  | act m' op k ih =>
    exact ⟨(Extract.onOwn_keeps (hp.1.trans (Extract.one_eq _ _))).trans (Extract.one_eq _ _), by omega, m, by omega,
      fun φ _ u => ((Extract.sparse C Unit Q V A _ φ m L).2 u).2.2.2.1 _, fun i => ih i (hp.2 i) R L le⟩
  | layer l f k ih =>
    rw [Spends] at hp
    rw [named]
    split_ifs at hp ⊢
    · have := hp.1
      exact ⟨(Fin.sum_univ_one _).trans ((Extract.query_keeps l _ L).trans (Extract.one_eq _ _)), by omega, m + l.card,
        by omega, fun _ _ u => u.query L l _, fun _ => ih hp.2.2 R L (by omega)⟩
    · exact ih hp.2.2.2 R L le
theorem shortens_claim (C V W : Type) [Fintype C] [LinearOrder C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W]
    (K : ℕ) {Q : Type} (α β : Type) (A : Q → Type) : Shortens C V W K α β A :=
  ⟨fun _ => card_short, fun _ _ _ _ _ _ _ => caps_shorten (S := regs C V W K), fun out _ ψ _ _ _ _ _ _ _ hp _ h s =>
    (alike_shorten (slim_named out hp _ _ (by omega)) (within_empty ψ)).lawWith_eq h s⟩
end Aggregate.Quantum

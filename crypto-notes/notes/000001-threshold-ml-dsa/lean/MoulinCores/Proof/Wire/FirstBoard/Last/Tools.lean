import MoulinCores.Proof.Wire.FirstBoard.Defs
import MoulinCores.Proof.Wire.FirstBoard.Guess

/-! # Code that reads some cells only, and code that reads cells again -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Last
open Common Function Classical
open scoped ENNReal
variable {Z α β γ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

theorem ro_eq (z : Z) (T : Tab V) : ro ν z T = ((T z).elim (ν z) .pure).map fun v => (v, update T z (some v)) := by
  rcases h : T z with _ | v
  · exact ro_none ν h
  · rw [ro_some ν h, Option.elim_some, PMF.pure_map, ← h, update_eq_self]
/-- The program calls only points that meet `A`. -/
def Reads (A : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Reads A (k b)
  | .ask z k => A z ∧ ∀ v, Reads A (k v)
namespace Reads
variable {A : Z → Prop}
theorem bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : Reads A p) (hf : ∀ a, Reads A (f a)) : Reads A (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem map {p : Prog Z V α} (f : α → β) (hp : Reads A p) : Reads A (f <$> p) := hp.bind fun _ => trivial
theorem pure (a : α) : Reads A (Pure.pure a : Prog Z V α) := trivial
theorem sample (l : PMF α) : Reads A (Common.sample l : Prog Z V α) := fun _ => trivial
theorem call {z : Z} (h : A z) : Reads A (Common.call z : Prog Z V (V z)) := ⟨h, fun _ => trivial⟩
theorem ite {c : Prop} [Decidable c] {p q : Prog Z V α} (hp : Reads A p) (hq : Reads A q) : Reads A (if c then p else q) := by
  split_ifs <;> assumption
/-- Two tables that agree on `A` give one run, and the other cells stay. -/
theorem agree {p : Prog Z V α} (hp : Reads A p) {T T' : Tab V} (e : ∀ z, A z → T z = T' z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ z, A z → r.2 z = r'.2 z) ∧ ∀ z, ¬ A z → r.2 z = T z ∧ r'.2 z = T' z) 1 0
      (lawWith (ro ν) p T) (lawWith (ro ν) p T') := by
  induction p generalizing T T' with
  | ret a => exact Coupled.pure ⟨rfl, e, fun _ _ => ⟨rfl, rfl⟩⟩
  | draw l k ih => exact coupled_binds l fun b _ => ih b (hp b) e
  | ask z k ih =>
    show Coupled _ 1 0 ((ro ν z T).bind fun r => lawWith (ro ν) (k r.1) r.2) ((ro ν z T').bind fun r => lawWith (ro ν) (k r.1) r.2)
    rw [ro_eq, ro_eq, PMF.bind_map, PMF.bind_map, ← e z hp.1]
    refine coupled_binds _ fun v _ => (ih v (hp.2 v) (T := update T z (some v)) (T' := update T' z (some v)) fun y hy => ?_).mono
      (fun r r' h => ⟨h.1, h.2.1, fun y hy => ?_⟩) le_rfl le_rfl
    · by_cases c : y = z
      · subst c; simp
      · simp [update_of_ne c, e y hy]
    · have c : y ≠ z := fun c => hy (c ▸ hp.1)
      simpa only [update_of_ne c] using h.2.2 y hy
theorem keeps {p : Prog Z V α} (hp : Reads A p) {T : Tab V} : ∀ r ∈ (lawWith (ro ν) p T).support, ∀ z, ¬ A z → r.2 z = T z := by
  induction p generalizing T with
  | ret a => intro r hr z _; rw [mem_lawWith_pure.1 hr]
  | draw l k ih =>
    intro r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hp b) r hr
  | ask y k ih =>
    intro r hr z hz
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rw [ih b.1 (hp.2 _) r hr z hz, (mem_ro _ hb).1, update_of_ne fun c : z = y => hz (c ▸ hp.1)]
end Reads

/-- `U` holds all cells of `T`. -/
def Grows (T U : Tab V) : Prop := ∀ z v, T z = some v → U z = some v
theorem Grows.trans {T U W : Tab V} (a : Grows T U) (b : Grows U W) : Grows T W := fun z v h => b z v (a z v h)
theorem grows_ro {z : Z} {T : Tab V} {r} (hr : r ∈ (ro ν z T).support) : Grows T r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨e, h⟩ := mem_ro _ hr
  refine ⟨fun y v hy => ?_, by rw [e, update_self]⟩
  rw [e]
  by_cases c : y = z
  · subst c; rw [update_self, h v hy]
  · rwa [update_of_ne c]
theorem grows (p : Prog Z V α) {T : Tab V} : ∀ r ∈ (lawWith (ro ν) p T).support, Grows T r.2 := by
  induction p generalizing T with
  | ret a => intro r hr; rewrite [mem_lawWith_pure.1 hr]; exact fun _ _ h => h
  | draw l k ih =>
    intro r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b r hr
  | ask y k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (grows_ro hb).1.trans (ih b.1 r hr)
/-- The program makes no draw of its own. -/
def Plain : Prog Z V α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask _ k => ∀ v, Plain (k v)
theorem Plain.bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : Plain p) (hf : ∀ a, Plain (f a)) : Plain (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k _ => exact hp.elim
  | ask z k ih => exact fun v => ih v (hp v)
/-- On this table the program gives `a` and draws nothing, and so on each larger table. -/
def Gives (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (a : α) (T : Tab V) : Prop := ∀ U, Grows T U → lawWith (ro ν) p U = .pure (a, U)
theorem Gives.grow {p : Prog Z V α} {a T U} (h : Gives ν p a T) (g : Grows T U) : Gives ν p a U := fun W e => h W (g.trans e)
theorem Gives.seq {p : Prog Z V α} {a T} (h : Gives ν p a T) (f : α → Prog Z V β) : lawWith (ro ν) (p >>= f) T = lawWith (ro ν) (f a) T := by
  rw [lawWith_seq, h T fun _ _ e => e, PMF.pure_bind]
theorem Gives.map {p : Prog Z V α} {a T} (h : Gives ν p a T) (f : α → β) : Gives ν (f <$> p) (f a) T := fun U g => by
  rw [lawWith_map, h U g, PMF.pure_map]
theorem gives_pure (a : α) (T : Tab V) : Gives ν (pure a) a T := fun _ _ => rfl
theorem gives_call {z : Z} {v : V z} {T : Tab V} (h : T z = some v) : Gives ν (call z) v T := fun U g => by
  rw [lawWith_call, ro_some ν (g z v h)]
theorem Plain.gives {p : Prog Z V α} (hp : Plain p) {T : Tab V} : ∀ r ∈ (lawWith (ro ν) p T).support, Gives ν p r.1 r.2 := by
  induction p generalizing T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact gives_pure _ _
  | draw l k _ => exact hp.elim
  | ask z k ih =>
    intro r hr U g
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have : U z = some b.1 := g _ _ (grows _ r hr _ _ (grows_ro hb).2)
    show (ro ν z U).bind (fun r => lawWith (ro ν) (k r.1) r.2) = _
    rw [ro_some ν this, PMF.pure_bind]
    exact ih b.1 (hp _) r hr U g
/-- One piece of code in front of two. -/
theorem coupled_front {Rel : β × Tab V → γ × Tab V → Prop} (p : Prog Z V α) {f : α → Prog Z V β} {g : α → Prog Z V γ} {T : Tab V}
    (h : ∀ r ∈ (lawWith (ro ν) p T).support, Coupled Rel 1 0 (lawWith (ro ν) (f r.1) r.2) (lawWith (ro ν) (g r.1) r.2)) :
    Coupled Rel 1 0 (lawWith (ro ν) (p >>= f) T) (lawWith (ro ν) (p >>= g) T) := by
  rw [lawWith_seq, lawWith_seq]; exact coupled_binds _ h

theorem law_front (p : Prog Z V α) {f g : α → Prog Z V β} {T : Tab V}
    (h : ∀ a U, Grows T U → lawWith (ro ν) (f a) U = lawWith (ro ν) (g a) U) : lawWith (ro ν) (p >>= f) T = lawWith (ro ν) (p >>= g) T := by
  refine ext_mean fun φ => ?_
  rw [lawWith_seq, lawWith_seq, mean_bind, mean_bind]
  exact mean_congr _ fun r hr => by rw [h r.1 r.2 (grows p r hr)]
theorem law_back {p q : Prog Z V α} (f : α → Prog Z V β) {T : Tab V} (h : lawWith (ro ν) p T = lawWith (ro ν) q T) :
    lawWith (ro ν) (p >>= f) T = lawWith (ro ν) (q >>= f) T := by rw [lawWith_seq, lawWith_seq, h]

end MoulinCores.Wire.First.Mid.Last

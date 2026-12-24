import LargeTables.Proof.Wire.Ops
import MoulinTables.Proof.Wire.Locks.Both

/-! # Code that draws nothing and reads some cells only -/
noncomputable section
namespace LargeTables.Wire.Swap
open Common Common.KeyOnly Function Classical
open MoulinTables.Wire.Locks (Both)
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)}

/-- No draw, and calls at points that meet A alone. -/
def Pure (A : Z → Prop) : Prog Z V α → Prop | .ret _ => True | .draw .. => False | .ask z k => A z ∧ ∀ v, Pure A (k v)
variable {A : Z → Prop} {A' : Z' → Prop}
theorem Pure.bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : Pure A p) (hf : ∀ a, Pure A (f a)) : Pure A (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact hp
  | ask z k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem Pure.map {p : Prog Z V α} (f : α → β) (hp : Pure A p) : Pure A (f <$> p) := hp.bind fun _ => trivial
theorem Pure.call {z : Z} (h : A z) : Pure A (call (R := V) z) := ⟨h, fun _ => trivial⟩
theorem Pure.each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Pure A (f i)) : Pure A (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Pure.mapM {γ : Type} (l : List γ) {f : γ → Prog Z V α} (h : ∀ i, Pure A (f i)) : Pure A (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem Pure.via {p : Prog Z V α} (hp : Pure A p) {k : (z : Z) → Prog Z' V' (V z)} (hk : ∀ z, A z → Pure A' (k z)) : Pure A' (p.via k) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact hp
  | ask z f ih => exact (hk z hp.1).bind fun v => ih v (hp.2 v)

/-- More cells are drawn. -/
def Grows (K K' : Tab V) : Prop := ∀ c v, K c = some v → K' c = some v
theorem Grows.refl (K : Tab V) : Grows K K := fun _ _ e => e
theorem Grows.trans {K K' K'' : Tab V} (a : Grows K K') (b : Grows K' K'') : Grows K K'' := fun c v e => b c v (a c v e)
theorem Grows.ne_none {K K' : Tab V} (h : Grows K K') {c : Z} (e : K c ≠ none) : K' c ≠ none := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 e; rw [h c v hv]; nofun
theorem ro_read {z : Z} {K : Tab V} {r} (hr : r ∈ (ro ν z K).support) : r.2 z = some r.1 ∧ Grows K r.2 ∧ ∀ c, c ≠ z → r.2 c = K c := by
  obtain ⟨a, b⟩ := mem_ro _ hr
  rw [a]
  refine ⟨update_self .., fun y v e => ?_, fun c e => update_of_ne e ..⟩
  by_cases c : y = z
  · subst c; rw [update_self, b v e]
  · rwa [update_of_ne c]
theorem grows (p : Prog Z V α) (K : Tab V) : ∀ r ∈ (lawWith (ro ν) p K).support, Grows K r.2 :=
  fun r hr y v e => lawWith_inv (Inv := fun K => K y = some v) (fun _ _ e _ hr => (ro_read hr).2.1 _ _ e) p e r hr
/-- Each later run gives the same value. -/
def Replays (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (a : α) (K : Tab V) : Prop := ∀ K', Grows K K' → lawWith (ro ν) p K' = .pure (a, K')
theorem Replays.mem {p : Prog Z V α} {a : α} {K : Tab V} (h : Replays ν p a K) : (a, K) ∈ (lawWith (ro ν) p K).support := by
  rw [h K (.refl K)]; simp
/-- Such code runs alike on two tables that agree on A. -/
theorem both_pure {p : Prog Z V α} (hp : Pure A p) {K₁ K₂ : Tab V} (e : ∀ c, A c → K₁ c = K₂ c) :
    Both (fun r r' => r.1 = r'.1 ∧ (∀ c, A c → r.2 c = r'.2 c) ∧ (∀ c, ¬ A c → r.2 c = K₁ c ∧ r'.2 c = K₂ c) ∧ Grows K₂ r'.2 ∧ Replays ν p r'.1 r'.2)
      (lawWith (ro ν) p K₁) (lawWith (ro ν) p K₂) := by
  induction p generalizing K₁ K₂ with
  | ret a => exact Both.pure ⟨rfl, e, fun _ _ => ⟨rfl, rfl⟩, .refl _, fun _ _ => rfl⟩
  | draw l k ih => exact hp.elim
  | ask z k ih =>
    have one : Both (fun r r' : V z × Tab V => r.1 = r'.1 ∧ (∀ c, A c → r.2 c = r'.2 c) ∧ (∀ c, ¬ A c → r.2 c = K₁ c ∧ r'.2 c = K₂ c) ∧
        Grows K₂ r'.2 ∧ r'.2 z = some r'.1) (ro ν z K₁) (ro ν z K₂) := by
      rcases d : K₂ z with _ | v
      · rw [ro_none _ d, ro_none _ ((e z hp.1).trans d)]
        refine Both.maps _ fun v => ⟨rfl, fun c hc => ?_, fun c hc => ?_, fun c w hw => ?_, by simp⟩
        · by_cases a : c = z
          · subst a; simp
          · simp only [update_of_ne a, e c hc]
        · have a : c ≠ z := fun a => hc (a ▸ hp.1)
          simp only [update_of_ne a, and_self]
        · have a : c ≠ z := fun a => by subst a; rw [d] at hw; cases hw
          simp only [update_of_ne a, hw]
      · rw [ro_some _ d, ro_some _ ((e z hp.1).trans d)]
        exact Both.pure ⟨rfl, e, fun _ _ => ⟨rfl, rfl⟩, .refl _, d⟩
    refine one.seq ?_
    rintro ⟨v, T₁⟩ ⟨_, T₂⟩ ⟨rfl, a, b, g, h⟩
    refine (ih v (hp.2 v) a).mono fun r r' ⟨r₁, r₂, r₃, r₄, r₅⟩ => ⟨r₁, r₂, fun c hc => ⟨(r₃ c hc).1.trans (b c hc).1, (r₃ c hc).2.trans (b c hc).2⟩,
      g.trans r₄, fun K' hK => ?_⟩
    show (ro ν z K').bind _ = _
    rw [ro_some _ (hK _ _ (r₄ _ _ h)), PMF.pure_bind]; exact r₅ K' hK
/-- The values of a list of reads stand in the table. -/
theorem mapM_read {γ W : Type} (rd : γ → Prog Z V W) (val : Tab V → γ → Option W)
    (one : ∀ n K, ∀ r ∈ (lawWith (ro ν) (rd n) K).support, val r.2 n = some r.1) (keep : ∀ n K K' w, Grows K K' → val K n = some w → val K' n = some w)
    (l : List γ) (K : Tab V) : ∀ r ∈ (lawWith (ro ν) (l.mapM rd) K).support, List.Forall₂ (fun n x => val r.2 n = some x) l r.1 := by
  induction l generalizing K with
  | nil => intro r hr; rw [mem_lawWith_pure.1 hr]; exact .nil
  | cons a l ih =>
    intro r hr
    rw [List.mapM_cons] at hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    exact .cons (keep _ _ _ _ (grows _ _ y hy) (one a K x hx)) (ih _ y hy)

end LargeTables.Wire.Swap

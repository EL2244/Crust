import Sylvanite.Proof.Math.Final.Same
import Sylvanite.Proof.Math.Oracle.Sim
import Sylvanite.Proof.Math.Oracle.Split
/-! One program under two functions, each run with a record of some of its queries. -/
open ENNReal
namespace Sylvanite
open _root_.Sylvanite.Comp Suite Seeding

/-- Two oracles that answer from fixed functions and keep related records. -/
structure Pair (Q : Type) (R : Q → Type) (σ τ : Type) where
  h : ∀ q, σ → PMF (R q × σ)
  h' : ∀ q, τ → PMF (R q × τ)
  Φ : σ → τ → Prop
  H : ∀ q, R q
  H' : ∀ q, R q
  fst : ∀ q s, (h q s).map Prod.fst = PMF.pure (H q)
  fst' : ∀ q t, (h' q t).map Prod.fst = PMF.pure (H' q)

namespace Pair
variable {Q : Type} {R : Q → Type} {σ τ α β : Type} (X : Pair Q R σ τ)

theorem run_fst {h : ∀ q, σ → PMF (R q × σ)} {H} (e : ∀ q s, (h q s).map Prod.fst = PMF.pure (H q))
    (c : Comp Q R α) (s) : (c.run h s).map Prod.fst = c.eval H := by
  induction c generalizing s with
  | pure a => simp [PMF.pure_map]
  | query q k ih =>
    rw [run_query, PMF.map_bind, eval_query]
    simp only [ih]
    rw [show (fun o : R q × σ => (k o.1).eval H) = (fun r => (k r).eval H) ∘ Prod.fst from rfl,
      ← PMF.bind_map, e, PMF.pure_bind]
  | sample p k ih => simp only [run_sample, PMF.map_bind, ih, eval_sample]

/-- Equal results and related records. -/
def Ok (c : Comp Q R α) : Prop := ∀ s t, X.Φ s t →
  Lift (fun x y => x.1 = y.1 ∧ X.Φ x.2 y.2) 0 (c.run X.h s) (c.run X.h' t)

/-- The query leaves no trace that matters. -/
def Quiet (q : Q) : Prop := ∀ s t, X.Φ s t →
  ∀ o ∈ (X.h q s).support, ∀ o' ∈ (X.h' q t).support, X.Φ o.2 o'.2

def comap {Q' : Type} (f : Q' → Q) : Pair Q' (fun q => R (f q)) σ τ where
  h q := X.h (f q)
  h' q := X.h' (f q)
  Φ := X.Φ
  H q := X.H (f q)
  H' q := X.H' (f q)
  fst q := X.fst (f q)
  fst' q := X.fst' (f q)

variable {X}
namespace Ok
theorem pure (a : α) : X.Ok (Pure.pure a) := fun _ _ e => Lift.pure ⟨rfl, e⟩
theorem coin (p : PMF α) : X.Ok (Comp.coin p) := fun _ _ e => by
  simp only [run_coin]; exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, e⟩

theorem bind' {c : Comp Q R α} {f : α → Comp Q R β} (h : X.Ok c)
    (hf : ∀ a ∈ (c.eval X.H').support, X.Ok (f a)) : X.Ok (c >>= f) := fun s t e => by
  rw [run_bind, run_bind, ← add_zero 0]
  refine (h s t e).bind ?_
  rintro ⟨a, s'⟩ - ⟨_, t'⟩ hb ⟨rfl, e'⟩
  exact hf a (run_fst X.fst' c t ▸ (PMF.mem_support_map_iff ..).2 ⟨_, hb, rfl⟩) _ _ e'

theorem bind {c : Comp Q R α} {f : α → Comp Q R β} (h : X.Ok c) (hf : ∀ a, X.Ok (f a)) :
    X.Ok (c >>= f) := h.bind' fun a _ => hf a

theorem map {c : Comp Q R α} (h : X.Ok c) (f : α → β) : X.Ok (f <$> c) := h.bind fun _ => pure _

theorem same {c : Comp Q R α} (h : X.Ok c) {s t} (e : X.Φ s t) : SameLaw X.H X.H' c := by
  have := close_zero ((h s t e).close (u := Prod.fst) (v := Prod.fst) fun _ _ e => e.1)
  rwa [run_fst X.fst, run_fst X.fst'] at this

theorem ask {q : Q} (h : X.Quiet q) (e : X.H q = X.H' q) : X.Ok (Comp.ask q) := fun s t r => by
  simp only [run_ask]
  refine Lift.of_forall fun a ha b hb => ⟨?_, h s t r a ha b hb⟩
  have h1 := (PMF.mem_support_map_iff Prod.fst _ _).2 ⟨a, ha, rfl⟩
  have h2 := (PMF.mem_support_map_iff Prod.fst _ _).2 ⟨b, hb, rfl⟩
  rw [X.fst] at h1; rw [X.fst'] at h2
  simp at h1 h2; rw [h1, h2, e]

theorem comap {Q' : Type} {f : Q' → Q} {c : Comp Q' (fun q => R (f q)) α} (h : (X.comap f).Ok c) :
    X.Ok (c.subst fun q => Comp.ask (f q)) := fun s t e => by
  rw [run_subst_ask, run_subst_ask]; exact h s t e

theorem forFin {n : ℕ} {c : Fin n → Comp Q R α} (h : ∀ i, X.Ok (c i)) : X.Ok (Suite.forFin c) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure _

theorem mapM {l : List α} {f : α → Comp Q R β} (h : ∀ a ∈ l, X.Ok (f a)) : X.Ok (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun _ => (ih fun b e => h b (by simp [e])).bind fun _ => pure _

theorem foldlM {l : List α} {f : β → α → Comp Q R β} (h : ∀ b, ∀ a ∈ l, X.Ok (f b a)) (b) :
    X.Ok (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact pure _
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact (h b a (by simp)).bind fun _ => ih (fun b a e => h b a (by simp [e])) _
end Ok

/-- All queries of the program are in `p`. -/
inductive Within (p : Q → Prop) : Comp Q R α → Prop
  | pure a : Within p (.pure a)
  | query {q k} : p q → (∀ r, Within p (k r)) → Within p (.query q k)
  | sample {γ : Type} {μ : PMF γ} {k} : (∀ r, Within p (k r)) → Within p (.sample μ k)

namespace Within
variable {p : Q → Prop}
theorem bind {c : Comp Q R α} {f : α → Comp Q R β} (h : Within p c) (hf : ∀ a, Within p (f a)) :
    Within p (c >>= f) := by
  induction h with
  | pure a => exact hf a
  | query e _ ih => exact .query e ih
  | sample _ ih => exact .sample ih
theorem map {c : Comp Q R α} (h : Within p c) (f : α → β) : Within p (f <$> c) :=
  h.bind fun _ => .pure _
theorem ask {q} (e : p q) : Within p (Comp.ask (R := R) q) := .query e fun _ => .pure _
theorem all (e : ∀ q, p q) (c : Comp Q R α) : Within p c := by
  induction c with
  | pure a => exact .pure a
  | query q k ih => exact .query (e q) ih
  | sample _ k ih => exact .sample ih
theorem subst {Q' : Type} {R' : Q' → Type} {p' : Q' → Prop} {g : ∀ q, Comp Q' R' (R q)}
    {c : Comp Q R α} (h : Within p c) (hg : ∀ q, p q → Within p' (g q)) : Within p' (c.subst g) := by
  induction h with
  | pure a => exact .pure a
  | query e _ ih => exact (hg _ e).bind ih
  | sample _ ih => exact .sample ih
end Within

/-- The query leaves the left record as it is, and each right step keeps the relation `X.Φ` with the unchanged left
record. -/
structure Still (X : Pair Q R σ τ) (q : Q) : Prop where
  left : ∀ s, ∀ o ∈ (X.h q s).support, o.2 = s
  right : ∀ s t, X.Φ s t → ∀ o ∈ (X.h' q t).support, X.Φ s o.2

theorem Still.quiet {q} (h : X.Still q) : X.Quiet q := fun s t e o ho o' ho' =>
  h.left s o ho ▸ h.right s t e o' ho'

theorem Ok.still {c : Comp Q R α} (h : Within X.Still c) (e : SameLaw X.H X.H' c) : X.Ok c := by
  intro s t r
  have l : ∀ {c : Comp Q R α}, Within X.Still c → ∀ o ∈ (c.run X.h s).support, o.2 = s := by
    intro c h
    induction h with
    | pure a => simp
    | query e _ ih =>
      simp only [run_query, PMF.mem_support_bind_iff]
      rintro o ⟨a, ha, ho⟩
      rw [e.left s a ha] at ho; exact ih _ _ ho
    | sample _ ih =>
      simp only [run_sample, PMF.mem_support_bind_iff]
      rintro o ⟨a, -, ho⟩; exact ih _ _ ho
  have l' : ∀ {c : Comp Q R α}, Within X.Still c → ∀ t, X.Φ s t →
      ∀ o ∈ (c.run X.h' t).support, X.Φ s o.2 := by
    intro c h
    induction h with
    | pure a => simp
    | query e _ ih =>
      simp only [run_query, PMF.mem_support_bind_iff]
      rintro t r o ⟨a, ha, ho⟩
      exact ih _ _ (e.right s t r a ha) _ ho
    | sample _ ih =>
      simp only [run_sample, PMF.mem_support_bind_iff]
      rintro t r o ⟨a, -, ho⟩; exact ih _ _ r _ ho
  have a := Lift.of_map_eq (ε := 0) ((run_fst X.fst c s).trans e)
  have b := Lift.of_eq_map (ε := 0) (run_fst X.fst' c t).symm
  refine ((a.trans b).mono (fun _ _ e => e) (add_zero _).le).mono_support ?_
  rintro x hx y hy ⟨_, rfl, e⟩
  exact ⟨e, l h x hx ▸ l' h t r y hy⟩

end Pair
end Sylvanite

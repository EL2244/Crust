import QuantumRewinding.ForwardingProver
import QuantumRewinding.SeenContents
/-! Hashes without collisions for the forwarding chain: a name lists the records below it. -/
open Finset
noncomputable section
namespace QuantumRewinding.Fwd
open Classical Sig
set_option synthInstance.maxSize 2048
variable {s : Shape}

/-- A record without its name; a name is the statement and the list of these. -/
abbrev Shape.Bare (s : Shape) := Option Bool × Fin 3 × (Fin 3 → Option (s.Dg × s.K × Fin (s.d + 1))) × s.Nv × (Unit → s.Nv)
abbrev Shape.Code (s : Shape) := s.Stmt × (Fin (s.d + 1) → Option s.Bare)
def bare (ρ : Rec s s.Code) : s.Bare :=
  (ρ.1.1.1, ρ.1.2.1, fun i => (ρ.1.2.2 i).map (Prod.map (Sum.elim id fun _ => default) id), ρ.2)
def nameOf (ρ : Rec s s.Code) : s.Code := (ρ.1.1.2 ()).elim (fun _ => (default, fun _ => none)) id
def code : (s.sig s.Code Unit).Cont → s.Code
  | .inl x => (x, fun _ => none)
  | .inr R => let ρ := (R 0).getD default; ((nameOf ρ).1, Fin.cons (some (bare ρ)) (Fin.init (nameOf ρ).2))
theorem code_inr (ρ : Rec s s.Code) :
    code (.inr fun _ => some ρ) = ((nameOf ρ).1, Fin.cons (some (bare ρ)) (Fin.init (nameOf ρ).2)) := rfl
namespace Rules
section
variable {Nm : Type} [Fintype Nm] {F : Rules s Nm}
theorem form.entry {ρ : Rec s Nm} (f : F.form ρ) (i : Fin 3) :
    ρ.1.2.2 i = ((ρ.1.2.2 i).map (Prod.map (Sum.elim id fun _ => default) id)).map (Prod.map .inl id) := by
  rcases e : ρ.1.2.2 i with _ | ⟨g, c⟩
  · rfl
  have t : (if (i : ℕ) ≤ rounds ρ.1.1.1 - 1 then ρ.1.2.2 i else none) = ρ.1.2.2 i := (congrFun (congrArg (·.2.2) f.1.1) i).symm
  have l : (i : ℕ) ≤ rounds ρ.1.1.1 - 1 := by_contra fun c => by rw [if_neg c, e] at t; cases t
  suffices ∃ g', g = .inl g' by obtain ⟨g', rfl⟩ := this; rfl
  have u : (last (Sig.trunc ρ.1 i)).1 = g := by
    have : cl 2 i = i := Fin.ext (min_eq_left (Nat.le_of_lt_succ i.2))
    simp only [last, Sig.trunc, this, le_refl, if_true, e]; rfl
  by_cases τ : ρ.1.1.1 = none
  · obtain rfl : i = 0 := by simpa [rounds, τ] using l
    exact ⟨_, u.symm.trans f.2.1⟩
  · rw [rounds, if_neg τ] at l
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact ⟨_, u.symm.trans f.2.1⟩
    · exact ⟨_, u.symm.trans (f.2.2.2 τ)⟩
theorem next_form {τ ρ c T} (e : F.next τ ρ c = some T) : F.form ρ := by
  unfold next at e; split_ifs at e with _ a b
  exacts [a.1, b.1]
variable {A : Type} [Fintype A] {out : A → Path s Nm} {b : A × ((s.sig Nm A).Pt → (s.sig Nm A).Val)}
  (v : (F.core out).verify b)
include v
theorem ct_succ {j : ℕ} (hj : j < (out b.1).dep) : (out b.1).ct (j + 1) = .inr fun _ => some ((out b.1).rc j) := by
  obtain ⟨R, n, e, -, k⟩ := (v.1.2 j hj).2
  exact e.trans (congrArg Sum.inr (funext fun i => Subsingleton.elim n i ▸ k))
theorem ct_zero : ∃ x, (out b.1).ct 0 = .inl x := by
  have := (v.2.2.1 0 (Nat.zero_le _)).2.1
  rcases e : (out b.1).ct 0 with x | R
  · exact ⟨x, rfl⟩
  · exact absurd (this.2 (by show ((out b.1).ct 0).isRight = true; rw [e]; rfl)) v.1.1
/-- The top's Check makes every record below it well formed. -/
theorem form_below : ∀ k j : ℕ, j + k + 1 = (out b.1).dep → F.form ((out b.1).rc j) := by
  have st : ∀ j < ((out b.1).dep : ℕ), (∃ T, (((out b.1).rc (j + 1)).2.2 ()).2 = some T) → F.form ((out b.1).rc j) :=
    fun j hj ⟨T, e⟩ => by
      have := congrArg Prod.snd (v.2.2.1 (j + 1) hj).2.2.2.2
      simp only [ct_succ v hj] at this
      exact next_form (this.symm.trans e)
  intro k
  induction k with
  | zero => exact fun j e => st j (by omega) ⟨_, by rw [show j + 1 = (out b.1).dep from e]; exact v.2.2.2.1.2.2.2.2.1⟩
  | succ k ih => exact fun j e => st j (by omega) ⟨_, (ih (j + 1) (by omega)).2.2.1⟩
end
variable {F : Rules s s.Code} (hn : F.hnm = code) {A : Type} [Fintype A] {out : A → Path s s.Code}
include hn
theorem name_rc {b} (v : (F.core out).verify b) {j : ℕ} (hj : j ≤ (out b.1).dep) :
    ((out b.1).rc j).1.1.2 = fun _ => .inr (code ((out b.1).ct j)) := funext fun _ => hn ▸ v.2.1 j hj
theorem code_none {b} (v : (F.core out).verify b) : ∀ j ≤ ((out b.1).dep : ℕ), ∀ i : Fin (s.d + 1), j ≤ i →
    (code ((out b.1).ct j)).2 i = none
  | 0, _, i, _ => by obtain ⟨x, e⟩ := ct_zero v; rw [e]; rfl
  | j + 1, hj, i, hi => by
    rw [ct_succ v hj]
    obtain ⟨i, rfl⟩ := i.exists_succ_eq.2 (by rintro rfl; simp at hi)
    simp only [code, Fin.cons_succ, Fin.init, Option.getD_some, nameOf, name_rc hn v (Nat.le_of_succ_le hj)]
    exact code_none v j (Nat.le_of_succ_le hj) _ (by simpa using hi)
theorem code_inj (ev : A → Prop) : Set.InjOn (F.model out ev).hnm (F.model out ev).seen := by
  rintro _ ⟨b, ⟨v, -⟩, j, hj, rfl⟩ _ ⟨b', ⟨v', -⟩, j', hj', rfl⟩ e
  have e : code ((out b.1).ct j) = code ((out b'.1).ct j') := hn ▸ Sum.inr.inj e
  show (out b.1).ct j = (out b'.1).ct j'
  rcases j with _ | j <;> rcases j' with _ | j'
  · obtain ⟨x, a⟩ := ct_zero v; obtain ⟨x', a'⟩ := ct_zero v'
    rw [a, a'] at e ⊢; exact congrArg Sum.inl (congrArg Prod.fst e)
  · obtain ⟨x, a⟩ := ct_zero v
    rw [a, ct_succ v' hj'] at e; cases congrFun (congrArg Prod.snd e) 0
  · obtain ⟨x, a⟩ := ct_zero v'
    rw [a, ct_succ v hj] at e; cases congrFun (congrArg Prod.snd e) 0
  rw [ct_succ v hj, ct_succ v' hj'] at e ⊢
  have d := (out b.1).dep.2
  have d' := (out b'.1).dep.2
  have hj : j + 1 ≤ (out b.1).dep := hj
  have hj' : j' + 1 ≤ (out b'.1).dep := hj'
  replace e := (code_inr _).symm.trans (e.trans (code_inr _))
  simp only [nameOf, name_rc hn v (Nat.le_of_succ_le hj), name_rc hn v' (Nat.le_of_succ_le hj'),
    Sum.elim_inr, id, Prod.mk.injEq, Fin.cons_inj, Option.some.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have n : code ((out b.1).ct j) = code ((out b'.1).ct j') := Prod.ext e1 (by
    rw [← Fin.snoc_init_self (code ((out b.1).ct j)).2, ← Fin.snoc_init_self (code ((out b'.1).ct j')).2, e3,
      code_none hn v j (by omega) _ (by simp; omega), code_none hn v' j' (by omega) _ (by simp; omega)])
  have f := form_below v ((out b.1).dep - j - 1) j (by omega)
  have f' := form_below v' ((out b'.1).dep - j' - 1) j' (by omega)
  simp only [bare, Prod.mk.injEq] at e2
  refine congrArg (fun ρ => Sum.inr fun _ => some ρ) (Prod.ext (Prod.ext (Prod.ext e2.1 ?_) (Prod.ext e2.2.1 (funext fun i => ?_))) e2.2.2.2)
  · rw [name_rc hn v (Nat.le_of_succ_le hj), name_rc hn v' (Nat.le_of_succ_le hj'), n]
  · rw [f.entry i, f'.entry i, congrFun e2.2.2.1 i]
end Rules

namespace Rules
variable {Nm A : Type} [Fintype Nm] [Fintype A] (F : Rules s Nm) (out : A → Path s Nm) (ev : A → Prop)
theorem rb_eq : (F.model out ev).rb = 2 * (s.d + 1) := by simp [Data.rb, model]
theorem dens_one (z : (F.model out ev).Pt) : dens (F.model out ev).ok z = 1 :=
  (RoundNodeSpec.dens_ok (D := F.spec out ev) z le_rfl).trans (by simp)
theorem eps_le (z : (F.model out ev).Pt) : Fintype.card (F.model out ev).Slot * dens (F.model out ev).ok z
    * (F.model out ev).eps z ≤ max ((1 / 2 : ℝ) ^ s.t) (1 / Fintype.card s.K : ℝ) := by
  rw [dens_one, Fintype.card_congr (show (F.model out ev).Slot ≃ Unit from Equiv.refl _), Fintype.card_unit, Nat.cast_one,
    one_mul, one_mul]
  show (if z.1.1 = none then (1 / 2) ^ s.t else 1 / Fintype.card s.K : ℝ) ≤ _
  by_cases c : z.1.1 = none
  · rw [if_pos c]; exact le_max_left _ _
  · rw [if_neg c]; exact le_max_right _ _
/-- A node's Ext gives the word in its first message. -/
def nodeExt : WideBottomModel.NExt (WideBottomModel.wide (F.model out ev)) :=
  ⟨fun _ _ _ _ m _ => F.word (m 0), fun _ _ _ m Ω => Ω = F.word m⟩
end Rules

section flat
variable (K X : Type) [Field K] [Fintype K] [CharP K 2] [Fintype X] [Inhabited X] (k t d : ℕ)
/-- Strings of k + 1 field elements under a tree of depth 2; a digest is the string itself. -/
abbrev flatShape : Shape :=
  { K := K, Pos := Fin (k + 1), Stmt := X, Str := (Fin (k + 1) → K) ⊕ K, Dg := (Fin (k + 1) → K) ⊕ K, k := k + 1, t := t,
    h := 2, d := d, iStr := ⟨.inr 0⟩, iDg := ⟨.inr 0⟩ }
variable {K X k} (ok : X → Fin (k + 1) → K → Prop) (chk : Prop)
/-- Column p is right for x if it is a field element v with ok x p v. -/
abbrev flat : Rules (flatShape K X k t d) (flatShape K X k t d).Code where
  ok x p c := ∃ v, c = .inr v ∧ ok x p v
  root m := m
  child p _ m := .inr (m.elim (· p) id)
  hdg m := m
  htr m := m
  hnm := code
  put := .inl
  word := Sum.elim id fun _ => 0
  word_put _ := rfl
  dec Ω := (fun _ => .inl Ω, Fin.last 2, fun p l => if l = Fin.last 2 then .inr (Ω p) else .inl Ω)
  chk := chk
def flatInput (x : X) (w : Fin (k + 1) → K) : Input (flatShape K X k t d) := ⟨x, .inl w, fun _ => w⟩
theorem flat_opens {x : X} {w : Fin (k + 1) → K} (h : ∀ p, ok x p (w p)) : (flat t d ok chk).Opens (flatInput t d x w) :=
  fun ps => ⟨rfl, rfl, fun j => ⟨fun l (hl : l < 2) => by interval_cases l <;> rfl, _, rfl, h _⟩⟩
theorem flat_cheats (x : X) (w : Fin (k + 1) → K) (G : Finset (Fin (k + 1))) (few : 2 * G.card < k + 1)
    (only : ∀ p v, ok x p v → p ∈ G) (good : ∀ p ∈ G, ok x p (w p)) : (∀ w', ¬ (flat t d ok True).Rel x w') ∧
    ((G.card : ℝ) / (k + 1)) ^ t ≤ ((flat t d ok True).honest (flatInput t d x w) fun _ => True).accept
      ((flat t d ok True).prover _ _) := by
  refine ⟨fun w' r => ?_, le_trans (le_of_eq ?_) (Rules.accepted_on (fun _ => trivial) (Fintype.piFinset fun _ => G)
    fun ps hp => ⟨rfl, rfl, fun j => ⟨fun l (hl : l < 2) => by interval_cases l <;> rfl, _, rfl,
      good _ (Fintype.mem_piFinset.1 hp j)⟩⟩)⟩
  · have := r.trans (Nat.mul_le_mul_left 2 (card_le_card (t := G) fun p hp => by
      simp only [mem_filter] at hp; obtain ⟨v, _, k⟩ := hp.2; exact only p v k))
    rw [Fintype.card_fin] at this; omega
  · simp [div_pow]
end flat
end QuantumRewinding.Fwd

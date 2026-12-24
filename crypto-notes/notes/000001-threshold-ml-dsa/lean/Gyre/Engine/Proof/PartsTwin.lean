import Gyre.Engine.Proof.CarryDefs
import Common.Tools.Prog
/-! # Parts under shifted pads, as twin programs -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Z α α' β β' : Type} {V : Z → Type}

theorem Twin.bind {P : α → α' → Prop} {Q : β → β' → Prop} {c : Prog Z V α} {c' : Prog Z V α'} (h : Twin P c c')
    {f : α → Prog Z V β} {f' : α' → Prog Z V β'} (hf : ∀ a a', P a a' → Twin Q (f a) (f' a')) : Twin Q (c >>= f) (c' >>= f') := by
  induction h with
  | ret h => exact hf _ _ h
  | ask _ ih => exact .ask ih
theorem Twin.map {P : α → α' → Prop} {Q : β → β' → Prop} {c : Prog Z V α} {c' : Prog Z V α'} (h : Twin P c c')
    {f : α → β} {f' : α' → β'} (hf : ∀ a a', P a a' → Q (f a) (f' a')) : Twin Q (f <$> c) (f' <$> c') :=
  h.bind fun a a' ha => .ret (hf a a' ha)

/-- The oracles with each answer moved by a bijection. -/
def moveBy (θ : (z : Ask p) → z.Reply ≃ z.Reply) : (x : Empty ⊕ Ask p) →
    Act p Empty (fun _ => Unit) (Two (fun _ : Empty => Unit) Ask.Reply x)
  | .inl e => e.elim
  | .inr z => θ z <$> call (R := Two (fun _ : Empty => Unit) Ask.Reply) (.inr z)
variable (θ : (z : Ask p) → z.Reply ≃ z.Reply) (sh : PadIn p → Fq) (hθ : ∀ x (y : Fq), θ (.inr x) y = y + sh x)
include hθ
theorem twin_pad (x : PadIn p) :
    Twin (fun y y' => y = y' + sh x) ((padOf x : Act p Empty (fun _ => Unit) Fq).via (moveBy θ)) (padOf x) :=
  .ask (x := Sum.inr (Sum.inr x)) fun r => .ret (hθ x r)
/-- The sign with which `j` adds its pad with `i`. -/
def signed (j i : Party p) (y : Fq) : Fq := if j < i then y else -y
theorem twin_fold (ix : Party p → PadIn p) (j : Party p) (l : List (Party p)) (a a' : Fq) :
    Twin (fun y y' => y - y' = a - a' + (l.map fun i => signed j i (sh (ix i))).sum)
      ((l.foldlM (fun a i => (fun y => if j < i then a + y else a - y) <$> (padOf (ix i) : Act p Empty (fun _ => Unit) Fq)) a).via
        (moveBy θ))
      (l.foldlM (fun a i => (fun y => if j < i then a + y else a - y) <$> padOf (ix i)) a') := by
  induction l generalizing a a' with
  | nil => exact .ret (by simp)
  | cons i l ih =>
    simp only [List.foldlM_cons, via_bind, via_map]
    refine Twin.bind (P := fun y y' => y - y' = a - a' + signed j i (sh (ix i))) ((twin_pad θ sh hθ _).map fun y y' h => ?_)
      fun y y' h => ?_
    · subst h; unfold signed; split_ifs <;> ring
    · have := ih y y'
      rw [h] at this
      simpa only [List.map_cons, List.sum_cons, add_assoc] using this
theorem twin_part (sid : Sid p) (W : View p) (G : Finset (Party p)) (j : Party p) (v : ℕ) (x x' : Fq)
    (h : weight G j * (x' - x) = ∑ i ∈ G.erase j, signed j i (sh (sid, W, G, v, min i j, max i j))) :
    Twin Eq ((part sid W G j v x : Act p Empty (fun _ => Unit) Fq).via (moveBy θ)) (part sid W G j v x') := by
  have := twin_fold θ sh hθ (fun i => (sid, W, G, v, min i j, max i j)) j (G.erase j).toList (weight G j * x) (weight G j * x')
  rw [Finset.sum_map_toList, ← h] at this
  have e : ∀ c c' : Act p Empty (fun _ => Unit) Fq, Twin (fun y y' => y - y' = weight G j * x - weight G j * x' + weight G j * (x' - x)) c c' →
      Twin Eq c c' := fun c c' t => by
    induction t with
    | ret h => exact .ret (by linear_combination h)
    | ask _ ih => exact .ask ih
  exact e _ _ this
omit hθ in
theorem twin_mapM {ι : Type} (f f' : ι → Act p Empty (fun _ => Unit) Fq) (l : List ι)
    (h : ∀ i ∈ l, Twin Eq ((f i).via (moveBy θ)) (f' i)) : Twin Eq ((l.mapM f).via (moveBy θ)) (l.mapM f') := by
  induction l with
  | nil => exact .ret rfl
  | cons i l ih =>
    simp only [List.mapM_cons, via_bind]
    refine (h i (by simp)).bind fun a a' ha => (ih fun i hi => h i (by simp [hi])).bind fun b b' hb => .ret ?_
    rw [ha, hb]

omit hθ in
/-- Each member's change rides on its pad with the centre. The centre carries the opposite of their sum. -/
theorem centre_sum (G L : Finset (Party p)) (gap : Party p → Fq) (u : Prop) [Decidable u] (hu : u) {j : Party p} (hj : j ∈ G)
    (hjC : j ∉ p.C) (hL : ∀ a ∈ L, a ∉ p.C) (hne : (G ∩ L).Nonempty) (hC : ∀ a ∈ p.C, gap a = 0)
    (hsum : j ∈ L → ∑ a ∈ G, gap a = 0) :
    gap j = ∑ i ∈ G.erase j, signed j i (if min i j < max i j ∧ min i j ∈ G ∧ max i j ∈ G ∧ min i j ∉ p.C ∧ max i j ∉ p.C ∧ u then
      if (G ∩ L).min = (max i j : Party p) then gap (min i j) else if (G ∩ L).min = (min i j : Party p) then -gap (max i j) else 0
      else 0) := by
  obtain ⟨c, hc⟩ := min_of_nonempty hne
  obtain ⟨hcG, hcL⟩ := mem_inter.1 (mem_of_min hc)
  have key : ∀ i ∈ G.erase j, signed j i (if min i j < max i j ∧ min i j ∈ G ∧ max i j ∈ G ∧ min i j ∉ p.C ∧ max i j ∉ p.C ∧ u then
      if (G ∩ L).min = (max i j : Party p) then gap (min i j) else if (G ∩ L).min = (min i j : Party p) then -gap (max i j) else 0
      else 0) = if c = j then -gap i else if c = i then gap j else 0 := by
    intro i hi
    obtain ⟨hij, hiG⟩ := mem_erase.1 hi
    have hci : c = i → i ∉ p.C := fun h => h ▸ hL c hcL
    simp only [hc, WithTop.coe_inj, signed]
    by_cases hiC : i ∈ p.C
    · rcases lt_or_gt_of_ne hij with h | h
      · simp [min_eq_left h.le, max_eq_right h.le, hiC, hC i hiC, show c ≠ i from fun e => hci e hiC]
      · simp [min_eq_right h.le, max_eq_left h.le, hiC, hC i hiC, show c ≠ i from fun e => hci e hiC]
    · rcases lt_or_gt_of_ne hij with h | h
      · simp only [min_eq_left h.le, max_eq_right h.le, h, hiG, hj, hiC, hjC, hu, not_false_eq_true, and_self, if_true,
          if_neg h.not_gt]
        split_ifs <;> simp
      · simp only [min_eq_right h.le, max_eq_left h.le, h, hiG, hj, hiC, hjC, hu, not_false_eq_true, and_self, if_true]
        split_ifs with h1 h2 <;> first | rfl | exact (hij (h1.symm.trans h2)).elim
  rw [sum_congr rfl key]
  by_cases hcj : c = j
  · have := hsum (hcj ▸ hcL)
    rw [← add_sum_erase _ _ hj] at this
    simp only [if_pos hcj, sum_neg_distrib]
    linear_combination this
  · simp only [if_neg hcj, sum_ite_eq, mem_erase]
    rw [if_pos ⟨hcj, hcG⟩]

section Step
variable {Q σ : Type} {R : Q → Type} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (hook : Hook p Q R σ) (ω : Coins p)
omit hθ
/-- The parts that member `j` sends for its local values `v`. -/
def partsOf (sid : Sid p) (W : View p) (j : Party p) (g : ℕ → Option (Finset (Party p))) (v : List Fq) : Act p Q R (List Fq) :=
  (List.range v.length).mapM fun i =>
    match g i with | some G => if j ∈ G then part sid W G j i (v.getD i 0) else pure 0 | none => pure 0
theorem step_parts (n m : ℕ) (x : Proc p) (sid : Sid p) (g) (s : State p) (z : σ) {v k D h W} (hx : x.halted = false)
    (hc : (node Γ H E ω s sid x.party x.view).1 = .sum v k) (hV : x.view = .dealt D h :: W) :
    step Γ H E hook ω n x sid (.parts m g) s z = if ∀ i < v.length, ∀ G ∈ g i, G ⊆ D ∧ #G = 2 * p.f + 1 then
      (·, s, z) <$> partsOf sid x.view x.party g v else pure ([], s, z) := by
  unfold step
  rcases hn : node Γ H E ω s sid x.party x.view with ⟨c, locked⟩
  rw [hn] at hc
  obtain rfl : c = .sum v k := hc
  simp only [hn]
  simp only [hx, hV, partsOf]
  rfl
theorem step_parts_idle (n m : ℕ) (x : Proc p) (sid : Sid p) (g) (s : State p) (z : σ)
    (h : x.halted = true ∨ (node Γ H E ω s sid x.party x.view).1.front.1 ≠ 0) :
    step Γ H E hook ω n x sid (.parts m g) s z = pure ([], s, z) := by
  unfold step
  rcases hn : node Γ H E ω s sid x.party x.view with ⟨c, locked⟩
  rw [hn] at h
  simp only [hn]
  rcases h with h | h
  · simp only [h, if_true]
  · cases c <;> first | exact (h rfl).elim | simp only [ite_self]
theorem answer_parts (n : ℕ) (g) (s : State p) (z : σ) : answer Γ H E hook ω (.parts n g) (s, z) =
    match s.procs[n]? with
    | none => pure ([], s, z)
    | some x => x.members.elim (pure ([], s, z)) fun M => step Γ H E hook ω n x (x.task, M) (.parts n g) s z := by
  simp only [answer, Move.proc]
  cases s.procs[n]? <;> rfl
end Step
end Gyre.Engine

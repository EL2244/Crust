import Common.Tools.Prog
import Moulin.Proof.Chain.Plan
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
noncomputable section
namespace Moulin.Proof.Trees
open Classical Function Shared.Games Moulin.Proof.Box Moulin.Proof.Chain
variable {n : ℕ} (ξ : Fin n → Block)

def atPlace (k : ℕ) : Block := if h : k < n then ξ ⟨k, h⟩ else default
theorem atPlace_val (B : Fin n) : atPlace ξ B = ξ B := dif_pos B.2
def fillTry (i : Fin 4) (τ : Attempt) : Attempt := { τ with x := slice (atPlace ξ τ.gn).nonce i, gn := 0 }
def fill (t : Attempts) : Attempts := { t with blocks := t.blocks.map fun b => (b.1, fun i => fillTry ξ i (b.2 i)) }
theorem lookup_fill (t : Attempts) (no : ℕ) :
    (fill ξ t).blocks.lookup no = (t.blocks.lookup no).map fun f i => fillTry ξ i (f i) := by
  obtain ⟨l, m⟩ := t
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [fill, List.map_cons, List.lookup] at ih ⊢
    cases no == b.1
    exacts [ih, rfl]
theorem get_fill (t : Attempts) (no : ℕ) (i : Fin 4) : (fill ξ t).get no i = (t.get no i).map (fillTry ξ i) := by
  simp only [Attempts.get, lookup_fill, Option.map_map]; rfl
theorem put_fill (t : Attempts) (no : ℕ) (i : Fin 4) (τ : Attempt) :
    (fill ξ t).put no i (fillTry ξ i τ) = fill ξ (t.put no i τ) := by
  simp only [fill, Attempts.put, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  by_cases h : b.1 = no
  · simp only [comp, if_pos h]
    refine congrArg _ (funext fun j => ?_)
    by_cases e : j = i
    · subst e; simp only [update_self]
    · simp only [update_of_ne e]
  · simp only [comp, if_neg h]
theorem length_fill (t : Attempts) : (fill ξ t).blocks.length = t.blocks.length := List.length_map _
theorem mem_of_get {t : Attempts} {no i τ} (h : t.get no i = some τ) : ∃ e ∈ t.blocks, e.1 = no ∧ e.2 i = τ := by
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hf
  exact ⟨(no, f), by simp [e], rfl, rfl⟩

def Steered : Stage → Prop
  | .opened _ _ p | .gated _ _ p .. => ∀ x ∈ p, Picked x.c
  | _ => True
def Fine (own : Fin n → ℕ) (K : Finset (Fin n)) (U O : Finset (Fin n × Fin 4)) (no : ℕ) (i : Fin 4) (τ : Attempt) : Prop :=
  ∃ B ∈ K, τ.gn = B ∧ own B = no ∧ ((B, i) ∈ U → τ.stage = .done) ∧ (τ.stage ≠ .made → (B, i) ∈ O) ∧ Steered τ.stage
def Inv (M : ℕ) (t : Attempts) (K : Finset (Fin n)) (U : Finset (Fin n × Fin 4)) : Prop := ∃ own O,
  U ⊆ O ∧ O.card ≤ t.mus.length ∧ t.mus.length ≤ M ∧ (∀ B ∈ K, B.val < t.blocks.length) ∧ (∀ x ∈ U, x.1 ∈ K) ∧
  ∀ e ∈ t.blocks, ∀ i, Fine own K U O e.1 i (e.2 i)
variable {ξ} {M : ℕ} {t : Attempts} {K : Finset (Fin n)} {U U' O O' : Finset (Fin n × Fin 4)} {own : Fin n → ℕ} {no : ℕ}
  {i : Fin 4} {τ : Attempt}
theorem inv_start : Inv (n := n) M ⟨[], []⟩ ∅ ∅ :=
  ⟨fun _ => 0, ∅, subset_rfl, le_rfl, zero_le, by simp, by simp, by simp⟩
theorem Inv.cap (h : Inv M t K U) : U.card ≤ M := by
  obtain ⟨_, _, a, b, c, -⟩ := h
  exact (Finset.card_le_card a).trans (b.trans c)
theorem fine_put (h : ∀ e ∈ t.blocks, ∀ i, Fine own K U O e.1 i (e.2 i)) {B} (hB : own B = no)
    (hU : ∀ x ∈ U', x = (B, i) ∨ x ∈ U) (hO : O ⊆ O') (new : Fine own K U' O' no i τ) :
    ∀ e ∈ (t.put no i τ).blocks, ∀ j, Fine own K U' O' e.1 j (e.2 j) := by
  intro e he j
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  have old (ne : d.1 = no → j ≠ i) : Fine own K U' O' d.1 j (d.2 j) := by
    obtain ⟨C, k, g, o, u, m, s⟩ := h d hd j
    refine ⟨C, k, g, o, fun x => u ((hU _ x).resolve_left fun e => ?_), fun x => hO (m x), s⟩
    obtain ⟨rfl, rfl⟩ := e
    exact ne (o.symm.trans hB) rfl
  split_ifs with c
  · by_cases e : j = i
    · subst e; simpa only [update_self] using new
    · simpa only [update_of_ne e, c] using old fun _ => e
  · exact old fun e => (c e).elim
theorem length_put : (t.put no i τ).blocks.length = t.blocks.length := List.length_map _
theorem Inv.opened (h : Inv M t K U) (g : t.get no i = some τ) (made : τ.stage = .made) (room : t.mus.length < M)
    {mu w p} (hp : ∀ x ∈ p, Picked x.c) : Inv M { t.put no i { τ with stage := .opened mu w p } with mus := mu :: t.mus } K U := by
  obtain ⟨own, O, a, b, -, d, e, f⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, k, gn, o, u, -, -⟩ := f x hx i
  refine ⟨own, insert (B, i) O, a.trans (Finset.subset_insert ..), (Finset.card_insert_le ..).trans (Nat.succ_le_succ b),
    room, fun B k => (d B k).trans_eq length_put.symm, e, fine_put f o (fun _ => .inr) (Finset.subset_insert ..)
      ⟨B, k, gn, o, fun m => ?_, fun _ => Finset.mem_insert_self .., hp⟩⟩
  cases made.symm.trans (u m)
theorem Inv.gated (h : Inv M t K U) (g : t.get no i = some τ) {mu w p} (st : τ.stage = .opened mu w p) (c gv) :
    Inv M (t.put no i { τ with stage := .gated mu w p c gv }) K U := by
  obtain ⟨own, O, a, b, r, d, e, f⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, k, gn, o, u, m, s⟩ := f x hx i
  rw [st] at u m s
  exact ⟨own, O, a, b, r, fun B k => (d B k).trans_eq length_put.symm, e, fine_put f o (fun _ => .inr) subset_rfl
    ⟨B, k, gn, o, fun z => (by cases u z), fun _ => m (by simp), s⟩⟩
theorem Inv.done (h : Inv M t K U) (g : t.get no i = some τ) {mu w p c gv} (st : τ.stage = .gated mu w (some p) c gv) :
    ∃ B ∈ K, τ.gn = B ∧ (B, i) ∉ U ∧ Picked p.c ∧ Inv M (t.put no i { τ with stage := .done }) K (insert (B, i) U) := by
  obtain ⟨own, O, a, b, r, d, e, f⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, k, gn, o, u, m, s⟩ := f x hx i
  rw [st] at u m s
  have mem := m (by simp)
  refine ⟨B, k, gn, fun z => (by cases u z), s p rfl, own, O, Finset.insert_subset mem a, b, r,
    fun B k => (d B k).trans_eq length_put.symm, fun y hy => ?_, fine_put f o (fun _ => Finset.mem_insert.1) subset_rfl
      ⟨B, k, gn, o, fun _ => rfl, fun _ => mem, trivial⟩⟩
  rcases Finset.mem_insert.1 hy with rfl | hy
  exacts [k, e y hy]
theorem Inv.made (h : Inv M t K U) (B : Fin n) (hB : B.val = t.blocks.length) : B ∉ K ∧
    (∀ f : Fin 4 → Attempt, (∀ i, (f i).gn = B ∧ (f i).stage = .made) →
      Inv M { t with blocks := t.blocks ++ [(no, f)] } (insert B K) U) ∧
    ∀ ξ b, fill (update ξ B b) t = fill ξ t := by
  obtain ⟨own, O, a, b, r, d, e, f⟩ := h
  have new : B ∉ K := fun k => (d B k).ne hB
  refine ⟨new, fun g hg => ⟨update own B no, O, a, b, r, fun C k => ?_, fun y hy => Finset.mem_insert_of_mem (e y hy),
    fun x hx j => ?_⟩, fun ξ c => ?_⟩
  · rw [List.length_append, List.length_singleton]
    rcases Finset.mem_insert.1 k with rfl | k
    exacts [hB ▸ Nat.lt_succ_self _, Nat.lt_succ_of_lt (d C k)]
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨C, k, gn, o, z⟩ := f x hx j
      exact ⟨C, Finset.mem_insert_of_mem k, gn, (update_of_ne (fun e : C = B => new (e ▸ k)) ..).trans o, z⟩
    · obtain rfl := List.mem_singleton.1 hx
      exact ⟨B, Finset.mem_insert_self .., (hg j).1, update_self .., fun u => (new (e _ u)).elim,
        fun m => (m (hg j).2).elim, (hg j).2 ▸ trivial⟩
  · refine congrArg (Attempts.mk · t.mus) (List.map_congr_left fun x hx => congrArg _ (funext fun j => ?_))
    obtain ⟨C, k, gn, -⟩ := f x hx j
    simp only [fillTry, gn, atPlace_val, update_of_ne fun e : C = B => new (e ▸ k)]
end Moulin.Proof.Trees

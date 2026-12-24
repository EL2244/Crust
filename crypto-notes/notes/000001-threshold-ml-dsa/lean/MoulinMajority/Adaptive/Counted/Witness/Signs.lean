import MoulinMajority.Adaptive.Static.Model.Steps
import MoulinMajority.Adaptive.Witness.Tie.Program
import MoulinMajority.Proof.RunNatKey
/-! # A program reads its first signs alone

A linear map clears the plain values from place 2^22 on. It fixes all that a program opens, and programs commute with it. -/
noncomputable section
namespace MoulinMajority.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin (Fp)
local instance noneBad : Bad := ⟨fun _ => False⟩
variable {β β' : Type} {top : Bool → ℕ}

/-- As long as p goes on, p' opens the same relations, at most 2^22 in a round, and ends alike. -/
def Same : Program Affine β → Program Affine β → (Bool → ℕ) → Prop
  | .fail, _, _ => True | .done b, p', _ => p' = .done b
  | .step c k, p', n => c.length ≤ 2 ^ 22 ∧ ∃ k', p' = .step c k' ∧ ∀ y : List Fp, y.length = c.length →
      Same (k (results c n y)) (k' (results c n y)) (assign c n).2
def cleared (v : Dealt) : Dealt := fun b n => if b = false ∧ 2 ^ 22 ≤ n then 0 else v b n
def clear : Affine →ₗ[Fp] Affine where
  toFun x := x.comp (LinearMap.toAffineMap ⟨⟨cleared, fun v w => by funext b n; simp only [cleared, Pi.add_apply]; split_ifs <;> simp⟩,
    fun a v => by funext b n; simp only [cleared, Pi.smul_apply]; split_ifs <;> simp⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem clear_below {x : Affine} (h : Below top x) (ht : top false ≤ 2 ^ 22) : clear x = x :=
  AffineMap.ext fun v => h v (cleared v) fun b k hk => if_neg fun e => by rw [e.1] at hk; omega
theorem same_of_maps {f : β → β'} {L : β → β → Prop} {last last' : β' → Prop} (ht : top false ≤ 2 ^ 22) (hL : ∀ b q, last (f b) → L b q → q = b)
    (hL' : ∀ b q, last' (f b) → L b q → q = b) : ∀ (p p' q : MoulinMajority.Program Affine β) n s cl pr s' cl' pr', p.Maps clear L q → p'.Maps clear L q →
    (p.up f).Within top last n s cl pr → (p'.up f).Within top last' n s' cl' pr' → Same (p.up f) (p'.up f) n
  | .fail, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .done b, .done b', .done q, _, _, _, _, _, _, _, h, h', w, w' => by rw [← hL b q w h, ← hL' b' q w' h']; rfl
  | .step c k, .step c' k', .step _ q, n, _, _, _, _, _, _, h, h', w, w' => by
    have fix {c : List (MoulinMajority.Relation Affine)} (w : ∀ x ∈ c.map (·.up), Below top x.v ∧ ∀ z ∈ x.pairs, Below top z.1 ∧ Below top z.2) :
        c.map (MoulinMajority.Relation.map clear) = c := (List.map_congr_left fun x m => by
      obtain ⟨u, v⟩ := w _ (List.mem_map_of_mem m)
      rw [MoulinMajority.Relation.map, clear_below (x := x.v) u ht, List.map_congr_left (l := x.pairs) (g := id) fun z m => by
        rw [clear_below (v z m).1 ht, clear_below (v z m).2 ht]; rfl, List.map_id]; rfl).trans (List.map_id _)
    obtain rfl : c = c' := (h.1.trans (fix w.2.2.2.2.2.1)).symm.trans (h'.1.trans (fix w'.2.2.2.2.2.1))
    refine ⟨w.2.2.1.trans (by norm_num), _, rfl, fun y hy => ?_⟩
    exact same_of_maps ht hL hL' _ _ _ _ _ _ _ _ _ _ (h.2 _) (h'.2 _) (w.2.2.2.2.2.2 y hy) (w'.2.2.2.2.2.2 y hy)
  | .done _, _, .fail, _, _, _, _, _, _, _, h, _, _, _ | .done _, _, .step .., _, _, _, _, _, _, _, h, _, _, _
  | .step .., _, .done _, _, _, _, _, _, _, _, h, _, _, _ | .step .., _, .fail, _, _, _, _, _, _, _, h, _, _, _ => h.elim
  | .done _, .fail, .done _, _, _, _, _, _, _, _, _, h, _, _ | .done _, .step .., .done _, _, _, _, _, _, _, _, _, h, _, _
  | .step .., .fail, .step .., _, _, _, _, _, _, _, _, h, _, _ | .step .., .done _, .step .., _, _, _, _, _, _, _, _, h, _, _ => h.elim
/-- The program of a plan is the same under sums that agree below 2^22. -/
theorem plan_same {G : Setup} {t : Task G} (F : t.plan.Fits t) {y y' : Vals} (h : ∀ n < 2 ^ 22, y' n = y n) (r : Broadcast G) :
    Same (t.plan.program (signsOf y) (candidateOf t r)) (t.plan.program (signsOf y') (candidateOf t r)) t.plan.start := by
  have e : clear ∘ signsOf y' = clear ∘ signsOf y := funext fun n => by
    by_cases c : n < 2 ^ 22
    · simp only [comp, signsOf, h n c]
    · have : clear (cell false n) = 0 := AffineMap.ext fun _ => if_pos ⟨rfl, not_lt.1 c⟩
      simp only [comp, signsOf, map_smul, this, smul_zero]
  have le : t.plan.signs + t.plan.masks ≤ 2 ^ 22 := by
    have := F.counts.2.2.1
    cases t <;> simp only [Task.plan, Plan.count, Bool.false_eq_true, if_false] at this ⊢ <;> omega
  have kept : clear ∘ cell true = cell true := funext fun n => AffineMap.ext fun v =>
    show cleared v true n = _ from if_neg fun e => Bool.noConfusion e.1
  have go {P : (ℕ → Affine) → MoulinMajority.Program Affine (MoulinMajority.Outputs Affine)} (hP : ∀ e, t.plan.program e (candidateOf t r) = (P e).up (·.up))
      (nat : ∀ e, (P e).Maps clear (fun o o' => MoulinMajority.Outputs.map clear o = o') (P (clear ∘ e))) :
      Same (t.plan.program (signsOf y) (candidateOf t r)) (t.plan.program (signsOf y') (candidateOf t r)) t.plan.start := by
    have out (b q : MoulinMajority.Outputs Affine) (u : ∀ x k, Below (if · then t.plan.kept else 0) (b.up.shared x k))
        (v : MoulinMajority.Outputs.map clear b = q) : q = b := by
      rw [← v, MoulinMajority.Outputs.map]
      congr 1; funext x k
      simpa [MoulinMajority.Outputs.up] using clear_below (u x.up k) (Nat.zero_le _)
    have w := F.within y r; have w' := F.within y' r
    rw [hP] at w w' ⊢; rw [hP]
    exact same_of_maps le (out · · ·.1) (out · · ·.1) _ _ _ _ _ _ _ _ _ _ (nat _) (e ▸ nat _) w w'
  have nat (e K) := MoulinMajority.natural _ _ clear rfl t.row (cell true) e K (candidateOf t r)
  simp only [kept] at nat
  rcases t with _ | ⟨S, key, K, k, m⟩ | _
  exacts [go (fun e => (up_keygen ..).symm) fun e => (nat e 0).2, go (fun e => (up_batch ..).symm) fun e => (nat e K).1,
    go (fun e => (up_keygen ..).symm) fun e => (nat e 0).2]
end MoulinMajority.Adaptive.Counted.Witness

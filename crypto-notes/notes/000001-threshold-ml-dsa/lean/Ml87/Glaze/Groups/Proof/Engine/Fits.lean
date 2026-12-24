import Ml87.Glaze.MoulinUnaided.Proof.Placing.A5
import Ml87.Glaze.Groups.Proof.Engine.Place
import Ml87.Glaze.Groups.Proof.Engine.Masks
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Fits` for keys on small groups.
/-! # The pool in a session of the engine: the layout fits -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Function Classical Sign Fresh
open Moulin (Fp)
open Moulin.Engine (Cell Setup Var Task)

/-- A sum over a list without repeats, of which at most one term is not 0. -/
theorem sum_le_of_one {α : Type} {f : α → ℕ} {B : ℕ} : ∀ {l : List α}, l.Nodup → (∀ x ∈ l, f x ≤ B) →
    (∀ x ∈ l, ∀ y ∈ l, f x ≠ 0 → f y ≠ 0 → x = y) → (l.map f).sum ≤ B
  | [], _, _, _ => by simp
  | a :: l, hn, hB, h => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.sum_cons]
    by_cases ha : f a = 0
    · rw [ha, zero_add]
      exact sum_le_of_one hn.2 (fun x hx => hB x (.tail _ hx)) fun x hx y hy => h x (.tail _ hx) y (.tail _ hy)
    · rw [List.sum_eq_zero fun z hz => ?_]
      · exact hB a (.head _)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      by_contra hy'
      exact hn.1 (h a (.head _) y (.tail _ hy) ha hy' ▸ hy)
theorem sum_flatMap {α β : Type} (f : α → List β) (g : β → ℕ) (l : List α) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l <;> simp [*]

/-- The weights of the Schur test within a group. -/
def Kind.weight : Kind → ℕ → ℕ | upper, _ + 1 | four, _ + 1 => 1 | _, _ => 2
/-- The term of a pair in row `i` of the matrix of pairs, under the weights `w`. -/
def term (w : ℕ → ℕ) (i : ℕ) (p : ℕ × ℕ) : ℕ := (if p.1 = i then w p.2 else 0) + if p.2 = i then w p.1 else 0
theorem Kind.row_le (κ : Kind) (w : Bool) : ∀ o < κ.width w, ((κ.pairs w).map (term κ.weight o)).sum ≤ 5 * κ.weight o := by cases κ <;> cases w <;> decide
theorem Kind.weight_mem (κ : Kind) (o : ℕ) : κ.weight o = 1 ∨ κ.weight o = 2 := by cases κ <;> cases o <;> simp [weight]

namespace Request
variable (r : Request)
/-- The groups, by kind and number. -/
def listed : List (Kind × ℕ) := Kind.all.flatMap fun κ => (List.range (r.groups κ)).map (κ, ·)
/-- The pairs of a group. -/
def within (b : Kind × ℕ) : List (ℕ × ℕ) := (b.1.pairs r.w).map fun p => (r.first b.1 b.2 + p.1, r.first b.1 b.2 + p.2)
theorem pairs_eq : r.pairs = r.listed.flatMap r.within := by
  simp only [pairs, listed, List.flatMap_assoc, List.flatMap_map]; rfl
/-- The weight of a ciphertext. -/
def weight (c : ℕ) : ℕ := if ∃ κ g o, g < r.groups κ ∧ o < κ.width r.w ∧ r.first κ g + o = c ∧ κ.weight o = 1 then 1 else 2
variable {r}
theorem mem_listed {b : Kind × ℕ} : b ∈ r.listed ↔ b.2 < r.groups b.1 := by
  simp only [listed, List.mem_flatMap, List.mem_map, List.mem_range, Kind.mem_all, true_and]
  exact ⟨fun ⟨_, _, h, e⟩ => e ▸ h, fun h => ⟨_, _, h, rfl⟩⟩
theorem nodup_listed : r.listed.Nodup := by
  refine List.nodup_flatMap.2 ⟨fun κ _ => List.nodup_range.map fun _ _ e => (Prod.ext_iff.1 e).2,
    Kind.nodup_all.pairwise_of_forall_ne fun κ _ κ' _ ne b hb hb' => ne ?_⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb
  obtain ⟨_, -, e⟩ := List.mem_map.1 hb'
  exact (Prod.ext_iff.1 e).1.symm
theorem nodup_pairs : r.pairs.Nodup := by
  rw [pairs_eq]
  refine List.nodup_flatMap.2 ⟨fun b _ => (b.1.nodup_pairs _).map fun p q e => ?_,
    nodup_listed.pairwise_of_forall_ne fun b hb b' hb' ne p hp hp' => ne ?_⟩
  · simpa only [Prod.ext_iff, add_right_inj] using e
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨q', hq', e⟩ := List.mem_map.1 hp'
  obtain ⟨a, c, -⟩ := first_inj (mem_listed.1 hb) (b.1.pairs_lt _ q hq).2 (mem_listed.1 hb') (b'.1.pairs_lt _ q' hq').2 (Prod.ext_iff.1 e).2.symm
  exact Prod.ext a c
theorem weight_first {κ : Kind} {g o : ℕ} (hg : g < r.groups κ) (ho : o < κ.width r.w) : r.weight (r.first κ g + o) = κ.weight o := by
  unfold weight
  split_ifs with h
  · obtain ⟨κ', g', o', hg', ho', e, w⟩ := h
    obtain ⟨rfl, -, rfl⟩ := first_inj hg' ho' hg ho e
    exact w.symm
  · exact ((κ.weight_mem o).resolve_left fun w => h ⟨κ, g, o, hg, ho, rfl, w⟩).symm
/-- A group adds to a row of its own alone. -/
theorem meets {b : Kind × ℕ} {i : ℕ} (h : ((r.within b).map (term r.weight i)).sum ≠ 0) : ∃ o < b.1.width r.w, r.first b.1 b.2 + o = i := by
  by_contra! no
  refine h (List.sum_eq_zero fun z hz => ?_)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  have := b.1.pairs_lt _ q hq
  rw [term, if_neg (no _ (this.1.trans_lt this.2)), if_neg (no _ this.2), add_zero]
theorem row_le (i : ℕ) : (r.pairs.map (term r.weight i)).sum ≤ 5 * r.weight i := by
  rw [pairs_eq, sum_flatMap]
  refine sum_le_of_one nodup_listed (fun b hb => ?_) fun b hb b' hb' h h' => ?_
  · by_cases h : ((r.within b).map (term r.weight i)).sum = 0
    · exact h.trans_le (Nat.zero_le _)
    obtain ⟨o, ho, rfl⟩ := meets h
    rw [weight_first (mem_listed.1 hb) ho]
    refine (le_of_eq ?_).trans (b.1.row_le _ o ho)
    rw [within, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    have := b.1.pairs_lt _ q hq
    simp only [comp, term, add_right_inj, weight_first (mem_listed.1 hb) this.2, weight_first (mem_listed.1 hb) (this.1.trans_lt this.2)]
  · obtain ⟨o, ho, e⟩ := meets h
    obtain ⟨o', ho', e'⟩ := meets h'
    obtain ⟨a, c, -⟩ := first_inj (mem_listed.1 hb) ho (mem_listed.1 hb') ho' (e.trans e'.symm)
    exact Prod.ext a c
/-- The matrix of pairs has norm at most 5. -/
theorem norm_le (G : Setup) (hc : r.span Kind.all ≤ 176) (a : Fin 176 → ℝ) :
    ∑ k, (∑ k', (r.layout True G).mat k k' * a k') ^ 2 ≤ 25 * ∑ k, a k ^ 2 := by
  have row (i : ℕ) : ((r.pairs.map (term r.weight i)).sum : ℝ) ≤ 5 * r.weight i := by exact_mod_cast row_le i
  refine (MoulinUnaided.Proof.Placing.schur (r.layout True G).mat (fun i j => by unfold Moulin.Engine.Layout.mat; positivity) (fun i j => add_comm _ _)
    (fun i : Fin 176 => r.weight i) (fun i => by unfold weight; split_ifs <;> norm_num) (c := 5) (by norm_num) (fun i => ?_) a).trans (by norm_num)
  refine (MoulinUnaided.Proof.Placing.sum_count _ _ _).trans_le (le_trans (le_of_eq ?_) (row i))
  simp only [layout, if_true]
  rw [Nat.cast_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have := pairs_lt hp
  have e₁ : p.1 % 176 = p.1 := Nat.mod_eq_of_lt (by omega)
  have e₂ : p.2 % 176 = p.2 := Nat.mod_eq_of_lt (by omega)
  simp [term, Fin.ext_iff, e₁, e₂]

variable {G : Setup} {cells : Fin 192 → Cell → Fp}
theorem rounds_within {ok : Form → Prop} (link : ∀ t lam, ∀ f ∈ r.links cells t lam, ok f) : ∀ (ls : List (List (Fresh × ℕ))) (t : Fresh × ℕ → Fp) (N : ℕ),
    (∀ l ∈ ls, ∀ y ∈ l, ∀ t, ok (r.opened cells t y)) → (ls.map List.length).sum + r.A ≤ N → (r.rounds (G := G) cells ls t).Within ok N
  | [], t, N, _, hN => ⟨Nat.zero_le _, nofun, fun _ => ⟨Nat.zero_le _, nofun, fun h => ⟨by simpa [links] using hN, link t h.v, fun _ => trivial⟩⟩⟩
  | l :: ls, t, N, h, hN => by
    rw [List.map_cons, List.sum_cons] at hN
    refine ⟨by rw [List.length_map]; omega, fun f hf => ?_, fun _ => rounds_within link ls _ _ (fun l' hl' => h l' (.tail _ hl')) ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hf
      exact h l (.head _) y hy t
    · rw [List.length_map]; omega
theorem rounds_lists : ∀ (ls : List (List (Fresh × ℕ))) (t : Fresh × ℕ → Fp), (r.rounds (G := G) cells ls t).Lists false
  | [], _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩⟩⟩
  | _ :: ls, _ => ⟨rfl, rfl, fun _ => rounds_lists ls _⟩
/-- The pairs bound the number of opened values. -/
theorem opened_le (hn : 3 ≤ r.n) (hp : r.pairs.length ≤ 192) : (r.n + 6 + 8 * r.w.toNat) * r.A + r.A ≤ 2097152 := by
  rw [length_pairs] at hp
  simp only [groups, Kind.units, one_mul] at hp
  rw [show r.n + 6 + 8 * r.w.toNat = r.n - 1 + (7 + 8 * r.w.toNat) by omega, add_mul]
  cases hw : r.w <;> simp only [hw, Bool.toNat_true, Bool.toNat_false, if_true, Bool.false_eq_true, if_false] at hp ⊢ <;> omega
end Request

/-- The formulas that read cells with the property `P` alone. -/
def reads (P : Var → Prop) : Submodule Fp Form where
  carrier := {f | ∀ v, ¬ P v → f.1 v = 0}
  add_mem' {f g} hf hg v hv := show f.1 v + g.1 v = 0 by rw [hf v hv, hg v hv, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c f hf v hv := show c * f.1 v = 0 by rw [hf v hv, mul_zero]
theorem one_reads {P : Var → Prop} {v : Var} (h : P v) : Moulin.Engine.one v ∈ reads P :=
  fun v' hv => Pi.single_eq_of_ne (fun e : v' = v => hv (e ▸ h)) _

theorem base_inj {r : Request} (ok : Prop) (G : Setup) : Injective (r.layout ok G).base := by
  rintro (p | p) (p' | p') e <;> have := p.2 <;> have := p'.2 <;>
    simp only [Request.layout, Prod.mk.injEq, true_and, Fin.ext_iff, Fin.val_ofNat, Sum.elim_inl, Sum.elim_inr] at e <;>
    first | omega | (congr 1; ext; omega)

theorem Request.fits {r : Request} (hr : r.Accepted) {G : Setup} {t : Task G} (ht : t.to = none) : (r.layout True G).Fits t := by
  obtain ⟨-, p₂, p₃⟩ := placing G hr
  obtain ⟨hA, hn, -, hc, hp⟩ := hr
  have cts : (r.layout True G).cts = r.span Kind.all := if_pos trivial
  have prs : (r.layout True G).pairs = r.pairs.map fun p => (.ofNat _ p.1, .ofNat _ p.2) := if_pos trivial
  have len : (r.layout True G).pairs.length = r.pairs.length := by rw [prs, List.length_map]
  have run (cells g) : (r.layout True G).run cells g = r.program cells := if_pos trivial
  refine ⟨⟨len.trans_le hp, prs ▸ Request.nodup_pairs.map_on fun p hp p' hp' e => ?_, fun p hp => ?_⟩, Request.norm_le G hc,
    ⟨base_inj _ _, fun _ => ?_⟩, fun p c ⟨_, k, hk, s, hs, e⟩ => ?_, fun cells g => ?_, fun cells g => ?_⟩
  · have a := Request.pairs_lt hp; have a' := Request.pairs_lt hp'
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e
    ext <;> omega
  · obtain ⟨p, hq, rfl⟩ := List.mem_map.1 (prs ▸ hp)
    have a := Request.pairs_lt hq
    simp only [Fin.le_def, Fin.val_ofNat, cts]
    omega
  · rw [cts, r.span_all]
    show 0 < _
    simp only [Request.groups, Kind.units, Request.A]
    omega
  · rw [len, show p = (r.square k s).1 from congrArg Prod.fst e]
    exact (p₃ k hk _ _ (paired_self hs)).1
  · rw [run, Request.program, cts, len]
    split_ifs
    swap; · trivial
    let P : Var → Prop := fun v => v.elim (·.1.val < r.span Kind.all) (·.1.val < r.pairs.length)
    have x (t) {k} (hk : k < r.A) (y : Fresh) (hy : y.Used r.n r.w) : (r.wires cells t k).x y ∈ reads P := one_reads (p₂ k hk y hy)
    have back {f : Form} (hf : f ∈ reads P) (v) (hv : f.1 v ≠ 0) : P v := by_contra fun no => hv (hf v no)
    refine Request.rounds_within (fun t lam f hf => back ?_) _ _ _ (fun l hl y hy t => back ?_) (le_trans (le_of_eq ?_) (Request.opened_le hn hp))
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
      have hk := List.mem_range.1 hk
      refine (reads P).sub_mem ((reads P).sum_mem fun p hp => (reads P).smul_mem _ ?_) (x t hk _ trivial)
      have hk' : k / 4 * 4 + p < r.A := by have := Finset.mem_range.1 hp; unfold Request.A at hk ⊢; omega
      exact reading_coin _ _ hn _ (fun _ _ => rfl) (fun y hy _ => x t hk' y hy) fun y y' h _ _ => one_reads (p₃ _ hk' y y' h).1
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
      obtain ⟨m, k⟩ := y
      obtain ⟨hm, hk⟩ := List.mem_product.1 hy
      have hk := List.mem_range.1 hk
      have hm : Masks r.n r.w s m := ⟨List.mem_range.1 hs, hm⟩
      exact (reads P).sub_mem ((reading r.far _ hn hm).1 _ (fun _ _ => rfl) (fun y hy => x t hk y hy.1)
        fun y y' h _ _ _ => one_reads (p₃ k hk y y' h).1) (x t hk m hm.used)
    · rw [← sum_opens hn, Finset.sum_mul, Request.plan, List.map_map]
      simp only [comp_def, List.length_product, List.length_range]
      rfl
  · rw [run, Request.program, ht]
    split_ifs
    · exact Request.rounds_lists _ _
    · exact fun _ => rfl

/-- A task that is served is a batch. -/
theorem Served.batch [Cap] {Γ : Setting} {C} {t : Task (setup Γ C)} (ok : Served t) : t.to = none := by
  have : 0 < (order t).quartets := ok.2.1
  obtain ⟨_ | _ | _⟩ := t <;> first | rfl | exact absurd this (show ¬ 0 < (0 * _ + 3) / 4 by simp)
/-- **Lemma A5, on the layout.** -/
theorem fits : Fits := @fun _ Γ C t _ => by
  simp only [layout]
  by_cases ok : Served t
  · rw [eq_true ok]
    exact Request.fits ok.2 ok.batch
  · rw [eq_false ok]
    refine ⟨by simp [Request.layout], by simp [Request.layout, Moulin.Engine.Layout.mat, Finset.sum_nonneg, sq_nonneg],
      ⟨base_inj _ _, by simp [Request.layout]⟩, fun _ _ h => h.1.elim, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
      simp [Request.layout, Moulin.Engine.Rounds.Within, Moulin.Engine.Rounds.Lists]

end Glaze.Game.Joined.OnEngine

import Gyre.Async.Quantum.Proof.Hashed.DoomDeal
import Gyre.Async.Quantum.Proof.Hashed.DoomShrink
open Common
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
open Gyre.Async.Base.Luck (uY)
open Common (mean ind)
open scoped ENNReal
theorem outer {α : Type} (p : PMF α) (S : Set α) : p.toOuterMeasure S = mean p fun a => ind (a ∈ S) := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  by_cases e : a ∈ S <;> simp [ind, e]
theorem outer_prod {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (S : Set α) (T : Set β) :
    (unif (α × β)).toOuterMeasure {y | y.1 ∈ S} = (unif α).toOuterMeasure S ∧
      (unif (α × β)).toOuterMeasure {y | y.2 ∈ T} = (unif β).toOuterMeasure T := by
  simp only [outer, mean_unif_prod, Set.mem_ofPred_eq, mean_const, and_self]
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {B : Base L} {D : Db L} {x : In (V L)} {a : V L}
theorem share_eq (k n : ℕ) : ((k * n : ℕ) : ℝ≥0∞) / sixQ = .ofReal (k * n / (6 * q ^ 16)) := by
  rw [sixQ, ENNReal.ofReal_div_of_pos (by have : (0 : ℝ) < q := by norm_num [q]
                                          positivity)]
  congr 1
  · rw [← Nat.cast_mul, ENNReal.ofReal_natCast]
  · rw [← ENNReal.ofReal_natCast]; push_cast; rfl
def kindOf : In (V L) → ℕ | .deal .. => 0 | .kings _ => 1 | .check .. => 2 | _ => 3
def Ends (D : Db L) (x : In (V L)) (n : ℕ) : Prop := ∃ x₀ ws es, Chain D x₀ ws es x ∧ Root x₀ ∧ kindOf x₀ = n
theorem ends_eq (hD : Apart D) {n n'} (h : Ends D x n) (h' : Ends D x n') : n = n' := by
  obtain ⟨_, _, _, h1, h2, rfl⟩ := h
  obtain ⟨_, _, _, k1, k2, rfl⟩ := h'
  rw [(h1.unique hD h2 k2 k1).1]
theorem ends : (B.BadD D x a → Ends D x 0) ∧ (B.BadG D x a → Ends D x 1) ∧ (B.BadK D x a → Ends D x 2) ∧ (B.BadM D x a → Ends D x 3) :=
  ⟨fun ⟨_, _, _, _, _, _, h, _⟩ => ⟨_, _, _, h, by exact trivial, rfl⟩,
    fun ⟨_, h, _⟩ => h ▸ ⟨_, _, _, .zero, by exact trivial, rfl⟩,
    fun ⟨_, _, _, _, _, _, _, _, h, _⟩ => ⟨_, _, _, h, by exact trivial, rfl⟩,
    fun ⟨_, _, _, _, _, _, _, _, h, _⟩ => ⟨_, _, _, h, by exact trivial, rfl⟩⟩
theorem bad_share (rare : Rare L) (hp : B.E.p.Ok) (hD : Apart D) {r} (hr : part x = some r) :
    (uY (V L)).toOuterMeasure {a | B.Bad D x a} ≤ ((if r = 30 then 28 else 7) * B.E.p.eps : ℕ) / sixQ := by
  have up {k : ℕ} (e : k ≤ if r = 30 then 28 else 7) : ((k * B.E.p.eps : ℕ) : ℝ≥0∞) / sixQ ≤
      ((if r = 30 then 28 else 7) * B.E.p.eps : ℕ) / sixQ :=
    ENNReal.div_le_div_right (Nat.cast_le.2 (Nat.mul_le_mul_right _ e)) _
  have low : 7 ≤ if r = 30 then 28 else 7 := by split_ifs <;> omega
  obtain ⟨g, k, m⟩ := rare B D x hp hD
  have no {n n'} (h : Ends D x n) (h' : Ends D x n') (e : n ≠ n' := by decide) : False := e (ends_eq hD h h')
  by_cases e : ∃ a, B.Bad D x a
  swap
  · rw [show {a | B.Bad D x a} = ∅ from Set.eq_empty_of_forall_notMem fun a h => e ⟨a, h⟩]
    simp
  obtain ⟨a, e | e | e | e⟩ := e
  · refine (MeasureTheory.measure_mono fun a h => ?_).trans ((rare_D B hD x).trans (up low))
    exact h.elim id fun h => (h.elim (fun h => no (ends.1 e) (ends.2.1 h)) fun h =>
      h.elim (fun h => no (ends.1 e) (ends.2.2.1 h)) fun h => no (ends.1 e) (ends.2.2.2 h)).elim
  · refine (MeasureTheory.measure_mono fun a h => ?_).trans (g.trans (up ?_))
    · exact h.elim (fun h => (no (ends.2.1 e) (ends.1 h)).elim) fun h => h.elim id fun h =>
        (h.elim (fun h => no (ends.2.1 e) (ends.2.2.1 h)) fun h => no (ends.2.1 e) (ends.2.2.2 h)).elim
    · obtain ⟨_, rfl, -⟩ := e
      cases hr
      rfl
  · refine (MeasureTheory.measure_mono fun a h => ?_).trans (k.trans (up (by omega)))
    exact h.elim (fun h => (no (ends.2.2.1 e) (ends.1 h)).elim) fun h => h.elim (fun h => (no (ends.2.2.1 e) (ends.2.1 h)).elim)
      fun h => h.elim id fun h => (no (ends.2.2.1 e) (ends.2.2.2 h)).elim
  · refine (MeasureTheory.measure_mono fun a h => ?_).trans (m.trans (up (by omega)))
    exact h.elim (fun h => (no (ends.2.2.2 e) (ends.1 h)).elim) fun h => h.elim (fun h => (no (ends.2.2.2 e) (ends.2.1 h)).elim)
      fun h => h.elim (fun h => (no (ends.2.2.2 e) (ends.2.2.1 h)).elim) id
theorem digs_le (s : Sd L) (Ds) : (dealDigs s Ds).length ≤ 3 * (128 * 128) := by
  have big {α β : Type} (l : List α) (f : α → List β) (n) (e : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
    rw [List.length_flatMap, ← smul_eq_mul, ← List.length_map (f := fun a => (f a).length)]
    exact List.sum_le_card_nsmul _ _ fun _ k => (List.mem_map.1 k).elim fun a k => k.2 ▸ e a k.1
  exact (big _ _ (128 * 128) fun b _ => (big _ _ 128 fun d _ => (List.length_filterMap_le ..).trans (List.length_take_le ..)).trans
    (Nat.mul_le_mul_right _ (List.length_take_le ..))).trans (by simp)
theorem names_le (x : In (V L)) : (names x).card ≤ 2 ^ 16 := by
  cases x with
  | leaf | vec | list => simp [names]
  | totals =>
    exact (List.toFinset_card_le _).trans ((Nat.succ_le_succ ((List.length_filterMap_le ..).trans (List.length_take_le ..))).trans
      (by norm_num))
  | node => exact Finset.card_le_two.trans (by norm_num)
  | next => simp [names]
  | deal => exact (List.toFinset_card_le _).trans (((List.length_filterMap_le ..).trans (List.length_take_le ..)).trans (by norm_num))
  | kings => exact (List.toFinset_card_le _).trans ((digs_le ..).trans (by norm_num))
  | check => exact (List.toFinset_card_le _).trans ((Nat.succ_le_succ (digs_le ..)).trans (by norm_num))
  | prove s ds _ _ hs =>
    refine (List.toFinset_card_le _).trans ?_
    have := digs_le s ds
    have := List.length_take_le 128 hs
    rw [List.length_append, List.length_map]
    omega
theorem spread (t : ℕ) : (unif (Ans L)).toOuterMeasure {y | (y.1 : ℕ) = t} ≤ .ofReal (1 / 2 ^ 512) := by
  refine (outer_prod (β := V L) {y : Fin (2 ^ 512) | (y : ℕ) = t} ∅).1.trans_le ?_
  by_cases e : t < 2 ^ 512
  · rw [show {y : Fin (2 ^ 512) | (y : ℕ) = t} = {⟨t, e⟩} from Set.ext fun y => ⟨fun k => Fin.ext k, fun k => congrArg Fin.val k⟩,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  · rw [show {y : Fin (2 ^ 512) | (y : ℕ) = t} = ∅ from Set.eq_empty_of_forall_notMem fun y h => e (h ▸ y.2)]
    simp
theorem caught (grounded : Grounded L) (later : Later L) (S : Scene L) (h : S.Ok)
    (k : ∀ D' ⊆ S.D, ∀ x, ¬ wit (S.base h.ok.dims) D' x) : S.cN.NoLuck (S.N S.last) := by
  have hf : Opening.Tabled S.h S.D := fun y hy => by
    simp only [Scene.D, Link.graph, List.mem_toFinset, List.mem_map] at hy
    obtain ⟨_, -, rfl⟩ := hy
    rfl
  have hD : Apart S.D := ⟨fun a ha b hb e => Prod.ext e (by rw [hf a ha, hf b hb, e]), h.apart⟩
  have no {x} (hx : (x, S.h x) ∈ S.D) (hb : (S.base h.ok.dims).Bad S.D x (S.h x).2) : False :=
    (shrink hf hD hx hb).elim fun W w => k W w.1 x w.2
  have fine : DealsFine S := by
    by_contra e
    obtain ⟨x, h1, h2⟩ := caught_D grounded S h e
    exact no h1 (.inl h2)
  obtain ⟨g, c, m⟩ := later S h fine
  have hσ := (grounded S h).1
  exact Rows.noLuck_of_off hσ.good hσ.reach ⟨fine, fun dg a b => (g dg a b).elim fun _ e => no e.1 (.inr (.inl e.2)),
    fun s st j pf a b => (c s st j pf a b).elim fun _ e => no e.1 (.inr (.inr (.inl e.2))),
    fun s st j i ds pf xs a b d => (m s st j i ds pf xs a b d).elim fun _ e => no e.1 (.inr (.inr (.inr e.2)))⟩
theorem doomed_of (grounded : Grounded L) (rare : Rare L) (later : Later L) : Doomed L := fun p u H hp => by
  refine ⟨names, fun τ π => wit ⟨⟨p, u, hp.dims⟩, H, τ, π⟩, fun S e1 e2 e3 h k => ?_, fun W ω τ π =>
    ⟨spread, fun _ => names_le, fun _ x r e => ?_, fun _ _ _ h => ⟨h.2.imp fun _ k => k.1, h.1.last⟩, fun _ _ _ h => h.1.one,
      fun _ _ _ h => h.1.rest, fun _ _ _ h => h.1.linked, fun w D x r h1 h2 h3 h4 => ?_⟩⟩
  · subst e1 e2 e3
    exact caught grounded later S h k
  · cases x <;> simp only [part, Option.some.injEq, reduceCtorEq, Option.ite_none_right_eq_some] at e <;> simp only [sizes] <;> omega
  · let B : Base L := ⟨⟨p, u, hp.dims⟩, H, τ w, π w⟩
    refine le_trans (MeasureTheory.measure_mono (t := {y : Ans L | y.2 ∈ {a | B.Bad D x a}}) fun y ⟨D', d1, _, y', d2, d3⟩ => ?_)
      ((outer_prod ∅ _).2.trans_le ((bad_share rare hp ⟨h1, h2⟩ h4).trans_eq ?_))
    · have ins {e} (k : e ∈ D') : e = (x, y) ∨ e ∈ D := by simpa only [Finset.mem_insert] using d1 k
      obtain rfl : y' = y := (ins d2).elim (fun e => (Prod.mk.inj e).2) fun e => absurd e (h3 _)
      have sub : D'.erase (x, y') ⊆ D := fun e he =>
        (ins (Finset.mem_of_mem_erase he)).resolve_left (Finset.ne_of_mem_erase he)
      have m := bad_mono (B := B) (x := x) (a := y'.2) ⟨h1, h2⟩ sub
      exact d3.imp m.1 (.imp m.2.1 (.imp m.2.2.1 m.2.2.2))
    · rw [share_eq]
      simp only [sizes]
      split_ifs <;> rfl
end Gyre.Async.Hashed.Doom

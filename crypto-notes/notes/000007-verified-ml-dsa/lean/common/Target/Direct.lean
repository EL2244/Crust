import Target.DirectDef
import Target.End
import Signer.Lazy
/-! The solver that programs entries wins if the given one wins, unless a new value of H names an entry that is fixed already. -/
namespace MlDsa.Target.Dir
open Skel Skel.Dist Classical Skel.Reads
open Quant.Cnt (Key Str)
open Problems (Y Mat Sb Sol unifT askH succSTM)
open FinSum (univ card)
attribute [local irreducible] FinSum.FinT.elems FinSum.card replant chal Fills Good cut
variable {α : Type}

/-- Each value of H at an input of the oracle names an entry that gives its challenge, and the oracle was asked nowhere else. -/
def Tied (τ : Table Bytes Y × Table Key Str) (γ : Table Pt Ball) : Prop :=
  (∀ x y g, look τ.1 x = some y → parse x = some g →
    ∃ c s, look γ g = some c ∧ look τ.2 (cut y) = some s ∧ (Fills s → chal s = c.poly)) ∧
  ∀ x g, parse x = some g → look τ.1 x = none → look γ g = none
theorem keep {X Z : Type} [DecidableEq X] {τ : Table X Z} {k j : X} {s : Z} (t : Z) (h : look τ k = none) (h' : look τ j = some s) :
    look ((k, t) :: τ) j = some s := by
  rw [look, if_neg (fun e => by rw [e, h'] at h; exact nomatch h), h']
theorem rest {X Z : Type} [DecidableEq X] {τ : Table X Z} {k j : X} {t : Z} (h : look ((k, t) :: τ) j = none) : k ≠ j ∧ look τ j = none := by
  rw [look] at h
  split at h
  · cases h
  · exact ⟨‹_›, h⟩
theorem ar0 {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by grind
theorem ar1 {a b e n : Rat} (h : a ≤ e + b) (h' : b ≤ n * e) : a ≤ (n + (1 : Nat)) * e := by simp only [Rat.natCast_ofNat]; grind
theorem ar2 {a w m s : Rat} (h : a ≤ w + m * s) (h' : 0 ≤ s) : a ≤ w + (m + (1 : Nat)) * s := by simp only [Rat.natCast_ofNat]; grind
theorem ar3 {w u v s m : Rat} (a : u ≤ v) (b : v ≤ s) : w + u + m * s ≤ w + (m + (1 : Nat)) * s := by simp only [Rat.natCast_ofNat]; grind
theorem ar4 {a w i p : Rat} (h : a ≤ w + p) (h' : 0 ≤ i) : a ≤ w + i + p := by grind
theorem ar5 {w u : Rat} (a : 0 ≤ w) (b : 0 ≤ u) : 1 ≤ w + 1 + u := by grind
theorem hit (τ : Table Key Str) : (unifT Y).E (fun y => ind (look τ (cut y)).isSome) ≤ τ.length * ((card Key : Nat) : Rat)⁻¹ := by
  induction τ with
  | nil => simp [look, E_zero]
  | cons e τ ih =>
    have a : (unifT Y).E (fun y => if cut y = e.1 then 1 else 0) = ((card Key : Nat) : Rat)⁻¹ := by
      rw [← Pl.join_law, ← Orc.unifT_point e.1]
      refine E_congr _ fun k => ?_
      simp only [Pl.cut_join]
      rw [E_const, mass_one, Rat.one_mul]
    have b := E_mono (unifT Y) (f := fun y => ind (look (e :: τ) (cut y)).isSome)
      (g := fun y => (if cut y = e.1 then 1 else 0) + ind (look τ (cut y)).isSome) fun y => by
        rw [look]
        by_cases z : e.1 = cut y
        · simp only [z, if_true, Option.isSome_some, ind_true]; exact ar0 (ind_nonneg _)
        · rw [if_neg z, if_neg (Ne.symm z), Rat.zero_add]
    rw [E_add, a] at b
    rw [List.length_cons, Rat.natCast_add]
    exact ar1 b ih

theorem couple (g : α → Table Bytes Y → Sb → Rat) (g' : α → Table Pt Ball → Rat) (g1 : ∀ a τ e, g a τ e ≤ 1) (g0 : ∀ a γ, 0 ≤ g' a γ)
    (hg : ∀ a τ γ e, Tied τ γ → g a τ.1 (over τ.2 e) ≤ g' a γ) (L : Nat) (T : Skel.Reads Key Str Bytes Y α) :
    ∀ n r τ γ, (∀ e, (fix (over τ.2 e) T).Budget (fun _ => 1) n) → T.Budget isRead r → τ.2.length + n + r ≤ L → Tied τ γ →
      (unifT Sb).E (fun e => ((fix (over τ.2 e) T).run (lazy (univ Y)) τ.1).E fun p => g p.1 p.2 (over τ.2 e)) ≤
        ((T.via answer τ).run (lazy (univ Ball)) γ).E (fun p => g' p.1.1 p.2) + n * (L * ((card Key : Nat) : Rat)⁻¹) := by
  have ε0 : (0 : Rat) ≤ ((card Key : Nat) : Rat)⁻¹ := inv_nonneg' Rat.natCast_nonneg
  have δ0 : (0 : Rat) ≤ L * ((card Key : Nat) : Rat)⁻¹ := Rat.mul_nonneg Rat.natCast_nonneg ε0
  have p0 : ∀ n : Nat, (0 : Rat) ≤ n * (L * ((card Key : Nat) : Rat)⁻¹) := fun n => Rat.mul_nonneg Rat.natCast_nonneg δ0
  induction T with
  | ret a =>
    intro n r τ γ _ _ _ t
    simp only [fix, Prog.via, Prog.run, E_pure]
    exact E_le_const _ (Rat.add_nonneg (g0 ..) (p0 n)) fun e _ => Rat.le_trans (hg a τ γ e t) (ar0 (p0 n))
  | coin d k ih =>
    intro n r τ γ a b c t
    simp only [fix, Prog.via, Prog.run, E_bind]
    rw [E_comm]
    exact E_add_le d (p0 n) fun x hx => ih x n r τ γ (fun e => a e x hx) (b x hx) c t
  | ask q k ih =>
    intro n r τ γ a b c t
    cases q with
    | inr j =>
      have b1 : 1 ≤ r := b.1
      simp only [fix, Prog.via, answer, Prog.bind, Prog.run, E_bind] at a ⊢
      cases h : look τ.2 j with
      | some s =>
        rw [E_lazy_some h]
        simp only [show ∀ e, over τ.2 e j = s from fun e => by simp [over, h]] at a ⊢
        exact ih _ n _ τ γ a (b.2 _) (by omega) t
      | none =>
        have o : ∀ s e, over ((j, s) :: τ.2) e j = s := fun s e => by simp [over, look]
        rw [E_lazy_none h, Signer.Lazy.unif_again j]
        simp only [over_set _ h, o]
        refine E_add_le _ (p0 n) fun s _ => ih _ n (r - 1) (τ.1, (j, s) :: τ.2) γ (fun e => ?_) (b.2 _) (by simp only [List.length_cons]; omega)
          ⟨fun x y p u v => ?_, t.2⟩
        · have := a (setAt e j s)
          rwa [over_set _ h, o] at this
        · obtain ⟨c, s', w1, w2, w3⟩ := t.1 x y p u v
          exact ⟨c, s', w1, keep s h w2, w3⟩
    | inl x =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := (a fun _ _ => 0).1; omega⟩
      have a' : ∀ y e, (fix (over τ.2 e) (k (.inl y))).Budget (fun _ => 1) m := fun y e => (a e).2 y
      have b' : ∀ y, (k (.inl y)).Budget isRead r := fun y => b.2 _
      rw [Rat.natCast_add]
      simp only [fix, Prog.via, answer, Prog.bind, Prog.run, E_bind]
      cases h : look τ.1 x with
      | some y =>
        simp only [E_lazy_some h, Prog.bind]
        exact ar2 (ih _ m r τ γ (a' y) (b' y) (by omega) t) δ0
      | none =>
        simp only [E_lazy_none h]
        rw [E_comm]
        have z := hit τ.2
        have l : (τ.2.length : Rat) * ((card Key : Nat) : Rat)⁻¹ ≤ L * ((card Key : Nat) : Rat)⁻¹ :=
          Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (by omega)) ε0
        refine Rat.le_trans (E_add_le (g := fun y => _ + ind (look τ.2 (cut y)).isSome) _ (p0 m) fun y _ => ?_) 
          (by rw [E_add]; exact ar3 z l)
        cases hp : parse x with
        | none =>
          simp only [Prog.bind]
          exact ar4 (ih (.inl y) m r ((x, y) :: τ.1, τ.2) γ (a' y) (b' y) (by dsimp only; omega)
            ⟨fun x' y' p u v => t.1 x' y' p (by rwa [look, if_neg fun e => by rw [← e, hp] at v; cases v] at u) v,
              fun x' p v u => t.2 x' p v (rest u).2⟩) (ind_nonneg _)
        | some p =>
          cases hk : look τ.2 (cut y) with
          | some s =>
            refine Rat.le_trans (E_le_const _ (by decide) fun e _ => E_le_const _ (c := 1) (by decide) fun _ _ => g1 ..) ?_
            simp only [Option.isSome_some, ind_true]
            exact ar5 (E_nonneg _ fun _ => g0 ..) (p0 m)
          | none =>
            have hγ := t.2 x p hp h
            simp only [Prog.bind, Prog.run, E_bind, E_lazy_none hγ, Option.isSome_none, ind_false, Rat.add_zero]
            rw [Signer.Lazy.unif_again (cut y), ← replant_law, E_comm]
            simp only [over_set _ hk]
            refine E_add_le _ (p0 m) fun c _ => E_add_le _ (p0 m) fun s _ =>
              ih _ m r ((x, y) :: τ.1, (cut y, replant s c) :: τ.2) ((p, c) :: γ) (fun e => ?_) (b' y)
                (by simp only [List.length_cons]; omega) ⟨fun x' y' p' u v => ?_, fun x' p' v u => ?_⟩
            · have := a' y (setAt e (cut y) (replant s c))
              rwa [over_set _ hk] at this
            · by_cases e : x = x'
              · rw [look, if_pos e] at u
                cases u
                rw [← e, hp] at v
                cases v
                exact ⟨c, _, if_pos rfl, if_pos rfl, fun f => replant_chal ((replant_fills ..).1 f) c⟩
              · rw [look, if_neg e] at u
                obtain ⟨c', s', w1, w2, w3⟩ := t.1 x' y' p' u v
                exact ⟨c', s', keep c hγ w1, keep _ hk w2, w3⟩
            · rw [look, if_neg fun e : p = p' => (rest u).1 (parse_inj hp (by rw [e]; exact v))]
              exact t.2 x' p' v (rest u).2

theorem answer_budget (T : Skel.Reads Key Str Bytes Y α) : ∀ n τ, (∀ e, (fix (over τ.2 e) T).Budget (fun _ => 1) n) →
    (T.via answer τ).Budget (fun _ => 1) n := by
  induction T with
  | ret a => exact fun _ _ _ => trivial
  | coin d k ih => exact fun n τ a x hx => ih x n τ fun e => a e x hx
  | ask q k ih =>
    intro n τ a
    cases q with
    | inr j =>
      simp only [fix, Prog.via, answer, Prog.bind] at a ⊢
      intro r hr
      cases h : look τ.2 j with
      | some s =>
        rw [lazy, h] at hr
        cases supp_pure hr
        exact ih _ n τ fun e => by have := a e; rwa [show over τ.2 e j = s by simp [over, h]] at this
      | none =>
        rw [lazy, h] at hr
        obtain ⟨s, -, rfl⟩ := supp_map hr
        refine ih _ n (τ.1, (j, s) :: τ.2) fun e => ?_
        have := a (setAt e j s)
        rwa [over_set _ h, show over ((j, s) :: τ.2) e j = s by simp [over, look]] at this
    | inl x =>
      have n1 : 1 ≤ n := (a fun _ _ => 0).1
      simp only [Prog.via, answer, Prog.bind]
      intro r _
      dsimp only
      split
      · next hk =>
        refine ⟨n1, fun c s _ => ih _ _ (r.2, _) fun e => ?_⟩
        have := (a (setAt e (cut r.1) (replant s c))).2 r.1
        rwa [over_set _ hk] at this
      · exact (ih _ _ (r.2, τ.2) fun e => (a e).2 r.1).mono (Nat.sub_le ..)
theorem judge {ζ : Nat} (hζ : 1 ≤ ζ) (A : Wide) : ∃ V : Sol → Table Pt Ball → Rat, (∀ x γ, 0 ≤ V x γ) ∧
    (∀ (P : Prog Pt Ball α) (f : α → Sol), wins ζ A (P.bind fun r => finish (f r)) = (P.run (lazy (univ Ball)) []).E fun r => V (f r.1) r.2) ∧
    ∀ x γ c, look γ (point x.μ x.w1) = some c → Good ζ (left A) (right A) c.poly x → V x γ = 1 := by
  refine ⟨fun x γ => ((finish x).run (lazy (univ Ball)) γ).E _, ?_, fun P f => by
    simp only [wins, Prog.out, Dist.Pr, E_map, E_bind, E_pure, id, Prog.E_run_bind]; rfl, fun x γ c h k => ?_⟩
  · exact fun _ _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  · obtain ⟨e, h1, h2⟩ := finish_ok hζ k
    simp only [finish, Prog.run, E_bind, E_pure, E_lazy_some h, e]
    exact congrArg ind (decide_eq_true ⟨h1, h2⟩)
theorem lazy_look {X Z : Type} [DecidableEq X] {u : List Z} {τ : Table X Z} {x : X} {r} (h : (lazy u τ x).Supp r) : look r.2 x = some r.1 := by
  cases z : look τ x with
  | some s => rw [lazy, z] at h; cases supp_pure h; exact z
  | none => rw [lazy, z] at h; obtain ⟨s, -, rfl⟩ := supp_map h; exact if_pos rfl
attribute [local irreducible] unifT pay wins Problems.matLaw Problems.flatT variant succ left right input lazy
variable {B : Reader} {q r : Nat} (hq : ∀ sb M t, (fix sb (B M t)).Budget (fun _ => 1) q)
include hq
theorem longer (M t e) : (fix (over [] e) ((B M t).bind fun x => (up (askH (input x))).map (x, ·))).Budget (fun _ => 1) (q + 1) := by
  rw [fix_bind]
  exact (hq _ M t).bind fun x => by rw [fix_map, fix_up]; exact ⟨Nat.le_refl 1, fun _ => trivial⟩
theorem direct_budget (A : Wide) : (direct B A).Budget (fun _ => 1) (q + 2) :=
  (answer_budget _ _ ([], []) (longer hq _ _)).bind (m := 1) fun _ => ⟨Nat.le_refl 1, fun _ => trivial⟩
theorem on_matrix (hr : ∀ M t, (B M t).Budget isRead r) (A : Wide) :
    (unifT Sb).E (fun sb => pay (fix sb (B (left A) (right A))) (full zeta (left A) (right A) · · sb)) ≤
      1 * wins zeta A (direct B A) + (q + 1 : Nat) * ((q + 1 + r : Nat) * ((card Key : Nat) : Rat)⁻¹) := by
  obtain ⟨V, v0, v1, v2⟩ := judge (α := (Sol × Y) × Table Bytes Y × Table Key Str) (ζ := zeta) (by decide) A
  rw [Rat.one_mul, direct, v1 _ (·.1.1)]
  have c := couple (fun (a : Sol × Y) τ e => if look τ (input a.1) = some a.2 then full zeta (left A) (right A) a.1 a.2 e else 0)
    (fun a => V a.1) (fun a τ e => by split; exact ind_le_one _; decide) (fun _ => v0 _) (fun a τ γ e t => by
      split
      · next h =>
        unfold full
        by_cases w : Fills (over τ.2 e (cut a.2)) ∧ Good zeta (left A) (right A) (chal (over τ.2 e (cut a.2))) a.1
        · obtain ⟨c, s, w1, w2, w3⟩ := t.1 _ _ _ h (parse_input (by unfold Good at w; exact w.2.1))
          have z : over τ.2 e (cut a.2) = s := by simp [over, w2]
          rw [z] at w
          rw [v2 _ _ c w1 (w3 w.1 ▸ w.2)]
          exact ind_le_one _
        · rw [decide_eq_false w]; exact v0 ..
      · exact v0 ..) (q + 1 + r) _ (q + 1) r ([], []) [] (longer hq (left A) (right A))
    ((hr _ _).bind (m := 0) fun x => Orc.budget_map (up_free _ fun _ => rfl) _) (by simp) ⟨nofun, fun _ _ _ _ => rfl⟩
  refine Rat.le_trans (E_mono _ fun e => le_of_eq' ?_) c
  rw [show over [] e = e from rfl]
  simp only [fix_bind, fix_map, fix_up, askH, pay, Prog.E_run_bind, Prog.E_run_map, Prog.run, E_bind, E_pure]
  exact E_congr _ fun p => E_congr_supp fun s hs => (if_pos (lazy_look hs)).symm
/-- **The step without a factor.** -/
theorem direct_le (hr : ∀ M t, (B M t).Budget isRead r) :
    succSTM (fun sb M t => fix sb (B M t)) ≤ succ zeta (direct B) + lossD q r := by
  have q0 : (0 : Rat) ≤ (q : Rat) + 1 := Rat.add_nonneg Rat.natCast_nonneg (by decide)
  have a := assemble (ζ := zeta) (F := 1) (fun sb M t => fix sb (B M t)) (fun A => wins zeta A (direct B A))
    (b := (q + 1 : Nat) * ((q + 1 + r : Nat) * ((card Key : Nat) : Rat)⁻¹)) (Rat.mul_nonneg q0 (by decide +kernel))
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (inv_nonneg' Rat.natCast_nonneg)))
    (fun M t => out_le q0 fun sb => pay_rareC (hq sb M t) _ Rat.le_refl) (on_matrix hq hr)
  rw [succSTM_eq]
  refine Rat.le_trans a ?_
  rw [Rat.one_mul, ← succ_eq zeta (direct B), lossD, Rat.div_def, Rat.natCast_add, Rat.natCast_add, Rat.natCast_add]
  refine Rat.add_le_add_left.2 ?_
  rw [loss, Rat.div_def, Rat.div_def]
  exact (fun {q r δ ε : Rat} (h : 0 ≤ δ) => show (q + 1) * (1 * δ) + (q + (1 : Nat)) * ((q + (1 : Nat) + r) * ε) ≤
    (q + 2) * δ + (q + 1) * (q + r + 1) * ε by simp only [Rat.natCast_ofNat]; grind) (inv_nonneg' (Rat.pow_nonneg (show (0 : Rat) ≤ 2 by decide)))
end MlDsa.Target.Dir

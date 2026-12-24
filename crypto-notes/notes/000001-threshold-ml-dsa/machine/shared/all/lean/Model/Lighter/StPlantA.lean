import Model.Lighter.StDef
import Model.Lighter.Ana
import Model.Lighter.GaPlant
import Model.Lighter.GaColl
/-! The points of one phase are fresh but with a small chance. -/
namespace Lighter.Layer
open Skel Sig E2E Classical
open Skel.Dist Skel.Prog
variable {K : Layer} {sb : Ball} {A : Mat}
attribute [local irreducible] unif
namespace Sp
theorem cand_inj (hL : K.toLevel.Ok) {w w' : Vq} {ν ν' : Nat} (h : K.enc (K.cand A w ν) = K.enc (K.cand A w' ν')) :
    ∀ n, n < K.d2 → K.cand A w ν n = K.cand A w' ν' n := by
  obtain ⟨_, _, _, _, _, _, _, g⟩ := hL
  rcases g with ⟨g, _⟩ | g
  · have hm : K.m = 16 := by unfold Level.m; rw [g]
    refine Ent.enc_inj K.toLevel (b := 4) (by rw [hm]; decide +kernel) (fun n => ?_) (fun n => ?_) h
    · have := Ent.cand_lt (K := K) (A := A) (by omega) w ν n; omega
    · have := Ent.cand_lt (K := K) (A := A) (by omega) w' ν' n; omega
  · have hm : K.m = 44 := by unfold Level.m; rw [g]
    refine Ent.enc_inj K.toLevel (b := 6) (by rw [hm]; decide +kernel) (fun n => ?_) (fun n => ?_) h
    · have := Ent.cand_lt (K := K) (A := A) (by omega) w ν n; omega
    · have := Ent.cand_lt (K := K) (A := A) (by omega) w' ν' n; omega
theorem nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, g => by
    have h' := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨fun m => ?_, nodup_map h'.2 fun x hx y hy => g x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 m
    exact h'.1 (g b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e ▸ hb)
theorem points_ok (hK : K.Fit) (hF : K.Full) (hL : K.toLevel.Ok) (hA : K.Apart A) (μ : Y) (w : Vq) :
    (K.points A μ w).Nodup ∧ (K.points A μ w).length = 32 :=
  ⟨nodup_map (hF.2 A w).2 fun a ha b hb e => hA w a b ((hK.2 A w).2 a ha) ((hK.2 A w).2 b hb) (cand_inj hL (List.append_cancel_left e)),
    by unfold points; rw [List.length_map]; exact (hF.2 A w).1⟩
theorem one_point (hK : K.Fit) (hL : K.toLevel.Ok) (hU : K.Uniq A) (μ : Y) (w : Vq) (x : Bytes) :
    (unif (MM.univ Y)).E (fun d => ind (decide (x ∈ K.pointsAt A μ w d))) ≤ 1 / 2 ^ 512 := by
  by_cases h : ∃ d, x ∈ K.pointsAt A μ w d
  · obtain ⟨d0, h0⟩ := h
    refine Rat.le_trans (E_mono _ fun d => ?_) (PF.y_point d0)
    by_cases hd : x ∈ K.pointsAt A μ w d
    · obtain ⟨ν, hν, e⟩ := List.mem_map.1 hd
      obtain ⟨ν', hν', e'⟩ := List.mem_map.1 h0
      have := hU w d d0 ν ν' ((hK.2 A _).2 ν hν) ((hK.2 A _).2 ν' hν') (cand_inj hL (List.append_cancel_left (e.trans e'.symm)))
      subst this
      simp [ind, hd]
    · rw [decide_eq_false hd]; exact ind_nonneg _
  · exact E_le_const _ p512 fun d _ => by rw [decide_eq_false fun g => h ⟨d, g⟩]; exact p512
theorem hit (hK : K.Fit) (hL : K.toLevel.Ok) (hU : K.Uniq A) (μ : Y) (w : Vq) (τ : Table Bytes Y) :
    (unif (MM.univ Y)).E (fun d => ind ((K.pointsAt A μ w d).any fun x => (look τ x).isSome)) ≤ (τ.length : Rat) * (1 / 2 ^ 512) := by
  refine Rat.le_trans (E_le_lsum_of_cover _ τ (h := fun e d => ind (decide (e.1 ∈ K.pointsAt A μ w d))) fun d _ => ?_) ?_
  · cases g : (K.pointsAt A μ w d).any fun x => (look τ x).isSome with
    | false => exact lsum_nonneg fun _ _ => ind_nonneg _
    | true =>
      obtain ⟨x, hx, g⟩ := List.any_eq_true.1 g
      obtain ⟨e, he, rfl⟩ := look_ne_none (τ := τ) (x := x) (fun z => by rw [z] at g; cases g)
      refine Rat.le_trans ?_ (le_lsum_of_mem (fun _ _ => ind_nonneg _) he)
      rw [decide_eq_true hx]; exact Rat.le_refl
  · exact Rat.le_trans (lsum_le (g := fun _ => 1 / 2 ^ 512) fun e _ => one_point hK hL hU μ w e.1) (le_of_eq' (lsum_const _ _))
theorem plant_length : ∀ (l : List Bytes) (ys : List Y) (τ : Table Bytes Y), (plant l ys τ).length ≤ τ.length + l.length
  | [], _, _ => by simp [plant]
  | _ :: _, [], _ => by simp [plant]
  | x :: l, y :: ys, τ => by
    rw [plant]
    refine Nat.le_trans (plant_length l ys _) ?_
    split <;> simp <;> omega
theorem ar {a b c h p : Rat} {n Z t : Nat} (hp : 0 ≤ p) (h1 : a ≤ b + ((n * Z : Nat) : Rat) * p + h) (h2 : h ≤ (t : Rat) * p) (h3 : t ≤ Z) (e : b = c) :
    a ≤ c + (((n + 1) * Z : Nat) : Rat) * p := by
  have := Pl.cast_key (a := n * Z) (b := t) (c := (n + 1) * Z) hp (by rw [Nat.add_mul]; omega)
  grind
theorem choose_close (hK : K.Fit) (hF : K.Full) (hL : K.toLevel.Ok) (hU : K.Uniq A) (hA : K.Apart A) (μ : Y) (Z : Nat) :
    ∀ (ws : List Vq) (τ : Table Bytes Y), τ.length + 32 * ws.length ≤ Z →
      Close (((ws.length * Z : Nat) : Rat) * (1 / 2 ^ 512)) ((K.choose sb A μ ws).run (lazy (MM.univ Y)) τ) (K.chooseP sb A μ ws τ)
  | [], τ, _ => (Close.refl _).mono (Rat.mul_nonneg Rat.natCast_nonneg p512)
  | w :: l, τ, h => by
    intro g hg
    have c0 : (0 : Rat) ≤ ((l.length * Z : Nat) : Rat) * (1 / 2 ^ 512) := Rat.mul_nonneg Rat.natCast_nonneg p512
    simp only [List.length_cons] at h ⊢
    refine ar p512 (b := (K.chooseP sb A μ (w :: l) τ).E g) ?_ (hit hK hL hU μ w τ) (by omega) rfl
    have key : ∀ d, ((((hashAll (K.pointsAt A μ w d)).bind fun ys => (K.choose sb A μ l).map
          ((d, if (K.pointsAt A μ w d).Nodup then K.select sb ys else none) :: ·))).run (lazy (MM.univ Y)) τ).E g ≤
        ((if (K.pointsAt A μ w d).any fun x => (look τ x).isSome then Dist.zero else ysLaw.bind fun ys =>
          (K.chooseP sb A μ l (plant (K.pointsAt A μ w d) ys τ)).map fun r => ((d, K.select sb ys) :: r.1, r.2)).E g
          + ((l.length * Z : Nat) : Rat) * (1 / 2 ^ 512)) + ind ((K.pointsAt A μ w d).any fun x => (look τ x).isSome) := fun d => by
      obtain ⟨hn, h32⟩ : (K.pointsAt A μ w d).Nodup ∧ (K.pointsAt A μ w d).length = 32 := points_ok hK hF hL hA μ _
      generalize K.pointsAt A μ w d = pts at hn h32
      cases e : pts.any fun x => (look τ x).isSome with
      | true =>
        have := E_test_le_one (((hashAll pts).bind fun ys => (K.choose sb A μ l).map
          ((d, if pts.Nodup then K.select sb ys else none) :: ·)).run (lazy (MM.univ Y)) τ) hg
        simp only [if_true, E_zero_dist, ind_true]
        grind
      | false =>
        simp only [Bool.false_eq_true, if_false, ind_false, Rat.add_zero, E_bind, E_map, E_run_bind, E_run_map, hn, if_true]
        rw [Pl.hash_eq pts 32 τ (fun u t => ((K.choose sb A μ l).run (lazy (MM.univ Y)) t).E fun r => g ((d, K.select sb u) :: r.1, r.2)) (by omega)]
        have a : (iid (unif (MM.univ Y)) 32).E (fun ys => ((K.choose sb A μ l).run (lazy (MM.univ Y)) (plant pts ys τ)).E
              fun r => g ((d, K.select sb (Pl.vals pts ys τ)) :: r.1, r.2)) ≤
            (iid (unif (MM.univ Y)) 32).E fun ys => (K.chooseP sb A μ l (plant pts ys τ)).E (fun r => g ((d, K.select sb ys) :: r.1, r.2))
              + ((l.length * Z : Nat) : Rat) * (1 / 2 ^ 512) := E_mono_supp fun ys hy => by
          rw [Pl.vals_take pts ys τ hn fun z hz => by
            have := List.any_eq_false.1 e z hz
            cases g : look τ z with
            | none => rfl
            | some _ => rw [g] at this; simp at this]
          rw [h32, ← iid_length _ _ hy, List.take_length]
          have := plant_length pts ys τ
          exact choose_close hK hF hL hU hA μ Z l _ (by omega) _ fun r => hg _
        rw [E_add, PF.E_one (Pl.iid_mass Pl.uY_mass 32)] at a
        exact a
    have b := E_mono (unif (MM.univ Y)) key
    rw [E_add, E_add, PF.E_one Pl.uY_mass] at b
    simp only [chooseP, choose, run, E_bind]
    exact b
theorem choose_budget (hK : K.Fit) (μ : Y) : ∀ ws : List Vq, Budget (fun _ => 1) (K.choose sb A μ ws) (32 * ws.length)
  | [] => trivial
  | w :: l => fun d _ => by
    have h3 : (K.pointsAt A μ w d).length ≤ 32 := by unfold pointsAt points; rw [List.length_map]; exact (hK.2 A _).1
    have hm : ∀ f : List (Y × Option Two) → List (Y × Option Two), Budget (fun _ => 1) ((K.choose sb A μ l).map f) (32 * l.length) :=
      fun f => (choose_budget hK μ l).bind (m := 0) fun _ => trivial
    refine ((Pl.hash_budget (K.pointsAt A μ w d)).bind (m := 32 * l.length) fun _ => hm _).mono ?_
    simp only [List.length_cons]; omega
end Sp
end Lighter.Layer

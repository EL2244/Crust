import Signer.ProgHopA
/-! From real attempts to simulated attempts that program H, for any requests and any final test. -/
namespace MlDsa.Signer.Hop
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y Mat tOf unifT)
open Quant (Draw)
variable {G : Reg XQ Y} {α : Type}

/-- The final test reads the oracle through the programmed entries. -/
noncomputable def judged (fin : α → List (Req × View) → Orc Bool) (r : α × Book) : Orc Bool :=
  Cover.subst r.2.read (fin r.1 (r.2.map (·.1)))

section
variable {A : Mat} {δ : Rat} (hδ : Spread δ A) (chal : Y → Sig.NP Int) (hc : ∀ y, ∃ n : Nat, n ≤ 60 ∧ Sig.IsChallenge n (chal y))
  {s : Nat → Int} (hs : Problems.Short s) (fin : α → List (Req × View) → Orc Bool)
theorem hyb_ask (t) (i : Nat) (q : Low) (k : LowAns → QP G Low LowAns α) (w : HSt) : hybGame A chal s t fin i (.ask q k) w =
    (QP.ofProg (hyb A chal s t i w q)).bind fun r => hybGame A chal s t fin i (k r.1) r.2 := by
  unfold hybGame
  rw [QP.via, QP.bind_assoc]
theorem real_w1 (r m y) : (realView A chal s r m y).w1 = high (commitment A r m) := rfl
theorem real_y (r m y) : (realView A chal s r m y).y = y := rfl
theorem pass_num {x u d h e n p : Rat} (f2 : x ≤ u + d) (f3 : d ≤ e * n) (c : h ≤ n * p) : x + h ≤ u + (e + p) * n := by grind
theorem fill_one (x : XQ) (F : Table XQ Y → Rat) : (fill uY [x] []).E F = (unifT Y).E fun y => F [(x, y)] := by
  simp only [fill, lazy, look, E_bind, E_map, E_pure]; rfl
attribute [local irreducible] maskLaw simView realView fill unifT
include hδ hc hs
/-- The attempt number l.length, real on a new value against simulated. -/
theorem one_pass (l : Book) (r : Req) (k : LowAns → QP G Low LowAns α) (h : XQ → Y) (w : G.V) :
    maskLaw.E (fun m => (fill uY [maskPt A r m] []).E fun u => ev (over u h) ind
      ((QP.ofProg ((l.read (maskPt A r m)).map fun Y => ((.inr (realView A chal s r m Y) : LowAns),
          ((l, [(r, realView A chal s r m Y)]) : HSt)))).bind fun x => hybGame A chal s (tOf A s) fin l.length (k x.1) x.2) w) ≤
      ev h ind (hybGame A chal s (tOf A s) fin (l.length + 1) (.ask (.inr r) k) (l, [])) w +
        (δ + l.length * ((1 + δ) / 2 ^ 6143)) * G.nrm w := by
  have n0 := G.nrm_nonneg w
  let F : View → Rat := fun v => if (look l.ov (hpt (r.μ ++ v.w1))).isSome then 0 else
    ev (over [(hpt (r.μ ++ v.w1), v.y)] h) ind (hybGame A chal s (tOf A s) fin l.length (k (.inr v)) (l, [(r, v)])) w
  have hF : ∀ v, 0 ≤ F v ∧ F v ≤ G.nrm w := fun v => by
    unfold F
    split
    · exact ⟨Rat.le_refl, n0⟩
    · exact ⟨ev_nonneg _ ind_nonneg _ _, ev_le _ (test_ind id) _ _⟩
  have a : ∀ m y, ev (over [(maskPt A r m, y)] h) ind
      ((QP.ofProg ((l.read (maskPt A r m)).map fun Y => ((.inr (realView A chal s r m Y) : LowAns),
          ((l, [(r, realView A chal s r m Y)]) : HSt)))).bind fun x => hybGame A chal s (tOf A s) fin l.length (k x.1) x.2) w ≤
      F (realView A chal s r m y) + G.nrm w * ind (look l.ov (maskPt A r m)).isSome := fun m y => by
    cases e : look l.ov (maskPt A r m) with
    | some y' =>
      have b := ev_le (over [(maskPt A r m, y)] h) (test_ind id) ((QP.ofProg ((l.read (maskPt A r m)).map fun Y =>
        ((.inr (realView A chal s r m Y) : LowAns), ((l, [(r, realView A chal s r m Y)]) : HSt)))).bind
          fun x => hybGame A chal s (tOf A s) fin l.length (k x.1) x.2) w
      have c := (hF (realView A chal s r m y)).1
      refine Rat.le_trans b ?_
      show _ ≤ _ + G.nrm w * 1
      grind
    | none =>
      have o : over l.ov (over [(maskPt A r m, y)] h) (maskPt A r m) = y := by
        unfold over; rw [e, look_cons', if_pos rfl]; rfl
      have e' : look l.ov (hpt (r.μ ++ (realView A chal s r m y).w1)) = none := by rw [real_w1]; exact e
      rw [ev_ofProg_bind, pv_read_map, o]
      unfold F
      rw [e']
      show _ ≤ _ + G.nrm w * 0
      rw [Rat.mul_zero, Rat.add_zero, real_w1, real_y]
      exact Rat.le_refl
  have b : ∀ y, maskLaw.E (fun m => F (realView A chal s r m y)) ≤ (simView A chal (tOf A s) r y).E (fun x =>
      ev h ind (hybGame A chal s (tOf A s) fin (l.length + 1) (k (.inr x.1)) (((r, x.1), x.2) :: l, [])) w) + δ * G.nrm w := fun y => by
    have c := close_scale (hδ.close chal s r y hs (hc y)) n0 F hF
    rw [E_map, E_map] at c
    refine Rat.le_trans c (Rat.add_le_add_right.2 (E_mono _ fun x => ?_))
    unfold F
    cases e : look l.ov (hpt (r.μ ++ x.1.w1)) with
    | some y' => exact ev_nonneg _ ind_nonneg _ _
    | none => exact shift_le A chal s _ fin l (r, x.1) x.2 e h _ w
  have c := Rat.mul_le_mul_of_nonneg_left (hit_le maskLaw (maskPt A r) (maskPt_le A hδ r) l.ov) n0
  have len : l.ov.length = l.length := List.length_map ..
  have e : ev h ind (hybGame A chal s (tOf A s) fin (l.length + 1) (.ask (.inr r) k) (l, [])) w = (unifT Y).E fun y =>
      (simView A chal (tOf A s) r y).E fun x =>
        ev h ind (hybGame A chal s (tOf A s) fin (l.length + 1) (k (.inr x.1)) (((r, x.1), x.2) :: l, [])) w := by
    rw [hyb_ask, ev_ofProg_bind]
    simp only [hyb, Nat.lt_succ_self, if_true]
    rfl
  have d0 := Rat.mul_nonneg hδ.nonneg n0
  have hit0 : ∀ m, 0 ≤ G.nrm w * ind (look l.ov (maskPt A r m)).isSome := fun m => Rat.mul_nonneg n0 (ind_nonneg _)
  have f1 : maskLaw.E (fun m => (unifT Y).E fun y => F (realView A chal s r m y) + G.nrm w * ind (look l.ov (maskPt A r m)).isSome) ≤
      maskLaw.E fun m => (unifT Y).E (fun y => F (realView A chal s r m y)) + G.nrm w * ind (look l.ov (maskPt A r m)).isSome :=
    E_mono _ fun m => by
      rw [E_add]
      exact Rat.add_le_add_left.2 (E_le_const _ (hit0 m) fun _ _ => Rat.le_refl)
  have f2 := E_mono (unifT Y) b
  rw [E_add] at f2
  have f3 := E_le_const (unifT Y) (f := fun _ => δ * G.nrm w) d0 fun _ _ => Rat.le_refl
  rw [E_add, E_mul_left, E_comm maskLaw (unifT Y) fun m y => F (realView A chal s r m y)] at f1
  rw [e]
  refine Rat.le_trans (E_mono maskLaw fun m => ?_) (Rat.le_trans f1 ?_)
  · rw [fill_one]
    exact E_mono (unifT Y) (a m)
  rw [len] at c
  exact pass_num f2 f3 c

theorem draw_hyb (i : Nat) (B : QP G Low LowAns α) {d : Nat} (hd : B.Budget Low.isXof 1 d) (l : Book) (hl : l.length ≤ i) :
    Draw uY ((1 + δ) / 2 ^ 6143) 1 1 (δ + i * ((1 + δ) / 2 ^ 6143)) d
      (hybGame A chal s (tOf A s) fin i B (l, [])) (hybGame A chal s (tOf A s) fin (i + 1) B (l, [])) := by
  have π0 : 0 ≤ (1 + δ) / 2 ^ 6143 := Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (hδ.entropy ⟨[], [], 0⟩ [])
  have κ0 : 0 ≤ δ + i * ((1 + δ) / 2 ^ 6143) := Rat.add_nonneg hδ.nonneg (Rat.mul_nonneg Rat.natCast_nonneg π0)
  induction B generalizing l d with
  | ret x =>
    refine .done fun h w => ?_
    have := Rat.mul_nonneg κ0 (G.nrm_nonneg w)
    show ev h ind _ w ≤ 1 * ev h ind (hybGame A chal s (tOf A s) fin i (.ret x) (l, [])) w + _
    grind
  | ask q k ih =>
    rw [hyb_ask]
    cases q with
    | inl p =>
      rw [hyb_ask]
      have e : d = 1 + (d - 1) := by have : 1 ≤ d := hd.1; omega
      rw [e]
      refine Draw.step (p := fun x : LowAns × HSt => x.2 = (l, [])) (budget_read l p _) (fun h g g' hg => ?_) fun x hx => ?_
      · simp only [hyb, pv_read_map]; exact hg _ rfl
      · rw [hx]; exact ih _ (hd.2 _) l hl
    | inr r =>
      by_cases c : l.length < i
      · rw [hyb_ask]
        simp only [hyb, if_pos c, if_pos (Nat.lt_succ_of_lt c)]
        exact .coin _ fun y _ => .coin _ fun x _ => ih _ (hd.2 _) _ c
      · obtain rfl : i = l.length := by omega
        simp only [hyb, if_neg c]
        refine .draw maskLaw (fun m => [maskPt A r m]) (fun _ _ => Nat.le_refl 1) (fun x => ?_) fun h w => ?_
        · refine Rat.le_trans (le_of_eq' (E_congr _ fun m => ?_)) (maskPt_le A hδ r x)
          simp only [List.mem_singleton, eq_comm]
        · rw [Rat.one_mul]
          exact one_pass hδ chal hc hs fin l r k h w
  | coin e k ih => exact .coin e fun b hb => ih b (hd b hb) l hl
  | meas I k ih => exact .meas I fun o => ih o (hd o) l hl
  | qry u k ih =>
    have e : d = (d - 1) + 1 := by have : 1 ≤ d := hd.1; omega
    rw [e]
    exact .qry _ (ih hd.2 l hl)
end

theorem hop_num {a b δ i N d η π : Rat} (hδ : 0 ≤ δ) (hb : b ≤ 1) (hi : i ≤ N) (i0 : 0 ≤ i) (d0 : 0 ≤ d) (hη : 0 < η) (π0 : 0 ≤ π)
    (h1 : (1 + η) * π ≤ η) (h2 : (1 + η⁻¹) * (4 * π) ≤ η)
    (h : a ≤ (1 + η) * (1 * b + (δ + i * ((1 + δ) * π))) + (1 + η⁻¹) * (4 * 1 * d * ((1 + δ) * π))) :
    a ≤ b + (δ + (1 + δ) * (N + d + 1) * η) := by
  have P : 0 ≤ 1 + δ := by grind
  have a1 := Rat.mul_le_mul_of_nonneg_left hb (Rat.le_of_lt hη)
  have a2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg i0 P)
  have a3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg d0 P)
  have a4 := Rat.mul_le_mul_of_nonneg_left hi (Rat.mul_nonneg P (Rat.le_of_lt hη))
  generalize η⁻¹ = j at *
  grind
theorem steps_le {F : Nat → Rat} {e : Rat} : ∀ n, (∀ i, i < n → F i ≤ F (i + 1) + e) → F 0 ≤ F n + n * e
  | 0, _ => by rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]
  | n + 1, h => by
    have a := steps_le n fun i hi => h i (by omega)
    have b := h n (by omega)
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    grind

theorem prog_le {A : Mat} {δ : Rat} (hδ : Spread δ A) (chal : Y → Sig.NP Int) (hc : ∀ y, ∃ n : Nat, n ≤ 60 ∧ Sig.IsChallenge n (chal y))
    {s : Nat → Int} (hs : Problems.Short s) (B : QP G Low LowAns α) (fin : α → List (Req × View) → Orc Bool) {N d : Nat}
    (hN : B.Budget Low.isReq 0 N) (hd : B.Budget Low.isXof 1 d) :
    val uY [] ((B.via (realStep A chal s) (fun _ => []) []).bind fun r => .ofProg (fin r.1 r.2)) ≤
      val uY [] ((B.via (simStep A chal (tOf A s)) Book.ov []).bind fun r => .ofProg (judged fin r)) +
        N * (δ + (1 + δ) * ((N + d + 1 : Nat) : Rat) / 2 ^ 1000) := by
  have π0 : 0 ≤ (1 + δ) / 2 ^ 6143 := Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (hδ.entropy ⟨[], [], 0⟩ [])
  have a := Quant.val_le (a := 1) (κ := 0) full_uY (by decide) (T' := hybGame A chal s (tOf A s) fin 0 B ([], []))
    (T := (B.via (realStep A chal s) (fun _ => []) []).bind fun r => .ofProg (fin r.1 r.2)) fun h => by
    have := real_le_hyb A chal s (tOf A s) fin B h G.v0
    rwa [Rat.one_mul, Rat.add_zero]
  have b := Quant.val_le (a := 1) (κ := 0) full_uY (by decide) (T := hybGame A chal s (tOf A s) fin N B ([], []))
    (T' := (B.via (simStep A chal (tOf A s)) Book.ov []).bind fun r => .ofProg (judged fin r)) fun h => by
    have := hyb_le_sim A chal s (tOf A s) fin B hN h G.v0
    rwa [Rat.one_mul, Rat.add_zero]
  rw [Rat.one_mul, Rat.add_zero] at a b
  have c := steps_le (F := fun i => val uY [] (hybGame A chal s (tOf A s) fin i B ([], [])))
    (e := δ + (1 + δ) * ((N : Rat) + d + 1) * (2 ^ 1000)⁻¹) N fun i hi => by
      have f := Quant.fresh full_uY (η := (2 ^ 1000)⁻¹) (by decide +kernel) π0 Rat.le_refl
        (Rat.add_nonneg hδ.nonneg (Rat.mul_nonneg Rat.natCast_nonneg π0)) (draw_hyb hδ chal hc hs fin i B hd [] (Nat.zero_le i))
      rw [Rat.div_def] at f
      exact hop_num (π := (2 ^ 6143)⁻¹) hδ.nonneg (val_le_one _ _) (Rat.natCast_le_natCast.2 (Nat.le_of_lt hi)) Rat.natCast_nonneg
        Rat.natCast_nonneg (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) f
  rw [Rat.natCast_add, Rat.natCast_add, Rat.div_def]
  exact Rat.le_trans a (Rat.le_trans c (Rat.add_le_add_right.2 b))
end MlDsa.Signer.Hop

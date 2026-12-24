import Ml87.Glaze.Centred.Proof.Plants.CommitsPlain
-- A copy of `Glaze.Centred.Proof.Plants.CommitsHide` at the constants of ML-DSA-87.
/-! # Uniform commitments: public reads, and the calls that draw a coin or a string -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Commit
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type}
variable {C : Finset (Party Γ.ρ)} {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n : Numbers} {Qr : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ}
  {ω : Hid Γ} {m m' : Mach π D R} {s s' : Held Γ} {T T' T₁ T₁' : Table π Γ R₀} {Q : ℕ}
variable {b : Notes π Γ.ρ} {o : Outer D R}

/-! ## Single calls of the safe -/
theorem val_safe {y : Chan π Γ} (h : b.Open C R₀ y) (F) :
    val (under (D := D) test C n Qr 5 z u X) early₁ (safe y) F ((b, T), o) = mean (step C 5 z u y (b, T)) fun r => F (r.1, r.2, o) := by
  rw [safe, val_call]; simp only [world, if_pos h, mean_map, Sum.elim_inr]
theorem val_pub (p : Ora₅ π Γ.ρ) (F) : val (under (D := D) test C n Qr 5 z u X) early₁ (pub p) F ((b, T), o) =
    mean (ro Low.law (.pub p) T) fun r => F (r.1, (b, r.2), o) := by
  rw [pub, val_safe (by trivial)]
  exact (mean_map ..).trans ((mean_lawWith_map ..).trans (by rw [Plants.low, lawWith_call]))
theorem val_peek (F) : val (under (D := D) test C n Qr 5 z u X) early₁ (safe .peek) F ((b, T), o) = F (shown T, (b, T), o) := by
  rw [val_safe (by trivial)]; exact mean_pure ..
theorem val_write {p : Ora₅ π Γ.ρ} (h : Loud (R₀ := 0) (.pub p)) (v F) :
    val (under (D := D) test C n Qr 5 z u X) early₁ (write p v) F ((b, T), o) = F ((), (b, update T (.pub p) (some v)), o) := by
  have op : b.Open C R₀ (.put 1 (update (fun _ => none) p (some v))) := ⟨(Tab.size_update_le ..).trans (by simp [Tab.size, Tab.dom]), fun y c => by
    obtain rfl : y = p := by_contra fun d => c (update_of_ne d ..)
    cases y <;> first | rfl | exact h.elim⟩
  have e : written (update (fun _ => none) p (some v)) T = update T (.pub p) (some v) := funext fun y => by
    cases y with
    | pub y =>
      by_cases d : y = p
      · subst d; simp [written]
      · rw [update_of_ne (by simpa using d), written, update_of_ne d]; rfl
    | _ => exact (update_of_ne (by simp) ..).symm
  rw [write, val_safe op, ← e]; exact mean_pure ..

/-! ## Guesses -/
theorem card_B32 : (Fintype.card B32 : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 ^ 32 = 2 ^ 256 by norm_num, Nat.cast_pow, Nat.cast_ofNat]
def setCoin (y : Slot Γ) (ω : Hid Γ) (c : Dig) : Hid Γ := (update ω.1 y c, ω.2)
def setString (y : Slot Γ) (ω : Hid Γ) (x : B32) : Hid Γ := (ω.1, update ω.2 y x)
theorem coin_lens (y : Slot Γ) : (∀ ω c, (setCoin y ω c).1 y = c) ∧ ∀ ω c, setCoin y (setCoin y ω c) (ω.1 y) = ω := by simp [setCoin]
theorem string_lens (y : Slot Γ) : (∀ ω c, (setString y ω c).2 y = c) ∧ ∀ ω c, setString y (setString y ω c) (ω.2 y) = ω := by simp [setString]
theorem redraw_coin (y : Slot Γ) (G) : mean (Common.unif (Hid Γ)) G = mean (Common.unif Dig) fun c => mean (Common.unif (Hid Γ)) fun ω => G (setCoin y ω c) :=
  redraw (get := (·.1 y)) (coin_lens y).1 (coin_lens y).2 G
theorem redraw_string (y : Slot Γ) (G) : mean (Common.unif (Hid Γ)) G = mean (Common.unif B32) fun c => mean (Common.unif (Hid Γ)) fun ω => G (setString y ω c) :=
  redraw (get := (·.2 y)) (string_lens y).1 (string_lens y).2 G
theorem guess_coin {S : Set (Slot Γ)} (h : S.encard ≤ Q) (c : Dig) : mean (Common.unif (Hid Γ)) (fun ω => ind (∃ y ∈ S, ω.1 y = c)) ≤ Q * ε := by
  lift S to Finset (Slot Γ) using S.toFinite
  refine (mean_ind_exists_le S _ _).trans ?_
  simp only [guess (get := fun ω : Hid Γ => ω.1 _) (coin_lens _).1 (coin_lens _).2, card_Dig, sum_const, nsmul_eq_mul]
  exact mul_le_mul_left (by simpa using h) _
theorem guess_string (y : Slot Γ) (x : B32) : mean (Common.unif (Hid Γ)) (fun ω => ind (ω.2 y = x)) = δ :=
  (guess (get := fun ω : Hid Γ => ω.2 y) (string_lens y).1 (string_lens y).2 x).trans (by rw [card_B32]; rfl)
theorem hit_string (S : Set B32) : mean (Common.unif B32) (fun x => ind (x ∈ S)) ≤ S.encard * δ := by
  obtain ⟨k, e⟩ := ENat.ne_top_iff_exists.1 S.toFinite.encard_lt_top.ne
  exact (mean_unif_set S k e.ge).trans_eq (by rw [← e, card_B32, δ, div_eq_mul_inv]; rfl)

/-! ## Public reads -/
theorem Tie.read (h : Tie ω m s T T') {p} (free : ¬ Owed ω m s p) (v) : Tie ω m s (update T p (some v)) (update T' p (some v)) := by
  refine ⟨h.same, fun y c => ?_, fun sid y c d => ?_, fun p' c => ?_⟩
  · have ne : .pub (.coin y.1 (ω.1 y)) ≠ p := fun e => free (.inl ⟨y, c, e.symm⟩)
    simpa only [update_of_ne ne] using h.coin y c
  · have ne : .pub (.commit sid y.1 (s y).op) ≠ p := fun e => free (.inr ⟨sid, y, c, d, e.symm⟩)
    simpa only [update_of_ne ne] using h.com sid y c d
  · by_cases e : p' = p
    · subst e; simp
    · simpa only [update_of_ne e] using h.rest p' c
theorem step_read {t : State π D R R₀} {p : Ora₅ π Γ.ρ} {e : ℝ≥0∞} (Bad : Hid Γ → Prop) (bad : ∀ ω s T, Tie ω t.1 s T t.2.1.2 → Owed (R₀ := R₀) ω t.1 s (.pub p) → Bad ω)
    (rare : mean (Common.unif _) (fun ω => ind (Bad ω)) ≤ e) (gr : Grows C Q 1 e t.1 t.2.1.2 t.1 t.2.1.2)
    (gr' : ∀ v, Grows C Q 1 e t.1 t.2.1.2 t.1 (update t.2.1.2 (.pub p) (some v))) {f A} (ahead : Ahead C Q 1 e t.1 t.2.1.2 f A) :
    mean (Common.unif (Hid Γ)) (fun ω => peak ω t.1 t.2.1.2 fun s T => run C test n Qr z u X ((·, lower t.1 s) <$> pub p) f ((t.2.1.1, T), t.2.2)) ≤
      run C test n Qr z u X ((·, t.1) <$> pub p) (fun r => mean (Common.unif (Hid Γ)) (A · r)) t.2 + e := by
  obtain ⟨m, ⟨b, T'⟩, o⟩ := t
  rw [run, val_mean]
  refine le_trans ?_ (add_le_add_right rare _)
  refine mean_le_add_bad _ (fun _ => peak_le fun _ _ _ => ?_) fun ω _ c => peak_le fun s T tie => ?_
  · exact val_le _ (fun _ => ind_le_one _) fun _ => ahead.1 _
  have free := mt (bad ω s T tie) c
  have same : T (.pub p) = T' (.pub p) := tie.rest _ free
  simp only [run, val_map, val_pub]
  rcases d : T (.pub p) with _ | v
  · rw [ro_none _ d, ro_none _ (same ▸ d), mean_map, mean_map]
    exact mean_mono _ fun v _ => ahead.2 ω (v, m, _, o) _ (.inr ⟨s, rfl, rfl, rfl, tie.read free v⟩) (gr' v)
  · rw [ro_some _ d, ro_some _ (same ▸ d), mean_pure, mean_pure]
    exact ahead.2 ω (v, m, _, o) _ (.inr ⟨s, rfl, rfl, rfl, tie⟩) gr
theorem one_le (x : ℝ≥0∞) {e : ℝ≥0∞} (h : e ≤ δ + 2 * Q * ε) : e ≤ x + (1 : ℕ) * (δ + 2 * Q * ε) := by simpa using h.trans le_add_self
theorem read_loud {k : ℕ} {t : State π D R R₀} (good : Good C Q k t) {p : Ora₅ π Γ.ρ} (loud : Loud (R₀ := 0) (.pub p)) : ∃ e ≤ δ + 2 * Q * ε, ∀ f A, Ahead C Q 1 e t.1 t.2.1.2 f A →
    mean (Common.unif (Hid Γ)) (fun ω => peak ω t.1 t.2.1.2 fun s T => run C test n Qr z u X ((·, lower t.1 s) <$> pub p) f ((t.2.1.1, T), t.2.2)) ≤
      run C test n Qr z u X ((·, t.1) <$> pub p) (fun r => mean (Common.unif (Hid Γ)) (A · r)) t.2 + e := by
  have ex := good.2.1
  have stay {e} (h : e ≤ δ + 2 * Q * ε) : Grows C Q 1 e t.1 t.2.1.2 t.1 t.2.1.2 := ⟨ex, le_self_add, le_self_add, add_le_add_right (by simpa using h) _⟩
  cases p with
  | coin l c =>
    have le : Q * ε ≤ δ + 2 * Q * ε := le_trans (by gcongr; rw [two_mul]; exact le_self_add) le_add_self
    refine ⟨_, le, fun f A => step_read (fun ω => ∃ y ∈ t.1.tossed, ω.1 y = c) ?_ (guess_coin (le_self_add.trans good.2.2.1) c) (stay le) fun v => ⟨ex, le_self_add, ?_, ?_⟩⟩
    · rintro ω s T - (⟨y, w, e⟩ | ⟨_, _, _, _, e⟩) <;> cases e
      exact ⟨y, w.1, rfl⟩
    · refine (Set.encard_le_encard (t := insert (l, c) (coins t.2.1.2)) fun x hx => ?_).trans (Set.encard_insert_le ..)
      by_cases d : x = (l, c)
      · exact .inl d
      · exact .inr (by simpa only [coins, Set.mem_ofPred_eq, update_of_ne (show Low.pub (.coin x.1 x.2) ≠ .pub (.coin l c) by simpa [Prod.ext_iff] using d)] using hx)
    · simpa [asks, update_of_ne] using (stay le).asks
  | commit sid l x =>
    have cs (v) : (coins (update t.2.1.2 (.pub (.commit sid l x)) (some v))).encard ≤ (coins t.2.1.2).encard + (1 : ℕ) := by simp [coins, update_of_ne]
    have other {y : Dig × Party Γ.ρ × Opened₅} (d : y ≠ (sid, l, x)) (v) :
        update t.2.1.2 (.pub (.commit sid l x)) (some v) (.pub (.commit y.1 y.2.1 y.2.2)) = t.2.1.2 (.pub (.commit y.1 y.2.1 y.2.2)) :=
      update_of_ne (by simpa [Prod.ext_iff] using d) ..
    by_cases made : t.1.made (sid, l) = none
    · refine ⟨0, zero_le, fun f A => step_read (fun _ => False) ?_ (by simp [ind]) (stay zero_le) fun v => ⟨ex, le_self_add, cs v, ?_⟩⟩
      · rintro ω s T - (⟨y, w, e⟩ | ⟨_, _, _, h, e⟩) <;> cases e
        exact nomatch made.symm.trans h.2.1
      · have : (asks t.1 (update t.2.1.2 (.pub (.commit sid l x)) (some v))).encard ≤ (asks t.1 t.2.1.2).encard + 1 :=
          (Set.encard_le_encard (t := insert (sid, l, x) (asks t.1 t.2.1.2)) fun y hy => (Classical.em _).imp_right fun d => ⟨other d v ▸ hy.1, hy.2⟩).trans (Set.encard_insert_le ..)
        rw [add_zero]
        refine (mul_le_mul_left (ENat.toENNReal_le.2 this) _).trans ?_
        simp [add_mul, mul_add, ← add_assoc]
    · refine ⟨δ, le_self_add, fun f A => step_read (fun ω => ω.2 (l, (t.1.owner (sid, l)).getD 0) = x.2.2) ?_ (guess_string ..).le (stay le_self_add)
        fun v => ⟨ex, le_self_add, cs v, le_trans ?_ (stay le_self_add).asks⟩⟩
      · rintro ω s T tie (⟨y, w, e⟩ | ⟨_, y, c, h, e⟩) <;> cases e
        rw [h.1]; exact (tie.com _ y c h).1.symm
      · gcongr
        exact fun y hy => ⟨other (y := y) (fun d => made (by subst d; exact hy.2)) v ▸ hy.1, hy.2⟩
  | _ => exact loud.elim
theorem note_loud {p : Ora₅ π Γ.ρ} (loud : Loud (R₀ := 0) (.pub p)) : m.note p = m := by cases p <;> first | rfl | exact loud.elim
theorem steps_ora {p : Ora₅ π Γ.ρ} (loud : Loud (R₀ := 0) (.pub p)) : Steps (D := D) C test U n Qr z u X Q (.ora p) := fun _ t _ good _ =>
  let ⟨e, le, h⟩ := read_loud (test := test) (n := n) (Qr := Qr) (z := z) (u := u) (X := X) good loud
  ⟨1, le_rfl, e, one_le _ le, fun f A ahead => by simpa only [go, answer, Functor.map_map, Mach.after, note_loud loud] using h f A ahead⟩
theorem steps_ora' {p : Ora₅ π Γ.ρ} (loud : Loud (R₀ := 0) (.pub p)) (i run) : Steps (D := D) C test U n Qr z u X Q (.act i run (.ora p)) := fun _ t _ good _ =>
  let ⟨e, le, h⟩ := read_loud (test := test) (n := n) (Qr := Qr) (z := z) (u := u) (X := X) good loud
  ⟨1, le_rfl, e, one_le _ le, fun f A ahead => by simpa only [go, answer, acting, Functor.map_map, Mach.after, note_loud loud] using h f A ahead⟩

end Glaze.Game.Generated.Plants.Commit

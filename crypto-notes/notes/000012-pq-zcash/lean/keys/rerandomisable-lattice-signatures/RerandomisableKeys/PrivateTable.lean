import RerandomisableKeys.SeededCoins
import RerandomisableKeys.GameProof
/-! The real game is the game on a private table, until a hidden point is read. -/
namespace EitherOrderSigning
open DecisionTreeGames Classical Function
variable {Sg : Sig} {Λ : Lay} {n : ℕ}
local notation "Nm" => Fin n × Lay.U Λ
/-- new names whose point was read before -/
noncomputable def new (sd : Fin n → Λ.Sd) (T : Nm → Val Sg Λ) (L : List Λ.Pnt) (D : List Nm) : List Nm → ℝ
  | [] => 0
  | a :: l => ind (a ∉ l ++ D ∧ (loc sd T a ∈ L ∨ ∃ b ∈ l ++ D, loc sd T b = loc sd T a)) + new sd T L D l
/-- α times the chance of a win plus β times the number of bad reads -/
noncomputable def idl (α β : ℝ) (F : Λ.Pnt → Val Sg Λ) (sd : Fin n → Λ.Sd) : AdvD Sg Λ n → (Nm → Val Sg Λ) → List Nm → List Λ.Pnt → St Sg n → ℝ
  | .hash x k, T, D, L, σ => look σ.τ x (·, none) fun v τ => idl α β F sd (k v.1) T D L { σ with τ }
  | .orc x k, T, D, L, σ => β * ind (∃ a ∈ D, a.1 ∉ σ.opened ∧ loc sd T a = x) + idl α β F sd (k (ans F sd T D σ.opened x)) T D (x :: L) σ
  | .trial i l mu u k, T, D, L, σ => β * new sd T L D (anc i u) + avg fun y =>
      look σ.τ (mu, Sg.pt l (Sg.f (Sg.sk (T (i, Λ.key)).2.2.1)) y) (·, some i) fun v τ => idl α β F sd (k (Sg.run l (T (i, Λ.key)).2.2.1 v.1 y))
        (setN T (i, u) y) (anc i u ++ D) L { σ with τ, past := update σ.past i (y :: σ.past i), called := (i, mu) :: σ.called }
  | .opn i k, T, D, L, σ => idl α β F sd (k (sd i)) T D L { σ with opened := i :: σ.opened }
  | .fin i mu w v, T, _, _, σ => α * real (fun i => (T (i, Λ.key)).2.2.1) (fun _ _ _ => 1) (.fin i mu w v) σ
theorem one_bd (s : Fin n → Sg.Sk) (A σ) : 0 ≤ real s (fun _ _ _ => 1) A σ ∧ real s (fun _ _ _ => 1) A σ ≤ 1 :=
  real_bd s (fun _ _ _ => ⟨zero_le_one, le_rfl⟩) A σ
variable {sd : Fin n → Λ.Sd}
theorem new_nonneg (T : Nm → Val Sg Λ) (L D l) : 0 ≤ new sd T L D l := by
  induction l with | nil => exact le_rfl | cons a l ih => exact add_nonneg (ind_nonneg _) ih
theorem look_nonneg {P T C : Type} [DecidableEq P] [Fintype C] {τ : P → Option T} {x} {mk : C → T} {k} (h : ∀ v τ, 0 ≤ k v τ) :
    0 ≤ look τ x mk k := by unfold look; split; exact h ..; exact avg_nonneg fun _ => h ..
theorem idl_nonneg (F) (A : AdvD Sg Λ n) : ∀ T D L σ, 0 ≤ idl 1 1 F sd A T D L σ := by
  induction A with
  | hash x k ih => exact fun T D L σ => look_nonneg fun _ _ => ih ..
  | orc x k ih => exact fun T D L σ => add_nonneg (mul_nonneg zero_le_one (ind_nonneg _)) (ih ..)
  | trial i l mu u k ih =>
    exact fun T D L σ => add_nonneg (mul_nonneg zero_le_one (new_nonneg ..)) (avg_nonneg fun _ => look_nonneg fun _ _ => ih ..)
  | opn i k ih => exact fun T D L σ => ih ..
  | fin => exact fun T D L σ => mul_nonneg zero_le_one (one_bd ..).1
theorem realD_bd (F) (A : AdvD Sg Λ n) : ∀ σ, 0 ≤ realD F sd A σ ∧ realD F sd A σ ≤ 1 := by
  induction A with
  | hash x k ih => exact fun σ => look_bd fun _ _ => ih ..
  | orc x k ih => exact fun σ => ih ..
  | trial i l mu u k ih => intro σ; simp only [realD]; exact look_bd fun _ _ => ih ..
  | opn i k ih => exact fun σ => ih ..
  | fin => exact fun σ => one_bd ..
def ov {P V : Type} (τ : P → Option V) (F : P → V) (x : P) : V := (τ x).getD (F x)
noncomputable def mix (D : List Nm) (T0 T : Nm → Val Sg Λ) (a : Nm) : Val Sg Λ := if a ∈ D then T0 a else T a
theorem ov_eq {τ : Λ.Pnt → Option (Val Sg Λ)} {x} (h : τ x = none) (v F) : ov τ (update F x v) = ov (update τ x (some v)) F :=
  funext fun y => by by_cases c : y = x <;> simp [ov, c, h]
theorem ov_upd {τ : Λ.Pnt → Option (Val Sg Λ)} {x} (h : τ x = none) (G : _ → ℝ) :
    avg (fun F => G (ov τ F)) = avg fun v => avg fun F => G (ov (update τ x (some v)) F) := by
  rw [avg_upd x, avg_comm]; simp only [ov_eq h]
theorem mix_upd {D : List Nm} {a} (h : a ∉ D) (T0 : Nm → Val Sg Λ) (G : _ → ℝ) :
    avg (fun T => G (mix D T0 T)) = avg fun v => avg fun T => G (mix (a :: D) (update T0 a v) T) := by
  rw [avg_upd a, avg_comm]
  refine congrArg avg (funext fun v => congrArg avg (funext fun T => congrArg G (funext fun b => ?_)))
  by_cases c : b = a <;> simp [mix, c, h]
def Cl (D : List Nm) (a : Nm) : Prop := a.2 ≠ Λ.root → (a.1, Λ.up a.2) ∈ D
theorem loc_congr {D : List Nm} {a} (h : Cl D a) {T T' : Nm → Val Sg Λ} (e : ∀ b ∈ D, T b = T' b) : loc sd T a = loc sd T' a := by
  unfold loc; split; rfl; next c => rw [e _ (h c)]
structure Inv (sd : Fin n → Λ.Sd) (τ τp : Λ.Pnt → Option (Val Sg Λ)) (T0 : Nm → Val Sg Λ) (D : List Nm) (L : List Λ.Pnt) : Prop where
  cl : ∀ a ∈ D, Cl D a
  prv : ∀ a ∈ D, τ (loc sd T0 a) = some (T0 a)
  vl : ∀ F, ∀ a ∈ D, vl (ov τ F) (sd a.1) a.2 = T0 a
  pub : ∀ x, (∀ a ∈ D, loc sd T0 a ≠ x) → τ x = τp x
  dom : ∀ x, τ x ≠ none → x ∈ L ∨ ∃ a ∈ D, loc sd T0 a = x
variable {τp : Λ.Pnt → Option (Val Sg Λ)} {L : List Λ.Pnt}
theorem step_one {G : _ → ℝ} {G' : _ → _ → ℝ} (g : ∀ F, G F ≤ 1) (g' : ∀ F T, 0 ≤ G' F T) {D : List Nm} {a} (c : Cl D a)
    (ih : ∀ τ T0, Inv sd τ τp T0 (a :: D) L → avg (fun F => G (ov τ F)) ≤ avg fun F => avg fun T => G' F (mix (a :: D) T0 T))
    {τ T0} (h : Inv sd τ τp T0 D L) : avg (fun F => G (ov τ F)) ≤ avg fun F : Λ.Pnt → Val Sg Λ => avg fun T =>
      ind (a ∉ D ∧ (loc sd (mix D T0 T) a ∈ L ∨ ∃ b ∈ D, loc sd (mix D T0 T) b = loc sd (mix D T0 T) a)) + G' F (mix D T0 T) := by
  have lm : ∀ T b, Cl D b → loc sd (mix D T0 T) b = loc sd T0 b := fun T b c => loc_congr c fun _ m => if_pos m
  by_cases q : a ∉ D ∧ τ (loc sd T0 a) ≠ none
  · refine (avg_le fun _ => g _).trans ((avg_const (1 : ℝ)).symm.trans_le (avg_mono fun F => (avg_const (1 : ℝ)).symm.trans_le (avg_mono fun T => ?_)))
    rw [ind_pos ⟨q.1, lm T a c ▸ (h.dom _ q.2).imp_right fun ⟨b, m, e⟩ => ⟨b, m, (lm T b (h.cl b m)).trans e⟩⟩]
    exact le_add_of_nonneg_right (g' ..)
  refine le_trans ?_ (avg_mono fun F => avg_mono fun T => le_add_of_nonneg_left (ind_nonneg _))
  have cl : ∀ b ∈ a :: D, Cl (a :: D) b := List.forall_mem_cons.2 ⟨fun z => .tail _ (c z), fun b m z => .tail _ (h.cl b m z)⟩
  by_cases m : a ∈ D
  · have e : ∀ b, b ∈ a :: D ↔ b ∈ D := fun b => ⟨fun z => (List.mem_cons.1 z).elim (· ▸ m) id, .tail _⟩
    have := ih τ T0 ⟨cl, by simpa only [e] using h.prv, by simpa only [e] using h.vl, by simpa only [e] using h.pub, by simpa only [e] using h.dom⟩
    simpa only [show mix (a :: D) T0 = mix D T0 from funext₂ fun T b => by simp only [mix, e]] using this
  have z : τ (loc sd T0 a) = none := byContradiction fun z => q ⟨m, z⟩
  simp only [ov_upd z, mix_upd m T0]; rw [avg_comm (Ω := Λ.Pnt → Val Sg Λ)]
  refine avg_mono fun v => ih _ _ ?_
  have u : ∀ b ∈ D, update T0 a v b = T0 b := fun b mb => update_of_ne (fun e : b = a => m (e ▸ mb)) ..
  have lu : ∀ b, Cl D b → loc sd (update T0 a v) b = loc sd T0 b := fun b c => loc_congr c u
  have ne : ∀ b ∈ D, loc sd T0 b ≠ loc sd T0 a := fun b mb e => by have := h.prv b mb; rw [e, z] at this; cases this
  refine ⟨cl, List.forall_mem_cons.2 ⟨by simp [lu a c], fun b mb => by rw [lu b (h.cl b mb), update_of_ne (ne b mb), u b mb, h.prv b mb]⟩,
    fun F => List.forall_mem_cons.2 ⟨?_, fun b mb => by rw [← ov_eq z, h.vl _ b mb, u b mb]⟩, fun x w => ?_, fun x w => ?_⟩
  · have : ov (update τ (loc sd T0 a) (some v)) F (loc sd T0 a) = v := by simp [ov]
    rw [vl, update_self]; split
    · next r => exact Eq.trans (by rw [loc, if_pos r]) this
    · next r => exact Eq.trans (by rw [← ov_eq z, h.vl _ _ (c r), loc, if_neg r]) this
  · rw [update_of_ne fun e => w a (.head _) ((lu a c).trans e.symm)]
    exact h.pub x fun b mb => lu b (h.cl b mb) ▸ w b (.tail _ mb)
  · by_cases e : x = loc sd T0 a
    · exact .inr ⟨a, .head _, (lu a c).trans e.symm⟩
    · rw [update_of_ne e] at w
      exact (h.dom x w).imp_right fun ⟨b, mb, r⟩ => ⟨b, .tail _ mb, (lu b (h.cl b mb)).trans r⟩
def ClL (D : List Nm) : List Nm → Prop | [] => True | a :: l => Cl (l ++ D) a ∧ ClL D l
theorem step_list {G : _ → ℝ} (g : ∀ F, G F ≤ 1) {D : List Nm} {τ T0} (h : Inv sd τ τp T0 D L) (l) : ∀ {G' : _ → _ → ℝ}, (∀ F T, 0 ≤ G' F T) → ClL D l →
    (∀ τ T0, Inv sd τ τp T0 (l ++ D) L → avg (fun F => G (ov τ F)) ≤ avg fun F => avg fun T => G' F (mix (l ++ D) T0 T)) →
    avg (fun F => G (ov τ F)) ≤ avg fun F : Λ.Pnt → Val Sg Λ => avg fun T => new sd (mix D T0 T) L D l + G' F (mix D T0 T) := by
  induction l with
  | nil => intro G' _ _ ih; simpa [new] using ih τ T0 h
  | cons a l ih =>
    intro G' g' c k
    refine (ih (G' := fun F T => ind (a ∉ l ++ D ∧ (loc sd T a ∈ L ∨ ∃ b ∈ l ++ D, loc sd T b = loc sd T a)) + G' F T)
      (fun F T => add_nonneg (ind_nonneg _) (g' F T)) c.2 fun τ T0 h => step_one g g' c.1 k h).trans_eq ?_
    simp only [new, add_assoc, add_left_comm]
theorem anc_ok (i : Fin n) {D : List Nm} (r : (i, Λ.root) ∈ D) (u) :
    ClL D (anc i u) ∧ (i, u) ∈ anc i u ++ D ∧ (anc i u).length ≤ Λ.dp u ∧ ∀ a ∈ anc i u, a.1 = i ∧ a.2 ≠ Λ.root := by
  fun_induction anc i u with
  | case1 => exact ⟨trivial, r, Nat.zero_le _, nofun⟩
  | case2 u h l ih => exact ⟨⟨fun _ => ih.2.1, ih.1⟩, .head _, by have := ih.2.2.1; simp only [List.length_cons]; omega,
      List.forall_mem_cons.2 ⟨⟨rfl, h⟩, ih.2.2.2⟩⟩
theorem setN_same {α} (T : α → Val Sg Λ) (a y b) : (setN T a y b).1 = (T b).1 ∧ (setN T a y b).2.1 = (T b).2.1 ∧ (setN T a y b).2.2.1 = (T b).2.2.1 := by
  by_cases c : b = a <;> simp [setN, c]
theorem look_mono {P T C : Type} [DecidableEq P] [Fintype C] {τ : P → Option T} {x} {mk : C → T} {k k'} (h : ∀ v τ, k v τ ≤ k' v τ) :
    look τ x mk k ≤ look τ x mk k' := by unfold look; split; exact h ..; exact avg_mono fun _ => h ..
theorem couple (A : AdvD Sg Λ n) : ∀ Q R q D L (σ : St Sg n) τ τp T0, A.Le Q R q D σ.opened → Inv sd τ τp T0 D L →
    (∀ i, (i, Λ.root) ∈ D ∧ (i, Λ.key) ∈ D) →
    avg (fun F => realD (ov τ F) sd A σ) ≤ avg fun F => avg fun T => idl 1 1 (ov τp F) sd A (mix D T0 T) D L σ := by
  induction A with
  | hash x k ih =>
    intro Q R q D L σ τ τp T0 b h r
    simp only [realD, idl, look_avg]
    exact look_mono fun v _ => ih _ _ _ _ _ _ _ _ _ _ (b.2 _) h r
  | opn i k ih => exact fun Q R q D L σ τ τp T0 b h r => ih _ _ _ _ _ _ { σ with opened := i :: σ.opened } _ _ _ (b.2.2 _) h r
  | fin i mu w v =>
    intro Q R q D L σ τ τp T0 b h r
    simp only [realD, idl, one_mul, fun F i => h.vl F (i, Λ.key) (r i).2, mix, fun i => (r i).2, if_true, avg_const, le_refl]
  | orc x k ih =>
    intro Q R q D L σ τ τp T0 b h r
    have lm : ∀ T, ∀ a ∈ D, loc sd (mix D T0 T) a = loc sd T0 a := fun T a m => loc_congr (h.cl a m) fun _ m => if_pos m
    simp only [realD, idl, one_mul]
    by_cases c : ∃ a ∈ D, a.1 ∉ σ.opened ∧ loc sd T0 a = x
    · refine (avg_le fun _ => (realD_bd ..).2).trans ((avg_const (1 : ℝ)).symm.trans_le (avg_mono fun F =>
        (avg_const (1 : ℝ)).symm.trans_le (avg_mono fun T => ?_)))
      rw [ind_pos (let ⟨a, m, o, e⟩ := c; ⟨a, m, o, (lm T a m).trans e⟩)]; exact le_add_of_nonneg_right (idl_nonneg ..)
    refine le_trans ?_ (avg_mono fun F => avg_mono fun T => le_add_of_nonneg_left (ind_nonneg _))
    have key : ∀ τ τp v, Inv sd τ τp T0 D (x :: L) → τ x = some v → avg (fun F => realD (ov τ F) sd (k (ov τ F x)) σ) ≤ avg fun F => avg fun T =>
        idl 1 1 (ov τp F) sd (k (ans (ov τp F) sd (mix D T0 T) D σ.opened x)) (mix D T0 T) D (x :: L) σ := fun τ τp v h e => by
      have : ∀ F T, ans (ov τp F) sd (mix D T0 T) D σ.opened x = v := fun F T => by
        unfold ans; cases f : D.find? _ with
        | some a =>
          have m := List.mem_of_find?_eq_some f; have p := h.prv a m
          rw [← lm T a m, (of_decide_eq_true (List.find?_some f :)).2, e] at p
          simp only [Option.map_some, Option.getD_some, mix, if_pos m]; exact (Option.some.inj p).symm
        | none =>
          rw [h.pub x fun a m z => List.find?_eq_none.1 f a m (decide_eq_true ⟨byContradiction fun o => c ⟨a, m, o, z⟩, (lm T a m).trans z⟩)] at e
          simp [ov, e]
      simp only [this, show ∀ F, ov τ F x = v from fun F => by simp [ov, e]]
      exact ih _ _ _ _ _ _ _ _ _ _ (b.2 _) h r
    cases e : τ x with
    | some v => exact key τ τp v ⟨h.1, h.2, h.3, h.4, fun y w => (h.dom y w).imp_left (.tail _)⟩ e
    | none =>
      have ne : ∀ a ∈ D, loc sd T0 a ≠ x := fun a m z => by have := h.prv a m; rw [z, e] at this; cases this
      rw [ov_upd e fun F => realD F sd (k (F x)) σ, ov_upd ((h.pub x ne).symm.trans e) fun F => avg fun T =>
        idl 1 1 F sd (k (ans F sd (mix D T0 T) D σ.opened x)) (mix D T0 T) D (x :: L) σ]
      refine avg_mono fun v => key _ _ v ⟨h.1, fun a m => by rw [update_of_ne (ne a m), h.prv a m], fun F => ov_eq e v F ▸ h.vl _,
        fun y w => by by_cases z : y = x <;> simp [z, h.pub y w], fun y w => ?_⟩ (update_self ..)
      by_cases z : y = x
      · exact .inl (z ▸ .head _)
      · rw [update_of_ne z] at w; exact (h.dom y w).imp_left (.tail _)
  | trial i l mu u k ih =>
    intro Q R q D L σ τ τp T0 b h r
    obtain ⟨c1, c2, _⟩ := anc_ok i (r i).1 u
    refine (step_list (G := fun F => realD F sd (.trial i l mu u k) σ) (fun _ => (realD_bd ..).2) h _ (G' := fun F T =>
      look σ.τ (mu, Sg.pt l (Sg.f (Sg.sk (T (i, Λ.key)).2.2.1)) (T (i, u)).2.2.2) (·, some i) fun v τ => idl 1 1 (ov τp F) sd
        (k (Sg.run l (T (i, Λ.key)).2.2.1 v.1 (T (i, u)).2.2.2)) T (anc i u ++ D) L
        { σ with τ, past := update σ.past i ((T (i, u)).2.2.2 :: σ.past i), called := (i, mu) :: σ.called })
      (fun _ _ => look_nonneg fun _ _ => idl_nonneg ..) c1 fun τ T0 h => ?_).trans (avg_mono fun F => le_of_eq ?_)
    · have c3 := List.mem_append_right (anc i u) (r i).2
      simp only [realD, fun F => h.vl F _ c2, fun F => h.vl F _ c3, show ∀ T, mix (anc i u ++ D) T0 T (i, u) = T0 (i, u) from fun _ => if_pos c2,
        show ∀ T, mix (anc i u ++ D) T0 T (i, Λ.key) = T0 (i, Λ.key) from fun _ => if_pos c3, look_avg]
      exact look_mono fun v _ => ih _ _ _ _ _ _ _ _ _ _ (b.2.2.2 _) h fun j => ⟨List.mem_append_right _ (r j).1, List.mem_append_right _ (r j).2⟩
    · simp only [idl, one_mul, avg_add]
      congr 1
      rw [avg_resample (fun T => (T (i, u)).2.2.2) (fun T y => setN T (i, u) y) (by simp [setN]) (by simp [setN])]
      have : ∀ T y, mix D T0 (setN T (i, u) y) = setN (mix D T0 T) (i, u) y := fun T y => funext fun a => by
        by_cases c : a = (i, u) <;> simp [mix, setN, c, b.2.1]
      simp only [this, (setN_same ..).2.2, show ∀ (T : Nm → Val Sg Λ) y, (setN T (i, u) y (i, u)).2.2.2 = y from fun T y => by simp [setN]]
end EitherOrderSigning

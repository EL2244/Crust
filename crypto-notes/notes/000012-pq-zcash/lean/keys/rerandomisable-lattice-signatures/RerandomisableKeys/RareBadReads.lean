import RerandomisableKeys.PrivateTable
import Mathlib.Tactic.DeriveFintype
/-! The bad reads are rare, as strings of unopened slots are free of the view; the rest is the true-coin game. -/
namespace EitherOrderSigning
open DecisionTreeGames Classical Function
variable {Sg : Sig} {Λ : Lay} {n : ℕ}
def reS (O : List (Fin n)) (sd : Fin n → Λ.Sd) (ω : (Fin n → Λ.Sd × (Λ.U → Λ.Hd))) (i : Fin n) : Λ.Sd := if i ∈ O then sd i else (ω i).1
def reT (O : List (Fin n)) (T : (Fin n × Λ.U) → Val Sg Λ) (ω : (Fin n → Λ.Sd × (Λ.U → Λ.Hd))) (a : (Fin n × Λ.U)) : Val Sg Λ := (if a.1 ∈ O then (T a).1 else (ω a.1).2 a.2, (T a).2)
noncomputable def wt (a : (Fin n × Λ.U)) : ℝ := if a.2 = Λ.root then Λ.ms else Λ.mz
theorem ms0 : 0 ≤ Λ.ms ∧ 0 ≤ Λ.mz := ⟨(avg_nonneg fun _ => ind_nonneg _).trans (Λ.hs (Λ.r0 (Classical.arbitrary _))),
  (avg_nonneg fun _ => ind_nonneg _).trans (Λ.hz Λ.key (Λ.r0 (Classical.arbitrary _)))⟩
theorem wt0 (a : (Fin n × Λ.U)) : 0 ≤ wt a := by unfold wt; split; exact ms0.1; exact ms0.2
section
variable {O : List (Fin n)} {sd : Fin n → Λ.Sd} {T : (Fin n × Λ.U) → Val Sg Λ}
/-- the point of a name of an unopened slot meets a given point, or the point of another name, with chance wt -/
theorem mass {a : (Fin n × Λ.U)} (o : a.1 ∉ O) (p : Λ.Pnt ⊕ (Fin n × Λ.U)) (h : p ≠ .inr a) :
    Pr (fun ω : (Fin n → Λ.Sd × (Λ.U → Λ.Hd)) => p.elim id (loc (reS O sd ω) (reT O T ω)) = loc (reS O sd ω) (reT O T ω) a) ≤ wt a := by
  obtain ⟨i, u⟩ := a
  by_cases r : u = Λ.root
  · subst r
    rw [Pr, avg_resample (fun ω : (Fin n → Λ.Sd × (Λ.U → Λ.Hd)) => (ω i).1) (fun ω s => update ω i (s, (ω i).2)) (by simp) (by simp)]
    refine avg_le fun ω => (avg_mono fun s => ind_mono fun e => ?_).trans ((Λ.hs (p.elim id (loc (reS O sd ω) (reT O T ω)))).trans_eq (if_pos rfl).symm)
    refine Eq.trans (by simp [loc, reS, o]) (e.symm.trans ?_)
    rcases p with x | ⟨j, v⟩; rfl
    by_cases c : j = i
    · subst c; simp [loc, reT, show v ≠ Λ.root from fun z => h (z ▸ rfl)]
    · simp [loc, reS, reT, c]
  by_cases q : ∃ v, p = .inr (i, v) ∧ v ≠ Λ.root ∧ Λ.up v = Λ.up u
  · obtain ⟨v, rfl, a, b⟩ := q
    exact avg_le fun ω => (ind_neg fun e => h (by rw [Λ.sep v u _ a r b (by simpa [loc, a, r, b] using e)])).trans_le (wt0 _)
  rw [Pr, avg_resample (fun ω : (Fin n → Λ.Sd × (Λ.U → Λ.Hd)) => (ω i).2 (Λ.up u)) (fun ω s => update ω i ((ω i).1, update (ω i).2 (Λ.up u) s)) (by simp) (by simp)]
  refine avg_le fun ω => (avg_mono fun s => ind_mono fun e => ?_).trans ((Λ.hz u (p.elim id (loc (reS O sd ω) (reT O T ω)))).trans_eq (if_neg r).symm)
  refine Eq.trans (by simp [loc, reT, o, r]) (e.symm.trans ?_)
  rcases p with x | ⟨j, v⟩; rfl
  by_cases c : j = i
  · subst c
    by_cases z : v = Λ.root
    · simp [loc, reS, z]
    · simp [loc, reT, z, show Λ.up v ≠ Λ.up u from fun w => q ⟨v, rfl, z, w⟩]
  · simp [loc, reS, reT, c]
theorem Pr_list {Ω α : Type} [Fintype Ω] (p : α → Ω → Prop) (w : α → ℝ) (l : List α) (h : ∀ a ∈ l, Pr (p a) ≤ w a) :
    Pr (fun ω => ∃ a ∈ l, p a ω) ≤ (l.map w).sum := by
  induction l with
  | nil => simp [Pr, avg, ind]
  | cons a l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
    exact (Pr_or _ _).trans (add_le_add (h a (.head _)) (ih fun b m => h b (.tail _ m)))
theorem new_le {L D m} {M : ℕ} (l : List (Fin n × Λ.U)) (h : ∀ a ∈ l, a.1 ∉ O ∧ wt a = m) (b : L.length + D.length + l.length ≤ M) :
    avg (fun ω : (Fin n → Λ.Sd × (Λ.U → Λ.Hd)) => new (reS O sd ω) (reT O T ω) L D l) ≤ l.length * (M * m) := by
  induction l with
  | nil => simp [new, avg_const]
  | cons a l ih =>
    obtain ⟨⟨o, rfl⟩, h⟩ := List.forall_mem_cons.1 h
    simp only [new, avg_add, List.length_cons] at b ⊢
    have w := wt0 a
    refine (add_le_add (show _ ≤ M * wt a from ?_) (ih h (by omega))).trans_eq (by push_cast; ring)
    by_cases c : a ∈ l ++ D
    · exact avg_le fun ω => (ind_neg fun e => e.1 c).trans_le (by positivity)
    refine (Pr_mono fun ω e => ?_).trans ((Pr_list _ (fun _ => wt a) (L.map .inl ++ (l ++ D).map .inr) fun p m => mass (sd := sd) (T := T) o p
      fun z => c (by simpa [z] using m)).trans ?_)
    · exact e.2.elim (fun m => ⟨.inl _, List.mem_append_left _ (List.mem_map_of_mem m), rfl⟩)
        fun ⟨b, m, z⟩ => ⟨.inr b, List.mem_append_right _ (List.mem_map_of_mem m), z⟩
    · rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by simp; omega)) w
theorem ans_congr (F D x) {sd' T'} (a : ∀ i ∈ O, sd i = sd' i) (b : ∀ a : (Fin n × Λ.U), a.1 ∈ O → T a = T' a) : ans F sd T D O x = ans F sd' T' D O x := by
  have : (fun c : (Fin n × Λ.U) => decide (c.1 ∈ O ∧ loc sd T c = x)) = fun c => decide (c.1 ∈ O ∧ loc sd' T' c = x) := funext fun c =>
    decide_eq_decide.2 (and_congr_right fun m => by rw [loc, loc, a _ m, b (c.1, Λ.up c.2) m])
  unfold ans; rw [this]
  cases f : D.find? _ with
  | none => rfl
  | some c => exact b c (of_decide_eq_true (List.find?_some f :)).1
theorem look_ub {P T C : Type} [DecidableEq P] [Fintype C] [Nonempty C] {τ : P → Option T} {x} {mk : C → T} {k b} (h : ∀ v τ, k v τ ≤ b) :
    look τ x mk k ≤ b := (look_mono h).trans_eq (look_const b)
theorem cost (F) {W : ℝ} (W0 : 0 ≤ W) (M : ℕ) (A : AdvD Sg Λ n) : ∀ Q R q D L (σ : St Sg n) sd T, A.Le Q R q D σ.opened → (∀ i, (i, Λ.root) ∈ D) →
    (D.map wt).sum + Λ.h * R * Λ.mz ≤ W → L.length + D.length + Q + Λ.h * R ≤ M →
    avg (fun ω : (Fin n → Λ.Sd × (Λ.U → Λ.Hd)) => idl 0 1 F (reS σ.opened sd ω) A (reT σ.opened T ω) D L σ) ≤ Q * W + R * (Λ.h * (M * Λ.mz)) := by
  have z := (ms0 (Λ := Λ)).2
  induction A with
  | hash x k ih =>
    rintro (_ | Q) R q D L σ sd T b r w m; cases b.1
    simp only [idl, look_avg]
    exact look_ub fun v τ => (ih _ Q R q D L { σ with τ } sd T (b.2 _) r w (by omega)).trans (by push_cast; linarith)
  | orc x k ih =>
    rintro (_ | Q) R q D L σ sd T b r w m; cases b.1
    simp only [idl, avg_add, one_mul, fun ω => ans_congr (sd := reS σ.opened sd ω) (T := reT σ.opened T ω) (sd' := sd) (T' := T) F D x
      (fun i m => if_pos m) fun a m => by simp [reT, m]]
    refine (add_le_add (Pr_list _ wt D fun a _ => ?_) (ih _ Q R q D _ σ sd T (b.2 _) r w (by simp; omega))).trans (by
      have : 0 ≤ Λ.h * R * Λ.mz := by positivity
      push_cast; linarith)
    by_cases o : a.1 ∈ σ.opened
    · exact avg_le fun ω => (ind_neg fun e => e.1 o).trans_le (wt0 _)
    · exact (Pr_mono fun ω e => e.2.symm).trans (mass o (.inl x) nofun)
  | fin => intro Q R q D L σ sd T _ _ _ _; simp only [idl, zero_mul, avg_const]; positivity
  | opn i k ih =>
    intro Q R q D L σ sd T b r w m
    rw [avg_upd i, avg_comm]
    refine avg_le fun c => le_trans (avg_mono fun ω => le_of_eq ?_) (ih c.1 Q R _ D L { σ with opened := i :: σ.opened }
      (reS σ.opened sd fun _ => c) (reT σ.opened T fun _ => c) (b.2.2 _) r w m)
    have o := b.2.1
    rw [idl]; congr 1
    · funext j; by_cases e : j = i <;> by_cases g : j ∈ σ.opened <;> simp [reS, e, g]
    · simp [reS, o]
    · funext a; by_cases e : a.1 = i <;> by_cases g : a.1 ∈ σ.opened <;> simp [reT, e, g]
  | trial i l mu u k ih =>
    rintro Q (_ | R) q D L σ sd T b r w m; cases b.1
    obtain ⟨_, _, c, d⟩ := anc_ok i (r i) u
    have c := c.trans (Λ.le u); have c' : ((anc i u).length : ℝ) ≤ Λ.h := Nat.cast_le.2 c
    have e : ∀ a ∈ anc i u, wt a = Λ.mz := fun a m => if_neg (d a m).2
    have s : ∀ ω y, setN (reT σ.opened T ω) (i, u) y = reT σ.opened (setN T (i, u) y) ω := fun ω y => funext fun a => by
      by_cases c : a = (i, u) <;> simp [setN, reT, c]
    rw [Nat.mul_succ] at m; push_cast at w
    simp only [idl, avg_add, one_mul, s, show ∀ ω a, (reT σ.opened T ω a).2 = (T a).2 from fun _ _ => rfl]
    rw [avg_comm]; simp only [look_avg]
    refine (add_le_add (new_le (M := M) _ (fun a m => ⟨(d a m).1 ▸ b.2.2.1, e a m⟩) (by omega)) (avg_le fun y => look_ub fun v τ =>
      ih _ Q R q _ L { σ with τ, past := _, called := _ } sd _ (b.2.2.2 _) (fun j => List.mem_append_right _ (r j)) ?_ (by simp; omega))).trans ?_
    · rw [List.map_append, List.sum_append, List.map_congr_left e, List.map_const', List.sum_replicate, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right c' z]
    · push_cast; linarith [mul_le_mul_of_nonneg_right c' (show 0 ≤ M * Λ.mz by positivity)]
theorem pay (F) (s : Fin n → Sg.Sk) (A : AdvD Sg Λ n) : ∀ Q R q D L (σ : St Sg n) T T2 us, A.Le Q R q D σ.opened →
    (∀ i u, T (i, u) = (if i ∈ σ.opened then T2 i else plant (T2 i) (s i) (us i) (σ.past i)) u) → (∀ i, (T (i, Λ.key)).2.2.1 = s i) →
    idl 1 1 F sd A T D L σ ≤ real s (fun _ _ _ => 1) (unfold F sd A T2 D σ.opened us) σ + idl 0 1 F sd A T D L σ := by
  have la : ∀ {τ : Sg.Pt → Option (Sg.Ct × Option (Fin n))} {x} {mk : Sg.Ct → _} {a b c}, (∀ v τ, a v τ ≤ b v τ + c v τ) →
      look τ x mk a ≤ look τ x mk b + look τ x mk c := fun h => by
    unfold look; split; exact h ..; rw [← avg_add]; exact avg_mono fun _ => h ..
  induction A with
  | hash x k ih => exact fun Q R q D L σ T T2 us b h e => la fun v τ => ih _ _ _ _ _ _ { σ with τ } _ _ _ (b.2 _) h e
  | orc x k ih =>
    intro Q R q D L σ T T2 us b h e
    simp only [idl, unfold, ← ans_congr (T := T) (T' := uncurry T2) F D x (fun _ _ => rfl) fun a m => by rw [h a.1 a.2, if_pos m]; rfl]
    linarith [ih (ans F sd T D σ.opened x) _ _ _ D (x :: L) σ _ _ _ (b.2 _) h e]
  | fin => intro Q R q D L σ T T2 us b h e; simp only [idl, unfold, e, one_mul, zero_mul, add_zero, le_refl]
  | opn i k ih =>
    refine fun Q R q D L σ T T2 us b h e => ih _ _ _ _ _ _ { σ with opened := i :: σ.opened } _ _ _ (b.2.2 _) (fun j u => ?_) e
    by_cases c : j = i <;> simp [h, c, b.2.1]
  | trial i l mu u k ih =>
    intro Q R q D L σ T T2 us b h e
    simp only [idl, unfold, real, e]
    rw [add_left_comm, ← avg_add]
    refine add_le_add_right (avg_mono fun y => la fun v τ => ih _ _ _ _ _ _ { σ with τ, past := _, called := _ } _ _ _ (b.2.2.2 _)
      (fun j w => ?_) fun j => (setN_same ..).2.2.trans (e j)) _
    by_cases c : j = i
    · by_cases g : w = u <;> simp [setN, plant, h, c, g, b.2.2.1]
    · simp [setN, h, c]
theorem unfold_Le (F) (A : AdvD Sg Λ n) : ∀ Q Q' R q D O T us, Q ≤ Q' → A.Le Q R q D O → (unfold F sd A T D O us).Le Q' R q := by
  induction A with
  | hash x k ih => exact fun Q Q' R q D O T us l b => ⟨b.1.trans_le l, fun c => ih c _ _ _ _ _ _ _ _ (by omega) (b.2 c)⟩
  | orc x k ih => exact fun Q Q' R q D O T us l b => ih _ _ _ _ _ _ _ _ _ (by omega) (b.2 _)
  | trial i l mu u k ih => exact fun Q Q' R q D O T us l b => ⟨b.1, fun o => ih o _ _ _ _ _ _ _ _ l (b.2.2.2 o)⟩
  | opn i k ih => exact fun Q Q' R q D O T us l b => ⟨b.1, fun _ _ => ih _ _ _ _ _ _ _ _ _ l (b.2.2 _)⟩
  | fin => intros; trivial
theorem new_append (L D) (l l' : List (Fin n × Λ.U)) : new sd T L D (l ++ l') = new sd T L (l' ++ D) l + new sd T L D l' := by
  induction l with
  | nil => simp [new]
  | cons a l ih => simp only [List.cons_append, new, ih, List.append_assoc, add_assoc]
theorem ClL_of {D l' : List (Fin n × Λ.U)} (h : ClL D l') (l) (c : ∀ a ∈ l, Cl l' a) : ClL D (l ++ l') := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ⟨fun z => List.mem_append_left _ (List.mem_append_right _ (c a (.head _) z)), ih fun b m => c b (.tail _ m)⟩
end
theorem dbound : DBound := fun Sg Λ n Q R q A b => by
  refine ⟨fun ω t => unfold_Le _ _ _ _ _ _ _ _ _ _ le_rfl (b _), ?_⟩
  obtain ⟨s0, z0⟩ := ms0 (Λ := Λ)
  have r : ∀ i, (i, Λ.root) ∈ D0 Λ n ∧ (i, Λ.key) ∈ D0 Λ n := fun i => by simp [D0]
  let vw := fun (T : Fin n × Λ.U → Val Sg Λ) i => (Sg.f (Sg.sk (T (i, Λ.key)).2.2.1), (T (i, Λ.root)).2.1)
  let bad := fun F sd T => new sd T [] [] (D0 Λ n) + idl 0 1 F sd (A (vw T)) T (D0 Λ n) [] .init
  let win := fun F sd (T : Fin n × Λ.U → Val Sg Λ) => idl 1 1 F sd (A (vw T)) T (D0 Λ n) [] .init - idl 0 1 F sd (A (vw T)) T (D0 Λ n) [] .init
  have h1 : gameD A ≤ avg fun sd => avg fun F => avg fun T => win F sd T + bad F sd T := avg_mono fun sd => by
    refine (step_list (sd := sd) (τ := fun _ => none) (τp := fun _ => none) (T0 := Classical.arbitrary _) (L := []) (D := []) (G := fun F => realD F sd
      (A fun i => (Sg.f (Sg.sk (vl F (sd i) Λ.key).2.2.1), (vl F (sd i) Λ.root).2.1)) .init) (fun _ => (realD_bd ..).2)
      ⟨nofun, nofun, nofun, fun _ _ => rfl, fun _ h => (h rfl).elim⟩ (D0 Λ n) (G' := fun F T => idl 1 1 F sd (A (vw T)) T (D0 Λ n) [] .init)
      (fun _ _ => idl_nonneg ..) (ClL_of (by simpa using ClL_of (D := []) (l' := []) trivial _ (by simp [Cl])) _ (by simp [Cl, Λ.kr.2]))
      fun τ T0 h => ?_).trans_eq ?_
    · rw [List.append_nil] at h ⊢
      simp only [fun F i => h.vl F (i, Λ.key) (r i).2, fun F i => h.vl F (i, Λ.root) (r i).1,
        show ∀ T, vw (mix (D0 Λ n) T0 T) = vw T0 from fun T => funext fun i => by simp only [vw, mix, r i, if_true]]
      have := couple (A (vw T0)) Q R q _ _ .init _ _ _ (b _) h r
      simpa only [show ∀ F : Λ.Pnt → Val Sg Λ, ov (fun _ => none) F = F from fun _ => rfl] using this
    · simp only [show ∀ T0 T : Fin n × Λ.U → Val Sg Λ, mix [] T0 T = T from fun _ _ => funext fun _ => if_neg List.not_mem_nil, win, bad]
      exact congrArg avg (funext fun F => congrArg avg (funext fun T => by ring))
  simp only [avg_add] at h1
  refine h1.trans (add_le_add ?_ ?_)
  · simp only [avg_prod]
    refine avg_mono fun sd => avg_mono fun F => ?_
    rw [avg_resample (fun T i => (T (i, Λ.key)).2.2.1) (fun T s a => plant (curry T a.1) (s a.1) [] [] a.2) (by simp [plant])
      fun T s => funext fun ⟨i, u⟩ => by by_cases c : u = Λ.key <;> simp [plant, c]]
    refine avg_mono fun T => avg_mono fun s => sub_le_iff_le_add.2 ((pay F s _ Q R q _ _ .init _ (curry T) (fun _ => []) (b _)
      (fun _ _ => rfl) fun i => by simp [plant]).trans_eq ?_)
    simp only [vw, toT, plant, update_self, update_of_ne Λ.kr.1.symm]; rfl
  · rw [avg_comm]
    refine avg_le fun F => ?_
    rw [← avg_prod fun x : _ × _ => bad F x.1 x.2, avg_resample (fun x i => (x.1 i, fun u => (x.2 (i, u)).1))
      (fun x ω => (reS [] x.1 ω, reT [] x.2 ω)) (fun _ _ => rfl) fun _ _ => rfl]
    refine avg_le fun x => ?_
    simp only [bad, avg_add]
    have c := cost F (W := n * Λ.mz + n * Λ.ms + Λ.h * R * Λ.mz) (by positivity) (n + n + Q + Λ.h * R) (A (vw x.2)) Q R q _ [] .init x.1 x.2 (b _)
      (fun i => (r i).1) (by simp [D0, wt, Λ.kr.1, Function.comp_def]) (by simp [D0])
    have a := new_le (O := []) (sd := x.1) (T := x.2) (L := []) (D := []) (m := Λ.ms) (M := n) ((List.finRange n).map (·, Λ.root)) (by simp [wt]) (by simp)
    have a' := new_le (O := []) (sd := x.1) (T := x.2) (L := []) (D := (List.finRange n).map (·, Λ.root) ++ []) (m := Λ.mz) (M := n + n)
      ((List.finRange n).map (·, Λ.key)) (by simp [wt, Λ.kr.1]) (by simp)
    refine (add_le_add (show _ ≤ _ + _ by simp only [D0, new_append, avg_add]; exact add_le_add a' a) c).trans ?_
    simp only [List.length_map, List.length_finRange]; push_cast
    have : 0 ≤ (n * Q + 2 * n * (Λ.h * R) + (Λ.h * R) ^ 2) * Λ.mz := by positivity
    linarith
/-- the bound in the classical model, from seeds: every term is a mean over the reduction's coins -/
theorem dbound' (Sg : Sig) (Λ : Lay) (n Q R q : ℕ) (A : (Fin n → Sg.Y × Λ.Pb) → AdvD Sg Λ n) (b : ∀ t, (A t).Le Q R q (D0 Λ n) []) :
    1 / (q + 2) * (1 - 1 / (q + 2)) ^ (q + 1) * (gameD A - ((Q + n) * n * Λ.ms + 2 * (n + Λ.h * R) * (Q + n + Λ.h * R) * Λ.mz)) ≤
      avg fun ω => Sg.γ ^ R * (avg (fun ω' => gameST (solver (toT A ω) q ω')) + (1 + Fintype.card Sg.Rj) * R * (Q + R + 1) * Sg.p +
        1 / (q + 2) * ∑ k, (advKey (test (toT A ω) q k false) - advKey (test (toT A ω) q k true))) := by
  obtain ⟨l, h⟩ := dbound Sg Λ n Q R q A b
  have c : (0 : ℝ) ≤ 1 - 1 / (q + 2) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) q]
  refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 h) (by positivity)).trans ?_
  rw [mul_avg]; exact avg_mono fun ω => (tbound Sg n Q R q _ (l ω)).2.2
/-- Names of the values derived from a seed: the root, a key, and up to three layers a, b, c (indexed by B1, B2, B3) below the root.
    For the one-message signer of either-order-signing, the layers are co (bd, salt), rho'' (mu) and mask (k).
    For the many-message signer they are coins (bd, salt, nu, mu) and stream (k). Here bd is the firmware digest. -/
inductive Name (B1 B2 B3 : Type) | root | key | a (b : B1) | b (b : B1) (c : B2) | c (b : B1) (c : B2) (d : B3) deriving Fintype
@[reducible] noncomputable def lay (Sd Z B1 B2 B3 : Type) [Fintype Sd] [Nonempty Sd] [Fintype Z] [Nonempty Z] [Fintype B1] [Fintype B2] [Fintype B3] : Lay where
  Sd := Sd; Hd := Z × Z; Pb := Z; Pnt := Sd ⊕ Z × Option (B1 ⊕ B2 ⊕ B3); U := Name B1 B2 B3
  root := .root; key := .key; r0 := .inl
  up | .b x _ => .a x | .c x y _ => .b x y | _ => .root
  r1 | .a x, s => .inr (s.2, some (.inl x)) | .b _ y, s => .inr (s.1, some (.inr (.inl y))) | .c _ _ y, s => .inr (s.1, some (.inr (.inr y)))
     | _, s => .inr (s.1, none)
  dp | .root => 0 | .b .. => 2 | .c .. => 3 | _ => 1
  h := 3
  lt u := by cases u <;> simp
  le u := by cases u <;> simp
  kr := ⟨nofun, rfl⟩
  sep u v s := by cases u <;> cases v <;> simp <;> tauto
  ms := 1 / Fintype.card Sd; mz := 1 / Fintype.card Z
  hs x := (Pr_mono fun s e => by rw [← e]; rfl).trans_eq (avg_eq (x.elim id fun _ => Classical.arbitrary _))
  hz u x := by
    have a : Pr (fun s : Z × Z => s.1 = x.elim (fun _ => Classical.arbitrary _) (·.1)) ≤ 1 / Fintype.card Z := by simp only [Pr, avg_prod, avg_const, avg_eq, le_refl]
    have b : Pr (fun s : Z × Z => s.2 = x.elim (fun _ => Classical.arbitrary _) (·.1)) ≤ 1 / Fintype.card Z := by simp only [Pr, avg_prod, avg_const, avg_eq, le_refl]
    cases u <;> first | exact (Pr_mono fun s e => by rw [← e]; rfl).trans a | exact (Pr_mono fun s e => by rw [← e]; rfl).trans b
end EitherOrderSigning
#print axioms EitherOrderSigning.dbound
#print axioms EitherOrderSigning.dbound'
#print axioms EitherOrderSigning.lay

import Quant.Real.Defs
namespace Skel.QL
open Skel Skel.Q Sig Sig.Real Lean.Grind
open Sig.Ordered (mul_le_left mul_nonneg' inv_pos')

theorem sq_nn (a : ℝ) : 0 ≤ a * a := by
  rcases Std.le_total (a := (0 : ℝ)) (b := a) with h | h
  · exact mul_nonneg' h h
  · have := mul_nonneg' (a := -a) (b := -a) (by grind) (by grind); grind
theorem up_nn {r : Rat} (h : 0 ≤ r) : (0 : ℝ) ≤ ofRat r := ofRat_le.2 h
theorem up_pos {r : Rat} (h : 0 < r) : (0 : ℝ) < ofRat r := ofRat_lt.2 h
theorem up_le_one {r : Rat} (h : r ≤ 1) : ofRat r ≤ (1 : ℝ) := ofRat_le.2 h

section sums
variable {ι κ : Type}
theorem rsum_le {f g : ι → ℝ} : ∀ {u : List ι}, (∀ x ∈ u, f x ≤ g x) → rsum u f ≤ rsum u g
  | [], _ => Std.le_refl _
  | x :: u, h => by
    have := rsum_le (u := u) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x (List.mem_cons_self ..); simp only [rsum]; grind
theorem rsum_congr {f g : ι → ℝ} : ∀ {u : List ι}, (∀ x ∈ u, f x = g x) → rsum u f = rsum u g
  | [], _ => rfl
  | x :: u, h => by
    simp only [rsum]; rw [rsum_congr (u := u) fun y hy => h y (List.mem_cons_of_mem _ hy), h x (List.mem_cons_self ..)]
theorem rsum_lin (a b : ℝ) (f g : ι → ℝ) : ∀ u : List ι, rsum u (fun x => a * f x + b * g x) = a * rsum u f + b * rsum u g
  | [] => by simp only [rsum]; grind
  | x :: u => by simp only [rsum, rsum_lin a b f g u]; grind
theorem rsum_mul (a : ℝ) (f : ι → ℝ) : ∀ u : List ι, rsum u (fun x => a * f x) = a * rsum u f
  | [] => by simp only [rsum]; grind
  | x :: u => by simp only [rsum, rsum_mul a f u]; grind
theorem rsum_nn {f : ι → ℝ} : ∀ {u : List ι}, (∀ x ∈ u, 0 ≤ f x) → 0 ≤ rsum u f
  | [], _ => Std.le_refl _
  | x :: u, h => by
    have := rsum_nn (u := u) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x (List.mem_cons_self ..); simp only [rsum]; grind
theorem rsum_term {f : ι → ℝ} (h : ∀ x, 0 ≤ f x) {y : ι} : ∀ {u : List ι}, y ∈ u → f y ≤ rsum u f
  | x :: u, hy => by
    have := rsum_nn (u := u) fun z _ => h z
    have := h x
    simp only [rsum]
    rcases List.mem_cons.1 hy with e | e
    · subst e; grind
    · have := rsum_term h e; grind
theorem rsum_up (f : ι → Rat) : ∀ u : List ι, rsum u (fun x => ofRat (f x)) = ofRat (lsum u f)
  | [] => rfl
  | x :: u => by simp only [rsum, lsum, ofRat_add, rsum_up f u]
theorem rsum_map (g : κ → ι) (f : ι → ℝ) : ∀ u : List κ, rsum (u.map g) f = rsum u fun x => f (g x)
  | [] => rfl
  | x :: u => by simp only [List.map_cons, rsum, rsum_map g f u]
theorem rsum_perm {u v : List ι} (h : u.Perm v) (f : ι → ℝ) : rsum u f = rsum v f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [rsum, ih]
  | swap x y l => simp only [rsum]; grind
  | trans _ _ a b => exact a.trans b
theorem sq_sum : ∀ u : List ι, ∃ c : ℝ, 1 ≤ c ∧ ∀ x : ι → ℝ, rsum u x * rsum u x ≤ c * rsum u fun i => x i * x i
  | [] => ⟨1, Std.le_refl _, fun x => by simp only [rsum]; grind⟩
  | i :: u => by
    obtain ⟨c, c1, hc⟩ := sq_sum u
    refine ⟨2 * c, by grind, fun x => ?_⟩
    have h1 := hc x
    have h2 := sq_nn (x i - rsum u x)
    have h3 := mul_le_left (sq_nn (x i)) c1
    simp only [rsum]
    generalize rsum u (fun i => x i * x i) = z at *
    generalize rsum u x = y at *
    grind

theorem ER_up {β : Type} (d : Dist β) (f : β → Rat) : ER d (fun x => ofRat (f x)) = ofRat (d.E f) := by
  unfold ER Dist.E; rw [← rsum_up]; exact rsum_congr fun p _ => (ofRat_mul _ _).symm
theorem ER_lin {β : Type} (d : Dist β) {f g : β → ℝ} {a c : ℝ} (hc : 0 ≤ c) (h : ∀ x, f x ≤ a * g x + c) :
    ER d f ≤ a * ER d g + c := by
  have h1 : ER d f ≤ rsum d.atoms fun p => a * (ofRat p.2 * g p.1) + c * ofRat p.2 :=
    rsum_le fun p hp => by have := mul_le_left (up_nn (d.nn p hp)) (h p.1); grind
  rw [rsum_lin, rsum_up] at h1
  have h2 := mul_le_left hc (up_le_one d.le1)
  unfold ER at *; grind
end sums

theorem small (c : ℝ) {γ : Rat} (hγ : 0 < γ) : ∃ e : Rat, 0 < e ∧ e ≤ 1 ∧ c * ofRat e ≤ ofRat γ := by
  obtain ⟨n, hn⟩ := archimedean c
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have p : (0 : Rat) < n + 1 + γ := by grind
  have i := inv_pos' p
  have e := Rat.mul_inv_cancel _ (show (n : Rat) + 1 + γ ≠ 0 by grind)
  have g0 := Rat.mul_pos hγ i
  have a : γ * ((n : Rat) + 1 + γ)⁻¹ ≤ 1 := by have := Rat.mul_nonneg (show (0 : Rat) ≤ n + 1 by grind) (Rat.le_of_lt i); grind
  have b : (n : Rat) * (γ * ((n : Rat) + 1 + γ)⁻¹) ≤ γ := by
    have := Rat.mul_nonneg (show (0 : Rat) ≤ 1 + γ by grind) (Rat.le_of_lt g0)
    have e2 : ((n : Rat) + 1 + γ) * (γ * ((n : Rat) + 1 + γ)⁻¹) = γ := by grind
    grind
  refine ⟨_, g0, a, Std.le_trans (Sig.Ordered.mul_le_right (up_nn (Rat.le_of_lt g0)) hn) ?_⟩
  rw [← ofRat_natCast, ← ofRat_mul]; exact ofRat_le.2 b
theorem le_of_small {a b c : ℝ} (h : ∀ t : Rat, 0 < t → t ≤ 1 → a ≤ b + c * ofRat t) : a ≤ b := by
  apply Classical.byContradiction; intro hn
  obtain ⟨ε, e0, he⟩ := exists_pos_rat_le (x := a - b) (by grind)
  obtain ⟨t, t0, t1, ht⟩ := small c (γ := ε / 2) (by grind)
  have := h t t0 t1
  have e : ofRat ε = ofRat (ε / 2) + ofRat (ε / 2) := by rw [← ofRat_add]; congr 1; grind
  have := up_pos (r := ε / 2) (by grind)
  grind

variable {X Y : Type} {R : Reg X Y}
theorem nrmR_nn (v : VR R) : 0 ≤ nrmR R v := rsum_nn fun _ _ => sq_nn _
theorem nrmR_up (w : R.V) : nrmR R (up R w) = ofRat (R.nrm w) := by
  unfold nrmR Reg.nrm; rw [← rsum_up]; exact rsum_congr fun b _ => (ofRat_mul _ _).symm
def upM (M : R.B → R.B → Rat) : R.B → R.B → ℝ := fun b c => ofRat (M b c)
theorem appR_up (M : R.B → R.B → Rat) (w : R.V) : appR R (upM M) (up R w) = up R (R.app M w) := funext fun b => by
  unfold appR up Reg.app upM; rw [← rsum_up]; exact rsum_congr fun c _ => (ofRat_mul _ _).symm
theorem nrmR_orc (h : X → Y) (v : VR R) : nrmR R (orcR R h v) = nrmR R v := by
  have inv : ∀ b, R.act (h (R.pt (R.act (h (R.pt b)) b))) (R.act (h (R.pt b)) b) = b := fun b => by rw [R.pt_act, R.act_act]
  have p : (R.uB.map fun b => R.act (h (R.pt b)) b).Perm R.uB :=
    (List.perm_ext_iff_of_nodup (List.pairwise_map.2 (R.nodup.imp fun {a b} n e => n (by rw [← inv a, ← inv b, e]))) R.nodup).2
      fun b => ⟨fun _ => R.all b, fun _ => List.mem_map.2 ⟨_, R.all _, inv b⟩⟩
  unfold nrmR orcR
  rw [← rsum_perm p (fun b => v b * v b), rsum_map]
theorem sq_near {η : ℝ} (hη : 0 < η) (a b : ℝ) : a * a ≤ (1 + η) * (b * b) + (1 + η⁻¹) * ((a - b) * (a - b)) := by
  have h := mul_le_left (c := η⁻¹) (Std.le_of_lt (inv_pos' hη)) (sq_nn (η * b - (a - b)))
  have e : η * η⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have e3 : η⁻¹ * ((η * b - (a - b)) * (η * b - (a - b))) = η * (b * b) - 2 * (b * (a - b)) + η⁻¹ * ((a - b) * (a - b)) := by grind
  rw [e3] at h; grind
theorem nrmR_near {η : ℝ} (hη : 0 < η) (v w : VR R) :
    nrmR R v ≤ (1 + η) * nrmR R w + (1 + η⁻¹) * nrmR R (fun b => v b - w b) := by
  unfold nrmR; rw [← rsum_lin]; exact rsum_le fun b _ => sq_near hη _ _
theorem nrmR_comm (v w : VR R) : nrmR R (fun b => v b - w b) = nrmR R (fun b => w b - v b) := rsum_congr fun b _ => by grind
theorem appR_sub (M : R.B → R.B → ℝ) (v w : VR R) : appR R M (fun b => v b - w b) = fun b => appR R M v b - appR R M w b :=
  funext fun b => by
    have := rsum_lin 1 (-1) (fun c => M b c * v c) (fun c => M b c * w c) R.uB
    have e : appR R M (fun b => v b - w b) b = rsum R.uB fun c => 1 * (M b c * v c) + -1 * (M b c * w c) :=
      rsum_congr fun c _ => by grind
    rw [e, this]; unfold appR; grind
noncomputable def fro (M : R.B → R.B → ℝ) : ℝ := rsum R.uB fun b => rsum R.uB fun c => M b c * M b c
theorem fro_nn (M : R.B → R.B → ℝ) : 0 ≤ fro M := rsum_nn fun _ _ => rsum_nn fun _ _ => sq_nn _
theorem app_le (R : Reg X Y) : ∃ c : ℝ, 0 ≤ c ∧ ∀ M v, nrmR R (appR R M v) ≤ c * nrmR R v * fro M := by
  obtain ⟨c, c1, hc⟩ := sq_sum R.uB
  have c0 : 0 ≤ c := by grind
  refine ⟨c, c0, fun M v => ?_⟩
  unfold fro; rw [← rsum_mul]
  refine rsum_le fun b _ => Std.le_trans (hc fun c => M b c * v c) ?_
  have : rsum R.uB (fun i => M b i * v i * (M b i * v i)) ≤ rsum R.uB fun i => nrmR R v * (M b i * M b i) :=
    rsum_le fun i hi => by
      have := mul_le_left (sq_nn (M b i)) (rsum_term (f := fun b => v b * v b) (fun _ => sq_nn _) hi)
      unfold nrmR; grind
  rw [rsum_mul] at this
  have := mul_le_left c0 this
  grind
theorem sq_small {x y : ℝ} {e : Rat} (e1 : e ≤ 1) (h1 : x ≤ y + ofRat e) (h2 : y ≤ x + ofRat e) : (x - y) * (x - y) ≤ ofRat e := by
  have a := mul_nonneg' (a := ofRat e - (x - y)) (b := ofRat e + (x - y)) (by grind) (by grind)
  have b := mul_le_left (c := ofRat e) (by grind) (up_le_one e1)
  grind
theorem near_vec (v : VR R) {γ : Rat} (hγ : 0 < γ) : ∃ w : R.V, nrmR R (fun b => v b - up R w b) ≤ ofRat γ := by
  obtain ⟨e, e0, e1, he⟩ := small (rsum R.uB fun _ => 1) hγ
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice fun b => exists_rat_near (v b) e e0
  refine ⟨w, Std.le_trans (rsum_le (g := fun _ => ofRat e * 1) fun b _ => ?_) ?_⟩
  · have := sq_small e1 (hw b).1 (hw b).2; unfold up; grind
  · rw [rsum_mul]; grind

theorem valid_real {β : Type} (I : Ins R β) (v : VR R) : rsum I.l (fun o => nrmR R (appR R (upM (I.M o)) v)) ≤ nrmR R v := by
  obtain ⟨c, c0, hc⟩ := app_le R
  have n0 := nrmR_nn v
  refine le_of_small (c := 3 * nrmR R v) fun η η0 η1 => ?_
  have p := up_pos η0; have p1 := up_le_one η1; have i := inv_pos' p
  have F0 : 0 ≤ c * rsum I.l fun o => fro (upM (I.M o)) := mul_nonneg' c0 (rsum_nn fun _ _ => fro_nn _)
  refine le_of_small (c := (1 + (ofRat η)⁻¹) * (2 + c * rsum I.l fun o => fro (upM (I.M o)))) fun t t0 _ => ?_
  obtain ⟨w, hw⟩ := near_vec v t0
  have h1 : rsum I.l (fun o => nrmR R (appR R (upM (I.M o)) v)) ≤ rsum I.l fun o =>
      (1 + ofRat η) * ofRat (R.nrm (R.app (I.M o) w)) + ((1 + (ofRat η)⁻¹) * (c * ofRat t)) * fro (upM (I.M o)) :=
    rsum_le fun o _ => by
      have a := nrmR_near p (appR R (upM (I.M o)) v) (appR R (upM (I.M o)) (up R w))
      rw [← appR_sub, appR_up, nrmR_up] at a
      have b := Std.le_trans (hc (upM (I.M o)) _) (Sig.Ordered.mul_le_right (fro_nn _) (mul_le_left c0 hw))
      have := mul_le_left (c := 1 + (ofRat η)⁻¹) (by grind) b
      grind
  rw [rsum_lin, rsum_up] at h1
  have h2 := mul_le_left (c := 1 + ofRat η) (by grind) (ofRat_le.2 (I.le w))
  have h3 := nrmR_near p (up R w) v
  rw [nrmR_up, nrmR_comm] at h3
  have h4 := mul_le_left (c := 1 + (ofRat η)⁻¹) (by grind) hw
  have h5 := mul_le_left (c := 1 + ofRat η) (by grind) (Std.le_trans h3 (OrderedAdd.add_le_right _ h4))
  have h6 := mul_le_left (mul_nonneg' (Std.le_of_lt p) n0) p1
  have h7 := mul_le_left (mul_nonneg' (a := 1 + (ofRat η)⁻¹) (by grind) (Std.le_of_lt (up_pos t0))) p1
  generalize rsum I.l (fun o => fro (upM (I.M o))) = F at *
  generalize (ofRat η)⁻¹ = j at *
  grind

theorem exists_round {β : Type} (I : InsR R β) {δ : Rat} (hδ : 0 < δ) : ∃ J : Ins R β, J.l = I.l ∧
    ∀ v, rsum I.l (fun o => nrmR R fun b => appR R (I.M o) v b - appR R (upM (J.M o)) v b) ≤ ofRat δ * nrmR R v := by
  obtain ⟨c, c0, hc⟩ := app_le R
  obtain ⟨t, t0, t1, ht⟩ := small 4 hδ
  obtain ⟨e, e0, e1, he⟩ := small (c * rsum I.l fun _ => rsum R.uB fun _ => rsum R.uB fun _ => 1) (γ := t * t / 2)
    (by have := Rat.mul_pos t0 t0; grind)
  have ex : ∀ o b c', ∃ r : Rat, _ := fun o b c' => exists_rat_near ((1 - ofRat t) * I.M o b c') e e0
  obtain ⟨M, hM⟩ := Classical.axiomOfChoice fun o => Classical.axiomOfChoice fun b => Classical.axiomOfChoice (ex o b)
  have p := up_pos t0; have p1 := up_le_one t1; have i := inv_pos' p
  have ei : ofRat t * (ofRat t)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have eg : 2 * ofRat (t * t / 2) = ofRat t * ofRat t := by
    rw [← ofRat_mul, show (2 : ℝ) = ofRat 2 from rfl, ← ofRat_mul]; congr 1; grind
  let Er := fun o b c' => (1 - ofRat t) * I.M o b c' - upM (M o) b c'
  have sp : ∀ o v b, appR R (upM (M o)) v b = (1 - ofRat t) * appR R (I.M o) v b - appR R (Er o) v b := fun o v b => by
    have := rsum_lin (1 - ofRat t) (-1) (fun c => I.M o b c * v c) (fun c => Er o b c * v c) R.uB
    have e : appR R (upM (M o)) v b = rsum R.uB fun c => (1 - ofRat t) * (I.M o b c * v c) + -1 * (Er o b c * v c) :=
      rsum_congr fun c _ => by simp only [Er]; grind
    rw [e, this]; unfold appR; grind
  have er : ∀ v, rsum I.l (fun o => nrmR R (appR R (Er o) v)) ≤ ofRat (t * t / 2) * nrmR R v := fun v => by
    have n0 := nrmR_nn v
    have a : rsum I.l (fun o => nrmR R (appR R (Er o) v)) ≤
        rsum I.l fun _ => (c * nrmR R v * ofRat e) * rsum R.uB fun _ => rsum R.uB fun _ => 1 := rsum_le fun o _ => by
      have f : fro (Er o) ≤ ofRat e * rsum R.uB fun _ => rsum R.uB fun _ => 1 := by
        rw [← rsum_mul]
        refine rsum_le fun b _ => ?_
        rw [← rsum_mul]
        exact rsum_le fun c' _ => by have := sq_small e1 (hM o b c').1 (hM o b c').2; simp only [Er, upM]; grind
      have := mul_le_left (mul_nonneg' c0 n0) f
      have := hc (Er o) v
      grind
    rw [rsum_mul] at a
    have := mul_le_left n0 he
    grind
  have val : ∀ v, rsum I.l (fun o => nrmR R (appR R (upM (M o)) v)) ≤ nrmR R v := fun v => by
    have n0 := nrmR_nn v
    have a : rsum I.l (fun o => nrmR R (appR R (upM (M o)) v)) ≤ rsum I.l fun o =>
        ((1 + ofRat t) * ((1 - ofRat t) * (1 - ofRat t))) * nrmR R (appR R (I.M o) v) +
          (1 + (ofRat t)⁻¹) * nrmR R (appR R (Er o) v) := rsum_le fun o _ => by
      unfold nrmR; rw [← rsum_lin]
      exact rsum_le fun b _ => by
        have := sq_near p (appR R (upM (M o)) v b) ((1 - ofRat t) * appR R (I.M o) v b)
        rw [sp] at this ⊢; grind
    rw [rsum_lin] at a
    have b := mul_le_left (mul_nonneg' (a := 1 + ofRat t) (by grind) (sq_nn (1 - ofRat t))) (I.le v)
    have d := mul_le_left (c := 1 + (ofRat t)⁻¹) (by grind) (er v)
    have f := mul_nonneg' (mul_nonneg' (sq_nn (ofRat t)) (show 0 ≤ 1 - ofRat t by grind)) n0
    have g := mul_nonneg' (mul_nonneg' (Std.le_of_lt p) (show 0 ≤ 1 - ofRat t by grind)) n0
    have k : 2 * ((1 + (ofRat t)⁻¹) * (ofRat (t * t / 2) * nrmR R v)) = (ofRat t * ofRat t + ofRat t) * nrmR R v := by grind
    generalize (1 + (ofRat t)⁻¹) * (ofRat (t * t / 2) * nrmR R v) = z at *
    clear hM sp er ex hc he ei eg
    grind
  refine ⟨⟨I.l, M, fun w => ofRat_le.1 ?_⟩, rfl, fun v => ?_⟩
  · have := val (up R w)
    simp only [appR_up, nrmR_up] at this
    rwa [rsum_up] at this
  · have n0 := nrmR_nn v
    have a : rsum I.l (fun o => nrmR R fun b => appR R (I.M o) v b - appR R (upM (M o)) v b) ≤ rsum I.l fun o =>
        (2 * (ofRat t * ofRat t)) * nrmR R (appR R (I.M o) v) + 2 * nrmR R (appR R (Er o) v) := rsum_le fun o _ => by
      unfold nrmR; rw [← rsum_lin]
      exact rsum_le fun b _ => by
        have := sq_nn (ofRat t * appR R (I.M o) v b - appR R (Er o) v b)
        simp only [sp]; grind
    rw [rsum_lin] at a
    have b := mul_le_left (c := 2 * (ofRat t * ofRat t)) (by have := sq_nn (ofRat t); grind) (I.le v)
    have d := er v
    have f := mul_le_left n0 ht
    have g := mul_nonneg' (mul_nonneg' (Std.le_of_lt p) (show 0 ≤ 1 - ofRat t by grind)) n0
    have g2 := mul_nonneg' (Std.le_of_lt p) n0
    have k : 2 * (ofRat (t * t / 2) * nrmR R v) = ofRat t * ofRat t * nrmR R v := by grind
    show rsum I.l (fun o => nrmR R fun b => appR R (I.M o) v b - appR R (upM (M o)) v b) ≤ _
    generalize ofRat (t * t / 2) * nrmR R v = z at *
    clear hM sp er ex hc he ei eg val
    grind

end Skel.QL

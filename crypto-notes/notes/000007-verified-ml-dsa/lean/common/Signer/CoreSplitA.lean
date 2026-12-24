import Signer.Mid
import Quant.Tools
/-! Runs against the simulator on a fixed table; hidden values are not guessed. -/
namespace MlDsa.Signer.Hop.Split
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y Mat unifT)
open Modular (Fq)
open Cover (Rets)
open Quant (QAsks)

section generic
variable {X Z Q A α τ : Type} [DecidableEq X] {R : Reg X Z}
theorem ev_const_zero (h : X → Z) (T : QP R X Z α) (v : R.V) : ev h (fun _ => 0) T v = 0 := by
  have a := ev_add h (fun _ => 0) (fun _ => 0) T v
  simp only [Rat.add_zero] at a
  grind
theorem ev_lsum {ι : Type} (h : X → Z) (l : List ι) (g : ι → α → Rat) (T : QP R X Z α) (v : R.V) :
    lsum l (fun i => ev h (g i) T v) = ev h (fun a => lsum l fun i => g i a) T v := by
  induction l with
  | nil => exact (ev_const_zero h T v).symm
  | cons i l ih => simp only [lsum_cons]; rw [ih, ev_add]
theorem ev_scale (h : X → Z) (c : Rat) (g : α → Rat) (T : QP R X Z α) (v : R.V) : ev h (fun a => c * g a) T v = c * ev h g T v := by
  induction T generalizing v with
  | ret x => show R.nrm v * (c * g x) = c * (R.nrm v * g x); grind
  | ask x k ih => exact ih _ v
  | coin d k ih => show d.E _ = c * d.E _; rw [← E_mul_left]; exact E_congr _ fun b => ih b v
  | meas I k ih => show lsum _ _ = c * lsum _ _; rw [← lsum_mul_left]; exact lsum_congr fun o _ => ih o _
  | qry u k ih => exact ih _
/-- Payoffs are compared on the states that meet an invariant. -/
theorem ev_via_inv {f : τ → Q → Prog X Z (A × τ)} (u : τ → Table X Z) (h : X → Z) {p : Q → Prop} {I : τ → Prop}
    (hI : ∀ t q, I t → p q → Rets (fun r => I r.2) (f t q)) {g g' : α × τ → Rat} (hg : ∀ r, I r.2 → g r ≤ g' r)
    {T : QP R Q A α} (hT : QAsks p T) {t : τ} (ht : I t) (v : R.V) : ev h g (T.via f u t) v ≤ ev h g' (T.via f u t) v := by
  induction T generalizing t v with
  | ret x => exact Rat.mul_le_mul_of_nonneg_left (hg (x, t) ht) (R.nrm_nonneg v)
  | ask q k ih =>
    simp only [QP.via, ev_ofProg_bind]
    exact Quant.pv_rets (hI t q ht hT.1) h _ _ fun r hr => ih r.1 (hT.2 r.1) hr v
  | coin d k ih => exact E_mono_supp fun b hb => ih b (hT b hb) ht v
  | meas J k ih => exact lsum_le fun o _ => ih o (hT o) ht _
  | qry x k ih => exact ih hT ht _
/-- A comparison on each table, with two programs on the right. -/
theorem val_le_two {uZ : List Z} (hY : Full uZ) {T T₁ T₂ : QP R X Z Bool} {a κ : Rat}
    (h : ∀ h, ev h ind T R.v0 ≤ ev h ind T₁ R.v0 + a * ev h ind T₂ R.v0 + κ) :
    val uZ [] T ≤ val uZ [] T₁ + a * val uZ [] T₂ + κ := by
  obtain ⟨z₁, c₁⟩ := Br.some_cov hY T₁
  obtain ⟨z₂, c₂⟩ := Br.some_cov hY T₂
  obtain ⟨zs, hn, hp, hm, c⟩ := exists_cov hY T (z₁ ++ z₂)
  rw [val_eq hY hn hp T c, val_eq hY hn hp T₁ (c₁.mono fun x m => hm x (List.mem_append_left _ m)),
    val_eq hY hn hp T₂ (c₂.mono fun x m => hm x (List.mem_append_right _ m)), ← E_mul_left, ← E_add]
  refine Rat.le_trans (E_mono _ fun g => h (over [] g)) (le_of_eq' ?_)
  rw [E_add, E_const, tabs_mass hY, Rat.one_mul]
theorem lsum_ind_le {ι : Type} [DecidableEq ι] {l : List ι} (hn : l.Nodup) (a : ι) : lsum l (fun z => ind (decide (z = a))) ≤ 1 := by
  induction l with
  | nil => exact zero_le_one'
  | cons b l ih =>
    rw [lsum_cons]
    by_cases e : b = a
    · have : lsum l (fun z => ind (decide (z = a))) = 0 := by
        rw [lsum_congr (g := fun _ => 0) fun z hz => by
          rw [decide_eq_false fun c => (List.nodup_cons.1 hn).1 (by rw [e, ← c]; exact hz)]; rfl, lsum_zero]
      rw [this, Rat.add_zero]; exact ind_le_one _
    · rw [decide_eq_false e, ind_false, Rat.zero_add]; exact ih (List.nodup_cons.1 hn).2
end generic

variable {G : Reg XQ Y} {α : Type} (A : Mat) (chal : Y → Sig.NP Int) (t : List Fq) (h : XQ → Y)
theorem pv_read (l : Book) (p : XQ) (g : Y → Rat) : pv h g (l.read p) = g (over l.ov h p) := by
  unfold Book.read over
  cases look l.ov p <;> rfl
theorem pv_sim_xof (l : Book) (p : XQ) (g) : pv h g (simStep A chal t l (.inl p)) = g (.inl (over l.ov h p), l) := by
  show pv h g ((l.read p).bind _) = _
  rw [pv_bind, pv_read]; rfl
theorem pv_sim_req (l : Book) (r : Req) (g) : pv h g (simStep A chal t l (.inr r)) =
    (unifT Y).E fun y => (simView A chal t r y).E fun p => g (.inr p.1, ((r, p.1), p.2) :: l) := rfl
attribute [local irreducible] simView unifT simStep
theorem ov_eq {l l' : Book} (e : l.map (·.1) = l'.map (·.1)) : l.ov = l'.ov := by
  have k : ∀ l : Book, l.ov = (l.map (·.1)).map fun e => (hpt (e.1.μ ++ e.2.w1), e.2.y) := fun l => by
    rw [List.map_map]; rfl
  rw [k, k, e]
/-- The hidden values do not steer the run. -/
theorem ghost {g : α → Rat} (hg : ∀ a, 0 ≤ g a) (B : QP G Low LowAns α) {l l' : Book} (e : l.map (·.1) = l'.map (·.1)) (v : G.V) :
    ev h (fun r => g r.1) (B.via (simStep A chal t) Book.ov l) v ≤ ev h (fun r => g r.1) (B.via (simStep A chal t) Book.ov l') v := by
  refine Quant.ev_via_le h h (fun l l' : Book => l.map (·.1) = l'.map (·.1)) (fun _ _ e => by rw [ov_eq e])
    (fun l l' q g g' e _ k => ?_) (fun r => hg r.1) (fun _ _ _ _ => Rat.le_refl) B e v
  cases q with
  | inl p => rw [pv_sim_xof, pv_sim_xof, ov_eq e]; exact k _ _ _ e
  | inr r =>
    rw [pv_sim_req, pv_sim_req]
    exact E_mono _ fun y => E_mono _ fun p => k _ _ _ (by rw [List.map_cons, List.map_cons, e])

/-- z is the hidden value of an attempt that did not show it. -/
def Hit (l : Book) (z : List Int) : Prop := ∃ e ∈ l, e.1.2.z = none ∧ e.2 = z
theorem ar_two {a b c m n : Rat} (h1 : a ≤ c * n) (h2 : b ≤ m * c * n) : a + b ≤ (m + 1) * c * n := by grind
theorem guess_run {c : Rat} (c0 : 0 ≤ c) (gs : ∀ (r : Req) (y : Y) (F : View → List Int → Rat) (C : Rat), (∀ v z, 0 ≤ F v z) →
      (∀ v (l : List (List Int)), l.Nodup → lsum l (F v) ≤ C) →
      (simView A chal t r y).E (fun p => if p.1.z = none then F p.1 p.2 else 0) ≤ c * C)
    (π : α → List Int) (B : QP G Low LowAns α) {n : Nat} (hn : B.Budget Low.isReq 0 n) (l : Book) (v : G.V) :
    ev h (fun r => ind (decide (Hit r.2 (π r.1)))) (B.via (simStep A chal t) Book.ov l) v ≤
      ev h (fun r => ind (decide (Hit l (π r.1)))) (B.via (simStep A chal t) Book.ov l) v + n * c * G.nrm v := by
  have pos : ∀ (n : Nat) (v : G.V), 0 ≤ n * c * G.nrm v := fun n v =>
    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg c0) (G.nrm_nonneg v)
  induction B generalizing n l v with
  | ret x =>
    exact Rat.le_trans (le_of_eq' (Rat.add_zero _).symm) (Rat.add_le_add_left.2 (pos n v))
  | ask q k ih =>
    simp only [QP.via, ev_ofProg_bind]
    cases q with
    | inl p => rw [pv_sim_xof, pv_sim_xof]; exact ih _ (hn.2 _) l v
    | inr r =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := hn.1; omega⟩
      rw [pv_sim_req, pv_sim_req]
      let F : View → List Int → Rat := fun w z =>
        ev h (fun a => ind (decide (z = π a.1))) ((k (.inr w)).via (simStep A chal t) Book.ov (((r, w), []) :: l)) v
      have one : ∀ y, (simView A chal t r y).E (fun p => if p.1.z = none then F p.1 p.2 else 0) ≤ c * G.nrm v := fun y =>
        gs r y F _ (fun _ _ => ev_nonneg h (fun _ => ind_nonneg _) _ v) fun w zs hz => by
          rw [ev_lsum]
          exact ev_le h (fun a => ⟨lsum_nonneg fun _ _ => ind_nonneg _, lsum_ind_le hz _⟩) _ v
      have step : ∀ p : View × List Int,
          ev h (fun a => ind (decide (Hit a.2 (π a.1)))) ((k (.inr p.1)).via (simStep A chal t) Book.ov (((r, p.1), p.2) :: l)) v ≤
          ev h (fun a => ind (decide (Hit l (π a.1)))) ((k (.inr p.1)).via (simStep A chal t) Book.ov (((r, p.1), p.2) :: l)) v +
            ((if p.1.z = none then F p.1 p.2 else 0) + m * c * G.nrm v) := fun p => by
        refine Rat.le_trans (ih _ (hn.2 (.inr p.1)) _ v) ?_
        rw [← Rat.add_assoc]
        refine Rat.add_le_add_right.2 ?_
        by_cases hz : p.1.z = none
        · rw [if_pos hz]
          refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (ghost A chal t h (g := fun a => ind (decide (p.2 = π a)))
            (fun _ => ind_nonneg _) (k (.inr p.1)) (l := ((r, p.1), p.2) :: l) (l' := ((r, p.1), []) :: l) rfl v))
          rw [← ev_add]
          refine ev_mono h (fun a => ?_) _ v
          by_cases e : p.2 = π a.1
          · rw [decide_eq_true e, ind_true]
            exact Rat.le_trans (ind_le_one _) (Rat.le_trans (le_of_eq' (Rat.zero_add _).symm) (Rat.add_le_add_right.2 (ind_nonneg _)))
          · rw [decide_eq_false e, ind_false, Rat.add_zero]
            refine le_of_eq' (congrArg ind (decide_eq_decide.2 ⟨fun ⟨x, hx, b⟩ => ?_, fun ⟨x, hx, b⟩ => ⟨x, List.mem_cons_of_mem _ hx, b⟩⟩))
            rcases List.mem_cons.1 hx with rfl | hx
            · exact absurd b.2 e
            · exact ⟨x, hx, b⟩
        · rw [if_neg hz, Rat.add_zero]
          refine ev_mono h (fun a => ?_) _ v
          refine le_of_eq' (congrArg ind (decide_eq_decide.2 ⟨fun ⟨x, hx, b⟩ => ?_, fun ⟨x, hx, b⟩ => ⟨x, List.mem_cons_of_mem _ hx, b⟩⟩))
          rcases List.mem_cons.1 hx with rfl | hx
          · exact absurd b.1 hz
          · exact ⟨x, hx, b⟩
      refine Rat.le_trans (E_mono _ fun y => E_mono _ step) ?_
      simp only [E_add]
      refine Rat.add_le_add_left.2 ?_
      have a1 := (unifT Y).E_le_const (Rat.mul_nonneg c0 (G.nrm_nonneg v)) fun y _ => one y
      have a2 := (unifT Y).E_le_const (f := fun y => (simView A chal t r y).E fun _ => m * c * G.nrm v) (pos m v)
        fun y _ => E_le_const _ (pos m v) fun _ _ => Rat.le_refl
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
      exact ar_two a1 a2
  | coin d k ih =>
    refine Rat.le_trans (E_mono_supp fun b hb => ih b (hn b hb) l v) ?_
    rw [E_add]
    exact Rat.add_le_add_left.2 (E_le_const _ (pos n v) fun _ _ => Rat.le_refl)
  | meas J k ih =>
    refine Rat.le_trans (lsum_le fun o _ => ih o (hn o) l _) ?_
    rw [lsum_add, lsum_mul_left]
    exact Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (J.le v) (Rat.mul_nonneg Rat.natCast_nonneg c0))
  | qry u k ih =>
    have := ih hn.2 l (G.orc (over (u ++ l.ov) h) v)
    rw [Reg.nrm_orc] at this
    exact this
end MlDsa.Signer.Hop.Split

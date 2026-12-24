import Faest.QProof.HopH3B
/-! The three cores of the `H₃` step. -/
namespace Faest.H3
open Ctx
variable {C : Ctx} {d : Nat} {α : Type} {n : Nat} (x : BitVec C.P.nx) (k : C.Key)

noncomputable abbrev tv (B : Base C) (R : C.Mu × Fin n → C.Key) (T : C.Mu × Fin n → C.Ans) : Stp (St2 C) :=
  stpTab B uE fun i => T (fst R i)
noncomputable abbrev hv (R : C.Mu × Fin n → C.Key) (T : C.Mu × Fin n → C.Ans) (G : Fn C.P.M) : Fn C.P.M :=
  ovr (fun q => (idx x k R q).map T) G
noncomputable abbrev fresh {X : Type} [Enum X] (ρf : X → C.Key) (B : Base C) : Sg (C.Log × Mem C) :=
  sgM ρf (sgT B fun (t : Tv C) _ => t)
def SetK (K : α → C.Log → QState d → Rat) : Prop := ∀ a s s' ψ, (∀ e, e ∈ s ↔ e ∈ s') → K a s ψ = K a s' ψ

theorem V_monoK {σ : Type} {H : Fn C.P.M} (o : Stp σ) {K K' : α → σ → QState d → Rat} (ok : KOK K')
    (le : ∀ a s ψ, K a s ψ ≤ K' a s ψ) (p : QProg C.WSig C.P.M d α) (s ψ) :
    V H (dsg o) p s ψ K ≤ V H (dsg o) p s ψ K' :=
  V_sim (Rl := Eq) (by rintro msg s _ r rfl e; exact ⟨r.2, e, rfl⟩) ok (by rintro a s _ ψ rfl; exact le ..) p s s ψ rfl

structure Set0 (x : BitVec C.P.nx) (k : C.Key) (L : List Query) (B : Fn C.P.M → Base C)
    (K K' : Fn C.P.M → α → C.Log → QState d → Rat) : Prop where
  hM : C.P.lam + 128 ≤ C.P.M
  hL : ∀ μ ρ, p3 x k μ ρ ∈ L
  fr : ∀ H G, Off3 H G → B H = B G ∧ K H = K G
  qf : ∀ H a s, QF (K H a s)
  ok : ∀ H, KOK (K' H)
  le : ∀ H a s ψ, K H a s ψ ≤ K' H a s ψ
  clash : ∀ H a s ψ, C.noClash s = false → K H a s ψ = 0
  set : ∀ H, SetK (K' H)

variable {x k} {L : List Query} {B : Fn C.P.M → Base C} {K K' : Fn C.P.M → α → C.Log → QState d → Rat}

theorem real_tab (h : Set0 x k L B K K') {X : Type} [Enum X] [Nonempty X] (ρf : X → C.Key)
    (p : QProg C.WSig C.P.M d α) (hr : ∀ msg, p.AtMost (WQ.isSignOf msg) (fun _ => false) n) (ψ) :
    (E0 L fun H => V H (sgT (B H) fun y μ => h3 x k H μ (ρf y)) p [] ψ (K H)) ≤
      avg fun W : C.Mu × Fin n → X => avg fun T => E0 L fun G =>
        V (hv x k (fun i => ρf (W i)) T G) (dsg (tv (B G) (fun i => ρf (W i)) T)) p ([], []) ψ fun a s => K G a s.1 := by
  rw [avg_congr fun W => (change x k ρf W h.hL B h.fr p ψ).symm]
  unfold E0
  rw [← Es_avg]
  refine Es_mono fun H => ?_
  rw [tab_avg]
  exact real_le (B H) _ (h.clash H) p ([], []) ψ hr

theorem mid_le (hM : C.P.lam + 128 ≤ C.P.M) {X β : Type} [Enum X] [Nonempty X] (ρf : X → C.Key)
    {K : Fn C.P.M → β → C.Log → QState d → Rat} (ok : ∀ H, KOK (K H)) (st : ∀ H, SetK (K H))
    (p : QProg C.WSig C.P.M d β) (ψ) :
    (avg fun W : C.Mu × Fin n → X => avg fun T => E0 L fun G =>
      V G (dsg (tv (B G) (fun i => ρf (W i)) T)) p ([], []) ψ fun a s => K G a s.1) ≤
      E0 L fun G => V G (fresh ρf (B G)) p ([], []) ψ fun a s => K G a s.1 := by
  unfold E0
  simp only [← Es_avg]
  exact Es_mono fun G => tab_memo hM (B G) ρf G (ok G) (st G) p ψ

theorem bb_pt (h : Set0 x k L B K K') (R : C.Mu × Fin n → C.Key) (T G) (p : QProg C.WSig C.P.M d α) {q3 : Nat}
    (hp : p.AtMost (WQ.isRO .H3) (·.tag = .H3) q3) (ψ) :
    Tri (V (hv x k R T G) (dsg (tv (B G) R T)) p ([], []) ψ fun a s => K G a s.1)
      (V G (dsg (tv (B G) R T)) p ([], []) ψ fun a s => K' G a s.1) 2
      (q3 * Ms G (SS x k R) (tv (B G) R T) p ([], []) ψ) :=
  (bbbv (H := hv x k R T G) (G := G) (S := SS x k R) (t := .H3) (ovr_off x k R T G) (fun _ s => (SS_hit x k s).tag) (tv (B G) R T) (K := fun a (s : St2 C) => K G a s.1)
    (fun a s => h.qf G a s.1) p q3 hp _ ψ).right
    (V_monoK (tv (B G) R T) (K := fun a s => K G a s.1) (K' := fun a s => K' G a s.1)
      (fun a s => h.ok G a s.1) (fun a s => h.le G a s.1) p _ ψ)

theorem p2pos (j : Nat) : (0 : Rat) < 2 ^ j := Rat.pow_pos (by decide)
theorem dnn (a j : Nat) : (0 : Rat) ≤ a / 2 ^ j := by
  rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.2 (p2pos j)))

theorem shift_small (W : C.Mu × Fin n → C.Key) (q : Query) :
    avg (fun o : C.Key => ind (SS x k (fun i => W i ^^^ o) q)) ≤ n / 2 ^ C.P.lam * ind (Hit (C := C) (· == k) q) := by
  by_cases c : ∃ μ ρ, q = p3 x k μ ρ
  · obtain ⟨μ, ρ, rfl⟩ := c
    rw [ind_true (p := Hit (C := C) (· == k) (p3 x k μ ρ)) (by simp [Hit, hitsKey, p3, parse_zH3]), Rat.mul_one]
    refine Rat.le_trans (avg_ind_le_length ((List.finRange n).map fun j => W (μ, j) ^^^ ρ) ?_) ?_
    · rintro o ⟨⟨μ', j⟩, e⟩
      obtain ⟨_, e1, e2⟩ := zH3_inj (congrArg Query.inp e)
      simp only at e1 e2; subst e1
      exact List.mem_map.2 ⟨j, List.mem_finRange j, by rw [e2, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]⟩
    · rw [card_bitVec, List.length_map, List.length_finRange]; push_cast; exact Rat.le_refl
  · rw [avg_congr (g := fun _ => 0) fun ω => ind_false fun ⟨i, e⟩ => c ⟨_, _, e⟩, avg_zero]
    exact Rat.mul_nonneg (dnn _ _) (ind_nonneg _)

theorem core_rand (h : Set0 x k L B K K') (p : QProg C.WSig C.P.M d α) {q3 : Nat}
    (hp : p.AtMost (WQ.isRO .H3) (·.tag = .H3) q3) (hr : ∀ msg, p.AtMost (WQ.isSignOf msg) (fun _ => false) n) (ψ) :
    Tri (E0 L fun H => V H (sgT (B H) fun y μ => h3 x k H μ y) p [] ψ (K H))
      (E0 L fun G => V G (fresh (fun y : C.Key => y) (B G)) p ([], []) ψ fun a s => K' G a s.1) 2
      (q3 * (n / 2 ^ C.P.lam * lsum (List.range q3) fun i => E0 L fun G =>
        V G (fresh (fun y : C.Key => y) (B G)) (C.pick (· == k) p i) ([], []) ψ Kb)) := by
  have t := Tri.avg fun W : C.Mu × Fin n → C.Key => Tri.avg fun T => Tri.Es (L := L) (H := fun _ => 0) fun G =>
    bb_pt h W T G p hp ψ
  refine t.mono (real_tab h (fun y : C.Key => y) p hr ψ) (mid_le h.hM (fun y : C.Key => y) h.ok h.set p ψ)
    ⟨by decide, Rat.le_refl⟩
    ⟨avg_nonneg fun _ => avg_nonneg fun _ => Es_nonneg fun _ => Rat.mul_nonneg Rat.natCast_nonneg (Ms_nonneg ..), ?_⟩
  simp only [Es_mul_left, avg_mul_left]
  refine Rat.mul_le_mul_of_nonneg_left ?_ Rat.natCast_nonneg
  have sh : ∀ f : (C.Mu × Fin n → C.Key) → Rat, avg f = avg fun W : C.Mu × Fin n → C.Key => avg fun o : C.Key => f fun i => W i ^^^ o := fun f => by
    rw [avg_comm, avg_congr (g := fun _ => avg f) fun o => avg_inj (fun (W : C.Mu × Fin n → C.Key) i => W i ^^^ o)
      (fun a b e => funext fun i => (BitVec.xor_left_inj o).1 (congrFun e i)) f, avg_const]
  rw [sh]
  refine Rat.le_trans (avg_mono (g := fun W => n / 2 ^ C.P.lam * lsum (List.range q3) fun i => avg fun T => E0 L fun G =>
    V G (dsg (tv (B G) W T)) (C.pick (· == k) p i) ([], []) ψ Kb) fun W => ?_) ?_
  · have e : ∀ o : C.Key, fst (fun i => W i ^^^ o) = fst W := fun o =>
      fst_congr fun _ _ _ => BitVec.xor_left_inj o
    simp only [tv, e]
    rw [avg_comm, ← avg_lsum, ← avg_mul_left]
    refine avg_mono fun T => ?_
    unfold E0
    rw [← Es_avg, ← Es_lsum, ← Es_mul_left]
    exact Es_mono fun G => Rat.le_trans (Ms_avg2 (shift_small W) _ p _ ψ)
      (Rat.mul_le_mul_of_nonneg_left (Ms_pick _ p q3 hp _ ψ) (dnn _ _))
  · rw [avg_mul_left, avg_lsum]
    exact Rat.mul_le_mul_of_nonneg_left (lsum_mono fun i _ => mid_le h.hM (fun y : C.Key => y)
      (K := fun _ => Kb) (fun _ => Kb_ok) (fun _ _ _ _ _ _ => rfl) _ ψ) (dnn _ _)

theorem tv_const (B : Base C) (ρ : C.Key) (T : C.Mu × Fin n → C.Ans) : tv B (fun _ => ρ) T = tv B (fun _ => 0) T := by
  simp only [tv, fst_congr (R := fun _ : C.Mu × Fin n => ρ) (R' := fun _ => 0) fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩]

theorem core_secret (h : Set0 x k L B K K') (p : QProg C.WSig C.P.M d α) {q3 : Nat}
    (hp : p.AtMost (WQ.isRO .H3) (·.tag = .H3) q3) (hr : ∀ msg, p.AtMost (WQ.isSignOf msg) (fun _ => false) n) :
    Tri (avg fun ρ : C.Key => E0 L fun H => V H (sgT (B H) fun (_ : Unit) μ => h3 x k H μ ρ) p [] (qinit d) (K H))
      (E0 L fun G => V G (fresh (fun _ : Unit => 0) (B G)) p ([], []) (qinit d) fun a s => K' G a s.1) 2
      (q3 * (q3 * ((1 : Nat) / 2 ^ C.P.lam))) := by
  have t := Tri.avg fun ρ : C.Key => Tri.avg fun T : C.Mu × Fin n → C.Ans => Tri.Es (L := L) (H := fun _ => 0) fun G =>
    bb_pt h (fun _ => ρ) T G p hp (qinit d)
  refine t.mono (avg_mono fun ρ => ?_) ?_ ⟨by decide, Rat.le_refl⟩
    ⟨avg_nonneg fun _ => avg_nonneg fun _ => Es_nonneg fun _ => Rat.mul_nonneg Rat.natCast_nonneg (Ms_nonneg ..), ?_⟩
  · have := real_tab h (fun _ : Unit => ρ) p hr (qinit d)
    rwa [avg_const] at this
  · have := mid_le (L := L) (B := B) (n := n) h.hM (fun _ : Unit => (0 : C.Key)) h.ok h.set p (qinit d)
    simp only [tv_const _ _ _, avg_const] at this ⊢
    exact this
  · simp only [tv_const _ _ _]
    rw [avg_comm]
    refine avg_le fun T => ?_
    rw [← Es_avg]
    refine Es_le fun G => ?_
    rw [avg_mul_left]
    refine Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (Ms_avg (t := .H3) (dnn 1 C.P.lam) (fun q => ?_)
      (fun ω q s => (SS_hit x k s).tag) _ p q3 hp _ _) ?_) Rat.natCast_nonneg
    · by_cases c : ∃ μ ρ, q = p3 x k μ ρ
      · obtain ⟨μ, ρ, rfl⟩ := c
        refine Rat.le_trans (avg_ind_le_length [ρ] ?_) ?_
        · rintro o ⟨i, e⟩
          exact List.mem_singleton.2 (zH3_inj (congrArg Query.inp e)).2.2.symm
        · rw [card_bitVec]; push_cast; exact Rat.le_refl
      · rw [avg_congr (g := fun _ => 0) fun ω => ind_false fun ⟨i, e⟩ => c ⟨_, _, e⟩, avg_zero]; exact dnn _ _
    · have := Rat.mul_le_mul_of_nonneg_left (qnorm_init_le d) (Rat.mul_nonneg (Rat.natCast_nonneg (a := q3)) (dnn 1 C.P.lam))
      rwa [Rat.mul_one] at this

theorem core_det (h : Set0 x k L B K K') (p : QProg C.WSig C.P.M d α) {q3 : Nat} (ρ : C.Key) (a0 : α)
    (hp : p.AtMost (WQ.isRO .H3) (·.tag = .H3) q3) (hr : ∀ msg, p.AtMost (WQ.isSignOf msg) (fun _ => false) n) (ψ) :
    Tri (E0 L fun H => V H (sgT (B H) fun (_ : Unit) μ => h3 x k H μ ρ) p [] ψ (K H))
      (E0 L fun G => V G (fresh (fun _ : Unit => 0) (B G)) (C.punct (· == k) p) ([], []) ψ
        fun a s => K' G (a.getD a0) s.1) 1
      (q3 * E0 L fun G => V G (fresh (fun _ : Unit => 0) (B G)) (C.punct (· == k) p) ([], []) ψ Kf) := by
  have t := Tri.avg fun T : C.Mu × Fin n → C.Ans => Tri.Es (L := L) (H := fun _ => 0) fun G =>
    sc (H := hv x k (fun _ => ρ) T G) (G := G) (sel := (· == k))
      (fun q nq => ovr_off x k _ T G q fun s => nq (SS_hit x k s)) (tv (B G) (fun _ => ρ) T)
      (K := fun a (s : St2 C) => K G a s.1) (fun a s => h.qf G a s.1)
      (K' := fun a s => K' G (a.getD a0) s.1) (fun a s => h.ok G _ s.1) (fun a s => h.le G a s.1) p q3 hp ([], []) ψ
  refine t.mono ?_ ?_ ⟨by decide, Rat.le_refl⟩ ⟨avg_nonneg fun _ => Es_nonneg fun _ =>
    Rat.mul_nonneg Rat.natCast_nonneg (V_range (dsg_ok _) Kf_ok ..).1, ?_⟩
  · have := real_tab h (fun _ : Unit => ρ) p hr ψ
    rwa [avg_const] at this
  · have := mid_le (L := L) (B := B) (n := n) h.hM (fun _ : Unit => (0 : C.Key))
      (K := fun G a => K' G (Option.getD a a0)) (fun H a => h.ok H _) (fun H a => h.set H _) (C.punct (· == k) p) ψ
    simp only [tv_const _ _ _, avg_const] at this ⊢
    exact this
  · have := mid_le (L := L) (B := B) (n := n) h.hM (fun _ : Unit => (0 : C.Key))
      (K := fun _ => Kf) (fun _ => Kf_ok) (fun _ _ _ _ _ _ => rfl) (C.punct (· == k) p) ψ
    simp only [tv_const _ _ _, avg_const, Es_mul_left, avg_mul_left] at this ⊢
    exact Rat.mul_le_mul_of_nonneg_left this Rat.natCast_nonneg

end Faest.H3

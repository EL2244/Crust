import OracleKit.WideDefs
import OracleKit.Examples
/-! The simulation of narrow cells. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y Z M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype Z] [Fintype M] [AddCommGroup Y] [AddCommGroup Z]
variable (π : X → Y →+ Z)

/-- The state v, beside uniform response registers. -/
def up (v : St Z M n T → ℂ) (w : St Y (Wide M Z n) n T) : ℂ := v (down w) / (√(Fintype.card (Fin n → Y)) : ℝ)
omit [Fintype X] in
theorem wt_up (E : St Z M n T → Prop) (v : St Z M n T → ℂ) : wt (fun w : St Y (Wide M Z n) n T => E (down w)) (up v) = wt E v := by
  have c : (0 : ℝ) < Fintype.card (Fin n → Y) := by exact_mod_cast Fintype.card_pos
  unfold wt
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => (Fintype.sum_prod_type _).trans (sum_congr rfl fun m _ => ?_)
  simp only [up, down, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt c.le, sum_const, card_univ,
    nsmul_eq_mul]
  split_ifs
  exacts [mul_div_cancel₀ _ c.ne', mul_zero _]
omit [Fintype X] in
theorem perm_kraus (σ : Equiv.Perm (M × (Fin n → Y))) (O H' : X → Y) (e) (v : St Y M n T → ℂ) :
    (Op.perm σ : Op X Y M C n T).kraus O H' e v = fun w => v (w.1, σ w.2) := by
  funext w; simp [Op.perm, Op.kraus, mulVec, dotProduct]
theorem perm_next (σ : Equiv.Perm (M × (Fin n → Y))) (H H' : X → Y) (c : Cfg X Y M C n T) :
    (c.next (.perm σ) ()).ψ H H' = fun w => c.ψ H H' (w.1, σ w.2) := perm_kraus (C := C) σ (merge c.rel H' H) H' () _
omit [Fintype X] in
theorem wt_perm (σ : Equiv.Perm (M × (Fin n → Y))) (E : St Y M n T → Prop) (h : ∀ w, E (w.1, σ w.2) ↔ E w) (v : St Y M n T → ℂ) :
    wt E (fun w => v (w.1, σ w.2)) = wt E v :=
  Fintype.sum_equiv ((Equiv.refl _).prodCongr σ) _ _ fun w => if_congr (h w).symm rfl rfl
omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem narrow_merge (U : Finset X) (H H' : X → Y) : narrow π (merge U H' H) = merge U (narrow π H') (narrow π H) := by
  funext x; simp only [narrow, merge]; split_ifs <;> rfl

/-- The three steps of the simulation act as the step of the run. -/
theorem wide_kraus (O H' : X → Y) (o : Op X Z M C n T) (e : (o.wide (Y := Y)).Out) (v : St Z M n T → ℂ)
    (live : ∀ a, o = .call a → HEq e (H' a)) :
    (fun w : St Y (Wide M Z n) n T => o.wide.kraus O H' e (fun w => up v (w.1, shift π o.inputs w.2))
      (w.1, (shift π o.inputs).symm w.2)) = up (o.kraus (narrow π O) (narrow π H') (o.back π e) v) := by
  funext ⟨c, ⟨m, η⟩, a⟩
  cases o with
  | act V h =>
    simp only [Op.wide, Op.kraus, Op.inputs, shift, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Option.elim, add_zero, sub_zero, up, down,
      mulVec, dotProduct, both, sum_div]
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun u _ => ?_)
    simp [one_apply, mul_div_assoc]
  | round inp =>
    cases e
    · simp only [Op.wide, Op.kraus, Op.inputs, shift, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, up, down, cut, Fits, Op.back,
        sub_add_cancel]
      split_ifs <;> simp [*]
    · simp only [Op.wide, Op.kraus, Op.inputs, shift, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, up, down, query, Op.back]
      have : (fun j => η j - (inp m j).elim 0 (π · (a j)) + (inp m j).elim 0 (π · (a j - (inp m j).elim 0 O)))
          = fun j => η j - (inp m j).elim 0 (narrow π O) := funext fun j => by cases inp m j <;> simp [narrow]
      by_cases k : wid (inp m) ≤ c
      · exact (if_pos k).trans (by erw [if_pos k, this])
      · exact (if_neg k).trans (by erw [if_neg k, zero_div])
  | read E f =>
    simp only [Op.wide, Op.kraus, Op.inputs, shift, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Option.elim, add_zero, sub_zero, up, down,
      cut, Op.back]
    by_cases k : f (c, m, η) = e <;> simp [k]
  | coin => simp [Op.wide, Op.kraus, Op.inputs, shift, up, down, Op.back, mul_div_assoc]
  | call a' =>
    obtain rfl := eq_of_heq (live a' rfl)
    simp [Op.wide, Op.kraus, Op.inputs, shift, up, down, Op.back, narrow]
  | _ => simp [Op.wide, Op.kraus, Op.inputs, shift, up, down]

/-- The two nodes have the same history. -/
def Same (c' : Cfg X Y (Wide M Z n) C n T) (c : Cfg X Z M C n T) : Prop :=
  c'.lab = c.lab ∧ c'.cl = c.cl ∧ c'.rel = c.rel ∧ c'.rounds = c.rounds ∧ c'.closes = c.closes ∧ c'.coined = c.coined
variable {c' : Cfg X Y (Wide M Z n) C n T} {c : Cfg X Z M C n T}
theorem Same.next (h : Same c' c) (o : Op X Z M C n T) (e) : Same (c'.next o.wide e) (c.next o (o.back π e)) := by
  obtain ⟨a, b, d, f, g, i⟩ := h
  cases o <;> simp [Same, Cfg.next, Op.wide, Op.back, *]

theorem all_body {q : Cfg X Z M C n T → Op X Z M C n T → Prop} {q' : Cfg X Y (Wide M Z n) C n T → Op X Y (Wide M Z n) C n T → Prop}
    (I : Cfg X Z M C n T → Prop) (keep : ∀ c o e, q c o → I (c.next o e)) (act : ∀ c' c V h, Same c' c → I c → q' c' (.act V h))
    (op : ∀ c' c o, Same c' c → q c o → q' c' o.wide) :
    ∀ (P : Prog X Z M C n T) c' c, Same c' c → I c → P.All q c → (P.body π).All q' c'
  | .stop, _, _, _, _, _ => trivial
  | .step o k, c', c, s, i, a => ⟨act c' c _ _ s i, fun _ => ⟨op _ c o s a.1, fun e =>
      ⟨act _ _ _ _ (Same.next π (c' := c'.next (.perm (shift π o.inputs)) ()) s o e) (keep c o _ a.1), fun _ =>
        all_body I keep act op (k _) _ _ (Same.next π (c' := c'.next (.perm (shift π o.inputs)) ()) s o e) (keep c o _ a.1) (a.2 _)⟩⟩⟩

theorem sum_dead {H H' : X → Y} {S : Cfg X Y M C n T → Finset X} {E : Cfg X Y M C n T → St Y M n T → Prop} :
    ∀ (P : Prog X Y M C n T) c, c.ψ H H' = 0 →
      P.sum (fun c o => wt (o.Hits (S c)) (c.ψ H H')) (fun c => wt (E c) (c.ψ H H')) c = 0
  | .stop, c, z => by simp [Prog.sum, z, wt_zero]
  | .step o k, c, z => by
    rw [Prog.sum, z, wt_zero, zero_add]
    exact sum_eq_zero fun e _ => sum_dead (k e) _ (by simp only [Cfg.next, z, kraus_zero])

theorem sum_body (H H' : X → Y) (S : Finset X → Finset X → Finset X) (E : C → Finset X → St Z M n T → Prop) :
    ∀ (P : Prog X Z M C n T) c' c, Same c' c → c'.ψ H H' = up (c.ψ (narrow π H) (narrow π H')) →
      (P.body π).sum (fun c o => wt (o.Hits (S c.cl c.rel)) (c.ψ H H')) (fun c => wt (fun w => E c.lab c.cl (down w)) (c.ψ H H')) c'
      = P.sum (fun c o => wt (o.Hits (S c.cl c.rel)) (c.ψ (narrow π H) (narrow π H')))
        (fun c => wt (E c.lab c.cl) (c.ψ (narrow π H) (narrow π H'))) c
  | .stop, c', c, s, v => by simp only [Prog.body, Prog.sum, v, s.1, s.2.1, wt_up]
  | .step o k, c', c, s, v => by
    have np : ∀ U σ u, wt ((Op.perm σ : Op X Y (Wide M Z n) C n T).Hits U) u = 0 := fun _ _ _ => by simp [wt, Op.perm, Op.Hits]
    set c₁ := c'.next (.perm (shift π o.inputs)) () with hc
    have v₁ : c₁.ψ H H' = fun w => up (c.ψ (narrow π H) (narrow π H')) (w.1, shift π o.inputs w.2) := by
      rw [← v]; exact perm_next _ _ _ _
    have ih : ∀ e, (∀ a, o = .call a → HEq e (H' a)) → _ := fun e live =>
      sum_body H H' S E (k (o.back π e)) ((c₁.next o.wide e).next (.perm (shift π o.inputs).symm) ()) _
        (Same.next π (c' := c₁) s o e) (by
          refine (perm_next _ _ _ _).trans ?_
          show (fun w : St Y (Wide M Z n) n T => o.wide.kraus (merge c'.rel H' H) H' e (c₁.ψ H H') (w.1, _)) = _
          rw [v₁, wide_kraus π _ _ o e _ live, narrow_merge, s.2.2.1]; rfl)
    show wt _ _ + (∑ _e : Unit, (wt (o.wide.Hits (S c'.cl c'.rel)) (c₁.ψ H H') + ∑ e, (wt _ _ + ∑ _e : Unit,
      ((k (o.back π e)).body π).sum _ _ ((c₁.next o.wide e).next (.perm (shift π o.inputs).symm) ())))) = _
    simp only [np, zero_add, Fintype.sum_unique, Prog.sum]
    congr 1
    · rw [v₁, wt_perm _ _ (fun w => by cases o <;> rfl), s.2.1, s.2.2.1, ← wt_up (Y := Y) (o.Hits _)]
      cases o <;> rfl
    by_cases cl : ∃ a, o = .call a
    · obtain ⟨a, rfl⟩ := cl
      rw [Fintype.sum_eq_single (H' a) fun y ne => sum_dead _ _ ((perm_next _ _ _ _).trans (by
          funext w; exact congrFun (if_neg (Ne.symm ne)) _)),
        Fintype.sum_eq_single (π a (H' a)) fun y ne => sum_dead _ _ (if_neg (Ne.symm ne))]
      exact ih _ fun a' e => by cases e; rfl
    · rw [sum_congr rfl fun e _ => ih e fun a h => absurd ⟨a, h⟩ cl]
      cases o <;> first | rfl | exact absurd ⟨_, rfl⟩ cl

variable [Inhabited M] [Inhabited C] (P : Prog X Z M C n T)
theorem sum_widen (H H' : X → Y) (S : Finset X → Finset X → Finset X) (E : C → Finset X → St Z M n T → Prop) :
    (P.widen π).sum (fun c o => wt (o.Hits (S c.cl c.rel)) (c.ψ H H')) (fun c => wt (fun w => E c.lab c.cl (down w)) (c.ψ H H')) .start
      = P.sum (fun c o => wt (o.Hits (S c.cl c.rel)) (c.ψ (narrow π H) (narrow π H')))
        (fun c => wt (E c.lab c.cl) (c.ψ (narrow π H) (narrow π H'))) .start := by
  rw [← sum_body π H H' S E P (Cfg.start.next (.act (fun _ => both 1 four) fun _ => both_iso (by rw [conjTranspose_one, Matrix.one_mul]) four_iso) ()) _
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
  · simp [Prog.widen, Op.seq, Prog.sum, wt, Op.Hits]
  funext ⟨c, m, a⟩
  simp only [Cfg.next, Op.kraus, start_eq, mulVec, dotProduct, up, down]
  rw [sum_eq_single (default, 0) (fun u _ ne => by simp [ket, ne]) (by simp)]
  by_cases k : c = 0 <;> by_cases k' : m = (default, 0) <;>
    simp [ket, both, four, one_apply, k, k', show (default : Wide M Z n) = (default, 0) from rfl]
theorem widen_leaves (H H' : X → Y) (E : C → Finset X → St Z M n T → Prop) :
    ((P.widen π).leaves fun c => wt (fun w => E c.lab c.cl (down w)) (c.ψ H H'))
      = P.leaves fun c => wt (E c.lab c.cl) (c.ψ (narrow π H) (narrow π H')) := by
  have a : ∀ {Y M : Type} [Fintype Y] [Fintype M] (o : Op X Y M C n T) v, wt (o.Hits ∅) v = 0 := fun o v => by
    cases o <;> simp [wt, Op.Hits]
  simpa only [a, Prog.leaves] using sum_widen π P H H' (fun _ _ => ∅) E
theorem widen_hits (H H' : X → Y) (S : Finset X → Finset X → Finset X) :
    ((P.widen π).nodes fun c o => wt (o.Hits (S c.cl c.rel)) (c.ψ H H'))
      = P.nodes fun c o => wt (o.Hits (S c.cl c.rel)) (c.ψ (narrow π H) (narrow π H')) := by
  simpa only [Prog.nodes, wt, if_false, sum_const_zero] using sum_widen π P H H' S fun _ _ _ => False
theorem widen_fits {D N : ℕ} {p : ℝ} : (P.Depth D → (P.widen π).Depth D) ∧ (P.Legal → (P.widen π).Legal) ∧
    (P.Closes N → (P.widen π).Closes N) ∧ (0 ≤ p → P.Coined p → (P.widen π).Coined p) ∧ (P.Plain → (P.widen π).Plain) := by
  have s : ∀ V h, Same ((Cfg.start : Cfg X Y (Wide M Z n) C n T).next (.act V h) ()) (Cfg.start : Cfg X Z M C n T) :=
    fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun h => ⟨False.elim, fun _ => all_body π (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => False.elim)
      (fun c' c o s a r => ?_) P _ _ (s _ _) trivial h⟩,
    fun h => ⟨⟨nofun, nofun⟩, fun _ => all_body π (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => ⟨nofun, nofun⟩)
      (fun c' c o s a => ?_) P _ _ (s _ _) trivial h⟩,
    fun h => ⟨nofun, fun _ => all_body π (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => nofun)
      (fun c' c o s a => ?_) P _ _ (s _ _) trivial h⟩,
    fun p0 h => ⟨fun _ => p0, fun _ => all_body π (·.coined ≤ p) (fun _ _ e a => a e) (fun _ _ _ _ s i _ => s.2.2.2.2.2.trans_le i)
      (fun c' c o s a e => (s.next π o e).2.2.2.2.2.trans_le (a _)) P _ _ (s _ _) p0 h⟩,
    fun h => ⟨⟨nofun, nofun, nofun⟩, fun _ => all_body π (fun _ => True) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => ⟨nofun, nofun, nofun⟩) (fun c' c o s a => ?_) P _ _ (s _ _) trivial h⟩⟩
  · exact s.2.2.2.1 ▸ a (by cases o <;> exact r)
  · rw [s.2.1]; cases o <;> simp_all [Op.wide]
  · rw [s.2.2.2.2.1]; cases o <;> simp_all [Op.wide]
  · cases o <;> simp_all [Op.wide]

theorem onto_mean {A B : Type} [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (onto : Function.Surjective φ)
    (f : B → ℝ) : 𝔼 a, f (φ a) = 𝔼 b, f b := by
  have : ∀ b, 𝔼 a, f (φ a) = 𝔼 a, f (φ a + b) := fun b => by
    obtain ⟨a₀, rfl⟩ := onto b
    exact (Fintype.expect_equiv (Equiv.addRight a₀) _ _ fun a => by simp).symm
  rw [← Fintype.expect_const (ι := B) (𝔼 a, f (φ a)), expect_congr rfl fun b _ => this b, expect_comm,
    ← Fintype.expect_const (ι := A) (𝔼 b, f b)]
  exact expect_congr rfl fun a _ => Fintype.expect_equiv (Equiv.addLeft (φ a)) _ _ fun _ => rfl
omit [Inhabited M] [Inhabited C] in
theorem narrow_mean (f : (X → Z) → ℝ) : 𝔼 H, f (narrow π H) = 𝔼 G : ∀ x, (π x).range, f fun x => G x :=
  onto_mean (AddMonoidHom.pi fun x => (π x).rangeRestrict.comp (Pi.evalAddMonoidHom (fun _ => Y) x))
    (fun G => by
      choose H e using fun x => (π x).rangeRestrict_surjective (G x)
      exact ⟨H, funext e⟩) fun G => f fun x => G x
/-- K2 for cells with the ranges of the π x. -/
theorem k2_narrow (H' : X → Y) {D g : ℕ} (depth : P.Depth D) (Tg : X → Z → Prop) {e : ℝ} (e0 : 0 ≤ e)
    (thin : ∀ x, Thin (fun z : (π x).range => Tg x z) e) (out : C → St Z M n T → Fin g → X) :
    𝔼 G : ∀ x, (π x).range, P.pr (fun x => G x) (narrow π H') (fun l w => ∃ i, Tg (out l w i) (G (out l w i)))
      ≤ (2 * √(min D T * T) + √g) ^ 2 * e := by
  have := k2 (unif Unit) (fun _ => P.widen π) (fun _ => H') (fun _ => (widen_fits π P (N := 0) (p := 0)).1 depth)
    (fun _ x y => Tg x (π x y)) (fun _ => e) (fun _ => e0) (fun _ x => by
      have m := onto_mean (π x).rangeRestrict (π x).rangeRestrict_surjective fun z => if Tg x z then 1 else 0
      have t := (thin x).div
      simp only [Fintype.expect_eq_sum_div_card, sum_boole, AddMonoidHom.coe_rangeRestrict] at m
      rw [mul_one_div] at t
      exact (div_le_iff₀ card_pos').1 (le_of_eq_of_le (by convert m; rw [card_filter]; push_cast; congr!) t)) fun _ l w => out l (down w)
  simp only [unif_mean, Fintype.expect_const] at this
  rw [← narrow_mean π fun G => P.pr G (narrow π H') fun l w => ∃ i, Tg (out l w i) (G (out l w i))]
  refine le_of_eq_of_le (expect_congr rfl fun H _ => ?_) this
  exact (widen_leaves π P H H' fun l _ w => ∃ i, Tg (out l w i) (narrow π H (out l w i))).symm
theorem firstBits_range (N w : ℕ) (z : Fin N → ZMod 2) : z ∈ (firstBits N w).range ↔ ∀ i : Fin N, w ≤ i → z i = 0 :=
  ⟨fun ⟨y, e⟩ i k => e ▸ if_neg (not_lt.2 k), fun h => ⟨z, funext fun i => by
    show (if (i : ℕ) < w then z i else 0) = z i
    split_ifs with k
    exacts [rfl, (h i (not_lt.1 k)).symm]⟩⟩

end OracleKit

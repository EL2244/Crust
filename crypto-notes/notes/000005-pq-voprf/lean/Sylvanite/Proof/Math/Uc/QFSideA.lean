import Sylvanite.Proof.Math.Uc.QFTrans
import Sylvanite.Proof.Math.Quantum.PrfVal
import Sylvanite.Proof.Math.Quantum.Keyed
import Sylvanite.Proof.Math.Sample.Small
/-! Game A of the renaming is the checked game, averaged over the last hashes. -/
open ENNReal Filter
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure

theorem wp_vec_zero {B α : Type} [Fintype B] (m : KProg B α) {f : α → Vec B → ℝ≥0∞}
    (h : ∀ a, f a 0 = 0) : wp m f 0 = 0 := by
  induction m with
  | pure a => exact h a
  | query i k ih => simp only [wp_query, map_zero, ih, Finset.sum_const_zero]
  | sample p k ih => simp only [wp_sample, ih, ex_const]

section
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem Mean.eq_uniform [Fintype Q] {f : (∀ q, R q) → ℝ≥0∞} {v} (h : Mean f v) :
    Ex (PMF.uniformOfFintype _) f = v := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h
  filter_upwards [eventually_ge_atTop Finset.univ] with D hD
  have hp : Patch (R := R) id fun η _ => η := ⟨fun _ _ _ => rfl, fun _ _ q h => absurd rfl (h q)⟩
  rw [hp.ex_window fun i => hD (Finset.mem_univ i)]
  simp only [ex_const]; rfl

theorem ex_evalAt {M : Reg Q} {α : Type} (c : Prog R M Q R α) (H : ∀ q, R q) (g : α → ℝ≥0∞) :
    Ex (evalAt c H) g = wp (c.sim (kstep ask fun q (u : Unit) => PMF.pure (H q, u)) ())
      (out fun o => g o.1) M.init.1 := by
  rw [← ex_den, ← eval_den, eval_eq_run, ex_map]

variable {M : Reg Q} {L : Log Q R} {β : Type}

theorem always_cread_gets (q : Q) (L : Log Q R) (ψ : Vec (Bas R M)) :
    Always (cread q L) (fun o _ => Nizk.Extends L o.2 ∧ o.2.get q = some o.1) ψ := by
  cases h : L.get q with
  | some r => rw [cread_of_some h]; exact ⟨.refl _, h⟩
  | none =>
    simp only [cread, h, always_map]
    exact .of_forall _ (fun r _ => ⟨Nizk.extends_cons h r, Log.get_cons_self ..⟩) _

open Classical in
theorem wp_cmeas_const {g : Part R → β} {k : β} {ψ : Vec (Bas R M)}
    (h : ∀ b, ψ b ≠ 0 → g (view L b.2) = k) {F : β → Vec (Bas R M) → ℝ≥0∞} (hF : ∀ a, F a 0 = 0) :
    wp (cmeas g L) F ψ = F k ψ := by
  rw [wp_cmeas, Finset.sum_eq_single k]
  · congr 1; funext b
    by_cases e : ψ b = 0
    · simp [proj, e]
    · simp [proj, h b e]
  · intro i _ hi
    rw [show proj (fun b => g (view L b.2) = i) ψ = 0 from ?_, hF]
    funext b
    by_cases e : ψ b = 0
    · simp [proj, e]
    · simp [proj, h b e, Ne.symm hi]
  · intro hk
    have : ψ = 0 := funext fun b => by
      by_contra e; exact hk (Finset.mem_image.2 ⟨b.2, Finset.mem_univ _, h b e⟩)
    rw [this, map_zero, hF]

variable {X : Type} [Fintype X] [DecidableEq X] {x₀ : X}

theorem wp_cread_pad (q : Q) (F) (ψ : Vec (Bas R M)) :
    wp (cread (M := M.ext x₀) q L) F (pad x₀ ψ) = wp (cread q L) (fun o φ => F o (pad x₀ φ)) ψ := by
  cases e : L.get q with
  | some r => rw [cread_of_some e, cread_of_some e]; rfl
  | none =>
    by_cases hq : q ∈ M.D
    · rw [wp_cread_in (M := M.ext x₀) ⟨q, hq⟩ e, wp_cread_in ⟨q, hq⟩ e]
      simp only [swap_pad, take_pad]
    · rw [wp_cread_out (M := M.ext x₀) hq e, wp_cread_out hq e]

theorem cquery_pad {q : Query R M} {q' : Query R (M.ext x₀)} (h : ∀ b, q'.at' b = q.at' b.1)
    (hσ : ∀ G, q'.σ G = Equiv.prodCongr (q.σ G) (Equiv.refl _)) (ψ : Vec (Bas R M)) :
    cquery L q' (pad x₀ ψ) = pad x₀ (cquery L q ψ) := by
  have : ∀ φ, ctrl L q' (pad x₀ φ) = pad x₀ (ctrl L q φ) := fun φ => by
    funext b; simp [ctrl, LinearMap.funLeft_apply, pad, hσ]; rfl
  rw [cquery_eq, cquery_eq, swapAt_pad h, this, swapAt_pad h]
end

namespace Foreign
variable {K T Z : Type} {RK : K → Type} {RZ : Z → Type} {A N Ref Key Ld CK : Type}
  {F : Foreign RK T RZ N Ref Key Ld CK} [DecidableEq Ref] [DecidableEq K] [DecidableEq T]
  [DecidableEq Z] [DecidableEq N] [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [Fintype A]
  [DecidableEq A] [Nonempty A] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)] [Fintype T] [Fintype N]
  {M : Reg (Q3 K T Z)} {α β : Type} {d : ℕ}

/-! ### Windows -/

theorem ex_window_right (D : Finset (T ⊕ Z)) (f : (∀ z, RZ z) → ℝ≥0∞) :
    Ex (window (SumR (fun _ : T => A) RZ) D) (fun H => f fun z => H (.inr z)) =
      Ex (window RZ D.toRight) f := by
  have hp : Patch (R := SumR (fun _ : T => A) RZ) (fun i : D.toRight => .inr i.1) fun η H q =>
      match q with
      | .inl t => H (.inl t)
      | .inr z => if h : z ∈ D.toRight then η ⟨z, h⟩ else H (.inr z) :=
    ⟨fun _ _ i => dif_pos i.2, fun _ _ q h => by
      rcases q with t | z
      · rfl
      · exact dif_neg fun hz => h ⟨z, hz⟩ rfl⟩
  rw [hp.ex_window fun i => Finset.mem_toRight.1 i.2]
  simp only [window, ex_map]
  refine ex_congr _ fun η _ => (ex_congr _ fun t _ => congrArg f ?_).trans (ex_const ..)
  funext z
  by_cases hz : z ∈ D.toRight
  · simp only [extendOn, dif_pos hz]
  · simp only [extendOn, dif_neg hz, dif_neg (mt Finset.mem_toRight.2 hz)]

theorem below_of {f : (∀ y : T ⊕ Z, SumR (fun _ => A) RZ y) → ℝ≥0∞} {b : (∀ z, RZ z) → ℝ≥0∞} {v δ}
    (hb : Below b v) (h : ∀ H₀, rt (Ex (PMF.uniformOfFintype (T ⊕ N → A))
      fun H => f (joinH (fun t => H (.inl t)) H₀)) ≤ rt (b H₀) + δ) : Below f ((rt v + δ) ^ 2) := by
  have hp : Patch (R := SumR (fun _ : T => A) RZ) .inl fun η H => joinH η fun z => H (.inr z) :=
    ⟨fun _ _ _ => rfl, fun _ _ q h => by
      rcases q with t | z
      · exact absurd rfl (h t)
      · rfl⟩
  have hm : ∀ φ : (T → A) → ℝ≥0∞, Ex (PMF.uniformOfFintype (T ⊕ N → A)) (fun H => φ fun t => H (.inl t)) =
      Ex (PMF.uniformOfFintype (T → A)) φ := fun φ => by
    rw [← Sample.uniform_map_fst (α := T → A) (β := N → A),
      ← unif_map_equiv (Equiv.sumArrowEquivProdArrow T N A), ex_map, ex_map]
    rfl
  have mono : Monotone fun x => (rt x + δ) ^ 2 := fun _ _ e => by have := rt_mono e; dsimp only; gcongr
  have cont : Continuous fun x => (rt x + δ) ^ 2 :=
    (ENNReal.continuous_pow 2).comp (ENNReal.continuous_rpow_const.add continuous_const)
  have ht : Tendsto (Finset.toRight : Finset (T ⊕ Z) → Finset Z) atTop atTop :=
    tendsto_atTop_atTop.2 fun E => ⟨E.map .inr, fun D hD z hz =>
      Finset.mem_toRight.2 (hD (Finset.mem_map_of_mem _ hz))⟩
  refine le_trans (limsup_le_limsup (v := fun D => (rt (Ex (window RZ D.toRight) b) + δ) ^ 2) ?_)
    (le_trans ?_ (mono hb))
  · filter_upwards [eventually_ge_atTop (Finset.univ.map .inl)] with D hD
    rw [hp.ex_window fun i => hD (Finset.mem_map_of_mem _ (Finset.mem_univ i)), Hidden.ex_comm]
    refine (ex_window_right D fun H₀ => Ex (PMF.uniformOfFintype (T → A)) fun η => f (joinH η H₀)).trans_le
      (le_sq_of_rt_le (rt_Ex_le_add _ fun H₀ _ => ?_))
    rw [← hm]; exact h H₀
  · refine le_trans ?_ (mono.map_limsup_of_continuousAt _ cont.continuousAt).ge
    exact (limsup_comp (fun D => (rt (Ex (window RZ D) b) + δ) ^ 2) _ _).trans_le
      (limsup_le_limsup_of_le ht)

/-! ### Game A on a fixed function -/

/-- The calls of game A when the outer oracle is the function H. -/
noncomputable def kp (X : Ren RK (T ⊕ N) Ref Key) (H : T ⊕ N → A) : ∀ x : PQ RK A N Ref Key M,
    (Log K RK × Ren.Fixed Ref Key) × Unit →
    KProg (Bas RK (base A M)) (PR x × ((Log K RK × Ren.Fixed Ref Key) × Unit))
  | .inl (.act I), s => .query ⟨I.n, fun j => onW (I.K j)⟩ fun j => .pure (j, s)
  | .inl (.query m), s => (·, s) <$> apply (cquery s.1.1 (m.q H))
  | .inl (.inner c), s => (fun o => (o.1, (o.2, s.1.2), ())) <$> cread c s.1.1
  | .inl (.meas g), s => (·, s) <$> cmeas g s.1.1
  | .inl (.fix r), s => match s.1.2.lookup r with
    | some k => .pure (k, s)
    | none => (fun k => (k, (s.1.1, (r, k) :: s.1.2), ())) <$> cmeas (X.ka · r) s.1.1
  | .inl (.outer q), s => .pure (if (s.1.2.lookup (X.col q)).isSome then H q else Classical.arbitrary A, s)
  | .inr l, s => .pure ((), (s.1.1, l.map (·, none) ++ s.1.2), ())

theorem wp_stepP (X : Ren RK (T ⊕ N) Ref Key) (H : T ⊕ N → A) (x : PQ RK A N Ref Key M) (s t f ψ) :
    wp ((stepP X false x s).sim (kstep ask fun q (u : Unit) => PMF.pure (H q, u)) t)
      (fun o φ => o.1.elim 0 fun a => f (a.1, a.2, o.2) φ) ψ = wp (kp X H x (s, t)) f ψ := by
  have hh : ∀ q, (ask q : Comp (T ⊕ N) (fun _ => A) A).run
      (fun q (u : Unit) => PMF.pure (H q, u)) () = PMF.pure (H q, ()) := fun q => by simp
  have hc := wp_run_cop (β := Option Key) (R := RK) (M := base A M) (D₂ := Finset.univ)
    (ask (Q := T ⊕ N) (R := fun _ => A)) fun q (u : Unit) => PMF.pure (H q, u)
  rcases x with (I | m | c | g | r | q) | l
  · exact (wp_sim_map ..).trans (hc ..)
  · refine (wp_sim_map ..).trans ((wp_sim_bind ..).trans ((hc ..).trans ((wp_map ..).trans
      ((wp_apply ..).trans (Eq.trans ?_ ((wp_map ..).trans (wp_apply ..)).symm)))))
    have fin : ∀ φ, wp ((COp.swap (β := Option Key) s.1 m).run.sim
        (kstep ask fun q (u : Unit) => PMF.pure (H q, u)) ()) (fun o φ => f ((), s, o.2) φ) φ =
        f ((), s, ()) (swapAt s.1 m.any φ) := fun φ => (hc ..).trans ((wp_map ..).trans (wp_apply ..))
    rw [cquery_eq, m.swapAt_eq]
    by_cases hr : ∀ w, m.rgt w = none
    · rw [if_pos hr]
      refine (wp_sim_bind ..).trans ((hc ..).trans ((wp_map ..).trans ((wp_apply ..).trans
        ((fin _).trans ?_))))
      congr 2
      funext b
      simp only [ctrl, LinearMap.funLeft_apply]
      rw [show m.any.σ (view s.1 b.2).total = (m.q H).σ (view s.1 b.2).total from
        Equiv.ext fun w => m.reads _ _ _ _ (by simp [hr])]
    · rw [if_neg hr]
      exact (wp_sim_bind ..).trans ((wp_sim_query ..).trans ((wp_kstep_query hh ..).trans (fin _)))
  · have := wp_ap (β := Option Key) (M := base A M) (D₂ := Finset.univ) ask
      (fun q (u : Unit) => PMF.pure (H q, u)) (.ask c) s.1 t (fun o => f (o.1, (o.2.1, s.2), ())) ψ
    refine (wp_sim_map ..).trans ((wp_run ..).trans (Eq.trans (congrArg (wp _ · ψ) ?_)
      (this.trans (wp_map ..).symm)))
    funext o φ; rcases o with ⟨_ | a, t⟩ <;> rfl
  · rw [kp, wp_map]
    exact (wp_sim_map ..).trans ((hc ..).trans (wp_map ..))
  · simp only [stepP, Ren.step, kp]
    cases s.2.lookup r with
    | some k => rfl
    | none =>
      dsimp only
      rw [wp_map]
      exact (wp_sim_map ..).trans ((hc ..).trans (wp_map ..))
  · simp only [stepP, Ren.step, kp]
    cases s.2.lookup (X.col q) with
    | some k => exact (wp_sim_map ..).trans ((wp_sim_query ..).trans (ex_pure ..))
    | none => rfl
  · rfl

/-! ### Classical reads -/

/-- The result of a program on a table for K and a function for Z. -/
def evalK (L : Log K RK) (H : ∀ z, RZ z) : Comp (K ⊕ Z) (SumR RK RZ) β → Option β
  | .pure a => some a
  | .query (.inl c) k => (L.get c).bind fun r => evalK L H (k r)
  | .query (.inr z) k => evalK L H (k (H z))
  | .sample .. => none

theorem exists_log {L : Log K RK} {H : ∀ z, RZ z} {p : Comp (K ⊕ Z) (SumR RK RZ) β} {a}
    (h : evalK L H p = some a) : ∃ E : Log (K ⊕ Z) (SumR RK RZ), E.evalLog p = some a ∧
      (∀ z r, E.get (.inr z) = some r → H z = r) ∧ ∀ c r, E.get (.inl c) = some r → L.get c = some r := by
  have key : ∀ (E : Log (K ⊕ Z) (SumR RK RZ)) q r (k : _ → Comp (K ⊕ Z) (SumR RK RZ) β),
      E.evalLog (k r) = some a → (∀ r', E.get q = some r' → r' = r) →
      Log.evalLog (⟨q, r⟩ :: E) (.query q k) = some a := fun E q r k h1 h2 => by
    simp only [Log.evalLog, Log.get_cons_self, Option.bind_some]
    refine Nizk.evalLog_mono (fun q' r' e => ?_) h1
    by_cases e' : q' = q
    · subst e'; rw [h2 _ e]; exact Log.get_cons_self ..
    · exact (Log.get_cons_ne e' _ _).trans e
  induction p with
  | pure a => exact ⟨[], h, by simp [Log.get], by simp [Log.get]⟩
  | sample => cases h
  | query q k ih =>
    rcases q with c | z
    · obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨E, e1, e2, e3⟩ := ih r h2
      refine ⟨⟨.inl c, r⟩ :: E, key E _ r k e1 fun r' e => Option.some.inj ((e3 _ _ e).symm.trans h1),
        fun z r' e => e2 z r' ((Log.get_cons_ne (by simp) _ _).symm.trans e), fun c' r' e => ?_⟩
      by_cases e' : c' = c
      · subst e'; rw [Log.get_cons_self] at e; cases e; exact h1
      · exact e3 _ _ ((Log.get_cons_ne (by simpa using e') _ _).symm.trans e)
    · obtain ⟨E, e1, e2, e3⟩ := ih (H z) h
      refine ⟨⟨.inr z, H z⟩ :: E, key E _ _ k e1 fun r' e => (e2 _ _ e).symm, fun z' r' e => ?_,
        fun c r' e => e3 c r' ((Log.get_cons_ne (by simp) _ _).symm.trans e)⟩
      by_cases e' : z' = z
      · subst e'; rw [Log.get_cons_self] at e; cases e; rfl
      · exact e2 _ _ ((Log.get_cons_ne (by simpa using e') _ _).symm.trans e)

theorem subst_det {Y : Type} {RY : Y → Type} {p : Comp Z RZ β} (hp : p.Det) (H : ∀ z, RZ z) (a : β) :
    (p.subst fun z => (.pure (H z) : Comp Y RY _)) = .pure (evalD H a p) := by
  induction hp with
  | pure a => rfl
  | query q k _ ih => exact ih _

variable {X : Ren RK (T ⊕ N) Ref Key} {H : T ⊕ N → A} {H₀ : ∀ z, RZ z}

theorem wp_reads {p : Comp (K ⊕ Z) (SumR RK RZ) β} (hp : p.Det) (G : ∀ y : T ⊕ Z, SumR (fun _ => A) RZ y)
    (hG : ∀ z, G (.inr z) = H₀ z) (S) {f f'} (L)
    (h : ∀ a L' φ, Nizk.Extends L L' → evalK L' H₀ p = some a →
      f (a, L') φ = f' (a, (L', S), ()) (pad none φ)) (ψ : Vec (Bas RK M.left)) :
    wp ((p.subst (fun
      | .inl c => ask (R := SumR (SumR OpR APR) fun _ : Part RK → Option Key => Option Key) (.inl (.inr (.ask c)))
      | .inr z => pure (G (.inr z))) : GameX RK M.left (Option Key) β).sim coX L) f ψ =
    wp ((readKZ H₀ p).sim (kp X H) ((L, S), ())) f' (pad none ψ) := by
  induction hp generalizing L ψ with
  | pure a => exact h a L ψ (.refl _) rfl
  | query q k _ ih =>
    rcases q with c | z
    · refine (wp_sim_query ..).trans (Eq.trans ?_ (wp_sim_query ..).symm)
      simp only [kp, wp_map, wp_cread_pad]
      refine wp_congr_always ((always_cread_gets c L ψ).mono fun o φ ho => ih o.1 o.2
        (fun a L' φ e1 e2 => h a L' φ (ho.1.trans e1) ?_) φ)
      simp only [evalK, e1 _ _ ho.2, Option.bind_some, e2]
    · have := ih (H₀ z) L (fun a L' φ e1 e2 => h a L' φ e1 e2) ψ
      rw [← hG z] at this
      refine this.trans ?_
      rw [hG z]; rfl

theorem wp_ren {B σ : Type} (k : ∀ x : PQ RK A N Ref Key M, σ → KProg B (PR x × σ)) (x s f ψ) :
    wp ((ren x).sim k s) f ψ = wp (k (.inl x) s) f ψ := by rw [ren, sim_ask]

theorem wp_ask {B X σ : Type} {RX : X → Type} (k : ∀ x, σ → KProg B (RX x × σ)) (x s f ψ) :
    wp ((ask x).sim k s) f ψ = wp (k x s) f ψ := by rw [sim_ask]

theorem kp_query (m s f) (ψ : Vec (Bas RK (base A M))) :
    wp ((ren (.query m)).sim (kp X H) s) f ψ = f ((), s) (cquery s.1.1 (m.q H) ψ) := by
  rw [wp_ren, kp, wp_map, wp_apply]
theorem kp_inner (c L S f) (ψ : Vec (Bas RK (base A M))) :
    wp ((ren (.inner c)).sim (kp X H) ((L, S), ())) f ψ =
      wp (cread c L) (fun o => f (o.1, (o.2, S), ())) ψ := by rw [wp_ren, kp, wp_map]
theorem kp_meas (g L S f) (ψ : Vec (Bas RK (base A M))) :
    wp ((ren (.meas g)).sim (kp X H) ((L, S), ())) f ψ =
      wp (cmeas g L) (fun o => f (o, (L, S), ())) ψ := by rw [wp_ren, kp, wp_map]
theorem kp_fix {r} {S : Ren.Fixed Ref Key} (e : S.lookup r = none) (L f) (ψ : Vec (Bas RK (base A M))) :
    wp ((ren (.fix r)).sim (kp X H) ((L, S), ())) f ψ =
      wp (cmeas (X.ka · r) L) (fun k => f (k, (L, (r, k) :: S), ())) ψ := by
  rw [wp_ren, kp]; simp only [e]; rw [wp_map]
theorem kp_outer {q} {S : Ren.Fixed Ref Key} (e : (S.lookup (X.col q)).isSome) (L f)
    (ψ : Vec (Bas RK (base A M))) :
    wp ((ren (.outer q)).sim (kp X H) ((L, S), ())) f ψ = f (H q, (L, S), ()) ψ := by
  rw [wp_ren, kp]; simp only [e, if_true]; rfl

theorem wp_clear (t : T) (s f') (ψ : Vec (Bas RK M.left)) (h0 : ∀ o, f' o 0 = 0) :
    wp (((do ren (.query (mixT t)); cleared <$> ren (.act (clear A M))) :
      PProg RK A N Ref Key M A).sim (kp X H) s) f' (pad none ψ) = f' (H (.inl t), s) (pad none ψ) := by
  have e : ∀ o : Option A, onW (LinearMap.toMatrix' (clearK o))
      (cquery s.1.1 ((mixT (RK := RK) (M := M) t).q H) (pad none ψ)) =
      if o = some (H (.inl t)) then pad none ψ else 0 := fun o => by
    have hs : ∀ φ, swapAt s.1.1 ((mixT (RK := RK) (M := M) t).q H) φ = φ := fun φ =>
      funext fun b => swapAt_of_none (by simp [target, mixT]) _
    rw [cquery_eq, hs, hs]
    funext b
    refine (congrFun (LinearMap.toMatrix'_mulVec (clearK o) fun w =>
      ctrl s.1.1 ((mixT (RK := RK) (M := M) t).q H) (pad none ψ) (w, b.2)) b.1).trans ?_
    simp only [clearK, LinearMap.coe_mk, AddHom.coe_mk, ctrl, LinearMap.funLeft_apply, mixT, pad]
    by_cases hb : b.1.2 = none <;> by_cases ho : o = some (H (.inl t)) <;>
      simp [hb, ho, pad, Equiv.swap_apply_eq_iff]
  rw [wp_sim_bind, wp_ren, kp, wp_map, wp_apply, wp_sim_map, wp_ren, kp, wp_query]
  refine ((Fintype.equivFin (Option A)).symm.sum_comp fun o =>
    f' (o.getD (Classical.arbitrary A), s) (onW (LinearMap.toMatrix' (clearK o))
      (cquery s.1.1 ((mixT (RK := RK) (M := M) t).q H) (pad none ψ)))).trans ?_
  simp only [e]
  rw [Finset.sum_eq_single (some (H (.inl t)))] <;> simp +contextual [h0]

/-- Equal fixed keys. -/
def Alike (s S : Ren.Fixed Ref Key) : Prop := ∀ r, s.lookup r = S.lookup r

theorem Laws.step (h : F.Laws d) (x : Op (R3 RK A RZ) M ⊕ CQ K T Z Ref Ld N) {s S} (hs : Alike s S)
    (L) {f f'} (h0 : ∀ o, f' o 0 = 0) (hn : ∀ L φ, f (none, L) φ = 0) (hn' : ∀ t φ, f' (none, t) φ = 0)
    (hf : ∀ a s L S φ, Alike s S → f (some (a, s), L) φ = f' (some (a, s), (L, S), ()) (pad none φ))
    (ψ : Vec (Bas RK M.left)) :
    wp ((checked (F := F) (joinH (fun t => H (.inl t)) H₀) x s).sim coX L) f ψ =
      wp ((F.trStep H₀ x s).sim (kp (h.ren H₀) H) ((L, S), ())) f' (pad none ψ) := by
  rcases x with (I | q) | (((c | t | z) | (l | l)) | n)
  · simp only [checked, trStep, wp_sim_map, wp_ask, coX]
    exact Finset.sum_congr rfl fun j _ => (hf _ _ _ _ _ hs).trans (congrArg _ (onW_pad ..).symm)
  · simp only [checked, trStep, wp_sim_map, wp_ask, coX]
    erw [kp_query]
    rw [wp_co_query, cquery_pad (q := q.left (joinH (fun t => H (.inl t)) H₀))
      (q' := (mixQ H₀ q).q H) (fun _ => rfl) fun _ => rfl]
    exact hf _ _ _ _ _ hs
  · simp only [checked, one, trStep, subst_map, subst_ask, wp_sim_map, wp_ask, coX]
    erw [kp_inner, wp_cread_pad]
    exact wp_congr_always (.of_forall _ (fun o φ => hf _ _ _ _ _ hs) _)
  · have := wp_clear (X := h.ren H₀) (H := H) t ((L, S), ()) (fun o => f' (some (o.1, s), o.2)) ψ
      fun _ => h0 _
    simp only [wp_sim_bind, wp_sim_map] at this
    simp only [trStep, wp_sim_bind, wp_sim_map, this]
    exact hf _ _ _ _ _ hs
  · exact hf _ _ _ _ _ hs
  · exact hf _ _ _ _ _ fun r => by simp only [List.lookup_append, hs r]
  · simp only [checked, trStep, wp_sim_bind]
    refine wp_reads (h.det.1 l) _ (fun _ => rfl) S L (fun o L' φ _ he => ?_) ψ
    rcases o with _ | ⟨ck, e⟩
    · exact hf _ _ _ _ _ hs
    dsimp only
    split_ifs with hl
    · exact hf _ _ _ _ _ hs
    simp only [wp_sim_bind, wp_ask, wp_map, coX]
    erw [kp_meas]
    rw [wp_cmeas, wp_cmeas]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [proj_pad (M := M.left) fun db => e (view L' db) = k]
    dsimp only
    split_ifs with hk
    swap; · exact (hn ..).trans (hn' ..).symm
    have hl' : s.lookup (F.ref ck) = none := Option.not_isSome_iff_eq_none.1 hl
    obtain ⟨E, e1, e2, e3⟩ := exists_log he
    rw [wp_sim_map]
    erw [kp_fix ((hs _).symm.trans hl')]
    rw [wp_cmeas_const (k := k) (fun b hb => ?_) fun _ => h0 _]
    · refine hf _ _ _ _ _ fun r => ?_
      by_cases er : r = F.ref ck
      · subst er; simp [List.lookup_append, hl']
      · simp [List.lookup_append, List.lookup_cons, show (r == F.ref ck) = false by simpa using er, hs r]
    · have : e (view L' b.2) = k := by
        by_contra hc; exact hb (by simp only [pad, proj, LinearMap.coe_mk, AddHom.coe_mk]; erw [if_neg hc, ite_self])
      rw [hk] at this ⊢
      exact h.agree l E ck e e1 H₀ _ _ e2 (fun c r e' => view_of_get (e3 c r e') _) this
  · simp only [checked, one, trStep]
    cases e : (s.lookup (F.colN n)).join with
    | none => exact hf _ _ _ _ _ hs
    | some k =>
      simp only [onKZ, liftR, subst_bind, subst_subst, subst_ask]
      erw [subst_det (h.det.2.2.1 k n) H₀ none]
      cases e' : evalD H₀ none (F.point k n) with
      | none => exact hf _ _ _ _ _ hs
      | some t =>
        have : (S.lookup ((h.ren H₀).col (.inl t))).isSome := by
          show (S.lookup (F.col t)).isSome
          rw [← h.col H₀ k t n ((h.inv ..).2 e'), ← hs]
          cases e₂ : s.lookup (F.colN n) <;> simp [e₂] at e ⊢
        simp only [wp_sim_map]
        erw [kp_outer this]
        exact hf _ _ _ _ _ hs

theorem Laws.run (h : F.Laws d) (c : F.Ctx A M α) (g : α → ℝ≥0∞) {s S} (hs : Alike s S) (L)
    (ψ : Vec (Bas RK M.left)) :
    wp ((c.simE (checked (F := F) (joinH (fun t => H (.inl t)) H₀)) s).sim coX L)
      (out fun o => o.1.elim 0 fun a => g a.1) ψ =
    wp ((c.simE (F.trStep H₀) s).sim (kp (h.ren H₀) H) ((L, S), ()))
      (out fun o => o.1.elim 0 fun a => g a.1) (pad none ψ) := by
  induction c generalizing s S L ψ with
  | pure a => simp only [simE, sim_pure, wp_pure, out, nsq_pad]
  | sample p k ih => exact ex_congr _ fun b _ => ih b hs L ψ
  | query x k ih =>
    refine (wp_sim_bind ..).trans (Eq.trans ?_ (wp_sim_bind ..).symm)
    exact h.step x hs L (fun _ => wp_vec_zero _ fun _ => by simp [out, nsq])
      (fun _ _ => by simp [out]) (fun _ _ => by simp [out]) (fun a s L S φ e => ih a e L φ) ψ

theorem Laws.valA (h : F.Laws d) (c : F.Ctx A M α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (H₀) :
    Ex (PMF.uniformOfFintype (T ⊕ N → A)) (fun H => valK c g (joinH (fun t => H (.inl t)) H₀)) =
      h.val false c g H₀ := by
  refine Mean.eq_uniform ((mean_qrom _ ?_).congr fun H => ?_)
  · rintro (_ | ⟨_ | a, s⟩) <;> simp [hg]
  refine (ex_evalAt ..).trans ?_
  rw [valK, h.run c g (S := []) fun _ => rfl, pad_start]
  have := wp_simE _ _ _ (wp_stepP (h.ren H₀) H) (F.tr H₀ c) ([], []) ()
    (out fun o => o.1.elim 0 g) (start RK (base A M))
  rw [tr, wp_sim_map] at this
  refine Eq.trans (congrArg (wp _ · _) ?_) (this.trans (congrArg (wp _ · _) ?_))
  · funext o φ; rcases o with ⟨_ | a, t⟩ <;> simp [out]
  · funext o φ; rcases o with ⟨_ | a, t⟩ <;> simp [out]

end Foreign
end Sylvanite.Quantum

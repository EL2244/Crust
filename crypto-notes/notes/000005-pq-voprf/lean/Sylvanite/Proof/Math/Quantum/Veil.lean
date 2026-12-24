import Sylvanite.Proof.Math.Quantum.VeilStop
import Sylvanite.Proof.Math.Quantum.Resample
/-! The real game against the game with veiled points. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
variable {Q : Type} {R : Q → Type} {M : Reg Q} {Lab A K J B : Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Lab] [Fintype A]
  [Nonempty A] (I : Veil R M Lab A K J B) {α : Type} {c : VeilGame R M Lab A K J B α}

/-- On a set of basis states that both queries preserve and treat alike, they act alike. -/
theorem cquery_part {q q' : Query R M} {L L' : Log Q R} {P : M.W → Prop} (h : q.AgreeOff q' P)
    (hL : ∀ w, ¬ P w → ∀ c, q'.at' w = some c → L.get c = L'.get c) (ψ : Vec (Bas R M)) :
    cquery L q (proj (fun b => ¬ P b.1) ψ) = cquery L' q' (proj (fun b => ¬ P b.1) ψ) := by
  have zero : ∀ (q : Query R M) (L : Log Q R), (∀ H w, P (q.σ H w) ↔ P w) → ∀ b : Bas R M, P b.1 →
      cquery L q (proj (fun b => ¬ P b.1) ψ) b = 0 := fun q L hq b hb => by
    have hs : ∀ (φ : Vec (Bas R M)) (b : Bas R M), P b.1 → (∀ b' : Bas R M, P b'.1 → φ b' = 0) →
        swapAt L q φ b = 0 := fun φ b hb hφ => by
      cases e : target L q b.1 with
      | none => rw [swapAt_of_none e, hφ b hb]
      | some x => rw [swapAt_of_some e, swap_congr (φ := 0) fun o => hφ _ hb, map_zero]; rfl
    refine hs _ b hb fun b' hb' => hs _ _ ?_ fun b'' h'' => by simp [proj, h'']
    exact (hq (view L b'.2).total _).1 (by simpa using hb')
  funext b
  by_cases hb : P b.1
  · rw [zero q L h.keep b hb, zero q' L' h.keep' b hb]
  generalize proj (fun b => ¬ P b.1) ψ = φ
  have ht : target L q b.1 = target L' q' b.1 := Option.ext fun x => by
    rw [target_eq_some, target_eq_some, h.at_eq _ hb]
    exact and_congr_right fun e => by rw [hL _ hb _ e]
  have hc : ∀ (φ : Vec (Bas R M)) db, ctrl L q φ (b.1, db) = ctrl L' q' φ (b.1, db) := fun φ db => by
    rw [ctrl_apply, ctrl_apply, ← src_congr (q := q') (L := L) (L' := L') (b := (b.1, db))
      (b' := (b.1, db)) rfl fun c e => by
      simp [view, hL _ hb c e]]
    congr 2
    rw [src, src, eq_comm, Equiv.symm_apply_eq, ← h.σ_eq, Equiv.apply_symm_apply]
    rw [← h.keep, Equiv.apply_symm_apply]
    exact hb
  cases e : target L' q' b.1 with
  | none => rw [cquery_of_none e, cquery_of_none (ht.trans e)]; exact hc _ _
  | some x => rw [cquery_of_some e, cquery_of_some (ht.trans e)]; exact swap_congr fun o => hc _ _

namespace Veil

/-- The veiled entries as a table. -/
def table (T : List (Lab × A)) : Log Q R := T.map fun e => ⟨(I.pt e.1).1, (I.pt e.1).2.symm e.2⟩

theorem table_none {T : List (Lab × A)} {x} : (I.table T).get x = none ↔ ¬ I.Veiled T x := by
  simp [Log.get, List.dlookup_eq_none, table, Veiled, List.keys]

theorem get_app (T L : Log Q R) (q) : Log.get (T ++ L) q = (T.get q).or (L.get q) :=
  List.dlookup_append ..

/-- A read with the veiled entries in front. -/
noncomputable def readV (x : Q) (s : List (Lab × A) × Log Q R) :
    KProg (Bas R M) (R x × Log Q R) :=
  match (I.table s.1).get x with
  | some r => .pure (r, s.2)
  | none => cread x s.2

open Classical in
/-- The real game with the veiled entries kept apart from the log. -/
noncomputable def realK : ∀ x : VeilX R M Lab A K J B, List (Lab × A) × Log Q R →
    KProg (Bas R M) (VeilXR x × (List (Lab × A) × Log Q R))
  | .inl (.inl (.query q)), s => (·, s) <$> apply (cquery (I.table s.1 ++ s.2) q)
  | .inl (.inr q), s => (fun o => (o.1, s.1, o.2)) <$> I.readV q s
  | .inr (.hide l), s => match (I.table s.1).get (I.pt l).1 with
    | some r => .pure ((I.pt l).2 r, s)
    | none => (fun o => ((I.pt l).2 o.1, (l, (I.pt l).2 o.1) :: s.1, s.2)) <$> cread (I.pt l).1 s.2
  | .inr (.alt k q), s => if (I.qr k).AgreeOff q (I.p k) then
      (·, s) <$> apply (cquery (I.table s.1 ++ s.2) (I.qr k)) else idealK (.inr (.alt k q)) s
  | .inr (.altAsk j _), s => (fun o => ((I.ar j).2 o.1, s.1, o.2)) <$> I.readV (I.ar j).1 s
  | x, s => idealK x s

theorem idealK_sub (x : VeilX R M Lab A K J B) (s) : Sub (idealK x s) := (Sub.sim co_sub _ _).map _

theorem readV_sub (x s) : Sub (I.readV x s) := by
  unfold readV; split
  exacts [.pure _, cread_sub _ _]

theorem realK_sub (x : VeilX R M Lab A K J B) (s) : Sub (I.realK x s) := by
  rcases x with ((_ | q) | q) | (l | _ | ⟨k, q⟩ | _)
  · exact idealK_sub _ _
  · exact (Sub.apply fun ψ => (nsq_cquery ψ).le).map _
  · exact (I.readV_sub _ _).map _
  · simp only [realK]; split
    exacts [.pure _, (cread_sub _ _).map _]
  · exact idealK_sub _ _
  · simp only [realK]; split
    exacts [(Sub.apply fun ψ => (nsq_cquery ψ).le).map _, idealK_sub _ _]
  · exact (I.readV_sub _ _).map _

theorem wp_cread_same {q : Q} {L L' : Log Q R} (h : L'.get q = L.get q)
    {f f' : R q × Log Q R → Vec (Bas R M) → ℝ≥0∞}
    (h₁ : ∀ r, L.get q = some r → f' (r, L') = f (r, L))
    (h₂ : L.get q = none → ∀ r, f' (r, ⟨q, r⟩ :: L') = f (r, ⟨q, r⟩ :: L)) (ψ) :
    wp (cread q L') f' ψ = wp (cread q L) f ψ := by
  cases e : L.get q with
  | some r => simp only [cread, h, e, wp, h₁ r e]
  | none => simp only [cread, h, e, wp_map, h₂ e]

theorem wp_readV {x T L L'} (h : Log.Same L' (I.table T ++ L))
    {f f' : R x × Log Q R → Vec (Bas R M) → ℝ≥0∞}
    (hf : ∀ r L L', Log.Same L' (I.table T ++ L) → f' (r, L') = f (r, L)) (ψ) :
    wp (cread x L') f' ψ = wp (I.readV x (T, L)) f ψ := by
  have hq := (h x).trans (get_app ..)
  unfold readV
  cases eT : (I.table T).get x with
  | some r =>
    rw [eT, Option.some_or] at hq
    simp only [cread_of_some hq, wp, hf r L L' h]
  | none =>
    rw [eT, Option.none_or] at hq
    refine wp_cread_same hq (fun r _ => hf r _ _ h) (fun _ r => hf r _ _ fun q' => ?_) ψ
    by_cases e' : q' = x
    · subst e'; simp [get_app, eT]
    · simp [get_app, Log.get_cons_ne e', h q']

/-- Unveiling moves an entry from the table to the log. -/
theorem same_unveil {T : List (Lab × A)} (hn : (T.map fun e => (I.pt e.1).1).Nodup) {l a}
    (ha : T.lookup l = some a) (L : Log Q R) : Log.Same (I.table T ++ L)
      (I.table (T.filter (·.1 ≠ l)) ++ ⟨(I.pt l).1, (I.pt l).2.symm a⟩ :: L) := fun q => by
  induction T with
  | nil => simp at ha
  | cons e T ih =>
    obtain ⟨l', a'⟩ := e
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases e : l' = l
    · subst e
      obtain rfl : a' = a := by simpa using ha
      have hT : T.filter (·.1 ≠ l') = T := List.filter_eq_self.2 fun x hx => by
        simpa using fun e : x.1 = l' => hn.1 (List.mem_map.2 ⟨x, hx, by rw [e]⟩)
      have h0 : (I.table T).get (I.pt l').1 = none :=
        I.table_none.2 fun ⟨x, hx, e⟩ => hn.1 (List.mem_map.2 ⟨x, hx, e⟩)
      rw [List.filter_cons_of_neg (by simp), hT]
      show Log.get (_ :: (I.table T ++ L)) q = _
      by_cases e' : q = (I.pt l').1
      · subst e'; simp [get_app, h0]
      · simp [get_app, Log.get_cons_ne e']
    · rw [List.lookup_cons, show (l == l') = false by simpa using Ne.symm e] at ha
      rw [List.filter_cons_of_pos (by simpa using e)]
      show Log.get (_ :: (I.table T ++ L)) q = Log.get (_ :: (I.table _ ++ _)) q
      by_cases e' : q = (I.pt l').1
      · subst e'; simp
      · rw [Log.get_cons_ne e', Log.get_cons_ne e', ih hn.2 ha]

theorem link (hw : c.Cost I.wBad 0) (g : α → ℝ≥0∞) {T L L'}
    (hn : (T.map fun e => (I.pt e.1).1).Nodup) (h : Log.Same L' (I.table T ++ L)) (ψ) :
    cval (c.subst I.real) g L' ψ = wp (c.sim I.realK (T, L)) (out fun o => g o.1) ψ := by
  induction c generalizing T L L' ψ with
  | pure a => rfl
  | sample p k ih => exact tsum_congr fun b => congrArg _ (ih b (cost_of_sample hw b) hn h ψ)
  | query x k ih =>
    obtain ⟨h0, hk⟩ := hw.of_query
    have wf : I.Wf x := by by_contra e; simp [wBad, e] at h0
    replace ih := fun r => @ih r ((hk r).mono (Nat.zero_sub _).le)
    rw [wp_sim_query]
    rcases x with ((i | q) | q) | (l | ⟨l, x, e⟩ | ⟨j, q⟩ | ⟨j, x⟩)
    · exact (cval_act ..).trans (Finset.sum_congr rfl fun j _ => ih j hn h _)
    · refine (cval_cquery ..).trans ?_
      rw [realK, wp_map, wp_apply, cquery_of_agree fun c _ => h c]
      exact ih _ hn h _
    · refine (cval_ask ..).trans ?_
      rw [realK, wp_map]
      exact I.wp_readV h (fun r L L' h => funext fun φ => ih r hn h φ) ψ
    · refine (cval_ask ..).trans ?_
      have hq := (h (I.pt l).1).trans (get_app ..)
      simp only [realK]
      cases eT : (I.table T).get (I.pt l).1 with
      | some r =>
        rw [eT, Option.some_or] at hq
        rw [cread_of_some hq]
        exact ih _ hn h ψ
      | none =>
        rw [eT, Option.none_or] at hq
        rw [wp_map]
        have hn' : ∀ a : A, (((l, a) :: T).map fun e => (I.pt e.1).1).Nodup := fun a =>
          List.nodup_cons.2 ⟨fun e => I.table_none.1 eT (List.mem_map.1 e), hn⟩
        have hp : ∀ r, Log.Same (⟨(I.pt l).1, r⟩ :: L') (I.table ((l, (I.pt l).2 r) :: T) ++ L) :=
          fun r => by simpa [table] using h.cons (I.pt l).1 r
        refine wp_cread_same hq (fun r hr => funext fun φ => ih _ (hn' _) (fun q' => ?_) φ)
          (fun _ r => funext fun φ => ih _ (hn' _) (hp r) φ) ψ
        rw [← hp]
        by_cases e' : q' = (I.pt l).1
        · subst e'; simp [hq, hr]
        · rw [Log.get_cons_ne e']
    · obtain ⟨rfl, e'⟩ := Sigma.mk.inj (wf : (⟨(I.pt l).1, (I.pt l).2⟩ : Σ x, R x ≃ A) = _)
      cases e'
      simp only [realK, idealK, ideal]
      cases ea : T.lookup l with
      | none => exact ih () hn h ψ
      | some a =>
        exact ih () (hn.sublist (List.filter_sublist.map _))
          (fun q => (h q).trans (I.same_unveil hn ea L q)) ψ
    · refine (cval_cquery ..).trans ?_
      rw [realK, if_pos (show (I.qr j).AgreeOff q (I.p j) from wf), wp_map, wp_apply, cquery_of_agree fun c _ => h c]
      exact ih _ hn h _
    · refine (cval_ask ..).trans ?_
      rw [realK, wp_map]
      exact I.wp_readV h (fun r L L' h => funext fun φ => ih _ hn h φ) ψ

/-- The two handlers agree off the basis states in `Meets` or `Knows`. -/
theorem agree (x : VeilX R M Lab A K J B) (s : List (Lab × A) × Log Q R) (ψ : Vec (Bas R M))
    (f) (hf : ∀ a, Eff (f a)) :
    let φ := proj (fun b => ¬ (I.Meets s.1 x b.1 ∨ I.Knows s.1 x (view s.2 b.2))) ψ
    wp (I.realK x s) f φ = wp (idealK x s) f φ := by
  intro φ
  have zero : (∀ b : Bas R M, I.Meets s.1 x b.1 ∨ I.Knows s.1 x (view s.2 b.2)) →
      wp (I.realK x s) f φ = wp (idealK x s) f φ := fun h => by
    have : φ = 0 := funext fun b => by simp [φ, proj, h b]
    rw [this, (Eff.wp (I.realK_sub _ _) hf).zero, (Eff.wp (idealK_sub _ _) hf).zero]
  have tab : ∀ c, ¬ I.Veiled s.1 c → Log.get (I.table s.1 ++ s.2) c = s.2.get c := fun c h => by
    rw [get_app, I.table_none.2 h, Option.none_or]
  rcases x with ((i | q) | q) | (l | ⟨l, x, e⟩ | ⟨j, q⟩ | ⟨j, x⟩)
  · rfl
  · refine .trans ?_ (wp_co_query q fun o => f ((), s.1, o.2)).symm
    rw [realK, wp_map, wp_apply]
    simp only [φ, Meets, Knows, or_false]
    rw [cquery_part (P := fun w => ∃ c, q.at' w = some c ∧ I.Veiled s.1 c) (q' := q) (L' := s.2)
      ⟨by simp [q.keeps], by simp [q.keeps], fun _ _ => rfl, fun _ _ _ => rfl⟩
      fun w hw c e => tab c fun h => hw ⟨c, e, h⟩]
  · by_cases h : I.Veiled s.1 q
    · exact zero fun _ => .inl h
    · rw [realK, wp_map, readV, I.table_none.2 h]
      simp only [idealK, ideal, gop, Comp.sim_map, Comp.sim_ask, wp_map]
      rfl
  · by_cases h : I.Veiled s.1 (I.pt l).1
    · exact zero fun _ => .inr (.inl h)
    simp only [realK, I.table_none.2 h, wp_map]
    rw [wp_cread_empty (fun b hb => by simp [φ, proj, Knows, hb]) fun _ => hf _]
    show Ex (unif R _) _ = Ex (PMF.uniformOfFintype A) fun a => f (a, (l, a) :: s.1, s.2) φ
    simp only [Ex, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_congr (I.pt l).2]
    exact Equiv.sum_comp (I.pt l).2 fun a => _ * f (a, (l, a) :: s.1, s.2) φ
  · rfl
  · simp only [realK]
    split_ifs with h
    swap; · rfl
    refine .trans ?_ (wp_co_query q fun o => f ((), s.1, o.2)).symm
    rw [wp_map, wp_apply]
    simp only [φ, Meets, Knows, or_false]
    have hat : ∀ H w, ¬ I.p j w → q.at' ((I.qr j).σ H w) = q.at' w := fun H w hw => by
      rw [h.σ_eq H w hw, q.keeps]
    rw [cquery_part (P := fun w => I.p j w ∨ ∃ c, q.at' w = some c ∧ I.Veiled s.1 c) (q' := q)
      (L' := s.2) ⟨fun H w => by by_cases hw : I.p j w <;> simp [h.keep, hw, hat],
        by simp [q.keeps, h.keep'], fun w hw => h.at_eq w fun e => hw (.inl e),
        fun H w hw => h.σ_eq H w fun e => hw (.inl e)⟩
      fun w hw c e => tab c fun h => hw (.inr ⟨c, e, h⟩)]
  · by_cases h : I.ar j ≠ x ∨ I.Veiled s.1 x.1
    · exact zero fun _ => .inl h
    · obtain ⟨h₁, h₂⟩ := not_or.1 h
      obtain rfl := not_not.1 h₁
      rw [realK, wp_map, readV, I.table_none.2 h₂]
      simp only [idealK, ideal, gop, Comp.sim_map, Comp.sim_ask, wp_map]
      rfl

/-- **Veiling.** -/
theorem veil_close {T n : ℕ} (hw : c.Cost I.wBad 0) (hT : c.Cost wA T) (hn : c.Cost wC n)
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (L : Log Q R) :
    let real := cval (c.subst I.real) g L (start R M)
    let ideal := cval (c.sim ideal []) (fun o => g o.1) L (start R M)
    let d := 2 * rt (T * I.totA c L) + 2 * rt (n * I.totC c L)
    rt real ≤ rt ideal + d ∧ rt ideal ≤ rt real + d := by
  intro real ideal d
  have e₁ : real = _ := I.link hw g (T := []) (L := L) List.nodup_nil (fun _ => rfl) _
  have e₂ : ideal = wp (c.sim idealK ([], L)) (out fun o => g o.1) (start R M) :=
    (wp_idealK c [] L (out fun o => g o.1) _).symm
  have bound : ∀ (x : VeilX R M Lab A K J B) (s : List (Lab × A) × Log Q R) (ψ : Vec (Bas R M)),
      2 * rt (nsq (proj (fun b => I.Meets s.1 x b.1 ∨ I.Knows s.1 x (view s.2 b.2)) ψ)) ≤
      rt (4 * nsq (proj (fun b => I.Meets s.1 x b.1) ψ)) +
        rt (4 * nsq (proj (fun b => I.Knows s.1 x (view s.2 b.2)) ψ)) := fun x s ψ => by
    rw [rt_four_mul, rt_four_mul, ← mul_add]
    gcongr
    refine (rt_mono ?_).trans (rt_add_le _ _)
    simp only [nsq_proj, wsq, ← Finset.sum_add_distrib, ← add_mul]
    refine Finset.sum_le_sum fun b _ => mul_le_mul_left ?_ _
    split_ifs <;> simp_all
  have H := hybrid_tot₂ (h := I.realK) (h' := idealK) I.realK_sub (fun _ _ => True) wA wC
    (fun x s ψ => 4 * nsq (proj (fun b => I.Meets s.1 x b.1) ψ))
    (fun x s ψ => 4 * nsq (proj (fun b => I.Knows s.1 x (view s.2 b.2)) ψ))
    (fun x s ψ h => by rw [nsq_proj_false fun b => I.meets_zero x _ _ h, mul_zero])
    (fun x s ψ h => by rw [nsq_proj_false fun b => I.knows_zero x _ _ h, mul_zero])
    (fun _ _ _ _ => .of_forall _ (fun _ _ => trivial) _) hT hn
    (f := out fun o => g o.1) (Eff.out fun _ => hg _) (s := ([], L)) (ψ := start R M) trivial
  simp only [tot_const_mul, mul_left_comm _ (4 : ℝ≥0∞), rt_four_mul (_ * tot ..), add_assoc] at H
  rw [e₁, e₂]
  exact ⟨H.1 fun x s ψ _ => (Dev.of_part (I.realK_sub x s) (idealK_sub x s) _ ψ
      (I.agree x s ψ)).mono (bound x s ψ),
    H.2 fun x s ψ _ => (Dev.of_part (idealK_sub x s) (I.realK_sub x s) _ ψ
      fun f hf => (I.agree x s ψ f hf).symm).mono (bound x s ψ)⟩

end Veil
end Sylvanite.Quantum

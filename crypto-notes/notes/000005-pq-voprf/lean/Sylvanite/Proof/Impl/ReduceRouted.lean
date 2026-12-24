import Sylvanite.Proof.Impl.ReduceTableCode
import Sylvanite.Proof.Math.Cost.LayerMain
/-! Routed steps of a layer: their law and their cost. -/
open ENNReal Aeneas Aeneas.Std sylvanite_reduce
namespace Sylvanite.Cost
open Final Model Impl Impl.Table _root_.Sylvanite.Comp Privacy
variable {G' α : Type} {RG' : G' → Type} {H : Bytes → Block} (P : Program) (D : Below G' RG')

/-- The program's test decides `pub` in at most `d` steps; long strings are public. -/
structure Program.Routes (pub : Bytes → Bool) (d : ℕ) : Prop where
  val : ∀ s, P.route s = .ok (pub (bytesV s.val))
  long : ∀ b, 2 ^ 31 ≤ b.length → pub b = true
  steps : ∀ s, (P.routeTr s).length ≤ d

theorem ofResult_ok (a : α) : Option.ofResult (.ok a) = some a := by simp [Option.ofResult]

variable {P} {pub : Bytes → Bool} {d : ℕ} (hr : P.Routes pub d)
include hr

theorem routed_cost {w : TOp ⊕ Bytes → ℕ} {u : ℕ} (hu : ∀ n, w (.inl (.tick n)) ≤ u * n) (b) {c}
    (h1 : pub b = true → w (.inr b) ≤ c)
    (h2 : pub b = false → b.length < 2 ^ 31 → w (.inl (.priv b)) ≤ c) :
    (routed P b).Cost w (u * d + c) := by
  by_cases hb : b.length < 2 ^ 31
  · obtain ⟨s, e, rfl, -⟩ := toSlice_some hb
    simp only [routed, e, hr.val, ofResult_ok, Option.some.injEq]
    refine ((Comp.Cost.ask _).mono ((hu _).trans (Nat.mul_le_mul_left _ (hr.steps s)))).bind fun _ => ?_
    split
    · exact (Comp.Cost.ask _).mono (h1 ‹_›)
    · exact (Comp.Cost.ask _).mono (h2 (by simp_all) hb)
  · simp only [routed, toSlice, dif_neg hb]
    exact (Comp.Cost.ask _).mono ((h1 (hr.long b (by omega))).trans (by omega))

theorem routed_run (F : Fun2) (b) :
    (routed P b).run (semF H) F = PMF.pure (blend pub H F.2 b, F) := by
  by_cases hb : b.length < 2 ^ 31
  · obtain ⟨s, e, rfl, -⟩ := toSlice_some hb
    simp only [routed, e, hr.val, ofResult_ok, Option.some.injEq, blend]
    refine (PMF.pure_bind ..).trans ?_
    cases pub (bytesV s.val) <;> exact PMF.pure_bind ..
  · simp only [routed, toSlice, dif_neg hb, blend, hr.long b (by omega)]
    exact run_ask ..

theorem lift_zero {w : TOp ⊕ Bytes → ℕ} (hu : ∀ n, w (.inl (.tick n)) = 0) (h1 : ∀ b, w (.inr b) = 0)
    (h2 : ∀ b, b.length < 2 ^ 31 → w (.inl (.priv b)) = 0) (c : Ticking α) :
    (Upper.lift (routed P) c).Cost w 0 :=
  Cost.subst (w := fun _ => 0) (by
    rintro (n | b)
    · exact (Comp.Cost.ask _).mono (hu n).le
    · simpa using routed_cost hr (u := 0) (fun n => by simp [hu]) b (c := 0) (fun _ => (h1 b).le)
        fun _ h => (h2 b h).le) (Cost.zero c)

theorem lift_fit (c : Ticking α) : (Upper.lift (routed P) c).Fit :=
  ⟨0, by norm_num, lift_zero hr (fun _ => rfl) (fun _ => rfl) (fun _ h => if_pos h) c⟩

omit hr in
theorem out_onPriv (c : Comp Bytes (fun _ => Block) α) (t : Tabs) :
    Upper.out H (c.subst fun b => Upper.op (.priv b) : Upper Bytes (fun _ => Block) α) t =
      out (unif _) c t.priv := by
  induction c generalizing t with
  | pure a => simp [Upper.out, PMF.pure_map]
  | query q k ih =>
    rw [subst_query, Upper.out_bind, out_query]
    erw [run_ask]
    simp only [semG, sem, PMF.bind_map, Function.comp_def, ih]
  | sample p k ih =>
    simp only [Upper.out, subst_sample, run_sample, PMF.map_bind, out_sample] at ih ⊢; simp only [ih]

omit hr in
theorem runF_onPriv (c : Comp Bytes (fun _ => Block) α) (F : Fun2) :
    (c.subst fun b => Upper.op (.priv b) : Upper Bytes (fun _ => Block) α).run (semF H) F =
      (c.eval F.2).map (·, F) := by
  induction c with
  | pure a => simp [PMF.pure_map]
  | query q k ih => exact (PMF.pure_bind ..).trans (ih _)
  | sample p k ih => simp only [subst_sample, run_sample, eval_sample, PMF.map_bind, ih]

/-- A routed run has the law of any program that computes its value from the private function. -/
theorem run_routed {f : Code α} (hf : f.Fine Env.fuel) {p : Comp Bytes (fun _ => Block) (Option α)}
    (hp : ∀ F, p.eval F = PMF.pure (f (blend pub H F)).val) :
    Eqv (fix H ((layerEnv P D).run true f)) (coin (out (unif _) p [])) := by
  refine (embed_fix _).trans fun _ _ _ => ?_
  rw [Upper.compile_eval H (lift_fit hr _), ← out_onPriv (H := H) p {}]
  congr 2
  refine Upper.out_congr H (lift_zero hr (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _)
    (Comp.Cost.subst (w := fun _ => 0) (fun b => Upper.op_cost wMark (.priv b)) (Cost.zero p)) (fun F => ?_) _
  rw [Upper.outF, Upper.outF, runF_onPriv, hp,
    Upper.runF_lift H hf.seq hf.total (routed_run hr F) (hf.few _), PMF.pure_map (·, F)]

/-- The ticks of a routed run. -/
theorem routed_ticks {w : (timed.E ⊕ Bytes) ⊕ G' → ℕ} (hu : ∀ n : ℕ, w (.inl (.inl n)) ≤ n)
    (hv : ∀ b, w (.inl (.inr b)) ≤ 1) {f : Code α} (hf : f.Fine Env.fuel) {W} {Q : Option α → Prop}
    (hW : ∀ H, (f H).steps + ((f H).asked.map fun b => d + opCost (.priv b)).sum ≤ W)
    (hQ : ∀ H, Q (f H).val) : ((layerEnv P D).run true f).Bound w W Q := by
  obtain ⟨m, hm, h⟩ := lift_fit hr (f.tree Env.fuel [])
  have b := Upper.lift_tree hf.seq hf.total (g := routed P) (w := Sum.elim opCost fun _ => 1) (u := 1)
    (fun k => by simp [opCost]) (c := fun b => d + opCost (.priv b)) (fun b => by
      simpa using routed_cost hr (w := Sum.elim opCost fun _ => 1) (u := 1) (fun k => by simp [opCost]) b
        (c := opCost (.priv b)) (fun _ => by simp [opCost]) fun _ _ => le_rfl)
    hf.few (by simpa using hW) hQ
  refine Bound.subst (w := wTime) ?_ ((Upper.machine_time (fun m T => ∃ t, RepO m T t)
    (fun _ _ _ e ⟨t, T, e', h⟩ => ⟨t, T, e', h.mono e⟩) table_bound b h
    ⟨_, _, rfl, rep_empty hm⟩).map _ ?_)
  · rintro ((n | _) | b)
    · exact (Comp.Cost.ask _).mono (hu n)
    · exact ((Comp.Cost.ask _).mono (hu 1)).bind (m := 0) fun _ => Cost.coin _ _
    · exact (Comp.Cost.ask _).mono (hv b)
  · rintro ⟨a, _⟩ ⟨h, t, T, rfl, -⟩; exact h

/-- The public hash calls of a routed run, for a weight that ignores ticks. -/
theorem routed_hashes {w : (timed.E ⊕ Bytes) ⊕ G' → ℕ} {v : Bytes → ℕ}
    (hu : ∀ n : ℕ, w (.inl (.inl n)) = 0) (hv : ∀ b, w (.inl (.inr b)) ≤ v b) {f : Code α}
    (hf : f.Fine Env.fuel) {W} (hW : ∀ H, ((f H).asked.map v).sum ≤ W) :
    ((layerEnv P D).run true f).Cost w W := by
  have b := (Upper.lift_tree hf.seq hf.total (g := routed P) (w := Sum.elim (fun _ => 0) v) (u := 0)
    (fun k => by simp) (c := v) (fun b => by
      simpa using routed_cost hr (w := Sum.elim (fun _ => 0) v) (u := 0) (fun k => by simp) b
        (c := v b) (fun _ => le_rfl) fun _ _ => Nat.zero_le _)
    hf.few (by simpa using hW) (P := fun _ => True) fun _ => trivial).cost
  have z : ∀ {β} {B : Machine Bytes (fun _ => Block) β}, B.Calls 0 → B.Cost (Sum.elim (fun _ => 0) v) 0 := by
    intro β B h
    unfold Machine.Calls at h
    induction B with
    | pure a => exact .pure _ _
    | query q k ih =>
      obtain ⟨h1, h2⟩ := h.of_query
      rcases q with q | q
      · exact Cost.query' (fun r => ih r (by simpa using h2 r)) (by simp)
      · simp at h1
    | sample p k ih => exact .sample _ _ _ fun b => ih b (h.of_sample b)
  refine Cost.subst (w := Sum.elim (fun _ => 0) v) ?_ ((Cost.sim ?_ b _).map _)
  · rintro ((n | _) | b)
    · exact (Comp.Cost.ask _).mono (hu n).le
    · exact ((Comp.Cost.ask _).mono (hu 1).le).bind (m := 0) fun _ => Cost.coin _ _
    · exact (Comp.Cost.ask _).mono (hv b)
  · rintro (q | x) s
    exacts [z (table_calls q s), (Comp.Cost.ask _).map _]

omit hr

theorem det_bind {Q β} {R : Q → Type} {c : Comp Q R α} {k : α → Comp Q R β} (h : c.Det)
    (hk : ∀ a, (k a).Det) : (c >>= k).Det := by
  induction h with
  | pure a => exact hk a
  | query q f _ ih => exact .query q _ ih

theorem det_ask {Q} {R : Q → Type} (q : Q) : (Comp.ask q : Comp Q R _).Det := .query _ _ fun _ => .pure _

theorem det_forFin {Q} {R : Q → Type} {n} {c : Fin n → Comp Q R α} (h : ∀ i, (c i).Det) :
    (Suite.forFin c).Det := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact det_bind (h _) fun _ => det_bind (ih fun _ => h _) fun _ => .pure _

theorem det_table {X RX} (q : TOp) (T) : (tableCode q T : Machine X RX _).Det := by
  have mp : ∀ {β γ} {c : Machine X RX β} (f : β → γ), c.Det → (f <$> c).Det :=
    fun f h => det_bind h fun _ => .pure _
  have ex : ∀ {α} (m : Result α) t, (Machine.exec m t : Machine X RX _).Det := fun _ _ => mp _ (det_ask _)
  have an : ∀ b f t, (Machine.answer b f t : Machine X RX _).Det := fun b f t => by
    unfold Machine.answer; split
    · exact .pure _
    · exact det_bind (det_forFin fun _ => det_ask _) fun _ => mp _ (ex ..)
  cases q <;> cases T <;> first
    | exact mp _ (det_ask _) | exact .pure _ | exact an .. | exact mp _ (ex ..) | skip
  simp only [tableCode]; split
  exacts [.pure _, mp _ (ex ..)]

theorem det_sim {Q Q' σ} {R : Q → Type} {R' : Q' → Type} {h : ∀ q, σ → Comp Q' R' (R q × σ)}
    (hh : ∀ q s, (h q s).Det) {c : Comp Q R α} (hc : c.Det) (s) : (c.sim h s).Det := by
  induction hc generalizing s with
  | pure a => exact .pure _
  | query q k _ ih => exact det_bind (hh q s) fun _ => ih _ _

theorem det_subst {Q Q'} {R : Q → Type} {R' : Q' → Type} {g : ∀ q, Comp Q' R' (R q)}
    (hg : ∀ q, (g q).Det) {c : Comp Q R α} (hc : c.Det) : (c.subst g).Det := by
  induction hc with
  | pure a => exact .pure _
  | query q k _ ih => exact det_bind (hg q) ih

variable (P) in
theorem layerEnv_paid : (layerEnv P D).Paid isTick := by
  have wd : Words isTick (word : timed.Adv G' RG' _) :=
    Words.word (Q := (timed.E ⊕ Bytes) ⊕ G') (R := SumR (SumR timed.RE fun _ => Block) RG')
      (.inl (.inl (1 : ℕ))) (fun _ w => .pure w) (Nat.le_refl 1) fun _ _ => .pure _
  refine ⟨fun _ => .ask _, wd, fun _ => .ask _, fun b f => ?_, fun _ _ => .pure _, .pure _, .pure _,
    fun m => ?_⟩
  · cases b
    · exact Words.subst (fun _ => .ask _) (det_tree ..)
    · refine Words.subst (by rintro ((_ | _) | _); exacts [.ask _, wd, .ask _])
        (det_bind (det_sim ?_ (det_subst ?_ (det_tree ..)) _) fun _ => .pure _)
      · rintro (q | x) s; exacts [det_table .., det_bind (det_ask _) fun _ => .pure _]
      · rintro (n | b)
        · exact det_ask _
        · simp only [routed]; split
          · refine det_bind (det_ask _) fun _ => ?_
            split <;> exact det_ask _
          · exact det_ask _
  · simp only [layerEnv]; cases D.dec m; exacts [.pure _, (Words.ask _).map _]

end Sylvanite.Cost

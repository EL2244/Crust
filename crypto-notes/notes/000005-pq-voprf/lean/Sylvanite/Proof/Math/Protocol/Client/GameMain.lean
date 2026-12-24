import Sylvanite.Proof.Math.Protocol.Client.GameMid
import Sylvanite.Proof.Math.Protocol.Client.GameBad
/-! Real clients against the hybrid: one session replacement per start, until a bad table. -/
open PMF ENNReal
namespace Sylvanite.Client
open Sylvanite.Comp hiding pure bind
open Privacy Suite
variable {S : Suite} {α β A B : Type}

theorem cl_fixed {c : S.M α} (hc : c.Cost (wCl S) 0) (L : S.Logs) (b : S.cl.L) :
    c.run S.rom (L.1, b, L.2.2) = (c.run S.rom L).map (fun o => (o.1, (o.2.1, b, o.2.2.2))) ∧
    ∀ o ∈ (c.run S.rom L).support, o.2.2.1 = L.2.1 := by
  induction c generalizing L with
  | pure a => simp [PMF.pure_map]
  | sample p k ih =>
    refine ⟨?_, fun o ho => ?_⟩
    · simp only [run_sample, PMF.map_bind]; congr 1; funext x; exact (ih x (hc.of_sample x) L).1
    · simp only [run_sample, mem_support_bind_iff] at ho
      obtain ⟨x, -, ho⟩ := ho; exact (ih x (hc.of_sample x) L).2 o ho
  | query q k ih =>
    have h := hc.of_query
    have hk : ∀ r, (k r).Cost (wCl S) 0 := by simpa using h.2
    rcases q with q | q | q
    · refine ⟨?_, fun o ho => ?_⟩
      · simp only [run_query, rom_h, PMF.map_bind, PMF.bind_map, Function.comp_def]
        congr 1; funext x; exact (ih x.1 (hk _) (x.2, L.2)).1
      · simp only [run_query, rom_h, PMF.bind_map, mem_support_bind_iff] at ho
        obtain ⟨x, -, ho⟩ := ho; exact (ih x.1 (hk _) (x.2, L.2)).2 o ho
    · simp [wCl] at h
    · refine ⟨?_, fun o ho => ?_⟩
      · simp only [run_query, rom_pk, PMF.map_bind, PMF.bind_map, Function.comp_def]
        congr 1; funext x; exact (ih x.1 (hk _) (L.1, L.2.1, x.2)).1
      · simp only [run_query, rom_pk, PMF.bind_map, mem_support_bind_iff] at ho
        obtain ⟨x, -, ho⟩ := ho; exact (ih x.1 (hk _) (L.1, L.2.1, x.2)).2 o ho

section steps
variable {E : A × S.Logs → Prop} {E' : B × S.Logs → Prop} {ε : ℝ≥0∞} {x : S.cl.L} {L : S.Logs}

theorem step_inCl (c : S.M β) {f : β → S.M A} {g : β × S.cl.L → S.M B}
    (h : ∀ o ∈ (c.run S.rom L).support, Pr ((f o.1).run S.rom o.2) E
      ≤ Pr ((g (o.1, o.2.2.1)).run S.rom (o.2.1, x, o.2.2.2)) E' + ε) :
    Pr ((c >>= f).run S.rom L) E
      ≤ Pr ((inCl c L.2.1 >>= g).run S.rom (L.1, x, L.2.2)) E' + ε := by
  rw [run_bind, run_bind, run_inCl, PMF.bind_map, pr_bind_ex, pr_bind_ex]
  exact ex_le_add _ h

theorem step_free {c : S.M β} (hc : c.Cost (wCl S) 0) {f : β → S.M A} {g : β → S.M B}
    (h : ∀ o ∈ (c.run S.rom L).support, o.2.2.1 = L.2.1 → Pr ((f o.1).run S.rom o.2) E
      ≤ Pr ((g o.1).run S.rom (o.2.1, x, o.2.2.2)) E' + ε) :
    Pr ((c >>= f).run S.rom L) E ≤ Pr ((c >>= g).run S.rom (L.1, x, L.2.2)) E' + ε := by
  rw [run_bind, run_bind, (cl_fixed hc L x).1, PMF.bind_map, pr_bind_ex, pr_bind_ex]
  exact ex_le_add _ fun o ho => h o ho ((cl_fixed hc L x).2 o ho)
end steps

open Classical in
theorem pr_toCl (c : S.M α) (E : α → Prop) (L : S.Logs) :
    Pr ((((fun o => decide (E o.1.1)) <$> toCl c L.1 L.2.2).run S.cl.ro L.2.1).map Prod.fst)
      (· = true) = Pr (c.run S.rom L) fun o => E o.1 := by
  rw [run_map, run_toCl, PMF.map_comp, PMF.map_comp, Pr_map]; simp

variable (X : S.cl.Sim) (Good : S.P.PkWit → Prop) (G : S.H.Seed → Option S.P.MatA)

def Bad (L : S.Logs) : Prop := S.BadH (keyG Good G) L.1 ∨ BadPk Good G L.2.2

variable {Good G} in
theorem Bad.mono {L L' : S.Logs} (h : Grows L L') : Bad Good G L → Bad Good G L'
  | .inl b => .inl (b.mono h.1)
  | .inr ⟨a, b, c⟩ => .inr ⟨a, b.trans h.2.2, c⟩

variable {Good G} in
theorem pr_le_of_bad {L : S.Logs} (hL : Bad Good G L) (c : S.M α) (E : α → Prop) {γ} (p : PMF γ)
    (F : γ → Prop) (ε : ℝ≥0∞) :
    Pr p F ≤ Pr (c.run S.rom L) (fun o => E o.1 ∨ Bad Good G o.2) + ε := by
  refine (Pr_le_one _ _).trans (le_add_right ?_)
  rw [← Pr_true (c.run S.rom L)]
  exact Pr_mono _ fun o ho _ => .inr (hL.mono (run_grows c L o ho))

/-- A real session and a hybrid session finish alike on every extension of the table. -/
def RelS (H : Log S.HQ S.HR) : Option S.ClientState → Option (S.SimState × Sel S) → Prop
  | none, none => True
  | some c, some st => ∀ resp (L : S.Logs), H.Le L.1 →
      (S.finalize c resp).run S.rom L = (finishWith Good st.1 st.2 resp).run S.rom L
  | _, _ => False

variable {Good} in
theorem RelS.mono {H H' : Log S.HQ S.HR} (h : H.Le H') :
    ∀ {a b}, RelS Good H a b → RelS Good H' a b
  | none, none, _ => trivial
  | some _, some _, r => fun resp L hL => r resp L (h.trans hL)

theorem forall₂_set {γ δ} {r : γ → δ → Prop} {l l'} (h : List.Forall₂ r l l') (i : ℕ) {a b}
    (hab : r a b) : List.Forall₂ r (l.set i a) (l'.set i b) := by
  induction h generalizing i with
  | nil => simp
  | cons h t ih => cases i <;> simp [*]

theorem forall₂_get {γ δ} {r : γ → δ → Prop} {l l'} (h : List.Forall₂ r l l') (i : ℕ) :
    (l[i]? = none ∧ l'[i]? = none) ∨ ∃ a b, l[i]? = some a ∧ l'[i]? = some b ∧ r a b := by
  induction h generalizing i with
  | nil => simp
  | cons h t ih =>
    cases i with
    | zero => simp [h]
    | succ i => exact ih i

theorem forFin_congr {n} {c c' : Fin n → S.M α} (H : Log S.HQ S.HR)
    (h : ∀ i (L : S.Logs), H.Le L.1 → (c i).run S.rom L = (c' i).run S.rom L) (L : S.Logs)
    (hL : H.Le L.1) : (forFin c).run S.rom L = (forFin c').run S.rom L := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    simp only [forFin, run_bind, h 0 L hL]
    refine bind_congr_support _ fun o ho => ?_
    rw [ih (fun i => h i.succ) o.2 (hL.trans (run_grows _ L o ho).2.1)]

/-- What the game hop needs to know about one session. -/
structure Session (cp T : ℕ) (δ : ℝ≥0∞) where
  rebuild : S.ClientKey → S.H.Tag → S.Inputs → S.P.F → (Fin S.P.nMain → S.P.F) → S.P.Ct →
    (S.P.Slot → S.P.F) → Sel S → S.ClientState
  close : ∀ (ck : S.ClientKey) tag inputs h x (w : S.P.PkWit), w.Encrypts ck.K → Good w →
    (∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) →
    (∀ i, x i ≠ 0 ∧ S.P.tagKey w.key h + x i ≠ 0) →
    ∀ (L : S.cl.L) T1, L.length + S.P.blindTries * cp + T1 ≤ T →
    ∀ D : ℕ × Option (S.Request × S.ClientState) → Comp S.cl.Q S.cl.R Bool,
      (∀ o, (D o).QBound T1) →
    Close δ (((retryN (S.blindAttempt ck tag inputs h x) S.P.blindTries >>= D).run S.cl.ro L).map
        Prod.fst)
      ((retryP (S.simAttempt X ck tag h) S.P.blindTries L).bind fun o => S.Dsel.bind fun sel =>
        ((D (o.1.1, o.1.2.map fun r =>
          (r.1, rebuild ck tag inputs (S.P.tagKey w.key h) x r.1.ct r.2 sel))).run
            S.cl.ro o.2).map Prod.fst)
  len : ∀ ck tag h L, ∀ o ∈ (retryP (S.simAttempt X ck tag h) S.P.blindTries L).support,
    o.2.length ≤ L.length + S.P.blindTries * cp
  finalize : ∀ ck tag inputs h κ x ct z sel resp, (∀ i, κ + x i ≠ 0) →
    S.finalize (rebuild ck tag inputs κ x ct z sel) resp = (do
      if ← acceptWith ⟨ck, tag, h, ct, z, inputs⟩ sel resp then
        some <$> forFin fun i =>
          hash (.h2 ck.kid tag (inputs i) (S.delta z resp i * S.P.chi (κ + x i)))
      else pure none)

/-- Costs and support facts of the honest programs. -/
structure Shape (cp : ℕ) : Prop where
  real : ∀ q s, (S.clientOracle G q s).Cost (wCl S) (q.wH + S.P.blindTries * cp * q.wS)
  check : ∀ pk π, (S.checkKeyG G pk π).Cost (wCl S) 0
  points : ∀ kid tag inputs, (points (S := S) kid tag inputs).Cost (wCl S) 0
  finalize : ∀ c resp, (S.finalize c resp).Cost (wCl S) 0
  check_some : ∀ pk π L ck, ∀ o ∈ ((S.checkKeyG G pk π).run S.rom L).support, o.1 = some ck →
    ∃ A, G pk.seed = some A ∧ ck.K = ⟨pk.mat, A⟩ ∧
      (⟨.kid pk π, ck.kid⟩ : Σ q, S.HR q) ∈ o.2.1 ∧
      Log.evalLog o.2.2.2 (S.pk.verify pk A π) = some true
  points_get : ∀ kid tag inputs L, ∀ o ∈ ((Client.points (S := S) kid tag inputs).run S.rom L).support,
    ∀ i, ∃ r, o.2.1.get (.h1 kid tag (inputs i)) = some r ∧ o.1 i = S.H.toX r

variable {X Good G}

theorem rel_rebuild {cp T δ} (Z : Session X Good cp T δ) (ck tag inputs h x ct z sel)
    (H : Log S.HQ S.HR) (hx : ∀ i, S.P.tagKey (S.keyOf Good ck.K) h + x i ≠ 0)
    (hH : ∀ i, ∃ r, H.get (.h1 ck.kid tag (inputs i)) = some r ∧ x i = S.H.toX r) :
    RelS Good H (some (Z.rebuild ck tag inputs (S.P.tagKey (S.keyOf Good ck.K) h) x ct z sel))
      (some (⟨ck, tag, h, ct, z, inputs⟩, sel)) := by
  intro resp L hL
  rw [Z.finalize ck tag inputs h _ x ct z sel resp hx, finishWith, run_bind, run_bind]
  refine bind_congr_support _ fun o ho => ?_
  split_ifs
  · rw [run_map, run_map, outputs]
    congr 1
    refine forFin_congr H (fun i L hL => ?_) _ (hL.trans (run_grows _ L o ho).2.1)
    obtain ⟨r, hr, e⟩ := hH i
    rw [run_bind, run_hash (.h1 ..), ro_of_some _ (hL _ _ hr), PMF.pure_map, PMF.pure_bind, e]
  · rfl

theorem real_le_mid {cp T δ} (Z : Session X Good cp T δ) (Y : Shape G cp) (E : α → Prop)
    (env : Comp S.CQ S.CR α) (x : S.cl.L) :
    ∀ (n T0 : ℕ) sr sm (L : S.Logs), env.Cost CQ.wS n →
      env.Cost (fun q => q.wH + S.P.blindTries * cp * q.wS) T0 → L.2.1.length + T0 ≤ T →
      List.Forall₂ (RelS Good L.1) sr sm →
      Pr ((env.sim (S.clientOracle G) sr).run S.rom L) (fun o => E o.1.1)
        ≤ Pr ((env.sim (midOracle X Good G true) (sm, L.2.1)).run S.rom (L.1, x, L.2.2))
            (fun o => E o.1.1 ∨ Bad Good G o.2) + n * δ := by
  classical
  induction env with
  | pure a =>
    intro n T0 sr sm L _ _ _ _
    refine le_add_right ?_
    simp only [sim_pure, run_pure, Pr_pure]
    split_ifs <;> simp_all
  | sample p k ih =>
    intro n T0 sr sm L h1 h2 h3 h4
    simp only [sim_sample, run_sample, pr_bind_ex]
    exact ex_le_add _ fun b _ => ih b n T0 sr sm L (h1.of_sample b) (h2.of_sample b) h3 h4
  | query q k ih =>
    intro n T0 sr sm L h1 h2 h3 h4
    obtain ⟨h1a, h1⟩ := h1.of_query
    obtain ⟨h2a, h2⟩ := h2.of_query
    have mono : ∀ {H' : Log S.HQ S.HR}, L.1.Le H' → List.Forall₂ (RelS Good H') sr sm :=
      fun h => h4.imp fun _ _ r => r.mono h
    rw [sim_query, sim_query]
    cases q with
    | hash q =>
      simp only [clientOracle, midOracle, bind_map_left]
      refine step_inCl _ fun o ho => ?_
      have := run_clLen (n := 1) ((Cost.ask (w := wCl S) q).mono (by
        rcases q with q | q | q <;> simp [wCl])) L o ho
      exact ih o.1 n _ sr sm o.2 (by simpa [CQ.wS] using h1 o.1) (h2 o.1)
        (by simp [CQ.wH, CQ.wS] at h2a ⊢; omega) (mono (run_grows _ L o ho).2.1)
    | finish i resp =>
      simp only [CQ.wS, CQ.wH, mul_zero, add_zero, tsub_zero] at h1 h2
      rcases forall₂_get h4 i with ⟨e, e'⟩ | ⟨a, b, e, e', r⟩
      · simp only [clientOracle, midOracle, e, e', pure_def, pure_bind']
        exact ih none n T0 sr sm L (h1 _) (h2 _) h3 h4
      · cases a <;> cases b <;> simp only [RelS] at r
        · simp only [clientOracle, midOracle, e, e', pure_def, pure_bind']
          exact ih none n T0 sr sm L (h1 _) (h2 _) h3 h4
        · simp only [clientOracle, midOracle, e, e', bind_map_left]
          have hr := r resp L (.refl _)
          refine le_of_eq_of_le (b := Pr ((finishWith Good _ _ resp >>= fun o =>
            (k o).sim (S.clientOracle G) (sr.set i none)).run S.rom L) fun o => E o.1.1)
            (by rw [run_bind, run_bind, hr]) ?_
          refine step_inCl _ fun o ho => ?_
          have hl := (cl_fixed (Y.finalize _ resp) L x).2 o (hr ▸ ho)
          exact ih o.1 n T0 _ _ o.2 (h1 _) (h2 _) (hl ▸ h3)
            (forall₂_set (mono (run_grows _ L o ho).2.1) i trivial)
    | start pk π tag inputs =>
      simp only [CQ.wS, CQ.wH, mul_one, zero_add] at h1a h1 h2a h2
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [add_tsub_cancel_right] at h1
      have fail : ∀ L' : S.Logs, Grows L L' → L'.2.1 = L.2.1 →
          Pr (((k (0, none)).sim (S.clientOracle G) (sr ++ [none])).run S.rom L') (fun o => E o.1.1)
          ≤ Pr (((k (0, none)).sim (midOracle X Good G true) (sm ++ [none], L'.2.1)).run S.rom
              (L'.1, x, L'.2.2)) (fun o => E o.1.1 ∨ Bad Good G o.2) + (n + 1 : ℕ) * δ :=
        fun L' g e => (ih _ n _ _ _ L' (h1 _) (h2 _) (by rw [e]; omega)
          (List.rel_append (mono g.2.1) (.cons (show RelS Good _ none none from trivial) .nil))).trans (by gcongr; simp)
      simp only [clientOracle, midOracle, bind_assoc]
      refine step_inCl _ fun ⟨ock, L1⟩ ho1 => ?_
      have g1 := run_grows _ L _ ho1
      have e1 := (cl_fixed (Y.check pk π) L x).2 _ ho1
      cases ock with
      | none => simpa using fail L1 g1 e1
      | some ck =>
        obtain ⟨Am, hA, hK, hkid, hver⟩ := Y.check_some pk π L ck _ ho1 rfl
        simp only [blindN, bind_assoc, bind_map_left]
        refine step_free (hash_cost _ _) fun ⟨rt, L2⟩ ho2 e2 => ?_
        have g2 := run_grows _ L1 _ ho2
        have hrt : L2.1.get (.ht ck.kid tag) = some rt := by
          rw [run_hash, mem_support_map_iff] at ho2
          obtain ⟨a, ha, e⟩ := ho2; cases e; exact ro_get _ ha
        cases hh : S.H.toH rt with
        | none => simpa [← e2] using fail L2 (g1.trans g2) (e2.trans e1)
        | some h =>
          simp only [if_true, bind_assoc]
          refine step_free (Y.points ..) fun ⟨xs, L3⟩ ho3 e3 => ?_
          have g3 := run_grows _ L2 _ ho3
          have hxs := Y.points_get _ _ _ _ _ ho3
          by_cases hb : Bad Good G L3
          · exact pr_le_of_bad (L := (L3.1, x, L3.2.2)) hb _ (fun o : α × MidState S => E o.1) _ _ _
          have hKG : ck.K = ⟨pk.mat, (G pk.seed).getD 0⟩ := by rw [hK, hA]; rfl
          have hw : ∃ w : S.P.PkWit, w.Encrypts ck.K ∧ Good w := by
            by_contra hn
            exact hb (.inr ⟨L1.2.2, (g2.trans g3).2.2, pk, π, by rw [hA]; exact hver,
              by rw [hKG] at hn; exact hn⟩)
          have hkey : S.keyOf Good ck.K = hw.choose.key := dif_pos hw
          have hx : ∀ i, xs i ≠ 0 ∧ S.P.tagKey (S.keyOf Good ck.K) h + xs i ≠ 0 := fun i => by
            obtain ⟨r, hr, e⟩ := hxs i
            rw [← not_or]
            refine fun hc => hb (.inl ⟨pk, π, ck.kid, tag, inputs i, rt, h, r,
              (g2.trans g3).1.subset hkid, g3.1.subset (Log.mem_of_get hrt), hh,
              Log.mem_of_get hr, ?_⟩)
            rw [keyG, ← hKG, ← e]; exact hc
          have e13 : L3.2.1 = L.2.1 := e3.trans (e2.trans e1)
          rw [if_neg (by simpa using fun i => (hx i).1)]
          let f : ℕ × Option (S.Request × S.ClientState) → S.M (α × List (Option S.ClientState)) :=
            fun r => (k (r.1, r.2.map Prod.fst)).sim (S.clientOracle G) (sr ++ [r.2.map Prod.snd])
          let D := fun r => (fun o => decide (E o.1.1.1)) <$> toCl (f r) L3.1 L3.2.2
          have hD : ∀ r (b : S.cl.L), Pr (((D r).run S.cl.ro b).map Prod.fst) (· = true)
              = Pr ((f r).run S.rom (L3.1, b, L3.2.2)) fun o => E o.1.1 := fun r b =>
            pr_toCl (f r) (fun o => E o.1) (L3.1, b, L3.2.2)
          have hc := (Z.close ck tag inputs h xs _ hw.choose_spec.1 hw.choose_spec.2
            (S.H.toH_short _ _ hh) (hkey ▸ hx) L3.2.1 (T0 - S.P.blindTries * cp)
            (by rw [e13]; omega) D
            (fun r => (toCl_bound (Cost.sim Y.real (h2 _) _) _ _).map _) (· = true)).1
          rw [← hkey, run_bind, PMF.map_bind, pr_bind_ex, pr_bind_ex] at hc
          simp only [pr_bind_ex, hD] at hc
          simp only [pure_def, run_pure, ex_pure, midBlind, bind_assoc, run_bind, run_liftCl, run_coin, PMF.bind_map,
            pr_bind_ex, Function.comp_def]
          refine hc.trans ?_
          rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← e2, ← e3]
          gcongr
          refine ex_le_add _ fun o ho => ex_le_add _ fun sel _ => ?_
          have hl := Z.len _ _ _ _ o ho
          have := ih (o.1.1, o.1.2.map Prod.fst) n _
            (sr ++ [o.1.2.map fun r => Z.rebuild ck tag inputs
              (S.P.tagKey (S.keyOf Good ck.K) h) xs r.1.ct r.2 sel])
            (sm ++ [o.1.2.map fun r => (⟨ck, tag, h, r.1.ct, r.2, inputs⟩, sel)])
            (L3.1, o.2, L3.2.2) (h1 _) (h2 _) (by rw [e13] at hl; simp only; omega)
            (List.rel_append (mono ((g1.trans g2).trans g3).2.1) (.cons (by
              cases o.1.2 with
              | none => trivial
              | some r => exact rel_rebuild Z _ _ _ _ _ _ _ _ _ (fun i => (hx i).2) hxs) .nil))
          simpa only [f, Option.map_map, Function.comp_def] using this

end Sylvanite.Client

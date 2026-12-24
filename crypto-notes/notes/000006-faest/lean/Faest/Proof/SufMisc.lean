import Faest.Proof.SufDefs
import Faest.Proof.SimCount
import Faest.Proof.ProbSim
import Faest.Proof.AvgReg
/-! The guard, query counts and collision bounds for SUF. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

theorem atMost_guard {A : C.Forger} {pk} {p : AdvQ C → Bool} {n}
    (h : AtMost (S := C.AdvSig) p (A pk) n) : AtMost (S := C.AdvSig) p (C.guard A pk) n := by
  unfold guard
  simp only [bind_eq, pure_eq]
  refine AtMost.map ?_ _
  have := atMost_simulate₂ (S := C.AdvSig) (S' := C.AdvSig) (p' := p) (h := C.recordSigs) (p₁ := p)
    (p₂ := fun _ => false) (c₁ := 1) (c₂ := 0) (fun q s => by
      cases q with
      | ro q => simpa [recordSigs] using (atMost_ask (S := C.AdvSig) (p := p) (.ro q)).map _
      | sign m r => simpa [recordSigs] using (atMost_ask (S := C.AdvSig) (p := p) (.sign m r)).map _)
    h (atMost_false _ 0) []
  simpa using this

theorem guard_bounded {A : C.Forger} {q qs} (hA : C.Bounded A q qs) : C.Bounded (C.guard A) q qs :=
  fun pk => ⟨fun t => atMost_guard ((hA pk).1 t), atMost_guard (hA pk).2⟩

theorem record_real {α : Type} (k pk) (X : Prog C.AdvSig α) (s) :
    (X.simulate C.recordSigs s).simulate (C.realOracles k pk) s =
      (X.simulate (C.realOracles k pk) s).bind fun r => .pure ((r.1, r.2), r.2) := by
  induction X generalizing s with
  | pure a => rfl
  | unif n f ih => simp only [simulate_unif, unif_bind, ih]
  | query q f ih =>
    cases q with
    | ro q =>
      simp only [simulate_query, simulate_bind, recordSigs, bind_assoc', pure_bind']
      rw [simulate_ask (S := C.AdvSig)]
      simp only [realOracles, bind_assoc', pure_bind']
      congr 1; funext a; exact ih a _
    | sign m r =>
      simp only [simulate_query, simulate_bind, recordSigs, bind_assoc', pure_bind']
      rw [simulate_ask (S := C.AdvSig)]
      simp only [realOracles, bind_assoc', pure_bind']
      congr 1; funext a; exact ih a _

theorem suf_guard_le (A : C.Forger) :
    C.advSUF A ≤ (C.keyGen (S := Sig.empty)).expect fun kp =>
      wp (((C.guard A kp.2).simulate (C.realOracles kp.1 kp.2) []).bind fun r =>
        (C.verify kp.2 r.1.1 r.1.2).bind fun ok => .pure (r, ok)) [] fun x => ind (x.1.2 = true) := by
  unfold advSUF sufGame
  simp only [bind_eq, pure_eq]
  rw [probROM_eq, wp_bind, wp_keyGen]
  refine expect_mono _ fun ⟨k, pk⟩ => ?_
  simp only [guard, bind_eq, pure_eq, simulate_bind, record_real, bind_assoc', pure_bind',
    simulate_pure, wp_bind, wp_pure]
  refine wp_mono _ _ fun ⟨⟨⟨msg, σ⟩, s⟩, c⟩ => ?_
  dsimp only
  split
  · rename_i h
    refine Rat.le_trans (wp_le _ _ (x := 0) fun r => ?_) (wp_nonneg _ _ fun _ => ind_nonneg _)
    rw [ind_false (by simp only [h]; simp)]; exact Rat.le_refl
  · exact wp_mono _ _ fun r => ind_mono fun h => by
      simp only [Bool.and_eq_true] at h; exact h.1

/-! ### Query counts -/

theorem atMost_sufBody {t : Tag} (pk mu δ ivpre nodes) :
    AtMost (S := C.O) (hasTag t) (C.sufBody pk mu δ ivpre nodes)
      (C.costBody t + tg .H21 t + tg .H22 t) := by
  unfold sufBody costBody
  simp only [bind_eq, pure_eq]
  refine AtMost.mono (n := tg .H4 t + (tg .H0 t + (C.costRec t + (tg .H21 t + tg .H22 t)))) ?_
    (by omega)
  refine AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ => AtMost.bind0 (atMost_bits _ _) fun _ =>
    AtMost.bind0 (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ => ?_
  exact (atMost_hash ..).bind fun _ => (atMost_uhash _).bind fun _ => (atMost_reconstruct ..).bind
    fun _ => (atMost_hash ..).bind fun _ => (atMost_hash ..).map _

theorem atMost_sufRun {p' : SprQ C → Bool} {P : Query → Bool} (hP : ∀ q, p' (.ro q) = P q)
    {pk} {n20 cn b nv nr n qs : Nat}
    (h20 : ∀ inp, AtMost (S := C.O) P (C.hash .H20 inp (2 * C.P.lam)) n20)
    (hn : ∀ mu δ, (if p' (.new mu δ) then 1 else 0) ≤ cn)
    (hb : ∀ mu δ iv nd, AtMost (S := C.O) P (C.sufBody pk mu δ iv nd) b)
    (hv : ∀ msg σ, AtMost (S := C.O) P (C.verify pk msg σ) nv)
    (hr : ∀ msg σ, AtMost (S := C.O) P (C.reopen pk msg σ) nr)
    {A : C.Forger} {p₁ : AdvQ C → Bool} (hp₁ : ∀ q, p₁ (.ro q) = P q)
    (h₁ : AtMost (S := C.AdvSig) p₁ (A pk) n) (h₂ : AtMost (S := C.AdvSig) C.isSign (A pk) qs) :
    AtMost (S := C.SprSig) p' (C.sufRun A pk) (n + (n20 + (cn + b)) * qs + (nv + nr)) := by
  have hro : ∀ q, AtMost (S := C.SprSig) p' (C.sprRO q) (if P q then 1 else 0) := fun q => by
    have := atMost_ask (S := C.SprSig) (p := p') (.ro q)
    rw [hP] at this; exact this
  unfold sufRun
  simp only [bind_eq, pure_eq]
  refine AtMost.bind ?_ fun r => (atMost_run hro (hv ..) _).bind fun _ =>
    (AtMost.lift (S := C.O) hro (hr ..)).map _
  have := atMost_simulate₂ (S := C.AdvSig) (S' := C.SprSig) (p' := p') (h := C.sufOracles pk) (c₁ := 1)
    (c₂ := n20 + (cn + b)) (fun q s => by
      cases q with
      | ro q => simpa [sufOracles, isSign, hp₁] using atMost_logged hro q s
      | sign m r =>
        refine AtMost.mono (n := n20 + (cn + b)) ?_ (by simp [isSign])
        show AtMost (S := C.SprSig) p' (C.sufSign pk m r s) _
        unfold sufSign
        simp only [bind_eq, pure_eq]
        refine (atMost_run hro (h20 _) _).bind fun r => ?_
        split
        · trivial
        · exact AtMost.bind0 (atMost_sampleUntil _) fun _ =>
            ((atMost_ask (S := C.SprSig) (p := p') _).mono (hn _ _)).bind fun _ =>
              (atMost_run hro (hb ..) _).map _) (atMost_guard h₁) (atMost_guard h₂) {}
  simpa using this

/-- Queries of `SprSig` to the oracle with tag `t`. -/
theorem atMost_sufRun_tag {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) (t : Tag) :
    AtMost (S := C.SprSig) (sprTag t) (C.sufRun A pk) (C.qhatS q qs t) := by
  refine (atMost_sufRun (P := hasTag t) (cn := 0) (fun _ => rfl) (fun inp => atMost_hash .H20 inp _)
    (fun _ _ => by simp [sprTag]) (fun _ _ _ _ => atMost_sufBody ..) (fun _ _ => atMost_verify ..)
    (fun _ _ => atMost_reopen ..) (p₁ := C.isRO t) (fun _ => rfl) ((hA pk).1 t) (hA pk).2).mono ?_
  cases t <;> simp [costReopen, costVerify, costBody, costRec, tg, qhat, qhatS, Nat.mul_add] <;> omega

theorem suf_count {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) :
    C.QB ((C.sufRun A pk).lift C.sprAnswer) (C.qhatS q qs) := fun t => by
  refine AtMost.lift (S := C.SprSig) (p := sprTag t) (fun q => ?_) (atMost_sufRun_tag hA pk t)
  cases q with
  | ro q => exact atMost_ask_tag q
  | new mu δ =>
    simp only [sprAnswer, bind_eq, pure_eq, sprTag]
    exact AtMost.bind0 (atMost_bits _ _) fun _ => (atMost_vec0 (atMost_bits _ _) _).map _

theorem sprAdv_new {A : C.Forger} {q qs} (hA : C.Bounded A q qs) :
    (C.sprAdv A).AtMost C.isSprNew qs := by
  unfold sprAdv
  simp only [bind_eq, pure_eq]
  refine AtMost.bind0 (atMost_keyGen _ _) fun ⟨_, pk⟩ => AtMost.map ?_ _
  have := atMost_sufRun (p' := C.isSprNew) (P := fun _ => false) (cn := 1) (n20 := 0) (b := 0)
    (nv := 0) (nr := 0) (n := 0) (pk := pk) (fun _ => rfl) (fun _ => atMost_false _ _)
    (fun _ _ => by simp [isSprNew]) (fun _ _ _ _ => atMost_false _ _) (fun _ _ => atMost_false _ _)
    (fun _ _ => atMost_false _ _) (p₁ := fun _ => false) (fun _ => rfl) (atMost_false _ _) (hA pk).2
  simpa using this

theorem sufTreeAdv_tree {A : C.Forger} {q qs} (hA : C.Bounded A q qs) :
    (C.sufTreeAdv A).AtMost C.isTree qs := by
  unfold sufTreeAdv
  simp only [bind_eq, pure_eq]
  refine AtMost.bind0 (atMost_keyGen _ _) fun ⟨k, pk⟩ => AtMost.map ?_ _
  have hro : ∀ q, AtMost (S := C.TreeSig) C.isTree (ask (S := C.TreeSig) (.ro q))
      (if (fun _ : Query => false) q then 1 else 0) := fun q => atMost_ask (S := C.TreeSig) (.ro q)
  have := atMost_simRun (S := C.TreeSig) (p' := C.isTree) (P := fun _ => false) hro (pk := pk)
    (body := fun mu δ ch1 ch2 st => (ask (S := C.TreeSig) (.tree mu δ)).bind fun o =>
      C.run (fun q => ask (S := C.TreeSig) (.ro q)) (C.treeBody k pk mu δ ch1 ch2 o) st)
    (n20 := 0) (b := 1) (nv := 0) (n := 0) (fun _ => atMost_false _ _)
    (fun mu δ _ _ st => (atMost_ask (S := C.TreeSig) (p := C.isTree) (.tree mu δ)).bind (m := 0)
      fun _ => atMost_run hro (atMost_false _ _) st)
    (fun _ _ => atMost_false _ _) (A := C.guard A) (p₁ := fun _ => false) (fun _ => rfl)
    (atMost_false _ _) (atMost_guard (hA pk).2)
  simpa using this

/-! ### Collisions -/

theorem collT_cons {t n} {c : Cache C.P.M} {q a} (h : C.CollT t n ((q, a) :: c)) :
    C.CollT t n c ∨ (q.tag = t ∧
      a.setWidth n ∈ (c.filter fun e => e.1.tag = t).map fun e => e.2.setWidth n) := by
  obtain ⟨e, he, e', he', h1, h2, hne, hv⟩ := h
  rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
  · exact absurd rfl hne
  · exact .inr ⟨h1, List.mem_map.2 ⟨e', List.mem_filter.2 ⟨he', by simpa using h2⟩, hv.symm⟩⟩
  · exact .inr ⟨h2, List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simpa using h1⟩, hv⟩⟩
  · exact .inl ⟨e, he, e', he', h1, h2, hne, hv⟩

theorem collT_bound (t : Tag) {n : Nat} (hn : n ≤ C.P.M) {α : Type} {p : Prog C.O α} {h}
    (hp : C.QB p h) : wp p [] (fun r => ind (C.CollT t n r.2)) ≤ (h t : Rat) * h t / 2 ^ n := by
  have h2 : (0 : Rat) ≤ 2 ^ n := Rat.pow_nonneg (by decide)
  have := potential_ro' [t] (by simp) (fun c => ind (C.CollT t n c)) h (fun _ => (h t : Rat) / 2 ^ n)
    (fun _ => by
      have := div_le_div_right' h2 (Rat.natCast_nonneg (a := h t))
      simpa [Rat.div_def] using this)
    (fun c q _ _ hc _ => by
      by_cases ht : q.tag = t
      · simp only [ht, List.mem_singleton, ite_true]
        refine Rat.le_trans (avg_mono (g := fun a => ind (C.CollT t n c) + ind (a.setWidth n ∈
          (c.filter fun e => e.1.tag = t).map fun e => e.2.setWidth n)) fun a => ?_) ?_
        · exact Rat.le_trans (ind_mono fun x => (collT_cons x).imp id (·.2)) (ind_or_le _ _)
        · rw [avg_add, avg_const]
          have h3 := avg_ind_setWidth_mem hn
            ((c.filter fun e => e.1.tag = t).map fun e => e.2.setWidth n)
          have h4 : (((c.filter fun e => e.1.tag = t).map fun e => e.2.setWidth n).length : Rat)
              ≤ h t := by
            have := hc t (by simp)
            rw [count, List.countP_eq_length_filter] at this
            rw [List.length_map]; exact Rat.natCast_le_natCast.2 this
          have := div_le_div_right' h2 h4
          grind
      · simp only [List.mem_singleton, ht, ite_false, Rat.add_zero]
        exact avg_le fun a => ind_mono fun x => (collT_cons x).elim id fun y => absurd y.1 ht)
    (p := p) (n := h) (fun t _ => hp t) (c := []) List.nodup_nil (fun t _ => by simp [count])
  rw [ind_false (by simp [CollT])] at this
  simp only [lsum, Rat.add_zero, Rat.zero_add] at this
  rw [Rat.div_def, Rat.mul_assoc, ← Rat.div_def]; exact this

theorem colS_bound (_hP : ParamsOK C.P) {α : Type} {p : Prog C.O α} {h} (hp : C.QB p h) :
    wp p [] (fun r => ind (C.ColS r.2)) ≤ C.epsCol h := by
  have b1 := collT_bound .H20 (n := 2 * C.P.lam) (by unfold Params.M; omega) hp
  have b2 := collT_bound .H1 (n := 2 * C.P.lam) (by unfold Params.M; omega) hp
  have b3 := collT_bound .H21 (n := 8 * C.P.lam + 64) (by unfold Params.M; omega) hp
  have b4 := collT_bound .H22 (n := 3 * C.P.lam + 64) (by unfold Params.M; omega) hp
  refine Rat.le_trans (wp_mono _ _ (g := fun r => ind (C.CollT .H20 (2 * C.P.lam) r.2) +
    ind (C.CollT .H1 (2 * C.P.lam) r.2) + ind (C.CollT .H21 (8 * C.P.lam + 64) r.2) +
    ind (C.CollT .H22 (3 * C.P.lam + 64) r.2)) fun r => ?_) ?_
  · have a1 := ind_or_le (C.CollT .H20 (2 * C.P.lam) r.2) (C.CollT .H1 (2 * C.P.lam) r.2 ∨
      C.CollT .H21 (8 * C.P.lam + 64) r.2 ∨ C.CollT .H22 (3 * C.P.lam + 64) r.2)
    have a2 := ind_or_le (C.CollT .H1 (2 * C.P.lam) r.2)
      (C.CollT .H21 (8 * C.P.lam + 64) r.2 ∨ C.CollT .H22 (3 * C.P.lam + 64) r.2)
    have a3 := ind_or_le (C.CollT .H21 (8 * C.P.lam + 64) r.2) (C.CollT .H22 (3 * C.P.lam + 64) r.2)
    unfold ColS; grind
  · rw [wp_add, wp_add, wp_add]; unfold epsCol; grind

end Ctx
end Faest

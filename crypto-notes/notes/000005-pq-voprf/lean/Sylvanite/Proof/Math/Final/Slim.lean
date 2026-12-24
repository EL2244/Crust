import Sylvanite.Proof.Math.Final.SlimReal
import Sylvanite.Proof.Math.Final.SlimQ
import Sylvanite.Proof.Math.Final.PlayedExact
import Sylvanite.Proof.Math.Final.PwBound
import Sylvanite.Proof.Math.Quantum.Rt
/-!
Lemmas for POPRF and password guessing from slim adversaries: simulated clients against the slim adversary, the error
and hypotheses of the reduction, and password guessing from the amplitude form of POPRF.
-/
open ENNReal
namespace Sylvanite.Final
open Model Privacy Quantum
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α τ : Type}
namespace Scheme
variable {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {E : S.Echo X} {H : ∀ q, R q}
  {exact : Bool} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ) {A : M.Adv Srv (Srv.Ans Leak) α}

variable (S) in
def marker (q : Srv) (tr : List Triple) : M.Adv Srv (Srv.Ans Leak) (q.Ans Leak × List Triple) :=
  (·, S.marks q ++ tr) <$> srv q

theorem keys_capped (n u) : (S.capped X exact n).keys u = S.keys u := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [keys, ih]; rfl

theorem keys_honest {u ks} (h : ks ∈ ((S.keys u).eval H).support) :
    ∀ k, some k ∈ ks.map Prod.snd → S.Honest H k.1 k.2 := by
  induction u generalizing ks with
  | zero => obtain rfl : ks = [] := by simpa [keys] using h
            simp
  | succ n ih =>
    simp only [keys, make, eval_bind, eval_coin, PMF.mem_support_bind_iff] at h
    obtain ⟨a, h1, ⟨l, b⟩, ⟨s, hs, h3⟩, h2⟩ := h
    obtain rfl : ks = a ++ [(l, b)] := by simpa using h2
    intro k hk
    rcases List.mem_append.1 (List.map_append ▸ hk) with hk | hk
    · exact ih h1 k hk
    · obtain rfl : some k = b := by simpa using hk
      exact ⟨s, hs, l, h3⟩

theorem at_marking (u) : (M.at H e t).run (serve (M := M) (S.marking X exact none) A ({}, [])) =
    ((S.keys u).eval H).bind fun ks => ((M.at H e t).run
      (serve (M := M) (S.marked X exact ks) A ([], {}))).map fun o => (o.1, o.2.2, o.2.1) := by
  have a := serve_early_at (S := S.capped X exact none) (H := H) e t (fun _ _ => rfl) u
    (wrap S.marker A []) {}
  have b : ∀ h : ∀ q, (S.capped X exact none).Servers → Comp Q R (_ × _),
      serve h (wrap S.marker A []) {} = (fun o => ((o.1, o.2.1), o.2.2)) <$>
        serve (fun q s => (fun o => (o.1, S.marks q ++ s.1, o.2)) <$> h q s.2) A ([], {}) :=
    fun h => serve_wrap_of _ _ _ (fun q s => by
      simp only [marker, srv, serve_map, serve_call, hon_map, Functor.map_map]) ..
  have c := sim_map_state (Prod.swap (α := List Triple))
    (h := driveH (M := M) fun q s => hon (S.marking X exact none q s))
    (h' := driveH fun q s => hon ((fun o => (o.1, S.marks q ++ s.1, o.2)) <$>
      (S.capped X exact none).servers q s.2))
    (by rintro (q | q) s <;> simp only [driveH, marking, hon_map, Functor.map_map]; rfl) A ([], {})
  simp only [at_serve, b, keys_capped] at a
  have a' := congrArg (PMF.map fun o => (o.1.1, o.2, o.1.2)) a
  simp only [PMF.map_bind] at a'
  refine Eq.trans ?_ (a'.trans ?_)
  · rw [serve_eq_drive, serve_eq_drive]
    refine (congrArg _ c).trans ((run_map' (M := M.at H e t) ..).trans (Eq.symm ?_))
    refine (congrArg _ (run_map' (M := M.at H e t) ..)).trans ?_
    exact PMF.map_comp ..
  · congr 1; funext ks
    exact (congrArg _ (run_map' (M := M.at H e t) ..)).trans (PMF.map_comp ..)

theorem at_slim (hL : S.LastLaws L H) (hS : S.SessionLaw X exact H) (hE : S.EchoLaw X E H)
    (h1 : S.StartLaw L X H) (h2 : S.Loads H) {u} (hA : Calls A Srv.wKey u) :
    Lift (fun o a => ZeroL (L := L) H o.2.1.keys o.2.2 ∨ o.1 = a) 0
      ((M.at H e t).run (serve (M := M) (S.marking X exact none) A ({}, [])))
      ((M.at H e t).run (Prod.fst <$> serve (M := M) S.fresh.servers (S.slim L X E u A) {})) := by
  rw [at_marking e t u, serve_slim, at_run_hon_bind]
  refine Lift.bind_same _ fun ks hk => ?_
  refine (run_map' (M := M.at H e t) ..).symm ▸ Lift.map_iff ?_
  refine serve_until_idx e t (h := S.marked X exact ks) (H := H)
    (h' := S.direct L X E (ks.map Prod.snd) (ks.map S.given))
    (fun m s t => DirRel E H ks m s.2 t) (fun s => ZeroL (L := L) H s.2.keys s.1)
    (fun q s z o ho => ?_) (fun q m s _ h => dir_step hL hS hE h1 h2 (keys_honest hk) q h) hA
    ⟨rfl, by simp, by simp [keys_length hk], by simp, rfl, by simp, by simp⟩
  simp only [marked, eval_map, PMF.mem_support_map_iff] at ho
  obtain ⟨a, ha, rfl⟩ := ho
  refine z.mono ?_ (List.subset_append_right ..)
  rcases early_keys ha with ⟨-, b⟩ | ⟨-, k, b, -⟩ <;> simp [b]

/-- The cap on the number of outputs is never reached. -/
theorem marking_cap (h1 : S.StartLaw L X H) :
    (M.at H e t).run (serve (M := M) (S.marking X exact none) A ({}, [])) =
      (M.at H e t).run (serve (M := M) (S.marking X exact (some S.nOut)) A ({}, [])) := by
  have fin : ∀ a st r, a.2.2.length ≤ S.nOut →
      S.capFin X exact none (a, st) r = S.capFin X exact (some S.nOut) (a, st) r := fun a st r h => by
    unfold capFin; congr 1; funext ⟨⟨l, d⟩, st⟩
    cases d with
    | none => rfl
    | some d => simp only [Option.elim, id, List.take_of_length_le (List.length_zip ▸
        (min_le_left ..).trans h : (a.2.2.zip d).length ≤ _)]
  have req : ∀ sk pk tg xs, Always H ((S.capped X exact none).request sk pk tg xs) fun o =>
      ∀ r, o.2 = some r → r.2.1.2.2.length ≤ S.nOut := fun sk pk tg xs o ho => by
    simp only [request, May, eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨l, _ | ck⟩, -, ho⟩ := ho
    · obtain rfl : o = _ := by simpa using ho
      simp
    simp only [eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨_, ⟨⟨l', _ | a⟩, ha, rfl⟩, rfl⟩ := ho
    · simp
    · simpa using (h1 _ _ _ _ _ ha).1.le
  rw [← at_serve H e t, ← at_serve H e t]
  refine (PMF.map_id _).symm.trans ((close_zero ((serve_lift e t
    (h := S.marking X exact none) (h' := S.marking X exact (some S.nOut))
    (fun s s' => s = s' ∧ ∀ a, some a ∈ s.1.sessions → a.1.2.2.length ≤ S.nOut) ?_ A
    ⟨rfl, by simp⟩).close (u := id) (v := id) fun a b x => Prod.ext x.1 x.2.1)).trans (PMF.map_id _))
  rintro q ⟨s, tr⟩ _ ⟨rfl, hs⟩
  have : ((S.capped X exact none).servers q s).eval H =
      ((S.capped X exact (some S.nOut)).servers q s).eval H := by
    have rq : (S.capped X exact (some S.nOut)).request = (S.capped X exact none).request := by
      funext sk pk tg xs; unfold request; congr 1; funext ⟨l, o⟩; cases o <;> rfl
    cases q
    case key src =>
      have : (S.capped X exact (some S.nOut)).newSeed src s = (S.capped X exact none).newSeed src s := by
        rcases src with _ | ⟨j, l⟩ <;> simp only [newSeed]
      simp only [servers, this]
    case start => simp only [servers, onKey_elim, rq]
    case session i tg xs shown =>
      simp only [servers, onKey_elim]
      rcases s.keys.getD i none with _ | k
      · rfl
      simp only [Option.elim_some, eval_map, session, eval_bind, rq]
      congr 2
      refine bind_congr_support _ ?_
      rintro ⟨l, _ | ⟨r, a, st⟩⟩ ho
      · rfl
      simp only [fin a st _ (req _ _ _ _ _ ho _ rfl)]
    case finish j r =>
      simp only [servers]
      rcases hj : s.sessions[j]? with _ | _ | ⟨a, st⟩ <;> try rfl
      simp only [fin a st r (hs _ (List.mem_of_getElem? hj))]
    all_goals simp only [servers, onKey_elim]
  simp only [marking, eval_map, ← this]
  refine Lift.of_map _ _ _ fun o ho => ⟨rfl, rfl, ?_⟩
  have on : ∀ {γ} i (d : γ) c, ∀ o ∈ (((S.capped X exact none).onKey s i d c).eval H).support,
      o.2 = s := fun i d c o ho => onKey_always o ho
  cases q with
  | key src =>
    simp only [servers, eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨x, s'⟩, h0, ho⟩ := ho
    have := (newSeed_keys h0).2
    have k : ∀ a, some a ∈ s'.sessions ++ [] → a.1.2.2.length ≤ S.nOut := by
      simpa [show s'.sessions = _ from this] using hs
    cases x with
    | none => obtain rfl : o = _ := by simpa using ho
              simpa using k
    | some x =>
      simp only [eval_bind, PMF.mem_support_bind_iff] at ho
      obtain ⟨_, -, ho⟩ := ho
      obtain rfl : o = _ := by simpa using ho
      simpa using k
  | start i tg xs =>
    simp only [servers, eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨⟨l, x⟩, s'⟩, h0, ho⟩ := ho
    obtain rfl : s' = s := on _ _ _ _ h0
    obtain rfl : o = _ := by simpa using ho
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hs a ha
    rw [onKey_elim] at h0
    rcases hk : s'.keys.getD i none with _ | k <;> rw [hk] at h0
    · obtain rfl : x = none := by simp at h0; exact h0.2
      simp at ha
    · simp only [Option.elim_some, eval_map, PMF.mem_support_map_iff, Prod.mk.injEq] at h0
      obtain ⟨y, hy, rfl, -⟩ := h0
      obtain ⟨r, e⟩ : ∃ r, x = some (r, a) := by simpa [eq_comm] using ha
      exact req _ _ _ _ _ hy _ e
  | finish j r =>
    simp only [servers] at ho
    rcases hj : s.sessions[j]? with _ | _ | ⟨a, st⟩ <;> rw [hj] at ho
    · obtain rfl : o = _ := by simpa using ho
      exact hs
    · obtain rfl : o = _ := by simpa using ho
      exact hs
    simp only [eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨y, hy, rfl⟩ := ho
    intro b hb
    rcases List.mem_or_eq_of_mem_set hb with hb | hb
    · exact hs b hb
    cases hb
    have : y.2.1 = a := by
      simp only [capFin, eval_bind, PMF.mem_support_bind_iff] at hy
      obtain ⟨⟨⟨l, _ | d⟩, st'⟩, -, hy⟩ := hy
      · obtain rfl : y = _ := by simpa using hy
        rfl
      · simp only [eval_bind, PMF.mem_support_bind_iff] at hy
        obtain ⟨_, -, hy⟩ := hy
        obtain rfl : y = _ := by simpa using hy
        rfl
    exact this ▸ hs _ (List.mem_of_getElem? hj)
  | _ => rw [servers] at ho; rw [on _ _ _ o ho]; exact hs

variable {ok : (∀ q, R q) → Prop} {cKey cLoad cBlind cEval cFin cVal qH qK qU qE qF qV qS qN : ℕ}

/-- The laws under each admissible function. -/
structure SlimLaws (L : S.Last) (E : S.Echo X) (exact : Bool) (H : ∀ q, R q) : Prop where
  last : S.LastLaws L H
  session : S.SessionLaw X exact H
  echo : S.EchoLaw X E H
  start : S.StartLaw L X H
  loads : S.Loads H
  consistent : S.Consistent H

/-- **Simulated clients against the slim adversary.** They differ only if an evaluation fails at a
permitted point. -/
theorem simulated_slim {ε} (hM : M.Pointwise ok) (hl : ∀ H, ok H → SlimLaws L E exact H)
    (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) (hZ : S.ZeroCore M L ε)
    (h : SrvBound A qH qK qU qE qF qV qS qN) :
    Close (ε (qH + (cKey * (qK + qU) + cEval * qE + cVal * (qF + qV) +
        (cLoad + cBlind + cEval + cFin + S.nOut * cVal) * qS + (cFin + S.nOut * cVal) * qN))
        qK (qF + qV + S.nOut * qS))
      ((S.fresh.simulated { X with } exact).real A) (S.fresh.real (S.slim L X E qK A)) := by
  refine Close.mono ?_ (hZ (alone ((fun o => S.group o.2.1.keys o.2.2) <$>
    serve (S.marking X exact (some S.nOut)) A ({}, []))) _ qK (qF + qV + S.nOut * qS)
    (.alone ((cost_serve (cost_marking hC) h.hash (((((h.key.add h.upkeep).smul _).add
      (h.eval.smul _)).add ((h.value.add h.check).smul _)).add (h.session.smul _) |>.add
      (h.finish.smul _)) _).map _)))
  rw [← capped_none]
  refine hM.close_bad fun H hH τ e t => ?_
  obtain ⟨hL, hS, hE, h1, h2, h3⟩ := hl H hH
  have k0 : (M.at H e t).run (Prod.fst <$> serve (M := M) (S.capped X exact none).servers A {}) =
      (M.at H e t).run (Prod.fst <$> serve (M := M) (S.marking X exact none) A ({}, [])) := by
    rw [← at_serve H e t, ← at_serve H e t]
    exact serve_fst_eq e t (fun a b => a = b.1) (fun q _ s' e => by
      subst e; rw [marking, eval_map]
      exact Lift.map_right (Lift.refl _ fun _ _ => ⟨rfl, rfl⟩)) A rfl
  have := (at_slim e t hL hS hE h1 h2 h.key).close_bad_left (u := Prod.fst) (v := id) fun _ _ => id
  rw [zero_add, PMF.map_id, ← run_map' (M := M.at H e t)] at this
  refine Close.mono (k0 ▸ this) ?_
  rw [marking_cap e t h1]
  have k : (serve (σ := Unit) (fun q => q.elim) (alone ((fun o => S.group o.2.1.keys o.2.2) <$>
      serve (S.marking X exact (some S.nOut)) A ({}, [])) : M.Adv Empty Empty.elim _) () >>=
      fun x => match x with
        | (cs, _) => if cs.length ≤ qK ∧ (cs.map (·.2.length)).sum ≤ qF + qV + S.nOut * qS then
          hon (every (cs.map fun c => (!·) <$> S.undefined L c)) else pure true) =
      serve (S.marking X exact (some S.nOut)) A ({}, []) >>= fun o => hon
        (if (S.group o.2.1.keys o.2.2).length ≤ qK ∧
          ((S.group o.2.1.keys o.2.2).map (·.2.length)).sum ≤ qF + qV + S.nOut * qS then
          every ((S.group o.2.1.keys o.2.2).map fun c => (!·) <$> S.undefined L c) else pure true) := by
    simp only [serve_alone, Functor.map_map, bind_map_left]
    congr 1; funext o; split <;> rfl
  refine le_trans ?_ (congrArg (fun c => Pr ((M.at H e t).run c) (· = false)) k).ge
  refine le_trans ?_ (congrArg (Pr · (· = false)) (at_run_bind_hon H e t _ _)).ge
  rw [pr_bind_ex, pr_eq_ex]
  refine ex_mono _ fun o ho => ?_
  split_ifs with z c
  · rw [gives_of_always (z.undefined hL h2 h3)]
    simp
  · refine absurd ⟨(group_length ..).trans ?_, (group_sum ..).trans ?_⟩ c
    · simpa using serve_measure e t (fun s => s.1.keys.length) (fun q s o ho => by
        obtain ⟨⟨l, a, b⟩, -⟩ := marking_grows (n := some S.nOut) q s o ho
        simp only [a, List.length_append]; omega) h.key _ o ho
    · simpa using serve_measure e t (fun s => s.2.length) (fun q s o ho => by
        have := marks_length (S := S) q
        simp only [(marking_grows (n := some S.nOut) q s o ho).2, List.length_append]; omega)
        ((h.value.add h.check).add (h.session.smul S.nOut)) _ o ho
  all_goals exact zero_le

/-- The error of passing to the slim adversary: derived seeds, simulated clients, zeros. -/
noncomputable def slimErr (S : Scheme Q R Leak) (εk : ℕ → ℕ → ℝ≥0∞) (εs : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞)
    (εz : ℕ → ℕ → ℕ → ℝ≥0∞) (cKey cLoad cBlind cEval cFin cVal qH qK qU qE qF qV qS qN : ℕ) : ℝ≥0∞ :=
  εk qH qK + εs (qH + ((1 + cKey) * qK + cKey * qU + cEval * (qE + qS) + cVal * (qF + qV))) qS qS
    (qS + qN) + εz (qH + (cKey * (qK + qU) + cEval * qE + cVal * (qF + qV) +
      (cLoad + cBlind + cEval + cFin + S.nOut * cVal) * qS + (cFin + S.nOut * cVal) * qN))
      qK (qF + qV + S.nOut * qS)

/-- What the reduction needs of the scheme in the model `M`. -/
structure SlimHyp (L : S.Last) (E : S.Echo X) (M : Model Q R) (ok : (∀ q, R q) → Prop) (εk εs εz)
    (cKey cLoad cBlind cEval cFin cVal : ℕ) : Prop where
  avg : M.Pointwise ok
  laws : ∀ H, ok H → SlimLaws L E false H
  costs : S.Costs X cKey cLoad cBlind cEval cFin cVal
  kdf : S.KdfCore M εk
  sim : S.SimCore X M εs
  zero : S.ZeroCore M L εz

variable {εk εs εz}

/-- For every event, the amplitude (the root of the probability) under `p` exceeds that under `p'` by at most
`d`, up to `ε` in probability. -/
def _root_.Sylvanite.Final.Amp {α} (d ε : ℝ≥0∞) (p p' : PMF α) : Prop :=
  ∀ E : α → Prop, Pr p E ≤ (rt (Pr p' E) + d) ^ 2 + ε

variable {Q' : Type} {R' : Q' → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)] {N : Reg Q} {X₀ : QSim R R' N Leak}
  {d ε : ℝ≥0∞}

theorem _root_.Sylvanite.Final.Amp.close {α} {p p' : PMF α} (h : Amp d ε p p') :
    Close (2 * d + ε) p p' := Close.of_le fun F => by
  have a := le_add_of_rt (p := min (Pr p F) ((rt (Pr p' F) + d) ^ 2)) (p' := Pr p' F) (d := d)
    ((rt_mono (min_le_right ..)).trans (rt_of_sq _).le) ((min_le_left ..).trans (Pr_le_one ..))
  rw [← add_assoc]
  refine le_trans ?_ (add_le_add a le_rfl)
  rw [← min_add_add_right]
  exact le_min le_self_add (h F)

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q']
  [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)] in
/-- **Password guessing** from the amplitude form of POPRF, in every model that is an average over fixed
functions. -/
theorem pw_amp {M' : Model Q' R'} (Y : Simulator M M' Leak) (hM : M.Pointwise ok) (g p)
    (B : M.Adv Pw (Pw.Ans Leak) Bytes)
    (h : Amp d ε (S.real (pwPrf X g p B)) (S.ideal Y (pwPrf X g p B))) :
    S.pwAdv g p B ≤ (rt p + d) ^ 2 + ε + S.simAdv X false ⊤ (S.pwEnv g p B) := by
  rw [pwAdv, real_pw]
  refine (le_add_adv _ ((S.simulated X false).withClients ⊤ (S.pwEnv g p B))).trans ?_
  rw [← simulated_pw X hM]
  refine add_le_add ?_ (by rw [simulated_pw X hM false]; rfl)
  have := h (· = true)
  rw [pr_true_eq, pr_true_eq] at this
  refine this.trans ?_
  gcongr
  exact rt_mono (ideal_pwPrf_le Y X g p B)

end Scheme
end Sylvanite.Final

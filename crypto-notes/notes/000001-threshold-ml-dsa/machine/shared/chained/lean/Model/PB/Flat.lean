import Model.PB.Supp
import Model.PB.FSide
namespace E2E.PB
open Skel Skel.Dist Skel.Prog Classical MM
attribute [local irreducible] unifT Par.step Par.stepKB Par.stepR Par.fresh form stored verifyProg

abbrev RS := Par × Om × RunSt × Option Fix

abbrev LS := Tb × List (Option RS)
noncomputable def engS : Step (Option RS) EngQ RunOut := engI.step
theorem engS_init (R : Par) : engS none (.init R) =
    if R.Ok then (unifT Om).map fun ω => (.quiet, some (R, ω, .init, none)) else .zero := rfl
theorem engS_act (R ω t fx x) : engS (some (R, ω, t, fx)) (.act x) =
    if R.kind = .reshare then (R.stepR ω t x).map fun r => (r.1, some (R, ω, r.2, fx))
    else (R.stepKB ω t (R.fresh ω (R.step ω t x).2) fx x).map fun r => (r.1, some (R, ω, r.2)) := rfl
noncomputable def lowS : Step LS LQ LA := fun s q => match q with
  | .inl x => (lz s.1 x).map fun r => (.inl r.1, (r.2, s.2))
  | .inr q => (vecStep engS s.2 q).map fun r => (.inr r.1, (s.1, r.2))
noncomputable def lowR (n : Nat) : Step LS LQ LA := (low engI n).step
theorem lowR_inl (n : Nat) (s : LS) (x : Bytes) : lowR n s (.inl x) =
    ((lz s.1 x).map fun r => ((.inl r.1 : LA), r.2)).map fun r => (r.1, (r.2, s.2)) := rfl
theorem lowR_inr (n : Nat) (s : LS) (q : Nat × EngQ) : lowR n s (.inr q) =
    ((vecStep engS s.2 q).map fun r => ((.inr r.1 : LA), r.2)).map fun r => (r.1, (s.1, r.2)) := rfl
theorem low_eqv (n : Nat) (s : LS) (q : LQ) : Eqv (lowR n s q) (lowS s q) := fun G => by
  cases q with
  | inl x => simp only [lowR_inl, lowS, E_map]
  | inr q => simp only [lowR_inr, lowS, E_map]
noncomputable def gS (E : Env) (cap : Caps) : Step (VH × (VSt × LS)) VQ VA := fun s q =>
  if Legal E s.1 cap q then ((vault E s.2.1 q).run lowS s.2.2).map fun r => (r.1.1, ((q, r.1.1) :: s.1, (r.1.2, r.2))) else .zero
noncomputable def gR (E : Env) (cap : Caps) : Step (VH × (VSt × LS)) VQ VA := (guard E cap (vaultSys E engI cap.run)).step
theorem gR_eq (E : Env) (cap : Caps) (s : VH × (VSt × LS)) (q : VQ) : gR E cap s q = if Legal E s.1 cap q then
    (((vault E s.2.1 q).run (lowR cap.run) s.2.2).map fun r => (r.1.1, (r.1.2, r.2))).map
      fun r => (r.1, ((q, r.1) :: s.1, r.2)) else .zero := rfl
theorem guard_eqv (E : Env) (cap : Caps) (s : VH × (VSt × LS)) (q : VQ) : Eqv (gR E cap s q) (gS E cap s q) := fun G => by
  rw [gR_eq]; unfold gS
  split
  · simp only [E_map]; exact run_congr (low_eqv cap.run) _ _ _
  · rfl

theorem E_liftL {β : Type} (P : PH β) (τ : Tb) (L : List (Option RS)) (G : β × LS → Rat) :
    ((liftL P).run lowS (τ, L)).E G = ex P τ fun x τ' => G (x, (τ', L)) := by
  induction P generalizing τ with
  | ret x => rw [ex_ret]; exact E_pure _ _
  | ask x c ih => rw [ex_ask]; simp only [liftL, run, lowS, E_bind, E_map]; exact E_congr _ fun r => ih r.1 r.2
  | coin d c ih => rw [ex_coin]; simp only [liftL, run, E_bind]; exact E_congr _ fun b => ih b τ

def kept (v : VSt) (n : Nat) (i : Id) : RunOut → VA × VSt
  | .pass o cs first => (.out (.pass Vec.nil.sec cs first), { v with out := upd2 v.out n i o })
  | o => (.out o, v)
theorem E_callRun (v : VSt) (n : Nat) (i : Id) (q : EngQ) (τ : Tb) (L : List (Option RS)) (G) :
    ((callRun v n i q).run lowS (τ, L)).E G = match L[n]? with
      | none => 0
      | some e => (engS e q).E fun r => G (kept v n i r.1, (τ, L.set n r.2)) := by
  simp only [callRun, run, lowS, E_bind, E_map, vecStep]
  cases L[n]? with
  | none => exact E_zero_dist _
  | some e =>
    dsimp only
    rw [E_map]
    refine E_congr _ fun r => ?_
    obtain ⟨o, e'⟩ := r
    cases o <;> exact E_pure _ _

theorem keep_eq (s : SSt) (n i R ω) (y : RunOut × RunSt × Option Fix) : (keep s n i R ω y).1 = (kept s.v n i y.1).1 ∧
    (keep s n i R ω y).2.v = (kept s.v n i y.1).2 ∧ (keep s n i R ω y).2.runs = s.runs.set n (R, ω, y.2) := by
  obtain ⟨o, y⟩ := y
  cases o <;> exact ⟨rfl, rfl, rfl⟩
theorem kept_kinds (v : VSt) (n i o) : (kept v n i o).2.kinds = v.kinds := by cases o <;> rfl

theorem act1_none (j : Nat) (s : SSt) (n : Nat) (x : RunIn) {R ω t fx} (h : s.runs[n]? = some (R, ω, t, fx)) :
    ∃ s' : SSt, s'.v = s.v ∧ s'.runs = s.runs ∧ ∀ G : VA × SSt → Rat, (act1 none j s n x).E G =
      (engS (some (R, ω, t, fx)) (.act x)).E fun r =>
        match r.2 with | some e => G (keep s' n (Par.actor x) e.1 e.2.1 (r.1, e.2.2)) | none => 0 := by
  unfold act1
  simp only [h, engS_act]
  by_cases h1 : R.kind = .reshare
  · exact ⟨s, rfl, rfl, fun G => by simp only [h1, if_true, E_map]⟩
  · simp only [h1, if_false, E_map]
    split
    · split
      · exact ⟨{ s with nk := s.nk + 1 }, rfl, rfl, fun G => E_map _ _ _⟩
      · exact ⟨s, rfl, rfl, fun G => E_map _ _ _⟩
    · exact ⟨s, rfl, rfl, fun G => E_map _ _ _⟩

structure FlatRel (a : VH × (VSt × LS)) (b : (VH × SSt) × Tb) : Prop where
  h : a.1 = b.1.1
  τ : a.2.2.1 = b.2
  v : a.2.1 = b.1.2.v
  L : ∃ m, a.2.2.2 = (b.1.2.runs.map some ++ List.replicate m none : List (Option RS))
  kinds : b.1.2.v.kinds.length = b.1.2.runs.length
  pars : b.1.1.pars.length = b.1.2.runs.length

theorem pars_cons (q : VQ) (a : VA) (h : VH) :
    VH.pars ((q, a) :: h) = h.pars ++ match q with | .new R => [R] | _ => [] := by
  unfold VH.pars
  rw [List.reverse_cons, List.filterMap_append]
  cases q <;> rfl

theorem flat_act (j : Nat) (h : VH) (s : SSt) (τ : Tb) (c : Nat) (q : VQ) (hq : VH.pars ((q, .bit true) :: h) = h.pars)
    (hq' : ∀ a, VH.pars ((q, a) :: h) = VH.pars ((q, .bit true) :: h))
    (n : Nat) (x : RunIn) (hn : n < s.runs.length) (hk : s.v.kinds.length = s.runs.length) (hp : h.pars.length = s.runs.length)
    (f : VA × (VH × (VSt × LS)) → Rat) (f' : VA × ((VH × SSt) × Tb) → Rat)
    (hf : ∀ a t t', FlatRel t t' → f (a, t) ≤ f' (a, t')) :
    ((callRun s.v n (Par.actor x) (.act x)).run lowS
        (τ, (s.runs.map some ++ List.replicate c none : List (Option RS)))).E
      (fun r => f (r.1.1, ((q, r.1.1) :: h, (r.1.2, r.2))))
      ≤ (act1 none j s n x).E fun r => f' (r.1, (((q, r.1) :: h, r.2), τ)) := by
  obtain ⟨⟨R, ω, t, fx⟩, he⟩ : ∃ e, s.runs[n]? = some e := ⟨_, List.getElem?_eq_getElem hn⟩
  obtain ⟨s', h1, h2, h3⟩ := act1_none j s n x he
  rw [E_callRun, h3]
  have : (s.runs.map some ++ List.replicate c none : List (Option RS))[n]? = some (some (R, ω, t, fx)) := by
    rw [List.getElem?_append_left (by rw [List.length_map]; exact hn), List.getElem?_map, he]; rfl
  rw [this]
  refine E_mono_supp fun r hr => ?_
  obtain ⟨o, e⟩ := r
  cases e with
  | none =>
    exfalso
    rw [engS_act] at hr
    split at hr <;> (obtain ⟨y, _, e⟩ := supp_map hr; cases e)
  | some e =>
    obtain ⟨a1, a2, a3⟩ := keep_eq s' n (Par.actor x) e.1 e.2.1 (o, e.2.2)
    dsimp only at a1 a2 a3 ⊢
    rw [a1, h1]
    refine hf _ _ _ ⟨rfl, rfl, by rw [← h1]; exact a2.symm, ⟨c, ?_⟩, ?_, ?_⟩
    · show List.set _ n (some e) = _
      rw [a3, h2, List.map_set, List.set_append_left _ _ (by rw [List.length_map]; exact hn)]
    · show (keep _ _ _ _ _ _).2.v.kinds.length = (keep _ _ _ _ _ _).2.runs.length
      rw [a2, a3, kept_kinds, List.length_set, h1, h2, hk]
    · show (VH.pars _).length = (keep _ _ _ _ _ _).2.runs.length
      rw [a3, List.length_set, h2, hq', hq, hp]

theorem flat_step (E : Env) (cap : Caps) (j : Nat) (s : VH × (VSt × LS)) (s' : (VH × SSt) × Tb) (q : VQ)
    (hR : FlatRel s s') (f : VA × (VH × (VSt × LS)) → Rat) (f' : VA × ((VH × SSt) × Tb) → Rat)
    (hf : ∀ a t t', FlatRel t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (gS E cap s q).E f ≤ (wrap (guarded E cap (core1 E none j)) lz s' q).E f' := by
  obtain ⟨h, v, τ, L⟩ := s
  obtain ⟨⟨h', s⟩, τ'⟩ := s'
  obtain ⟨e1, e2, e3, ⟨c, e4⟩, hk, hp⟩ := hR
  dsimp only at e1 e2 e3 e4 hk hp
  subst e1 e2 e3 e4
  have r1 : (wrap (guarded E cap (core1 E none j)) lz ((h, s), τ) q).E f' =
      ex (guarded E cap (core1 E none j) (h, s) q) τ fun r τ' => f' (r.1, (r.2, τ')) := E_map _ _ _
  rw [r1, ex_guarded]
  unfold gS
  dsimp only
  split
  · rename_i hl
    rw [E_map]
    have same : ∀ (a : VA) (v' : VSt) (τ' : Tb), v'.kinds = s.v.kinds → VH.pars ((q, a) :: h) = h.pars →
        f (a, ((q, a) :: h, (v', (τ', (s.runs.map some ++ List.replicate c none : List (Option RS)))))) ≤
          f' (a, (((q, a) :: h, { s with v := v' }), τ')) := fun a v' τ' a1 a2 =>
      hf _ _ _ ⟨rfl, rfl, rfl, ⟨c, rfl⟩, by show v'.kinds.length = _; rw [a1]; exact hk, by show (VH.pars _).length = _; rw [a2]; exact hp⟩
    cases q with
    | hash x =>
      simp only [vault, core1, E_run_map, E_liftL, ex_map]
      exact ex_mono _ _ fun r _ => same _ _ _ rfl (by rw [pars_cons]; simp)
    | encResp n i I l c' =>
      simp only [vault, core1, encRespOf, E_run_map, E_liftL, ex_map]
      exact ex_mono _ _ fun r _ => same _ _ _ rfl (by rw [pars_cons]; simp)
    | forge n k M σ =>
      simp only [vault, core1, E_run_map, E_liftL, ex_map]
      exact ex_mono _ _ fun r _ => same _ _ _ rfl (by rw [pars_cons]; simp)
    | form n i w => simp only [vault, core1, run, E_pure, ex_ret]; exact same _ _ _ rfl (by rw [pars_cons]; simp)
    | store n i p k d => simp only [vault, core1, run, E_pure, ex_ret]; exact same _ _ _ rfl (by rw [pars_cons]; simp)
    | guess n p g => simp only [vault, core1, run, E_pure, ex_ret]; exact same _ _ _ rfl (by rw [pars_cons]; simp)
    | reply n i x =>
      simp only [core1, ex_ofD]
      exact flat_act j h s τ c _ (by rw [pars_cons]; simp) (fun a => by rw [pars_cons, pars_cons]) n (.reply i x)
        (hp ▸ hl.2.2.2) hk hp f f' hf
    | fin n i =>
      simp only [core1, ex_ofD]
      exact flat_act j h s τ c _ (by rw [pars_cons]; simp) (fun a => by rw [pars_cons, pars_cons]) n (.fin i)
        (hp ▸ hl.2.2.2) hk hp f f' hf
    | peek n i l kn =>
      simp only [core1, ex_ofD]
      exact flat_act j h s τ c _ (by rw [pars_cons]; simp) (fun a => by rw [pars_cons, pars_cons]) n (.peek i ⟨l, kn, .nil⟩)
        (hp ▸ hl.2.2.2) hk hp f f' hf
    | join n i l kn src =>
      simp only [core1, ex_ofD]
      obtain ⟨R, hR, _⟩ := hl.2.2.2
      exact flat_act j h { s with v := { s.v with key := upd2 s.v.key n i (loadKey s src) } } τ c _ (by rw [pars_cons]; simp)
        (fun a => by rw [pars_cons, pars_cons]) n (.join i ⟨l, kn, loadKey s src⟩)
        (hp ▸ (List.getElem?_eq_some_iff.1 hR).1) hk hp f f' hf
    | new R =>
      simp only [core1, ex_ofD, vault, E_callRun, newRun, E_map]
      cases c with
      | zero =>
        have : (s.runs.map some ++ List.replicate 0 none : List (Option RS))[s.v.kinds.length]? = none := by
          rw [List.getElem?_eq_none]; simp [hk]
        rw [this]
        exact E_nonneg _ fun _ => h0 _
      | succ c =>
        have : (s.runs.map some ++ List.replicate (c + 1) none : List (Option RS))[s.v.kinds.length]? = some none := by
          rw [List.getElem?_append_right (by simp [hk])]; simp [hk]
        rw [this]
        dsimp only
        rw [engS_init, if_pos hl.2.2.2, E_map]
        refine E_mono _ fun ω => hf _ _ _ ⟨rfl, rfl, rfl, ⟨c, ?_⟩, by simp [kept, hk], by simp [pars_cons, hp]⟩
        show List.set _ _ _ = _
        rw [hk, List.set_append_right _ _ (by simp)]
        simp [List.replicate_succ]
  · exact le_of_eq' (E_zero_dist _)

theorem wonAt_le (E : Env) (cap : Caps) (j : Nat) {α : Type} (T : Prog VQ VA α) :
    wonAt E cap (vaultSys E engI cap.run) j T ≤ val (guarded E cap (core1 E none j)) (won j) T ([], {}) [] := by
  have i0 : ∀ G : VH × (VSt × LS) → Rat, (guard E cap (vaultSys E engI cap.run)).init.E G
      = G ([], (.init, ([], List.replicate cap.run none))) := fun G =>
    ((E_map _ _ _).trans (E_map _ _ _)).trans (((E_bind _ _ _).trans (E_pure _ _)).trans
      ((E_map _ _ _).trans (E_iid_det (d := engI.init) (x := none) (fun G => E_pure _ G) _ _)))
  refine Rat.le_trans (le_of_eq' ((i0 _).trans (run_congr (guard_eqv E cap) T _ _))) ?_
  have e := E_run_via (guarded E cap (core1 E none j)) lz T ([], {}) [] fun r => won j r.2.1 r.2.2
  refine Rat.le_trans ?_ (le_of_eq' e.symm)
  exact run_sim FlatRel (flat_step E cap j) T _ _ ⟨rfl, rfl, rfl, ⟨cap.run, rfl⟩, rfl, rfl⟩ _ _
    (fun x t t' h => by unfold won; rw [← h.h]; exact Rat.le_refl) fun r => ind_nonneg _

end E2E.PB

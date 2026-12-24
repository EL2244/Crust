import Model.PC.Defs
import Model.PB.Flat
namespace E2E.PC
open Skel Skel.Dist Skel.Prog Classical MM E2E.PB
attribute [local irreducible] unifT Par.step Par.stepKB Par.stepR Par.fresh form stored verifyProg batchDraw draws

theorem act2_flat (E : Env) (k : FKey) (j : Nat) (g : G2) (n : Nat) (x : RunIn) {R ω t fx}
    (h : g.s.runs[n]? = some (R, ω, t, fx)) (hj : g.s.nk ≠ j) (hl : n ∉ g.s.lin) :
    ∃ g' : G2, g'.s.v = g.s.v ∧ g'.s.runs = g.s.runs ∧ ∀ G : VA × G2 → Rat, (act2 E k j g n x).E G =
      (engS (some (R, ω, t, fx)) (.act x)).E fun r =>
        match r.2 with
        | some e => G ((keep g'.s n (Par.actor x) e.1 e.2.1 (r.1, e.2.2)).1,
            { g' with s := (keep g'.s n (Par.actor x) e.1 e.2.1 (r.1, e.2.2)).2 })
        | none => 0 := by
  unfold act2
  simp only [h, engS_act]
  by_cases h1 : R.kind = .reshare
  · exact ⟨g, rfl, rfl, fun G => by simp only [h1, if_true, E_map]⟩
  · simp only [h1, if_false, E_map]
    split
    · split
      · exact ⟨{ g with s := { g.s with nk := g.s.nk + 1 } }, rfl, rfl, fun G => E_map _ _ _⟩
      · exact ⟨g, rfl, rfl, fun G => E_map _ _ _⟩
    · exact ⟨g, rfl, rfl, fun G => E_map _ _ _⟩

def Rel2 (a : VH × (VSt × LS)) (b : (VH × G2) × Tb) : Prop := FlatRel a ((b.1.1, b.1.2.s), b.2)

theorem flat_act2 (E : Env) (k : FKey) (j : Nat) (h : VH) (g : G2) (τ : Tb) (c : Nat) (q : VQ)
    (hq : ∀ a, VH.pars ((q, a) :: h) = h.pars) (n : Nat) (x : RunIn) (hn : n < g.s.runs.length)
    (hk : g.s.v.kinds.length = g.s.runs.length) (hp : h.pars.length = g.s.runs.length) (hj : g.s.nk ≠ j) (hl : n ∉ g.s.lin)
    (f : VA × (VH × (VSt × LS)) → Rat) (f' : VA × ((VH × G2) × Tb) → Rat) (hf : ∀ a t t', Rel2 t t' → f (a, t) ≤ f' (a, t')) :
    ((callRun g.s.v n (Par.actor x) (.act x)).run lowS
        (τ, (g.s.runs.map some ++ List.replicate c none : List (Option RS)))).E
      (fun r => f (r.1.1, ((q, r.1.1) :: h, (r.1.2, r.2))))
      ≤ (act2 E k j g n x).E fun r => f' (r.1, (((q, r.1) :: h, r.2), τ)) := by
  obtain ⟨⟨R, ω, t, fx⟩, he⟩ : ∃ e, g.s.runs[n]? = some e := ⟨_, List.getElem?_eq_getElem hn⟩
  obtain ⟨g', h1, h2, h3⟩ := act2_flat E k j g n x he hj hl
  rw [E_callRun, h3]
  have : (g.s.runs.map some ++ List.replicate c none : List (Option RS))[n]? = some (some (R, ω, t, fx)) := by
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
    obtain ⟨a1, a2, a3⟩ := keep_eq g'.s n (Par.actor x) e.1 e.2.1 (o, e.2.2)
    dsimp only at a1 a2 a3 ⊢
    rw [a1, h1]
    refine hf _ _ _ ⟨rfl, rfl, by rw [← h1]; exact a2.symm, ⟨c, ?_⟩, ?_, ?_⟩
    · show List.set _ n (some e) = List.map some (keep _ _ _ _ _ _).2.runs ++ _
      rw [a3, h2, List.map_set, List.set_append_left _ _ (by rw [List.length_map]; exact hn)]
    · show (keep _ _ _ _ _ _).2.v.kinds.length = (keep _ _ _ _ _ _).2.runs.length
      rw [a2, a3, kept_kinds, List.length_set, h1, h2, hk]
    · show (VH.pars _).length = (keep _ _ _ _ _ _).2.runs.length
      rw [a3, List.length_set, h2, hq, hp]

theorem flat_step2 (E : Env) (cap : Caps) (s : VH × (VSt × LS)) (s' : (VH × G2) × Tb) (q : VQ) (hR : Rel2 s s')
    (hnk : s'.1.2.s.nk = (s'.1.1.firsts .keygen).length) (hlin : s'.1.2.s.lin = []) (hd : s'.1.2.s.disks = [])
    (f : VA × (VH × (VSt × LS)) → Rat) (f' : VA × ((VH × G2) × Tb) → Rat)
    (hf : ∀ a t t', Rel2 t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (gS E cap s q).E f ≤ ex (gv E cap s'.1 q) s'.2 fun r τ' => f' (r.1, (r.2, τ')) := by
  obtain ⟨h, v, τ, L⟩ := s
  obtain ⟨⟨h', g⟩, τ'⟩ := s'
  obtain ⟨e1, e2, e3, ⟨c, e4⟩, hk, hp⟩ := hR
  dsimp only at e1 e2 e3 e4 hk hp hnk hlin hd
  subst e1 e2 e3 e4
  unfold gv
  rw [ex_guarded]
  unfold gS
  dsimp only
  split
  · rename_i hl
    have hj : g.s.nk ≠ cap.kg + 1 := by have := hl.2.2.1; omega
    have nl : ∀ n, n ∉ g.s.lin := fun n => by rw [hlin]; exact List.not_mem_nil
    rw [E_map]
    have same : ∀ (a : VA) (s' : SSt) (τ' : Tb), s'.runs = g.s.runs → s'.v.kinds = g.s.v.kinds → VH.pars ((q, a) :: h) = h.pars →
        f (a, ((q, a) :: h, (s'.v, (τ', (g.s.runs.map some ++ List.replicate c none : List (Option RS)))))) ≤
          f' (a, (((q, a) :: h, { g with s := s' }), τ')) := fun a s' τ' a0 a1 a2 =>
      hf _ _ _ ⟨rfl, rfl, rfl, ⟨c, by show _ = List.map some s'.runs ++ _; rw [a0]⟩,
        by show s'.v.kinds.length = s'.runs.length; rw [a1, a0]; exact hk,
        by show (VH.pars _).length = s'.runs.length; rw [a2, a0]; exact hp⟩
    cases q with
    | hash x =>
      simp only [vault, core2, E_run_map, E_liftL, ex_map]
      exact ex_mono _ _ fun r _ => same _ g.s _ rfl rfl (by rw [pars_cons]; simp)
    | forge n k M σ =>
      simp only [vault, core2, E_run_map, E_liftL, ex_map]
      exact ex_mono _ _ fun r _ => same _ g.s _ rfl rfl (by rw [pars_cons]; simp)
    | form n i w =>
      have e := entry_off (E := E) (k := k0) (nl n) i w
      simp only [vault, core2, run, E_pure, ex_ret, e]; exact same _ g.s _ rfl rfl (by rw [pars_cons]; simp)
    | encResp n i I l c =>
      simp only [vault, core2, E_run_map, E_liftL, ex_map, (tout_off (nl n) i).1, (tout_off (nl n) i).2, encRespOf]
      exact ex_mono _ _ fun r _ => same _ g.s _ rfl rfl (by rw [pars_cons]; simp)
    | store n i p k d =>
      simp only [vault, core2, run, E_pure, ex_ret]; exact same _ (storeS g.s n i p d) _ rfl rfl (by rw [pars_cons]; simp)
    | guess n p x =>
      have e : g.disk k0 = g.s.v.disk := funext fun p => by unfold G2.disk; rw [hd, if_neg List.not_mem_nil]
      simp only [vault, core2, run, E_pure, ex_ret, e]; exact same _ g.s _ rfl rfl (by rw [pars_cons]; simp)
    | reply n i x =>
      simp only [core2, ex_ofD]
      exact flat_act2 E k0 _ h g τ c _ (fun a => by rw [pars_cons]; simp) n (.reply i x) (hp ▸ hl.2.2.2) hk hp hj (nl n) f f' hf
    | fin n i =>
      simp only [core2, ex_ofD]
      exact flat_act2 E k0 _ h g τ c _ (fun a => by rw [pars_cons]; simp) n (.fin i) (hp ▸ hl.2.2.2) hk hp hj (nl n) f f' hf
    | peek n i l kn =>
      simp only [core2, ex_ofD]
      exact flat_act2 E k0 _ h g τ c _ (fun a => by rw [pars_cons]; simp) n (.peek i ⟨l, kn, .nil⟩) (hp ▸ hl.2.2.2) hk hp hj (nl n) f f' hf
    | join n i l kn src =>
      simp only [core2, ex_ofD]
      obtain ⟨R, hR, _⟩ := hl.2.2.2
      refine flat_act2 E k0 _ h { g with s := joinS g.s n i src } τ c _ (fun a => by rw [pars_cons]; simp) n
        (.join i ⟨l, kn, loadKey g.s src⟩) (hp ▸ (List.getElem?_eq_some_iff.1 hR).1) hk hp hj ?_ f f' hf
      show n ∉ (if src.any (· ∈ g.s.disks) then n :: g.s.lin else g.s.lin)
      rw [hd, if_neg (by cases src <;> simp)]; exact nl n
    | new R =>
      simp only [core2, ex_ofD, vault, E_callRun, newRun, E_map]
      cases c with
      | zero =>
        have : (g.s.runs.map some ++ List.replicate 0 none : List (Option RS))[g.s.v.kinds.length]? = none := by
          rw [List.getElem?_eq_none]; simp [hk]
        rw [this]
        exact E_nonneg _ fun _ => h0 _
      | succ c =>
        have : (g.s.runs.map some ++ List.replicate (c + 1) none : List (Option RS))[g.s.v.kinds.length]? = some none := by
          rw [List.getElem?_append_right (by simp [hk])]; simp [hk]
        rw [this]
        dsimp only
        rw [engS_init, if_pos hl.2.2.2, E_map]
        refine E_mono _ fun ω => hf _ _ _ ⟨rfl, rfl, rfl, ⟨c, ?_⟩, by simp [hk], by simp [pars_cons, hp]⟩
        show List.set _ _ _ = _
        rw [hk, List.set_append_right _ _ (by simp)]
        simp [List.replicate_succ]
  · exact le_of_eq' (E_zero_dist _)

end E2E.PC

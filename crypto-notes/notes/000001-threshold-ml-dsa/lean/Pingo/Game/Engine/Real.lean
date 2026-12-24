import Pingo.Game.Engine.RealStep
import Pingo.Game.Engine.Start
/-! From the protocol with its engine to the real world of Theorem C. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}
variable {T : Tapes Γ} {S : κ.Pages} {hid : (κ.setting C).Table}

/-- The invariant between the two games. -/
structure Joint (T : Tapes Γ) (S : κ.Pages) (hid : (κ.setting C).Table) (p : Public Γ.X) (u : Config (whole κ) × Tab κ.Ans)
    (v : Front κ × Back κ C) : Prop where
  log : u.1.log = v.1.log
  pub : v.1.log.pub = p
  corrupt : ∀ i, v.1.log.Corrupt i ↔ i ∈ C
  shared : u.1.shared = mixed T S hid
  core : Core T S hid u.1.state u.2 v.1 v.2

theorem Core.tabs' {st t s b} (h : Core (C := C) T S hid st t s b) {t' tab o w} (ht : Tabs t' tab o) (hw : w.drawn = b.1.drawn) :
    Core T S hid st t' { s with tab := tab } (w, b.2.1, o) :=
  ⟨h.state, h.streams, ht, fun i n L j z e => hw ▸ h.run i n L j z e, h.apart, fun i ν e => h.fresh i ν (hw ▸ e)⟩

theorem move_real {p u v} (x) (h : Joint T S hid p u v) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Joint T S hid p r.2 r'.2) ∨ r'.2.2.1.bad) 1 0
      (whost x u) (under (watched rhost) (Front.move C T S) x v) := by
  obtain ⟨g, t⟩ := u
  obtain ⟨s, w, r, o⟩ := v
  have same : ∀ {t' tab o'}, Tabs t' tab o' → Joint T S hid p (g, t') ({ s with tab := tab }, w, r, o') := fun ht =>
    ⟨h.log, h.pub, h.corrupt, h.shared, h.core.tabs' ht rfl⟩
  cases x with
  | oracle z =>
    rw [whost_oracle]
    rcases z with z | ⟨a, c, e⟩
    · by_cases k : Free z
      · have : s.oracle C (.inl z) = (fun a => (a.1, { s with tab := a.2 })) <$> sample (ro (laws Γ) z s.tab) := by
          rcases z with _ | _ | _ | _ | y
          iterate 4 rfl
          rcases y with y | _ | _ | _ | _ | _
          · cases y <;> first | rfl | exact (k (_, _) rfl).elim
          all_goals rfl
        simp only [under, Front.move, this, lawWith_map, lawWith_sample, PMF.map_comp]
        exact cmap (h.core.tabs.ro_free k) fun a a' k => .inl ⟨k.1, same k.2⟩
      · obtain ⟨⟨L, list⟩, rfl⟩ : ∃ x, z = poolAt x := by simpa using k
        have : s.oracle C (.inl (poolAt (L, list))) = (·, s) <$> asks (.hash (.name (L, list))) := rfl
        rw [under, Front.move, this]
        erw [lawWith_map, asks, lawWith_call]
        rw [watched, rhost_hash, PMF.map_comp, PMF.map_comp, PMF.map_comp]
        exact cmap (h.core.tabs.ro_name (L, list)) fun a a' (k : _ ∧ _) => .inl ⟨k.1, same k.2⟩
    · simp only [under, Front.move, Front.oracle, asks, lawWith_map, lawWith_call, watched, rhost_hash, PMF.map_comp]
      exact cmap (h.core.tabs.ro_chain a c e) fun a a' k => .inl ⟨k.1, same k.2⟩
  | corrupt i =>
    rw [whost_corrupt, under, Front.move, lawWith_pure, PMF.pure_map]
    exact .pure (.inl ⟨rfl, h⟩)
  | ideal c x =>
    rw [whost_ideal, under, Front.move, lawWith_pure, PMF.pure_map]
    refine .pure (.inl ⟨?_, h⟩)
    have hc : ∀ i, g.log.Corrupt i ↔ i ∈ C := fun i => h.log ▸ h.corrupt i
    simp only [hc]
    split_ifs with k
    · have kn : ∀ A, (∃ i ∈ c, i ∈ A) → ¬ Disjoint A C := fun A ⟨i, a, b⟩ d => disjoint_left.1 d b (k i a)
      rw [show g.shared = _ from h.shared]
      cases x with
      | cell A x => simp only [Read.answer, mixed]; split_ifs with a; exacts [by rw [mixT_known (kn A a)], rfl]
      | page A x => simp only [Read.answer, mixed]; split_ifs with a; exacts [by rw [mixS_known (kn A a)], rfl]
    · rfl
  | step i n x =>
    have hl : g.log = s.log := h.log
    rw [whost_step, under, Front.move, hl, h.corrupt, show g.shared = _ from h.shared]
    split_ifs with k
    · rw [lawWith_map, PMF.map_comp]
      refine cmap (step_real h.core k.1 x) fun a a' k => k.imp_left fun k => ⟨congrArg (fun y => some (y, [])) k.1, ?_⟩
      exact ⟨congrArg (fun y => s.log.add (.step i n x y [])) k.1, h.pub, fun l => (corrupt_add ..).trans (h.corrupt l), rfl,
        k.2.state, k.2.streams, k.2.tabs, k.2.run, k.2.apart, k.2.fresh⟩
    · rw [lawWith_pure, PMF.pure_map]
      exact .pure (.inl ⟨rfl, h⟩)

theorem verify_real {t tab o} (ht : Tabs (C := C) t tab o) (p k m σ) : Coupled (fun r r' => r.1 = r'.1) 1 0
    (lawWith (ro (lawsAll κ)) ((whole κ).verify p k m σ) t) (lawWith (ro (laws Γ)) ((scheme Γ).verify p k m σ) tab) := by
  change Coupled _ 1 0 (lawWith _ (Prog.via _ _) t) _
  rw [lawWith_via]
  refine cmono (run_within (Inv := fun t tab => Tabs t tab o) (verify_within p k m σ) (fun z hz t tab ht => ?_) ht) fun _ _ k => k.1
  rw [lawWith_call]
  exact ht.ro_free hz

theorem played_real (A : Adversary (whole κ) (Forgery (types Γ))) (x : Public Γ.X × (Party Γ → State Γ)) (hx : ∀ i n, (x.2 i).desk.pool n = none) :
    mean (lawWith (ro (lawsAll κ)) (((A (x.1, fun i => if i ∈ C then some { state := x.2 i } else none)).serve (model (whole κ)).answer
        ⟨⟨x.1, C.toList.map .corrupt⟩, fun i => { state := x.2 i }, mixed T S hid⟩) >>= fun r =>
          (model (whole κ)).unapproved 4 r.1 r.2) fun _ => none) (fun r => ind r.1) ≤
      mean (lawWith (watched rhost) (played C A x T S) ({}, ⟨hid, some (κ.table C S (bitsAt κ T)), fun _ _ => .unused⟩, fun _ => none))
        fun r => ind (r.1 ∨ r.2.1.bad) := by
  rw [played, mean_lawWith_seq, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_serve]
  refine cmean (run_right (h := whost) (Inv := Joint T S hid x.1) (Bad := fun v => v.2.1.bad) (fun x v b r hr => ?_)
    (fun x _ _ h => move_real x h) _ ⟨rfl, rfl, corrupt_first _, rfl, fun _ => rfl, ⟨rfl, rfl⟩,
      ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, fun i n _ _ _ e => ?_, fun i n _ _ e => (e (hx i n)).elim, fun _ _ _ => rfl⟩)
    (fun _ => mean_le _ fun _ _ => ind_le_one _) ?_
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lawWith_inv (Inv := fun u : Back κ C => u.1.bad) (watched_bad _) _ b a ha
  · cases (hx i n).symm.trans e
  rintro ⟨f, g, t⟩ ⟨f', s, b⟩ k
  simp only [mean_lawWith_sample_seq, mean_lawWith_pure]
  rcases k with ⟨rfl, k⟩ | k
  · simp only [Model.unapproved, Model.forged, Model.valid, bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_pure]
    have hl : g.log = s.log := k.log
    rw [hl]
    exact cmean (verify_real k.core.tabs x.1 f.origin.key f.msg f.sig) (fun _ => ind_le_one _) fun a a' e => ind_mono fun z => .inl ⟨e ▸ z.1.1, z.1.2, z.2⟩
  · simp only [show b.1.bad from k, or_true, ind_pos trivial, mean_const]
    exact mean_le _ fun _ _ => ind_le_one _

/-- A game `G` after the set-up of `whole` against a run in the real world. -/
theorem toReal_of {G : Public Γ.X × (Party Γ → Signer κ) × Tapes Γ × κ.Pages → Prog κ.Ora κ.Ans Prop} {play : Play κ C}
    (h : ∀ a d T S hid, mean (lawWith (ro (lawsAll κ)) (G ((dealt a d).1, fun i => { state := (dealt a d).2 i }, mixed T S hid))
      fun _ => none) (fun r => ind r.1) ≤ mean (lawWith (watched rhost) (play (dealt a d) T S)
        ({}, ⟨hid, some (κ.table C S (bitsAt κ T)), fun _ _ => .unused⟩, fun _ => none)) fun r => ind (r.1 ∨ r.2.1.bad)) :
    ENNReal.ofReal (κ.rom.Pr ((whole κ).setup >>= G)) ≤
      mean ((κ.setting C).real.law (front C play)) fun r => ind (r.1 ∨ r.2.bad) := by
  have left : ENNReal.ofReal (κ.rom.Pr ((whole κ).setup >>= G)) = mean (unif (Rho × Mat)) fun a => mean Γ.deal fun d =>
      mean (unif (Tapes Γ)) fun T => mean (unif κ.Pages) fun S => mean (lawWith (ro (lawsAll κ))
        (G ((dealt a d).1, fun i => { state := (dealt a d).2 i }, T, S)) fun _ => none) (fun r => ind r.1) := by
    rw [Env.ofReal_pr, Env.law_true, rom_answer]
    refine (mean_pure _ _).trans ?_
    simp only [onOracles, via_bind, via_sample, via_pure, bind_assoc, pure_bind]
    exact (mean_bind _ _ _).trans (mean_congr _ fun a _ => (mean_bind _ _ _).trans (mean_congr _ fun d _ => (mean_bind _ _ _).trans
      (mean_congr _ fun T _ => (mean_bind _ _ _).trans ((mean_congr _ fun _ _ => mean_bind _ _ _).trans (mean_const _ _)))))
  rw [left, real_mean]
  simp only [front, mean_lawWith_serve, under_watch, mean_lawWith_sample_seq, asks, mean_lawWith_call_seq, watched, rhost_fix,
    mean_map, mean_pure]
  rw [mean_comm (unif (κ.setting C).Table)]
  refine mean_mono _ fun a _ => ?_
  rw [mean_comm (unif (κ.setting C).Table)]
  refine mean_mono _ fun d _ => ?_
  rw [← mean_mix_real (C := C)]
  exact mean_mono _ fun hid _ => mean_mono _ fun T _ => mean_mono _ fun S _ => h a d T S hid
theorem toReal (A : Adversary (whole κ) (Forgery (types Γ))) : ENNReal.ofReal (κ.forgery C A) ≤
    mean ((κ.setting C).real.law (front C (played C A))) fun r => ind (r.1 ∨ r.2.bad) := by
  simp only [Arith.forgery, Model.adv, Model.game, Model.play, bind_assoc]
  exact toReal_of (G := fun z => (A (z.1, fun i => if i ∈ C then some (z.2.1 i) else none)).serve (model (whole κ)).answer
    ⟨⟨z.1, C.toList.map .corrupt⟩, z.2.1, z.2.2⟩ >>= fun r => (model (whole κ)).unapproved 4 r.1 r.2)
    fun a d T S hid => played_real A (dealt a d) fun _ _ => rfl
end Pingo.Game.Engine

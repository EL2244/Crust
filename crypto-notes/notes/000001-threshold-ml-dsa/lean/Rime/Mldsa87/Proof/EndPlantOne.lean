import Rime.Mldsa87.Proof.EndPlantFair
import Rime.Mldsa87.Proof.EndPlantOneStep
import Rime.Mldsa87.Proof.EndPlantTwo
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Tool Rime.Kit
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (g : (z : Deep ρ T) → z.Ans Cn)
namespace One
theorem step_slots (F : Tabs ρ T) (x : Call ρ T) (hx : ∀ tk a, x ≠ .plant tk a) (s : State ρ T) :
    ∀ r ∈ (step O F x s).support, r.2.slots = s.slots := by
  intro r hr
  cases x with
  | deal rest => simp only [step, PMF.mem_support_pure_iff] at hr; subst hr; unfold State.deal; split_ifs <;> rfl
  | plant tk a => exact (hx tk a rfl).elim
  | peek tk mu i =>
    simp only [step] at hr
    cases c : s.slots tk with
    | none => rw [c] at hr; simp only [PMF.mem_support_pure_iff] at hr; subst hr; rfl
    | some d =>
      rw [c] at hr; dsimp only at hr
      by_cases a : (¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none) ∧ Box.Named tk mu (F.γ (Box.head mu))
      · rw [if_pos a, PMF.mem_support_bind_iff] at hr
        obtain ⟨b, -, hb⟩ := hr
        by_cases u : b
        · rw [if_pos u, PMF.mem_support_pure_iff] at hb; subst hb; rfl
        rw [if_neg u] at hb
        split_ifs at hb with v
        · rw [PMF.mem_support_pure_iff] at hb; subst hb; rfl
        · rw [PMF.mem_support_map_iff] at hb; obtain ⟨z, -, rfl⟩ := hb; rfl
      · rw [if_neg a, PMF.mem_support_pure_iff] at hr; subst hr; rfl
  | _ => simp only [step, PMF.mem_support_pure_iff] at hr; subst hr; rfl
variable (new real guard : Bool) (w : Win)
abbrev Both (ρ : Row) (T : ℕ) := (Whole × State ρ T) × TagL ρ T
def firstC : Prog (Bytes ⊕ PZ ρ T) (CV ρ T) ((Key × Mat) × Both ρ T) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (startOf T real guard).serve (below new) []
def hostL : (x : Call ρ T) → Whole × State ρ T →
    Prog (PCall ρ T ⊕ Bytes) (Two (PReply ρ T) fun _ => Out) (x.Reply × Whole × State ρ T) := (toPlant T O real guard w).host
def hostC (x : Call ρ T) (s : Both ρ T) : Prog (Bytes ⊕ PZ ρ T) (CV ρ T) (x.Reply × Both ρ T) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (hostL O real guard w x s.1).serve (below new) s.2
def lastC (a : Dig × Bytes) (s : Both ρ T) : Prog (Bytes ⊕ PZ ρ T) (CV ρ T) Bool :=
  ((close (plantSrc O s.1.1) w a s.1.2).via pVia).serve (below new) s.2 >>= fun r => pure (r.1 && @decide True (Classical.propDecidable True))
theorem chance_eq (B : Caller ρ T) :
    (Plant.game (Prod.fst : Pt ρ → Dig) Out (Tag ρ T) (Fin ρ.K) new (ρ.K / 2 ^ 535)).chance ((toPlant T O real guard w).run B) =
      (lazy law (play (firstC new real guard) (hostC O new real guard w) (lastC O new w) B) (fun _ => none) true).toReal := by
  rw [game_eq]
  refine (comp_on (toPlant T O real guard w) _ _ _ _ B).trans ?_
  rw [chance_on]
  refine congrArg₂ (fun (ν : (c : Bytes ⊕ PZ ρ T) → PMF (CV ρ T c)) (p : Prog (Bytes ⊕ PZ ρ T) (CV ρ T) Bool) =>
    (lazy ν p (fun _ => none) true).toReal) ?_ ?_
  · funext c; rcases c with y | c | c <;> rfl
  · have a {f f' : Prog (Bytes ⊕ PZ ρ T) (CV ρ T) ((Key × Mat) × Both ρ T)} {h h'} {l l' : Dig × Bytes → Both ρ T → _}
        (e : f = f') (e' : h = h') (e'' : l = l') : play f h l B = (play f' h' l' B : Prog _ _ Bool) := by rw [e, e', e'']
    exact a rfl rfl rfl
def Rel (ω : Whole) (st : Both ρ T) (s : State ρ T) : Prop := st.1 = (ω, s) ∧ Opened ω s.slots st.2
theorem fixed_hostC (G : Given) (hT : T ≤ 2 ^ 72) (ω : Whole) (x : Call ρ T) (st : Both ρ T) (s : State ρ T) (h : Rel ω st s) :
    ∃ e : x.Reply × State ρ T → Both ρ T, fixed (pull g) (hostC O new real guard w x st) =
      (step O (tabsP O g ω new) x s).map (fun r => (r.1, e r)) ∧ ∀ r ∈ (step O (tabsP O g ω new) x s).support, Rel ω (e r) r.2 := by
  obtain ⟨_, l⟩ := st
  obtain ⟨rfl, ho⟩ := h
  have other (x : Call ρ T) (hx : ∀ tk a, x ≠ .plant tk a) (e : hostL O real guard w x (ω, s) =
      (fun r => (r.1, (ω, r.2))) <$> (engine O (plantSrc O ω) x s).via pVia) :
      ∃ e : x.Reply × State ρ T → Both ρ T, fixed (pull g) (hostC O new real guard w x ((ω, s), l)) =
        (step O (tabsP O g ω new) x s).map (fun r => (r.1, e r)) ∧
        ∀ r ∈ (step O (tabsP O g ω new) x s).support, Rel ω (e r) r.2 := by
    refine ⟨fun r => ((ω, r.2), l), ?_, fun r hr => ⟨rfl, (step_slots O _ x hx s r hr).symm ▸ ho⟩⟩
    rw [hostC, fixed_map, e, serve_map, fixed_map, fixed_served, fixed_engine O (gives O new g hT ho), PMF.map_comp, PMF.map_comp]; rfl
  cases x with
  | plant tk a =>
    have shut (hp : s.plant O tk a = (false, s)) : ∃ e : Bool × State ρ T → Both ρ T,
        fixed (pull g) (hostC O new real guard w (.plant tk a) ((ω, s), l)) =
          (PMF.pure (s.plant O tk a)).map (fun r => (r.1, e r)) ∧ ∀ r ∈ (PMF.pure (s.plant O tk a)).support, Rel ω (e r) r.2 := by
      have e : hostL O real guard w (.plant tk a) (ω, s) = pure (false, (ω, s)) := by
        dsimp only [hostL, toPlant]; rw [hp]; cases s.dealt <;> rfl
      refine ⟨fun r => ((ω, r.2), l), ?_, fun r hr => ?_⟩
      · rw [hostC, fixed_map, e, hp, PMF.pure_map]; exact PMF.pure_map _ _
      · rw [hp, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨rfl, ho⟩
    cases hd : s.dealt with
    | none => exact shut (by rw [State.plant, hd])
    | some t =>
      by_cases c : s.slots tk = none ∧ (a.fits → a.lead ∈ a.H ∧ #a.H ≤ ρ.t ∧ ∀ k, O.serves (a.d k))
      swap; · exact shut (by rw [State.plant, hd]; exact if_neg c)
      let d : Data ρ := ⟨s.A, t.1, a⟩
      let s' : State ρ T := { s with dealt := some t, slots := update s.slots tk (some d) }
      have hp : s.plant O tk a = (true, s') := by rw [State.plant, hd]; exact if_pos c
      have e : hostL O real guard w (.plant tk a) (ω, s) = (fun _ => (true, (ω, s'))) <$>
          call (Sum.inl (Plant.Call.open (ω, tk, d) (claimOf ω tk d)) : PCall ρ T ⊕ Bytes) := by
        dsimp only [hostL, toPlant]; rw [hp, hd]
      have fresh : (ω, tk, d) ∉ l.map (·.1) := fun m => by
        obtain ⟨r, hr, k⟩ := List.mem_map.1 m
        obtain ⟨tk', d', hs, rfl⟩ := (ho r).1 hr
        obtain rfl : tk' = tk := congrArg (·.2.1) k
        rw [c.1] at hs; cases hs
      refine ⟨fun r => ((ω, r.2), ((ω, tk, d), claimOf ω tk d) :: l), ?_, fun r hr => ?_⟩
      · rw [hostC, fixed_map, e, serve_map, fixed_map, serve_call]
        refine (congrArg (fun p => (PMF.map _ p).map _) ((fixed_second (pull g) _).trans
          (fixed_open _ _ _ new fresh (fair_claimOf G ω tk d)))).trans ?_
        show _ = (PMF.pure (s.plant O tk a)).map _
        rw [hp]; simp only [PMF.pure_map]
      · have hr' : r ∈ (PMF.pure (s.plant O tk a)).support := hr
        rw [hp, PMF.mem_support_pure_iff] at hr'; subst hr'
        refine ⟨rfl, fun r => ?_⟩
        rw [List.mem_cons, ho r]
        refine ⟨fun m => m.elim (fun k => ⟨tk, d, update_self .., k⟩) fun ⟨tk', d', hs, k⟩ => ⟨tk', d', ?_, k⟩,
          fun ⟨tk', d', hs, k⟩ => ?_⟩
        · exact (update_of_ne (fun u => by rw [u, c.1] at hs; cases hs) ..).trans hs
        · by_cases u : tk' = tk
          · subst u
            obtain rfl : d = d' := Option.some.inj ((update_self tk' (some d) s.slots).symm.trans hs)
            exact .inl k
          · exact .inr ⟨tk', d', (update_of_ne u ..).symm.trans hs, k⟩
  | _ => exact other _ nofun rfl
theorem fixed_lastC (hT : T ≤ 2 ^ 72) (ω : Whole) (a : Dig × Bytes) (st : Both ρ T) (s : State ρ T) (h : Rel ω st s) :
    fixed (pull g) (lastC O new w a st) true = win (tabsP O g ω new) w a s := by
  obtain ⟨_, l⟩ := st
  obtain ⟨rfl, ho⟩ := h
  rw [lastC, fixed_bind, fixed_served, fixed_close (gives O new g hT ho), PMF.pure_map, PMF.pure_bind, ← win_pure]
  simp only [decide_true, Bool.and_true]; rfl
theorem fixed_firstC (G : (c : Bytes ⊕ PZ ρ T) → CV ρ T c) : fixed G (firstC new real guard) =
    (unif Whole).bind fun ω => (startLaw (ρ := ρ) real guard).map fun y => (y.1, (ω, y.2), []) := by
  have e : (startOf T real guard).serve (below (ρ := ρ) (T := T) new) [] = (·, []) <$> startOf (ρ := ρ) T real guard := rfl
  rw [firstC, e, fixed_map, fixed_map, fixed_startOf, PMF.map_comp, PMF.map_bind]
  exact congrArg (PMF.bind (unif Whole)) (funext fun ω => PMF.map_comp ..)
end One
theorem plant_value (G : Given) (hT : T ≤ 2 ^ 72) (new real guard : Bool) (w : Win) (B : Caller ρ T) :
    ∃ Q : Y ρ T Cn Bool, (Plant.game (Prod.fst : Pt ρ → Dig) Out (Tag ρ T) (Fin ρ.K) new (ρ.K / 2 ^ 535)).chance
      ((toPlant T O real guard w).run B) = (lazy (Deep.law O) Q (fun _ => none) true).toReal ∧
      ∀ g, fixed g Q true = avg (unif Whole) fun ω => avg (startLaw real guard) fun y =>
        Hop.val (step O (tabsP O g ω new)) (win (tabsP O g ω new) w) (B y.1) y.2 := by
  refine ⟨(play (One.firstC new real guard) (One.hostC O new real guard w) (One.lastC O new w) B).via One.route,
    by rw [One.chance_eq, One.lazy_routed], fun g => ?_⟩
  rw [fixed_via _ (One.fixed_route g), play, fixed_bind, One.fixed_firstC, bind_true, avg_bind]
  refine congrArg (avg (unif Whole)) (funext fun ω => ?_)
  rw [avg_map]
  have key : ∀ y ∈ (startLaw (ρ := ρ) (T := T) real guard).support, fixed (One.pull g) ((B y.1).serve
      (One.hostC O new real guard w) ((ω, y.2), []) >>= fun r => One.lastC O new w r.1 r.2) true =
      Hop.val (step O (tabsP O g ω new)) (win (tabsP O g ω new) w) (B y.1) y.2 := fun y hy => by
    obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hi
    refine (fixed_run (One.pull g) (One.hostC O new real guard w) (One.lastC O new w) _ _).trans ?_
    exact One.val_eq_rel (One.Rel ω) (One.fixed_lastC O g new w hT ω) (One.fixed_hostC O g new real guard w G hT ω) _ _ _
      ⟨rfl, fun r => ⟨nofun, fun ⟨_, _, k, _⟩ => nomatch k⟩⟩
  exact le_antisymm (avg_le_avg fun y hy => (key y hy).le) (avg_le_avg fun y hy => (key y hy).ge)
end Rime.Mldsa87.Ideal

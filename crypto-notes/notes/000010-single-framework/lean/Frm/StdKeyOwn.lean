import Frm.StdKeyAt
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In K K' Out Out' HX HY α : Type}

/-- One call, answered with the key k' of the simulator. The oracle's algorithm is never called. -/
def ownStep (F' : Alg K' Pb In Out' HX HY) (k' : K') : FA Pt In HX → FP Pt Pb In Out HX HY (FC Pt Pb In Out' HY)
  | .hash x => (liftH (call x)).map .y
  | .appr => .ask .appr fun a => match a with | .appr l => .ret (.appr l) | _ => Prog.fail
  | .pub => getPub fun p => .ret (.pub p)
  | .give i => .ask (.give i) fun _ => .ret .unit
  | .eval m => (liftH (F'.eval k' m)).map .out
/-- The simulator that draws a key of its own from D p, for the public key p, and evaluates F' with it. -/
def own (F' : Alg K' Pb In Out' HX HY) (D : Pb → Dist K') :
    Simu (FA Pt In HX) (FC Pt Pb In Out' HY) (FA Pt In HX) (FC Pt Pb In Out HY) where
  τ := Option K'
  t0 := none
  step t q := match t with
    | some k' => (ownStep F' k' q).map (·, some k')
    | none => getPub fun p => .coin (D p) fun k' => (ownStep F' k' q).map (·, some k')
/-- D draws a key of F' with the public key of F, and the two steps together draw as the key generation of F' does. -/
structure Resamples (F : Alg K Pb In Out HX HY) (F' : Alg K' Pb In Out' HX HY) (D : Pb → Dist K') : Prop where
  pub : ∀ k k', F.gen.Supp k → (D (F.pub k)).Supp k' → F'.pub k' = F.pub k
  law : ∀ G, F'.gen.E G = F.gen.E fun k => (D (F.pub k)).E G

variable (F : Alg K Pb In Out HX HY) (F' : Alg K' Pb In Out' HX HY) (D : Pb → Dist K') (P : Pol Pt) (once : Bool) (uY : List HY)
abbrev Rest (Pt In HX HY : Type) := Table HX HY × List (Appr Pt In) × List Pt
noncomputable def oStep : Step (Option K' × K × Rest Pt In HX HY) (Ev.TQ Pt In HX) (Ev.TA Pt Pb In Out' HY) :=
  ((own F' D).on (F.res P once uY)).sys.step
theorem o_hon (t s q f) : (oStep F F' D P once uY (t, s) (.inl q)).E f = ((F.res P once uY).hon s q).E fun r => f (.inl r.1, (t, r.2)) :=
  sim_hon (own F' D) (F.res P once uY) t s q f
theorem o_some (k' s q f) : (oStep F F' D P once uY (some k', s) (.inr q)).E f =
    ((ownStep F' k' q).run (fAdv F P once uY) s).E fun r => f (.inr r.1, (some k', r.2)) :=
  (sim_adv (own F' D) (F.res P once uY) (some k') s q f).trans (E_run_map _ _ _ _ _)
theorem o_none (k τ l g q f) : (oStep F F' D P once uY (none, (k, τ, l, g)) (.inr q)).E f =
    (D (F.pub k)).E fun k' => (oStep F F' D P once uY (some k', (k, τ, l, g)) (.inr q)).E f :=
  (sim_adv (own F' D) (F.res P once uY) none (k, τ, l, g) q f).trans ((E_getPub F P once uY k τ l g _ _).trans
    ((E_coin _ _ _ _ _).trans (E_congr _ fun k' => (E_run_map _ _ _ _ _).trans (o_some F F' D P once uY k' _ q f).symm)))
theorem f_hon (r : Rest Pt In HX HY) (q) (p : Pb) : ∃ d : Dist (SB Pb HY × Rest Pt In HX HY),
    ∀ {K₂ Out₂ : Type} (F₂ : Alg K₂ Pb In Out₂ HX HY) k₂, F₂.pub k₂ = p → ∀ f,
      ((F₂.res P once uY).hon (k₂, r) q).E f = d.E fun z => f (z.1, (k₂, z.2)) := by
  cases q with
  | hash x => exact ⟨(lazy uY r.1 x).map fun y => (.y y.1, (y.2, r.2)), fun F₂ k₂ _ f => by
      simp [Alg.res]; exact E_map _ _ _⟩
  | approve a => exact ⟨.pure (.unit, (r.1, a :: r.2.1, r.2.2)), fun F₂ k₂ _ f => by simp [Alg.res]; exact E_pure _ _⟩
  | key i => exact ⟨.pure (.key (if i ∈ r.2.2 then some p else none), r), fun F₂ k₂ h f => by
      simp [Alg.res, h]; exact E_pure _ _⟩

theorem after_own (k : K) (k' : K') (e : F'.pub k' = F.pub k) (T : Prog (Ev.TQ Pt In HX) (Ev.TA Pt Pb In Out' HY) α) (r)
    (g : α → Rat) (hg : ∀ x, 0 ≤ g x) : (T.run (Ev.sS F' P once uY) (k', r)).E (fun z => g z.1) ≤
      (T.run (oStep F F' D P once uY) (some k', (k, r))).E fun z => g z.1 := by
  refine run_sim (fun s s' => s.1 = k' ∧ s' = (some k', (k, s.2))) (fun ⟨_, τ, l, gv⟩ _ q ⟨h1, h2⟩ f f' hf h0 => ?_) T _ _
    ⟨rfl, rfl⟩ _ _ (fun _ _ _ _ => Rat.le_refl) fun z => hg _
  dsimp only at h1 h2; subst h1 h2
  rcases q with q | (x | _ | _ | i | m)
  · obtain ⟨d, hd⟩ := f_hon P once uY (τ, l, gv) q (F.pub k)
    rw [o_hon, hd F k rfl]
    refine Rat.le_trans (le_of_eq' ((sys_inl (F'.res P once uY) _ q f).trans (hd F' _ e _))) (E_mono _ fun z => hf _ _ _ ⟨rfl, rfl⟩)
  · rw [o_some, Ev.s_hashR, ownStep, E_run_map, E_liftH, E_call]; exact E_mono _ fun z => hf _ _ _ ⟨rfl, rfl⟩
  · rw [o_some, Ev.s_appr, ownStep, E_appr, E_ret]; exact hf _ _ _ ⟨rfl, rfl⟩
  · rw [o_some, Ev.s_pub, ownStep, E_getPub, E_ret, e]; exact hf _ _ _ ⟨rfl, rfl⟩
  · rw [o_some, Ev.s_give, ownStep, E_give, E_ret]; exact hf _ _ _ ⟨rfl, rfl⟩
  · rw [o_some, Ev.s_eval, ownStep, E_run_map, E_liftH]
    split
    · exact E_mono _ fun z => hf _ _ _ ⟨rfl, rfl⟩
    · exact E_nonneg _ fun _ => h0 _
theorem before_own (k : K) (T : Prog (Ev.TQ Pt In HX) (Ev.TA Pt Pb In Out' HY) α) (r) (g : α → Rat) (hg : ∀ x, 0 ≤ g x) :
    (D (F.pub k)).E (fun k' => (T.run (oStep F F' D P once uY) (some k', (k, r))).E fun z => g z.1) ≤
      (T.run (oStep F F' D P once uY) (none, (k, r))).E fun z => g z.1 := by
  induction T generalizing r with
  | ret x => simp only [Prog.run, E_pure]; exact E_le_const _ (hg x) fun _ _ => Rat.le_refl
  | coin d c ih => simp only [E_coin]; rw [E_comm]; exact E_mono _ fun b => ih b r
  | ask q c ih =>
    simp only [E_ask]
    cases q with
    | inl q =>
      obtain ⟨d, hd⟩ := f_hon P once uY r q (F.pub k)
      simp only [o_hon, hd F k rfl]; rw [E_comm]; exact E_mono _ fun z => ih _ z.2
    | inr q => exact le_of_eq' (o_none F F' D P once uY k r.1 r.2.1 r.2.2 q _).symm

/-- **The oracle for a random key fixes only the public key.** Each scheme F' whose keys can be drawn from the public key of F
realizes the oracle of F with error 0, by a simulator that never calls the algorithm of F. -/
theorem own_realizes (h : Resamples F F' D) : Realizes 0 (F'.res P once uY) (own F' D) (F.res P once uY) := fun α T g hg => by
  rw [Comp.E_out, Comp.E_out, Rat.add_zero]
  refine Rat.le_trans (le_of_eq' ((E_map (fun k => ((k, [], [], []) : K' × Rest Pt In HX HY)) F'.gen _).trans (h.law _)))
    (Rat.le_trans (E_mono_supp fun k hs => ?_)
    (le_of_eq' ((E_map (fun s => ((none : Option K'), s)) (F.res P once uY).init _).trans
      (E_map (fun k => ((k, [], [], []) : K × Rest Pt In HX HY)) F.gen _)).symm))
  exact Rat.le_trans (E_mono_supp fun k' hk => after_own F F' D P once uY k k' (h.pub k k' hs hk) T _ g fun x => (hg x).1)
    (before_own F F' D P once uY k T _ g fun x => (hg x).1)

/-- With a constant public key, the simulator runs key generation. -/
theorem resamples_const {p : Pb} (h : ∀ k, F.pub k = p) (h' : ∀ k', F'.pub k' = p) (hm : F.gen.mass = 1) :
    Resamples F F' fun _ => F'.gen :=
  ⟨fun k k' _ _ => (h' k').trans (h k).symm, fun G => by rw [E_const, hm, Rat.one_mul]⟩

end Frm.Std

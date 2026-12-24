import Frm.StdKeyBad
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb Pp Pp' In X X' O Out Out' HX HY α : Type}

abbrev Own (Pp X : Type) := X × (Nat → Option (Pp × X))
/-- One call, answered with the key and the presignatures of the simulator. -/
noncomputable def ownStep (F' : Two X' Pb Pp' In Out' HX HY) (t : Own Pp' X') :
    QA Pt In HX → FP Pt Pb Pp In Out HX HY (QC Pt Pb Pp' In Out' HY × Option (Own Pp' X'))
  | .hash x => (liftH (call x)).map fun y => (.y y, some t)
  | .appr => getAppr fun l => .ret (.appr l, some t)
  | .pub => getPub fun p => .ret (.pub p, some t)
  | .give i => .ask (.give i) fun _ => .ret (.unit, some t)
  | .pre j => .coin (F'.pre (F'.leaf j t.1)) fun z => .ret (.part z.1, some (t.1, put t.2 j (some z)))
  | .fin j m => match t.2 j with
    | some z => (liftH (F'.fin t.1 z.1 z.2 m)).map fun o => (.out o, some t)
    | none => Prog.fail
/-- The simulator that draws a key of its own from D p, for the public key p, and runs F' with it. -/
noncomputable def own (F' : Two X' Pb Pp' In Out' HX HY) (D : Pb → Dist X') :
    Simu (QA Pt In HX) (QC Pt Pb Pp' In Out' HY) (QA Pt In HX) (QC Pt Pb Pp In Out HY) where
  τ := Option (Own Pp' X')
  t0 := none
  step t q := match t with
    | some t => ownStep F' t q
    | none => getPub fun p => .coin (D p) fun k' => ownStep F' (k', fun _ => none) q

variable (F : Two X Pb Pp In Out HX HY) (F' : Two X' Pb Pp' In Out' HX HY) (D : Pb → Dist X') (P : Pol Pt) (uY : List HY)
noncomputable def oStep : Step (Option (Own Pp' X') × GSt Pt Pp In X HX HY) (TQ Pt In HX) (TA Pt Pb Pp' In Out' HY) :=
  ((own F' D).on (preRes F P uY)).sys.step
theorem o_hon (t u q f) : (oStep F F' D P uY (t, u) (.inl q)).E f = ((preRes F P uY).hon u q).E fun r => f (.inl r.1, (t, r.2)) :=
  sim_hon (own F' D) (preRes F P uY) t u q f
theorem o_hash (t u x f) : (oStep F F' D P uY (t, u) (.inl (.hash x))).E f =
    (lazy uY u.τ x).E fun r => f (.inl (.y r.1), (t, { u with τ := r.2 })) := (o_hon F F' D P uY t u _ f).trans
  (E_map (fun r : HY × Table HX HY => ((.y r.1 : SB Pb HY), ({ u with τ := r.2 } : GSt Pt Pp In X HX HY))) (lazy uY u.τ x) _)
theorem o_approve (t u a f) : (oStep F F' D P uY (t, u) (.inl (.approve a))).E f =
    f (.inl .unit, (t, { u with appr := a :: u.appr })) := (o_hon F F' D P uY t u _ f).trans (E_pure _ _)
theorem o_key (t u i f) : (oStep F F' D P uY (t, u) (.inl (.key i))).E f =
    f (.inl (.key (if i ∈ u.given then some (F.pub u.k) else none)), (t, u)) := (o_hon F F' D P uY t u _ f).trans (E_pure _ _)
theorem o_some (t u q f) : (oStep F F' D P uY (some t, u) (.inr q)).E f =
    ((ownStep F' t q).run (ga F P uY) u).E fun r => f (.inr r.1.1, (r.1.2, r.2)) :=
  sim_adv (own F' D) (preRes F P uY) (some t) u q f
theorem o_give (t u i f) : (oStep F F' D P uY (some t, u) (.inr (.give i))).E f =
    f (.inr .unit, (some t, { u with given := i :: u.given })) := by
  rw [o_some, ownStep, E_ask]
  exact (E_pure ((.unit : QC Pt Pb Pp In Out HY), ({ u with given := i :: u.given } : GSt Pt Pp In X HX HY)) _).trans (E_ret _ _ _ _)
theorem o_none (u q f) : (oStep F F' D P uY (none, u) (.inr q)).E f =
    (D (F.pub u.k)).E fun k' => (oStep F F' D P uY (some (k', fun _ => none), u) (.inr q)).E f :=
  (sim_adv (own F' D) (preRes F P uY) none u q f).trans ((E_getPub _ _ _).trans
    ((E_coin _ _ _ _ _).trans (E_congr _ fun k' => (o_some F F' D P uY _ _ q f).symm)))

theorem after_own (k : X) (k' : X') (e : F'.pub k' = F.pub k) (T : Prog (TQ Pt In HX) (TA Pt Pb Pp' In Out' HY) α)
    (g : α → Rat) (hg : ∀ x, 0 ≤ g x) : (T.run (sS F' P uY) { k := k' }).E (fun z => g z.1) ≤
      (T.run (oStep F F' D P uY) (some (k', fun _ => none), { k := k })).E fun z => g z.1 := by
  refine run_sim (fun s s' => s.k = k' ∧ s' = (some (k', s.slot), { k := k, τ := s.τ, appr := s.appr, given := s.given }))
    (fun s _ q ⟨h1, h2⟩ f f' hf h0 => ?_) T _ _ ⟨rfl, rfl⟩ _ _ (fun _ _ _ _ => Rat.le_refl) fun z => hg _
  subst h1 h2
  rcases q with (x | a | i) | (x | _ | _ | i | j | ⟨j, m⟩)
  · rw [o_hash, s_hashL]; exact E_mono _ fun z => hf _ _ _ ⟨rfl, rfl⟩
  · rw [o_approve, s_approve]; exact hf _ _ _ ⟨rfl, rfl⟩
  · rw [o_key, s_key, e]; exact hf _ _ _ ⟨rfl, rfl⟩
  · rw [o_some, s_hashR, ownStep, E_run_map, E_liftH, E_call]; exact E_mono _ fun z => hf _ _ _ ⟨rfl, rfl⟩
  · rw [o_some, s_appr, ownStep, E_getAppr, E_ret]; exact hf _ _ _ ⟨rfl, rfl⟩
  · rw [o_some, s_pub, ownStep, E_getPub, E_ret, e]; exact hf _ _ _ ⟨rfl, rfl⟩
  · rw [o_give, s_give]; exact hf _ _ _ ⟨rfl, rfl⟩
  · rw [o_some, s_pre, ownStep, E_coin]
    split
    · exact E_mono _ fun z => by rw [E_ret]; exact hf _ _ _ ⟨rfl, rfl⟩
    · exact E_nonneg _ fun _ => E_nonneg _ fun _ => h0 _
  · cases z : s.slot j with
    | none => rw [s_fin0 _ _ _ _ _ _ _ z]; exact E_nonneg _ h0
    | some z' =>
      rw [o_some, s_fin _ _ _ _ _ _ _ z]; simp only [ownStep, z]; rw [E_run_map, E_liftH]
      split
      · exact E_mono _ fun _ => hf _ _ _ ⟨rfl, rfl⟩
      · exact E_nonneg _ fun _ => h0 _
theorem before_own (T : Prog (TQ Pt In HX) (TA Pt Pb Pp' In Out' HY) α) (u) (g : α → Rat) (hg : ∀ x, 0 ≤ g x) :
    (D (F.pub u.k)).E (fun k' => (T.run (oStep F F' D P uY) (some (k', fun _ => none), u)).E fun z => g z.1) ≤
      (T.run (oStep F F' D P uY) (none, u)).E fun z => g z.1 := by
  induction T generalizing u with
  | ret x => simp only [Prog.run, E_pure]; exact E_le_const _ (hg x) fun _ _ => Rat.le_refl
  | coin d c ih => simp only [E_coin]; rw [E_comm]; exact E_mono _ fun b => ih b u
  | ask q c ih =>
    simp only [E_ask]
    rcases q with (x | a | i) | q
    · simp only [o_hash]; rw [E_comm]; exact E_mono _ fun z => ih _ { u with τ := z.2 }
    · simp only [o_approve]; exact ih _ { u with appr := a :: u.appr }
    · simp only [o_key]; exact ih _ u
    · exact le_of_eq' (o_none F F' D P uY u q _).symm

/-- **The scheme with presignatures for a random key fixes only the public key.** -/
theorem own_realizes (hp : ∀ k k', F.gen.Supp k → (D (F.pub k)).Supp k' → F'.pub k' = F.pub k)
    (hl : ∀ G, F'.gen.E G = F.gen.E fun k => (D (F.pub k)).E G) : Realizes 0 (preRes F' P uY) (own F' D) (preRes F P uY) :=
  fun α T g hg => by
  rw [Comp.E_out, Comp.E_out, Rat.add_zero]
  refine Rat.le_trans (le_of_eq' ((E_map (fun k => ({ k := k } : GSt Pt Pp' In X' HX HY)) F'.gen _).trans (hl _)))
    (Rat.le_trans (E_mono_supp fun k hs => ?_) (le_of_eq' ((E_map (fun s => ((none : Option (Own Pp' X')), s)) (preRes F P uY).init _).trans
      (E_map (fun k => ({ k := k } : GSt Pt Pp In X HX HY)) F.gen _)).symm))
  exact Rat.le_trans (E_mono_supp fun k' hk => after_own F F' D P uY k k' (hp k k' hs hk) T g fun x => (hg x).1)
    (before_own F F' D P uY T { k := k } g fun x => (hg x).1)

/-- The scheme with the keys and presignatures of F whose output is the key and the state. -/
def keyTwo (F : Two X Pb Pp In Out HX HY) : Two X Pb Pp In (X × X) HX HY := { F with fin := fun k _ x _ => .ret (k, x) }
/-- **For a random key, every standard program realizes the scheme with presignatures**, by the unbounded simulator that draws a key
given the public key. -/
theorem any_realizes {Γ : Prg Pt Pb In Nat X O HX HY} {d : Nat} (mk : List Pt → Pp → Pb) (x0 : X) (n : Nat) (hY : uY ≠ [])
    (hs : Shape Γ d) : Realizes 0 (ideal Γ P x0 uY (preSrc F mk n))
      ((simPre Γ P mk n fun a p m z => (trace Γ a p m (two z.1 z.2) d []).prog).comp (own (keyTwo F) (given F.gen F.pub)))
      (preRes F P uY) := by
  have f : FinSim Γ (keyTwo F) mk d uY (fun a p m z => (trace Γ a p m (two z.1 z.2) d []).prog) 0 := fun _ _ _ _ _ _ _ _ => Close.refl _
  have a := pre_realizes P x0 n hY Rat.le_refl hs f
  have b := own_realizes F (keyTwo F) _ P uY (fun _ _ _ => given_supp) (given_law F.gen F.pub)
  have c := (a.trans b).mono (δ' := 0) (by simp)
  exact c

end Frm.Pre

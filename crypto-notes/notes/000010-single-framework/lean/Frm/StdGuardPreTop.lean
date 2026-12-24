import Frm.StdGuardPre
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb Pp In X O Out Sg HX HY A C α : Type} {uY : List HY}
  {Γ : Prg Pt Pb In Nat X O HX HY} {F : Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {d : Nat}
  {sim : Nat → List Pb → In → Out → Prog HX HY (List O)} {ε δ : Rat} {bad : X → In → Out → Prop} {V : X → In → Prop}

/-- The condition for presignatures on the inputs V k. -/
def FinSimOn (Γ : Prg Pt Pb In Nat X O HX HY) (F : Two X Pb Pp In Out HX HY) (V : X → In → Prop) (mk : List Pt → Pp → Pb) (d : Nat)
    (uY : List HY) (sim : Nat → List Pb → In → Out → Prog HX HY (List O)) (ε : Rat) : Prop :=
  ∀ k z g W m τ, F.gen.Supp k → (F.pre (F.leaf g k)).Supp z → V k m →
    Close ε ((trace Γ g [F.pub k, mk W z.1] m (two k z.2) d []).prog.run (lazy uY) τ)
      (((F.fin k z.1 z.2 m).bind (sim g [F.pub k, mk W z.1] m)).run (lazy uY) τ)
/-- Fin never fails on a key that key generation can give and a presignature that Pre can give for it. -/
def Total (F : Two X Pb Pp In Out HX HY) (uY : List HY) : Prop :=
  ∀ k g z, F.gen.Supp k → (F.pre (F.leaf g k)).Supp z → ∀ m τ, ((F.fin k z.1 z.2 m).run (lazy uY) τ).mass = 1
/-- The probability that an honest party approves an input outside V k. -/
noncomputable def offside (F : Two X Pb Pp In Out HX HY) (P : Pol Pt) (uY : List HY) (V : X → In → Prop)
    (T : Prog (TQ Pt In HX) (TA Pt Pb Pp In Out HY) α) : Rat :=
  hits (preRes F P uY).sys (fun s q _ => ∃ a, q = .inl (.approve a) ∧ P.cor a.1 = false ∧ ¬ V s.k a.2.1) T
/-- The scheme with the guard t in fin. -/
def guardTwo (t : Pb → In → HP HX HY Bool) (F : Two X Pb Pp In Out HX HY) : Two X Pb Pp In (Option Out) HX HY :=
  ⟨F.gen, F.pub, F.pre, fun k p x m => (t (F.pub k) m).prog.bind fun b => if b then (F.fin k p x m).map some else .ret none, F.leaf⟩
/-- T with the three simulators inside. -/
noncomputable def inside (Γ : Prg Pt Pb In Nat X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (mk : List Pt → Pp → Pb) (n : Nat)
    (sim : Nat → List Pb → In → Out → Prog HX HY (List O))
    (σ : Simu A C (BN Pt (Lab Nat In) X O ⊕ SA Pt) (BD Pt (Lab Nat In) X O ⊕ SC Pb Pp))
    (T : Prog (SH Pt In HX ⊕ ((Pt × Act Nat In) ⊕ (A ⊕ HX))) (SB Pb HY ⊕ (Unit ⊕ (C ⊕ HY))) α) :
    Prog (TQ Pt In HX) (TA Pt Pb Pp In Out HY) α :=
  (simPre Γ P mk n sim).absorb ((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).absorb T)

theorem FinSimOn.but (hF : Total F uY) (hε : 0 ≤ ε) (h : FinSimOn Γ F V mk d uY sim ε) :
    FinSimBut Γ F (fun k m _ => ¬ V k m) mk d uY sim ε := fun k z g W m τ s s' =>
  (em (V k m)).elim (fun v => except_in (fun _ z => z v) (h k z g W m τ s s' v)) fun v => except_out (hF k g z s s' m τ) hε fun _ => v
theorem FinSimOn.guard (t : Pb → In → HP HX HY Bool) (hF : Total F uY) (hε : 0 ≤ ε) (h : FinSimOn Γ F V mk (d + 1) uY sim ε) :
    FinSimBut (guardPrg t Γ) (guardTwo t F) (Passes V) mk (d + 1) uY (guardSim sim) ε := fun k z g W m τ s s' =>
  guard_except t (hF k g z s s' m) hε (fun _ => rfl) rfl (fun v τ => h k z g W m τ s s' v)
    fun G _ => le_of_eq' (guard_trace t g _ _ m _ τ G)
theorem guard_shape (t : Pb → In → HP HX HY Bool) (h : Shape Γ (d + 1)) : Shape (guardPrg t Γ) (d + 1) where
  once := h.once
  groups := h.groups
  depth a p m vs l := by
    cases vs with
    | nil => cases l
    | cons v vs => exact h.depth a p m _ l
  reads a p m vs := by
    rcases vs with _ | ⟨v, vs⟩
    · rcases p with _ | ⟨q, p⟩
      · exact h.reads a [] m []
      · refine Ev.all_bind (Ev.all_true _) fun b _ => ?_
        cases b
        · exact fun _ e => nomatch e
        · exact h.reads a _ m []
    · exact h.reads a p m _

def badA (P : Pol Pt) (V : X → In → Prop) (s : GSt Pt Pp In X HX HY) (q : TQ Pt In HX) (_ : TA Pt Pb Pp In Out HY) : Prop :=
  ∃ a, q = .inl (.approve a) ∧ P.cor a.1 = false ∧ ¬ V s.k a.2.1
theorem appr_le {P : Pol Pt} (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (T : Prog (TQ Pt In HX) (TA Pt Pb Pp In Out HY) α)
    (s : GSt Pt Pp In X HX HY) (h : ∀ a ∈ s.appr, P.cor a.1 = false → V s.k a.2.1) :
    hit (sS F P uY) (badF fun k m _ => ¬ V k m) T s ≤ hit (sS F P uY) (badA P V) T s := by
  induction T generalizing s with
  | ret x => exact Rat.le_refl
  | coin d c ih => exact E_mono _ fun b => ih b s h
  | ask q c ih =>
    simp only [hit]
    rcases q with (x | a | i) | (x | _ | _ | i | j | ⟨j, m⟩)
    · rw [s_hashL, s_hashL]
      exact E_mono _ fun r => by rw [if_neg (by simp [badF]), if_neg (by simp [badA])]; exact ih _ _ h
    · rw [s_approve, s_approve, if_neg (by simp [badF])]
      split
      · exact hit_eq (st := sS F P uY) _ _ ▸ (till_test test_zero _ _).2
      · next c =>
        exact ih _ _ fun b hb e => (List.mem_cons.1 hb).elim
          (fun q => byContradiction fun z => c ⟨b, q ▸ rfl, e, z⟩) fun q => h b q e
    · rw [s_key, s_key, if_neg (c := badF _ _ _ _) (by simp [badF]), if_neg (c := badA _ _ _ _ _) (by simp [badA])]; exact ih _ _ h
    · rw [s_hashR, s_hashR]
      exact E_mono _ fun r => by rw [if_neg (by simp [badF]), if_neg (by simp [badA])]; exact ih _ _ h
    · rw [s_appr, s_appr, if_neg (by simp [badF]), if_neg (by simp [badA])]; exact ih _ _ h
    · rw [s_pub, s_pub, if_neg (by simp [badF]), if_neg (by simp [badA])]; exact ih _ _ h
    · rw [s_give, s_give, if_neg (by simp [badF]), if_neg (by simp [badA])]; exact ih _ _ h
    · rw [s_pre, s_pre]
      split
      · exact E_mono _ fun r => by rw [if_neg (by simp [badF]), if_neg (by simp [badA])]; exact ih _ _ h
      · exact Rat.le_refl
    · cases e : s.slot j with
      | none => rw [s_fin0 F P uY s _ j m e, s_fin0 F P uY s _ j m e]; exact Rat.le_refl
      | some z =>
        rw [s_fin F P uY s _ j m e, s_fin F P uY s _ j m e]
        split
        · next c =>
          obtain ⟨a, x, y, z⟩ := signed_honest P true hP c.2
          have v : V s.k m := z ▸ h a x y
          exact E_mono _ fun r => by rw [if_neg (by simpa [badF] using v), if_neg (by simp [badA])]; exact ih _ _ h
        · exact Rat.le_refl
theorem strays_le_offside {P : Pol Pt} (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false)
    (T : Prog (TQ Pt In HX) (TA Pt Pb Pp In Out HY) α) : strays F P uY (fun k m _ => ¬ V k m) T ≤ offside F P uY V T :=
  E_mono_supp fun s hs => by obtain ⟨k, _, rfl⟩ := supp_map hs; exact appr_le hP T _ fun _ h => nomatch h

variable (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Res (BH Pt (Lab Nat In) X O) (BB Pb O) A C} {σ : Simu A C (BN Pt (Lab Nat In) X O ⊕ SA Pt) (BD Pt (Lab Nat In) X O ⊕ SC Pb Pp)}
  (hR : Realizes δ R σ ((box B).on (preSrc F mk n)))
include hc hB hY hε hR
theorem forge_but (hs : Shape Γ d) (h : FinSimBut Γ F bad mk d uY sim ε) (vf : Pb → In → Sg → Prog HX HY Bool) (T) :
    forge P true vf (scheme Γ P uY R) T ≤ preEuf F vf uY (toPre (inside Γ P B mk n sim σ T)) +
      (δ + n * ε + strays F P uY bad (inside Γ P B mk n sim σ T)) := by
  have a := Ev.forge_mono P true vf (engine_ideal Γ P B hc hB uY hR) T
  rw [forge_absorb] at a
  have b := pre_but P B.x0 n hY hε hs h (game P true vf ((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).absorb T)) _ (test_ind id)
  rw [← out_absorb] at b
  have c := forge_le_preEuf F P uY vf (inside Γ P B mk n sim σ T)
  unfold inside at c
  rw [← forge_absorb] at c
  refine ar_f a (Rat.le_trans b (Rat.add_le_add_right.2 c)) (hit_game P true _ (preRes F P uY) _ vf ?_ _)
  rintro _ _ _ ⟨_, _, _, rfl, _⟩; exact Nat.one_pos
/-- **Guards, with presignatures.** The extra term is the probability that an input outside V k passes the guard in fin. -/
theorem forge_guard (t : Pb → In → HP HX HY Bool) (hF : Total F uY) (hs : Shape Γ (d + 1)) (h : FinSimOn Γ F V mk (d + 1) uY sim ε)
    (vf : Pb → In → Sg → Prog HX HY Bool) (T) : let T' := inside (guardPrg t Γ) P B mk n (guardSim sim) σ T
    forge P true vf (scheme (guardPrg t Γ) P uY R) T ≤
      preEuf (guardTwo t F) vf uY (toPre T') + (δ + n * ε + strays (guardTwo t F) P uY (Passes V) T') :=
  forge_but (F := guardTwo t F) P B hc hB n hY hε hR (guard_shape t hs) (h.guard t hF hε) vf T
/-- **Restricted approvals, with presignatures.** -/
theorem forge_approved (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (hF : Total F uY) (hs : Shape Γ d)
    (h : FinSimOn Γ F V mk d uY sim ε) (vf : Pb → In → Sg → Prog HX HY Bool) (T) :
    forge P true vf (scheme Γ P uY R) T ≤ preEuf F vf uY (toPre (inside Γ P B mk n sim σ T)) +
      (δ + n * ε + offside F P uY V (inside Γ P B mk n sim σ T)) :=
  Rat.le_trans (forge_but P B hc hB n hY hε hR hs (h.but hF hε) vf T)
    (Rat.add_le_add_left.2 (Rat.add_le_add_left.2 (strays_le_offside hP _)))

end Frm.Pre

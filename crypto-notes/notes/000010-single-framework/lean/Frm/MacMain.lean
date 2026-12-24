import Frm.MacAcc
import Base.Coupling
namespace Frm.Mac
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K} {B : BoxPar Pt X O} {lam : Nat}

abbrev RS (Pt R K Pb L X O σ : Type) := (Nat × (Pt → St Pt R Pb L X O)) × (DS Pt R K Pb X σ × List (Pt × Msg Pt R L X O))
abbrev IS (Pt R K Pb L X O σ : Type) := (Nat × Fix Pt R K X) × (BSt Pt Pb L X O × σ)
def Rel {σ : Type} (S : Par Pt R K) (B : BoxPar Pt X O) (ω : Keys Pt K) (s : RS Pt R K Pb L X O σ) (s' : IS Pt R K Pb L X O σ) : Prop :=
  s.2.1.2 = s'.2.2 ∧ s.1.1 = s'.1.1 ∧ s.2.1.1.1 = ω ∧ Inv S B ω s.1.2 s.2.1.1.2.1 s.2.1.1.2.2 s.2.2 s'.1.2 s'.2.1
def bad {σ : Type} (S : Par Pt R K) (cor : Pt → Bool) (lam : Nat) (s : IS Pt R K Pb L X O σ) (q : EA Pt R L X O (DN Pt R K X ⊕ A))
    (ω : Keys Pt K) : Prop := match q with
  | .inl q => s.1.1 ≠ 0 ∧ Forged S cor lam s.1.2 q ω
  | _ => False
noncomputable def paH (S : Par Pt R K) (B : BoxPar Pt X O) (s : Nat × (Pt → St Pt R Pb L X O)) (q : BH Pt L X O) :
    Prog (MH Pt R L X O) (MB Pt R K Pb X) (BB Pb O × (Nat × (Pt → St Pt R Pb L X O))) :=
  (onCall S B (s.2 (who q)) q).map fun x => (x.1, (s.1, put s.2 (who q) x.2))
noncomputable def paN (S : Par Pt R K) (B : BoxPar Pt X O) (lam : Nat) (s : Nat × (Pt → St Pt R Pb L X O)) (q : Dlv Pt R L X O) :
    Prog (MH Pt R L X O) (MB Pt R K Pb X) (Bool × (Nat × (Pt → St Pt R Pb L X O))) :=
  if s.1 = 0 then Prog.fail else if B.cor q.1 then .ret (false, (s.1 - 1, s.2)) else
    (onList S lam (s.2 q.1) q).map fun x => (x.1, (s.1 - 1, put s.2 q.1 x.2))

variable {ω : Keys Pt K} (Ω : Dist (Keys Pt K)) (v0 : Fix Pt R K X) (Z : Src Pt Pb X A C)
noncomputable def dA (S : Par Pt R K) (cor : Pt → Bool) (x0 : X) (Ω : Dist (Keys Pt K)) (v0 : Fix Pt R K X) (Z : Src Pt Pb X A C) :
    Step (DS Pt R K Pb X Z.σ) (DN Pt R K X ⊕ A) (View Pt R K X ⊕ C) := (dealM S cor x0 Ω v0 Z).adv
theorem dA_set (cor x0) (c : Cache Pb X) (v : Fix Pt R K X) (z g k d) : dA S cor x0 Ω v0 Z ((ω, c, v), z) (.inl (.set g k d)) =
    if v.1 (g, k) = none then .pure (.inl none, ((ω, c, (put v.1 (g, k) (some d), v.2)), z)) else .zero := rfl
theorem dA_keys (cor x0) (c : Cache Pb X) (v : Fix Pt R K X) (z a) : dA S cor x0 Ω v0 Z ((ω, c, v), z) (.inl (.keys a)) =
    if v.2 = none then .pure (.inl none, ((ω, c, (v.1, some a)), z)) else .zero := rfl
theorem dA_look (cor x0) (c : Cache Pb X) (v : Fix Pt R K X) (z) : dA S cor x0 Ω v0 Z ((ω, c, v), z) (.inl .look) =
    .pure (.inl (some (v.at, v.keys)), ((ω, c, v), z)) := rfl
theorem dA_pass (cor x0) (s z a) : dA S cor x0 Ω v0 Z (s, z) (.inr a) = (Z.adv z a).map fun r => (.inr r.1, (s, r.2)) := rfl

theorem sim_hon (hL : Linear K B) (s : RS Pt R K Pb L X O Z.σ) (s' : IS Pt R K Pb L X O Z.σ) (q : BH Pt L X O) (h : Rel S B ω s s')
    (f : BB Pb O × RS Pt R K Pb L X O Z.σ → Rat) (f' : BB Pb O × IS Pt R K Pb L X O Z.σ → Rat)
    (hf : ∀ a t t', Rel S B ω t t' → f (a, t) ≤ f' (a, t')) :
    (wrap (paH S B) (both (dH S B.cor B.x0 Ω v0 Z) (tgH B.cor)) s q).E f ≤
      ((wrap (bxH B) Z.hon s'.2 q).map fun r => (r.1, (s'.1, r.2))).E f' := by
  obtain ⟨⟨n, ps⟩, ⟨⟨ω', c, v⟩, t⟩, T⟩ := s
  obtain ⟨⟨n', sv⟩, b, t'⟩ := s'
  obtain ⟨e, e1, e2, h⟩ := h
  simp only at e e1 e2 h
  subst e e1 e2
  have hc := h.cache
  subst hc
  cases q with
  | info i g =>
    simp only [wrap, paH, onCall, who, bxH_info, E_map, E_run_map, E_bothL, E_dL]
    exact read_sim Z.hon h.core t i g _ _ fun o a c' v' s' hc e1 e3 _ => hf _ _ _ ⟨rfl, rfl, rfl, h.grow hc e1 e3⟩
  | opn i r =>
    simp only [wrap, paH, onCall, who, bxH_opn, E_map, E_run_map]
    split
    · rename_i ok
      simp only [E_run_bind, E_run_map, E_bothL, E_dL]
      refine readAll_sim Z.hon i r.G h.core t _ _ fun x a c' v' s' hc e1 e3 hx => ?_
      have h' := h.grow hc e1 e3
      cases x with
      | false => simp only [Bool.false_eq_true, if_false, run, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, h'⟩
      | true =>
        simp only [if_true, E_run_map, E_bothR, E_run_bind, call, run, tgH_send, E_bind, E_pure]
        have := h'.send (hL _ _ ok.2.2.2) ok.2.1 ok.2.2.1 (by rw [put_self]; exact hx rfl) rfl rfl rfl
        rw [put_twice, put_self] at this
        exact hf _ _ _ ⟨rfl, rfl, rfl, this⟩
    · simp only [run, E_pure, put_id]; exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  | get i r =>
    simp only [wrap, paH, onCall, who, bxH_get, E_map, E_run_map, run, E_pure, put_id, h.got]
    exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩

theorem sim_adv (hS : S.Hides B.cor) (hQ : Sets S B.Q) (s : RS Pt R K Pb L X O Z.σ) (s' : IS Pt R K Pb L X O Z.σ)
    (q : EA Pt R L X O (DN Pt R K X ⊕ A)) (h : Rel S B ω s s') (hb : ¬ bad S B.cor lam s' q ω)
    (f : EC Pt R L X O (View Pt R K X ⊕ C) × RS Pt R K Pb L X O Z.σ → Rat) (f' : EC Pt R L X O (View Pt R K X ⊕ C) × IS Pt R K Pb L X O Z.σ → Rat)
    (hf : ∀ a t t', Rel S B ω t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (onAdv (paN S B lam) (both (dH S B.cor B.x0 Ω v0 Z) (tgH B.cor)) (both (dA S B.cor B.x0 Ω v0 Z) tgA) s q).E f ≤
      (wrap (step S B.cor lam A C) (onAdv (bxN B) Z.hon Z.adv) s' q).E f' := by
  obtain ⟨⟨n, ps⟩, ⟨⟨ω', c, v⟩, t⟩, T⟩ := s
  obtain ⟨⟨n', sv⟩, b, t'⟩ := s'
  obtain ⟨e, e1, e2, h⟩ := h
  simp only at e e1 e2 h
  subst e e1 e2
  rcases q with q | ((⟨g, k, u⟩ | a | _) | a) | _
  · simp only [onAdv, wrap, paN, step, E_map]
    by_cases hn : n = 0
    · simp only [hn, if_true, E_run_fail]; exact Rat.le_refl
    by_cases hi : B.cor q.1 = true
    · simp only [hn, hi, if_true, if_false, run, E_pure]; exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
    have acc := h.accept (q := q) hS (fun x _ e => hQ _ (e ▸ x)) fun x => hb ⟨hn, x⟩
    simp only [hn, hi, if_false, Bool.false_eq_true, E_run_map, E_run_bind, E_getLog, onList, E_bothL, E_dK, ← h.tags]
    by_cases h1 : SimOk S B.cor lam sv T q
    · obtain ⟨p1, p2⟩ := h.passes hS (fun x _ e => hQ _ (e ▸ x)) h1
      obtain ⟨r1, r2⟩ := acc.2 h1
      simp only [eq_true h1, eq_true r1, if_true, E_run_map, E_bothR, E_checkEach, eq_true r2, decide_true, run, onAdv, wrap,
        bxN_allow, if_pos p1, E_bind, E_map, E_pure, p2]
      exact hf _ _ _ ⟨rfl, rfl, rfl, h.take p1.1⟩
    · simp only [eq_false h1, if_false, run, E_pure]
      split
      · rename_i r1
        have r2 : ¬ ∀ j ∈ q.2.1.W.filter (· ≠ q.1), B.cor j = true ∨ (j, q.2.1, q.2.2.1 j, none) ∈ T := fun x => h1 (acc.1 ⟨r1, x⟩)
        simp only [E_run_map, E_bothR, E_checkEach, eq_false r2, decide_false, Bool.false_eq_true, if_false, put_id]
        exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
      · simp only [run, E_pure, put_id]; exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · simp only [onAdv, both, wrap, step, dA_set, E_map]
    by_cases hv : v.1 (g, k) = none
    · simp only [hv, h.core.unset _ hv, if_true, run, E_pure]
      exact hf _ _ _ ⟨rfl, rfl, rfl, h.set (k := (g, k)) u hv⟩
    · simp only [hv, if_false, E_zero_dist]
      exact E_nonneg _ fun _ => h0 _
  · simp only [onAdv, both, wrap, step, dA_keys, E_map]
    by_cases hv : v.2 = none
    · simp only [hv, h.core.unsetK hv, if_true, run, E_pure]
      exact hf _ _ _ ⟨rfl, rfl, rfl, h.keys a hv⟩
    · simp only [hv, if_false, E_zero_dist]
      exact E_nonneg _ fun _ => h0 _
  · simp only [onAdv, both, wrap, step, dA_look, E_map, run, E_pure, funext h.core.link, h.core.linkK]
    exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · simp only [wrap, step, E_map, E_run_map, E_onAdvR, call, run, E_bind, E_pure]
    simp only [onAdv, both, dA_pass, E_map]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, rfl, rfl, h⟩
  · simp only [wrap, step, E_map, E_run_map, E_getLog, ← h.tags]
    simp only [onAdv, both, tgA, E_map, E_pure]
    exact hf _ _ _ ⟨rfl, rfl, rfl, h⟩

theorem supp_of_E {γ : Type} {d : Dist γ} (p : γ → Prop) (h : d.E (fun y => if p y then 0 else 1) ≤ 0) {x : γ} (hx : d.Supp x) : p x :=
  Classical.byContradiction fun hp => by
    have := eq_zero_of_E_le_zero d (fun y => by split <;> decide) h x hx
    simp [hp] at this
theorem sim_count (x : IS Pt R K Pb L X O Z.σ) (q : EA Pt R L X O (DN Pt R K X ⊕ A)) {r}
    (h : (wrap (step S B.cor lam A C) (onAdv (bxN B) Z.hon Z.adv) x q).Supp r) :
    match q with | .inl _ => x.1.1 ≠ 0 ∧ r.2.1.1 = x.1.1 - 1 | _ => r.2.1.1 = x.1.1 := by
  obtain ⟨⟨m, v⟩, b, t⟩ := x
  rcases q with q | ((⟨g, c, d⟩ | a | _) | a) | u
  · refine supp_of_E (fun r : _ × IS Pt R K Pb L X O Z.σ => m ≠ 0 ∧ r.2.1.1 = m - 1) ?_ h
    by_cases hm : m = 0
    · simp only [wrap, step, hm, if_true, E_map, E_run_fail]; exact Rat.le_refl
    · simp only [wrap, step, hm, if_false, E_map]
      split
      · simp [run, hm]
      · simp only [E_run_bind, E_getLog]
        split
        · simp only [run, E_bind, E_pure]; exact E_le_const _ Rat.le_refl fun _ _ => by simp [hm]
        · simp [run, hm]
  all_goals refine supp_of_E (fun r : _ × IS Pt R K Pb L X O Z.σ => r.2.1.1 = m) ?_ h
  · simp only [wrap, step, E_map]; split
    · simp [run]
    · simp only [E_run_fail]; exact Rat.le_refl
  · simp only [wrap, step, E_map]; split
    · simp [run]
    · simp only [E_run_fail]; exact Rat.le_refl
  · simp [wrap, step, run]
  · simp only [wrap, step, E_map, E_run_map]; exact E_le_const _ Rat.le_refl fun _ _ => by simp
  · simp only [wrap, step, E_map, E_run_map]; exact E_le_const _ Rat.le_refl fun _ _ => by simp
theorem count {ε : Rat} (hB : ∀ (v : Fix Pt R K X) (q : Dlv Pt R L X O), Ω.Pr (fun ω => decide (Forged S B.cor lam v q ω)) ≤ ε)
    (hε : 0 ≤ ε) (x : IS Pt R K Pb L X O Z.σ)
    (q : EA Pt R L X O (DN Pt R K X ⊕ A)) : Ω.Pr (fun ω => decide (bad S B.cor lam x q ω)) ≤ x.1.1 * ε ∧
    ∀ r, (wrap (step S B.cor lam A C) (onAdv (bxN B) Z.hon Z.adv) x q).Supp r →
      Ω.Pr (fun ω => decide (bad S B.cor lam x q ω)) + r.2.1.1 * ε ≤ x.1.1 * ε := by
  have hΦ : ∀ m : Nat, 0 ≤ (m : Rat) * ε := fun m => Rat.mul_nonneg Rat.natCast_nonneg hε
  have hz : ∀ p : Keys Pt K → Bool, (∀ ω, p ω = false) → Ω.Pr p = 0 := fun p h => by simp [Pr, E_zero, h]
  cases q with
  | inr q =>
    rw [hz (fun ω => decide (bad S B.cor lam x (.inr q) ω)) fun _ => decide_eq_false fun h => h]
    refine ⟨hΦ _, fun r hr => ?_⟩
    have : r.2.1.1 = x.1.1 := sim_count Z x (.inr q) hr
    simp only [this]; grind
  | inl q =>
    by_cases hm : x.1.1 = 0
    · rw [hz (fun ω => decide (bad (A := A) S B.cor lam x (.inl q) ω)) fun _ => decide_eq_false fun h => h.1 hm]
      exact ⟨hΦ _, fun r hr => absurd hm (sim_count Z x (.inl q) hr).1⟩
    · have h1 : Ω.Pr (fun ω => decide (bad (A := A) S B.cor lam x (.inl q) ω)) ≤ ε :=
        Rat.le_trans (E_mono _ fun ω => ind_imp fun h => h.2) (hB x.1.2 q)
      obtain ⟨k, hk⟩ : ∃ k, x.1.1 = k + 1 := ⟨x.1.1 - 1, by omega⟩
      have := hΦ k
      refine ⟨?_, fun r hr => ?_⟩
      · simp only [hk, Rat.natCast_add]; grind
      · have e : r.2.1.1 = k := by rw [(sim_count Z x (.inl q) hr).2, hk]; rfl
        simp only [e, hk, Rat.natCast_add]; grind

theorem eng_adv (n : Nat) : (engine (L := L) S B lam n (dealM S B.cor B.x0 Ω v0 Z)).adv =
    onAdv (paN S B lam) (both (dH S B.cor B.x0 Ω v0 Z) (tgH B.cor)) (both (dA S B.cor B.x0 Ω v0 Z) tgA) := by
  refine (on_adv _ _).trans ?_
  rw [par_hon, par_adv]; rfl
theorem init_le (ini : Dist Z.σ) (n : Nat) (f : RS Pt R K Pb L X O Z.σ → Rat) (f' : Keys Pt K → IS Pt R K Pb L X O Z.σ → Rat)
    (hf : ∀ ω s s', Rel S B ω s s' → f s ≤ f' ω s') :
    (((ini.bind fun z => Ω.map fun ω => (((ω, fun _ => none, v0), z) : DS Pt R K Pb X Z.σ)).bind fun s =>
      (Dist.pure ([] : List (Pt × Msg Pt R L X O))).map fun t => (s, t)).map
        fun s => (((n, fun _ => {}) : Nat × (Pt → St Pt R Pb L X O)), s)).E f ≤
    ((ini.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt Pb L X O), s)).map fun s => ((n, v0), s)).E
      fun s' => Ω.E fun ω => f' ω s' := by
  simp only [E_map, E_bind, E_pure]
  exact E_mono _ fun z => E_mono _ fun ω => hf _ _ _ ⟨rfl, rfl, rfl, Inv.start _⟩

theorem mac_core (S : Par Pt R K) (B : BoxPar Pt X O) (hS : S.Hides B.cor) (hQ : Sets S B.Q) (hL : Linear K B)
    {Ω : Dist (Keys Pt K)} {lam : Nat} {ε : Rat}
    (hB : ∀ (v : Fix Pt R K X) (q : Dlv Pt R L X O), Ω.Pr (fun ω => decide (Forged S B.cor lam v q ω)) ≤ ε) (hε : 0 ≤ ε) (n : Nat)
    (v0 : Fix Pt R K X) (Z : Src Pt Pb X A C) :
    Realizes (n * ε) (engine (L := L) S B lam n (dealM S B.cor B.x0 Ω v0 Z)) (sim S B.cor lam n v0 A C) ((box B).on Z) := by
  have hΦ : ∀ m : Nat, 0 ≤ (m : Rat) * ε := fun m => Rat.mul_nonneg Rat.natCast_nonneg hε
  have e2 : ((sim (L := L) S B.cor lam n v0 A C).on ((box B).on Z)).adv =
      wrap (step S B.cor lam A C) (onAdv (bxN B) Z.hon Z.adv) := congrArg (wrap (step S B.cor lam A C)) (on_adv (box B) Z)
  refine Comp.Mac.le_until_bad (R := engine (L := L) S B lam n (dealM S B.cor B.x0 Ω v0 Z))
    (I := (sim S B.cor lam n v0 A C).on ((box B).on Z)) Ω (Rel (σ := Z.σ) S B) (bad (σ := Z.σ) S B.cor lam)
    (fun x : IS Pt R K Pb L X O Z.σ => x.1.1 * ε) (hΦ n) (fun _ => hΦ _) (fun f f' hf => init_le Ω v0 Z Z.init n f f' hf)
    (fun x hx => ?_) (fun ω s x q h f f' hf _ => sim_hon Ω v0 Z hL s x q h f f' hf) (fun ω s x q h hb f f' hf h0 => ?_)
    (fun x q r hr => ?_) fun x q => ?_
  · obtain ⟨y, _, rfl⟩ := supp_map hx
    exact Rat.le_refl
  · rw [eng_adv, e2]; exact sim_adv Ω v0 Z hS hQ s x q h hb f f' hf h0
  · obtain ⟨y, _, rfl⟩ := supp_map hr
    exact Rat.le_refl
  · rw [e2]; exact count Ω Z hB hε x q

/-- **Openings with pairwise MACs realize F_open**, on any source, for linear maps into a module without torsion, with n
deliveries and a probability ε to guess one key. All but one member of a set may be corrupt. -/
theorem mac_realizes (S : Par Pt R K) (B : BoxPar Pt X O) (hS : S.Hides B.cor) (hQ : Sets S B.Q) (hL : Linear K B) (hF : Free K O)
    {Ω : Dist (Keys Pt K)} {lam : Nat} {ε : Rat} (hG : Guess Ω lam ε) (hε : 0 ≤ ε) (n : Nat) (v0 : Fix Pt R K X)
    (Z : Src Pt Pb X A C) :
    Realizes (n * ε) (engine (L := L) S B lam n (dealM S B.cor B.x0 Ω v0 Z)) (sim S B.cor lam n v0 A C) ((box B).on Z) :=
  mac_core S B hS hQ hL (forged_le hF hG B.cor) hε n v0 Z
/-- The same over any ring and module, if a key meets lam equations α • d = μ with d ≠ 0 with probability at most ε. -/
theorem mac_sound (S : Par Pt R K) (B : BoxPar Pt X O) (hS : S.Hides B.cor) (hQ : Sets S B.Q) (hL : Linear K B)
    {Ω : Dist (Keys Pt K)} {lam : Nat} {ε : Rat} (hG : Sound O Ω lam ε) (hε : 0 ≤ ε) (n : Nat) (v0 : Fix Pt R K X)
    (Z : Src Pt Pb X A C) :
    Realizes (n * ε) (engine (L := L) S B lam n (dealM S B.cor B.x0 Ω v0 Z)) (sim S B.cor lam n v0 A C) ((box B).on Z) :=
  mac_core S B hS hQ hL (forged_sound hG hε B.cor) hε n v0 Z

end Frm.Mac

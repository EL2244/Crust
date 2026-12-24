import Frm.LateExact
namespace Frm.Late.Twice
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Sum Arith Unif
variable {Pt K A' C' τ α : Type} [FinT K] (H : List Pt) (z : K) (P : Pol Pt)

/-- Ask party i for the public data of record 0 and compare the half m with the guess. -/
noncomputable def checkAt (i : Pt) (m : Bool) (g : K) : Prog (SH Pt Bool Empty ⊕ A') (SB (Option (Key K)) Empty ⊕ C') Bool :=
  .ask (.inl (.key i)) fun a => .ret (match a with | .inl (.key (some (some y))) => decide (y m = g) | _ => false)

variable (ok : Appr Pt Bool → Prop)
def Read (s : IS Pt K) : Prop := s.2.1.2 = true
def Idle (x x' : Key K) (s s' : IS Pt K) : Prop := s.2 = ((x, false), []) ∧ s'.2 = ((x', false), []) ∧ s.1.appr = s'.1.appr ∧
  s.1.held = s'.1.held ∧ s.1.ph ((), none) = none ∧ s'.1.ph ((), none) = none ∧ (∀ a ∈ s.1.appr, ok a) ∧
  ∃ h, h 0 = false ∧ Shape x s.1.c h ∧ Shape x' s'.1.c h
variable (hno : ∀ l m, (∀ a ∈ l, ok a) → ¬ P.Signed true l m)
include hno
theorem ad_idle (x x' : Key K) : StepD (ad H z P) (Idle ok x x') Read := by
  have nm : ∀ m, (prg H z).name () m = ((), none) := fun _ => rfl
  refine ⟨fun ⟨e, s, t⟩ q d f k => ?_, fun ⟨e, _⟩ ⟨e', _⟩ q ⟨h1, h2, h3, h4, h5, h5', h6, h, h0, s1, s2⟩ f f' a k c => ?_⟩
  · rcases q with (_ | ⟨i, g⟩ | ⟨⟨⟩, m⟩ | ⟨⟨⟩, m⟩) | (q | q)
    · simp only [ad_net, exN, exec, E_ret]; exact k _ _ d
    · rw [ad_hold]; refine k _ _ ?_; unfold ans; split; rfl; exact d
    · simp only [ad_net, exN, exec]; split <;> (rw [E_ret]; exact k _ _ d)
    · simp only [ad_net, exN, exec]; split
      · simp only [prg, HP.prog, inR, E_run_map, E_ret]; exact k _ _ d
      · rw [E_ret]; exact k _ _ d
    · exact q.elim
    · exact q.elim
  · dsimp only at h1 h2 h3 h4 h5 h5' h6 s1 s2; subst h1 h2
    have same : Idle ok x x' (e, ((x, false), [])) (e', ((x', false), [])) := ⟨rfl, rfl, h3, h4, h5, h5', h6, h, h0, s1, s2⟩
    rcases q with (_ | ⟨i, g⟩ | ⟨⟨⟩, m⟩ | ⟨⟨⟩, m⟩) | (q | q)
    · simp only [ad_net, exN, exec, E_ret, h3]; exact a _ _ _ same
    · simp only [ad_hold, ans]
      by_cases g0 : g = 0
      · simp only [g0, if_true]; exact Rat.le_trans (k _ _ rfl) (c _)
      · simp only [g0, if_false, after, heldE, s1.keep g g, s2.keep g g, put_self, h4, if_true, Option.map_some]
        exact a _ _ _ ⟨rfl, rfl, h3, rfl, h5, h5', h6, _, (put_ne _ _ (Ne.symm g0)).trans h0, s1.keep g, s2.keep g⟩
    · simp only [ad_net, exN, exec]
      rw [if_neg fun ⟨_, _, _, _, _, y, _⟩ => hno _ _ h6 y, if_neg fun ⟨_, _, _, _, _, y, _⟩ => hno _ _ (h3 ▸ h6) y, E_ret, E_ret]
      exact a _ _ _ same
    · simp only [ad_net, exN, exec, nm, h5, h5', E_ret]; exact a _ _ _ same
    · exact q.elim
    · exact q.elim
omit hno
noncomputable def bad : SH Pt Bool Empty ⊕ A' → Nat | .inl (.approve a) => if ok a then 0 else 1 | _ => 0
theorem run_free {Q Y σ : Type} {c : Q → Nat} (st : Step σ Q Y) (T : Prog Q Y α) (h : Budget c T 0) (s) (G : α × σ → Rat) :
    (T.run st s).E G = (T.run (fun s q => if c q = 0 then st s q else .zero) s).E G := by
  induction T generalizing s with
  | ret x => rfl
  | ask q k ih =>
    have e : c q = 0 := Nat.le_zero.1 h.1
    simp only [E_ask, e, if_true]
    exact E_congr _ fun r => ih r.1 (by simpa [e] using h.2 r.1) r.2
  | coin d k ih => simp only [E_coin]; exact E_congr_supp fun b x => ih b (h b x) s
variable (sim : τ → A' → Prog (IA Pt Bool Unit Empty Empty) (IC Pt (Option (Key K)) Bool K Empty Empty) (C' × τ))
include hno
theorem st_idle (x x' : Key K) : StepD (fun s q => if bad ok q = 0 then st H z P sim s q else .zero)
    (fun s s' => s.1 = s'.1 ∧ Idle ok x x' s.2 s'.2) fun s => Read s.2 := by
  refine ⟨fun ⟨t, e, s, u⟩ q d f k => ?_, fun ⟨t, e, _⟩ ⟨_, e', _⟩ q ⟨h0, h1, h2, h⟩ f f' a k c => ?_⟩
  · dsimp only; split
    · rcases q with (q | q | i) | q
      · exact q.elim
      · simp only [st, E_map, ho_appr]; exact k _ _ d
      · simp only [st, E_map, ho_key]; exact k _ _ rfl
      · simp only [st, E_map, E_wrap]; exact run_dead (ad_idle H z P ok hno x x') _ (e, s, u) d _ fun _ _ w => k _ _ w
    · exact le_of_eq' (E_zero_dist _)
  · dsimp only at h0 h1 h2 ⊢; subst h0 h1 h2; split
    · next b =>
      rcases q with (q | q | i) | q
      · exact q.elim
      · have o : ok q := Classical.byContradiction fun n => by simp [bad, n] at b
        simp only [st, E_map, ho_appr]
        exact a _ _ _ ⟨rfl, rfl, rfl, congrArg (q :: ·) h.1, h.2.1, h.2.2.1, h.2.2.2.1,
          fun y w => (List.mem_cons.1 w).elim (· ▸ o) (h.2.2.2.2.1 y), h.2.2.2.2.2⟩
      · simp only [st, E_map, ho_key]; exact Rat.le_trans (k _ _ rfl) (c _)
      · simp only [st, E_map, E_wrap]
        exact run_rel (ad_idle H z P ok hno x x') _ _ _ ⟨rfl, rfl, h⟩ _ _ (fun _ _ _ w => a _ _ _ ⟨rfl, w⟩) (fun _ _ w => k _ _ w) fun _ => c _
    · exact Rat.le_refl
/-- If the approvals accept no input, the ideal execution hides both halves. -/
theorem hides_all [Nonempty K] (i : Pt) (m : Bool) (T : Prog (SH Pt Bool Empty ⊕ A') (SB (Option (Key K)) Empty ⊕ C') K)
    (hT : Budget (bad ok) T 0) (σ : Simu A' C' (IA Pt Bool Unit Empty Empty) (IC Pt (Option (Key K)) Bool K Empty Empty)) :
    ((T.bind (checkAt i m)).out (σ.on (ideal (prg H z) P (fun _ => z) [] (src Pt K))).sys).Pr id ≤ 1 / (card K : Nat) := by
  have p : (0 : Rat) ≤ 1 / (card K : Nat) := div_nonneg' (by decide) (by exact_mod_cast Nat.zero_le _)
  have k : ∀ c : Rat, (unifT K).E (fun _ => c) = c := fun c => by rw [E_const, unifT_mass, Rat.one_mul]
  have mv : ∀ x : Key K, (((T.bind (checkAt i m)).run (st H z P σ.step) (σ.t0, {}, (x, false), [])).E fun r => ind r.1) ≤
      (T.run (st H z P σ.step) (σ.t0, {}, (fun _ => z, false), [])).E fun r => ind (decide (x m = r.1)) := fun x => by
    rw [E_run_bind, run_free _ T hT, run_free (st H z P σ.step) T hT _ fun r => ind (decide (x m = r.1))]
    refine run_rel (st_idle H z P ok hno σ.step x fun _ => z) T (σ.t0, {}, (x, false), []) (σ.t0, {}, (fun _ => z, false), [])
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, nofun, fun _ => false, rfl, fun _ => rfl, fun _ => rfl⟩ _ _
      (fun y ⟨_, e, _⟩ ⟨_, e', _⟩ ⟨_, h1, _, _, _, _, _, _, h, h0, s1, _⟩ => ?_) (fun y ⟨t, e, ⟨x, r⟩, u⟩ d => ?_) fun r => ind_nonneg _
    · dsimp only at h1 s1; subst h1
      have c0 : e.c 0 = none := by rw [s1 0, h0]; rfl
      simp [checkAt, E_ask, st, ho_key, E_ret, ans, after, Cache.keep, c0, put_self]
    · cases d; simp [checkAt, E_ask, st, ho_key, E_ret, ans, after]
  have : ((unifT K).E fun a => (unifT K).E fun b =>
      ((T.bind (checkAt i m)).run (st H z P σ.step) (σ.t0, {}, (half a b, false), [])).E fun r => ind r.1) ≤ 1 / (card K : Nat) := by
    refine Rat.le_trans (E_mono _ fun a => E_mono _ fun b => mv _) ?_
    have g : ((unifT K).E fun a => (T.run (st H z P σ.step) (σ.t0, {}, (fun _ => z, false), [])).E fun r => ind (decide (a = r.1))) ≤
        1 / (card K : Nat) := by rw [E_comm]; exact E_le_const _ p fun r _ => le_of_eq' (Comp.Mac.unif_point _)
    cases m
    · simp only [half, Bool.false_eq_true, if_false, k]; exact g
    · simp only [half, if_true, k]; exact g
  refine Rat.le_trans (le_of_eq' ((Comp.E_out _ _ _).trans ?_)) this
  rw [show (σ.on (ideal (prg H z) P (fun _ => z) [] (src Pt K))).sys.step = st H z P σ.step from
    funext fun _ => funext fun q => by cases q <;> rfl]
  show ((((((unifT K).bind fun a => (unifT K).map fun b => (half a b, false)).bind fun s =>
    (Dist.pure ([] : Table Empty Empty)).map fun s₂ => (s, s₂)).map
      fun s => (({} : ESt Pt (Option (Key K)) Bool Unit (Key K) K), s)).map fun s => (σ.t0, s)).E
        fun s => ((T.bind (checkAt i m)).run (st H z P σ.step) s).E fun r => ind r.1) = _
  simp only [E_bind, E_map, E_pure]
omit hno

omit [FinT K] in
theorem begins_free (W m nm n) : ∀ V : List Pt, (∀ j ∈ V, ok (j, m, nm)) → Budget (bad ok) (begins (K := K) W m nm n V) 0
  | [], _ => trivial
  | j :: l, h => ⟨by simp [bad, h j List.mem_cons_self], fun _ => ⟨by simp [bad], fun _ => by
      simpa using begins_free W m nm n l fun k x => h k (List.mem_cons_of_mem _ x)⟩⟩
/-- **The ideal execution must count the approvals that the parties act on.** The members of a quorum V of W approve m, with
the name nm. If the policy P' accepts no input on such approvals, every simulator errs by at least 1 − 1/|K|. -/
theorem counts_needed [Nonempty K] (Z : Par Pt) {W V : List Pt} {i : Pt} (m : Bool) {nm : Option (List Pt)} (hu : Z.use H W) (ho : P.ok W)
    (hq : Z.quo W V) (hs : V ⊆ W) (hi : i ∈ V) (ci : P.cor i = false) (hn : nm = none ∨ (Z.named = true ∧ nm = some W)) (P' : Pol Pt)
    (hno : ∀ l m', (∀ a ∈ l, a.1 ∈ V ∧ a.2 = (m, nm)) → ¬ P'.Signed true l m') {δ : Rat} (σ)
    (hσ : Realizes δ (real H z P Z) σ (ideal (prg H z) P' (fun _ => z) [] (src Pt K))) : 1 - 1 / (card K : Nat) ≤ δ := by
  have k : ∀ c : Rat, (unifT K).E (fun _ => c) = c := fun c => by rw [E_const, unifT_mass, Rat.one_mul]
  have a : (((session H z W V i m nm fun _ => 0).bind (checkAt i m)).out (real H z P Z).sys).Pr id = 1 := by
    rw [E_real, ← k 1]; refine E_congr _ fun a => ?_
    rw [← k 1]; refine E_congr _ fun b => ?_
    obtain ⟨ap, ps, d, c, lg, al, ⟨h, f0, f⟩, o, e⟩ := run_session H z P Z (m := m) (n := fun _ => 0) hu ho hq hs hi ci hn (fun _ => .inr rfl)
      (half a b) [] [] [] (fun _ => []) (fun _ _ => .idle) (fun _ => none) [] ⟨fun _ => false, rfl, fun _ => rfl⟩ fun _ _ _ => rfl
    have c0 : c 0 = none := by rw [f 0, f0]; rfl
    rw [E_run_bind, e]
    simp [checkAt, E_ask, s_hon, Late.run, l_info, ans, Sum.after, Cache.keep, c0, put_self, E_ret]
  have b := hides_all H z P' (fun a => a.1 ∈ V ∧ a.2 = (m, nm)) hno i m (session H z W V i m nm fun _ => 0)
    (Prog.Budget.bind (m := 0) (begins_free _ W m nm _ V fun j x => ⟨x, rfl⟩) fun _ =>
      ⟨Nat.le_refl _, fun _ => ⟨Nat.le_refl _, fun _ => ⟨Nat.le_refl _, fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩⟩⟩⟩) σ
  have c := hσ Bool ((session H z W V i m nm fun _ => 0).bind (checkAt i m)) _ (test_ind id)
  unfold Pr at a b; rw [a] at c; grind

section numbers
variable [Nonempty K] {n T t f : Nat} (e : Nat) (hf : f < t) (ht : t < T) (hT : T ≤ n) {δ : Rat}
theorem outside {t T : Nat} {U : List Nat} (ht : t < T) (h : U.Nodup ∧ T ≤ U.length) : ∃ j ∈ U, t ≤ j :=
  Classical.byContradiction fun no => by
    have := Comp.Late.len_le (m := List.range t) h.1 fun j x => List.mem_range.2 (Nat.lt_of_not_le fun y => no ⟨j, x, y⟩)
    rw [List.length_range] at this; omega
include ht hT
theorem first_quorum : Quo.atLeast t (List.range n) (List.range t) :=
  ⟨List.nodup_range, fun j x => by simp only [List.mem_range] at x ⊢; omega, Nat.le_of_eq List.length_range.symm⟩
include hf
/-- **The quorums must be added to the allowed sets**: with quorums of t < T and the policy for sets of T, every simulator errs by
at least 1 − 1/|K|. -/
theorem quorums_added (named : Bool) (σ) (hσ : Realizes δ (real (List.range n) z (pol T f) (place f e (Quo.atLeast t) named)) σ
    (ideal (prg (List.range n) z) (pol T f) (fun _ => z) [] (src Nat K))) : 1 - 1 / (card K : Nat) ≤ δ :=
  counts_needed _ z (pol T f) (place f e (Quo.atLeast t) named) false (W := List.range n) (V := List.range t) (i := f) (nm := none) (fun _ x => x)
    ⟨List.nodup_range, by rwa [List.length_range]⟩ (first_quorum ht hT) (first_quorum ht hT).2.1 (List.mem_range.2 hf) (by simp [pol])
    (.inl rfl) _ (fun l m' h ⟨U, o, g⟩ => by
      obtain ⟨j, x, y⟩ := outside ht o
      have := g j x (by simp only [pol, decide_eq_false_iff_not]; omega)
      have := List.mem_range.1 (this.elim (fun a => (h _ a).1) fun a => (h _ a).1); omega) σ hσ
/-- **Under quorums, parties must not act on approvals that name a set**: if they do, every simulator errs by at least 1 − 1/|K|. -/
theorem named_fails (σ) (hσ : Realizes δ (real (List.range n) z (pol T f) (place f e (Quo.atLeast t) true)) σ
    (ideal (prg (List.range n) z) (quorumPol (pol T f) (place f e (Quo.atLeast t) true)) (fun _ => z) [] (src Nat K))) :
    1 - 1 / (card K : Nat) ≤ δ :=
  counts_needed _ z (pol T f) (place f e (Quo.atLeast t) true) false (W := List.range n) (V := List.range t) (i := f)
    (nm := some (List.range n)) (fun _ x => x)
    ⟨List.nodup_range, by rwa [List.length_range]⟩ (first_quorum ht hT) (first_quorum ht hT).2.1 (List.mem_range.2 hf) (by simp [pol])
    (.inr ⟨rfl, rfl⟩) _ (fun l m' h ⟨U, o, g⟩ => by
      obtain ⟨j, x, c⟩ := quorumPol_honest _ _ (fun W o => (outside (t := f) (by omega) o).imp fun j y =>
        ⟨y.1, by simp only [pol, decide_eq_false_iff_not]; omega⟩) U o
      have u : U = List.range n := (g j x c).elim (fun a => by cases (h _ a).2) fun a => by cases (h _ a).2; rfl
      subst u
      have := g t (List.mem_range.2 (by omega)) (by simp only [quorumPol, pol, decide_eq_false_iff_not]; omega)
      have := List.mem_range.1 (this.elim (fun a => (h _ a).1) fun a => (h _ a).1); omega) σ hσ
end numbers

end Frm.Late.Twice

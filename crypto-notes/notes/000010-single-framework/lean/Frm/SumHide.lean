import Frm.SumBad
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt K In Sl X U O HX HY A C α : Type}

/-- **A source that hides a value from every simulator.** It draws x uniformly from ks. All records hold x. The public data of record 0
are x, and only the first read of record 0 succeeds. -/
noncomputable def vault (Pt : Type) (ks : List K) : Src Pt (Option K) K Empty Empty where
  σ := K × Bool
  init := (unif ks).map (·, false)
  hon s q := .pure (if q.2 = 0 then (if s.2 then none else some (some s.1, s.1), (s.1, true)) else (some (none, s.1), s))
  adv _ q := q.elim
def approveAll : List (Appr Pt In) → Prog (SH Pt In HX ⊕ A) (SB (Option K) HY ⊕ C) α → Prog (SH Pt In HX ⊕ A) (SB (Option K) HY ⊕ C) α
  | [], k => k
  | x :: l, k => approveAll l (.ask (.inl (.approve x)) fun _ => k)
noncomputable def hit (i : Pt) (y : K) : Prog (SH Pt In HX ⊕ A) (SB (Option K) HY ⊕ C) Bool :=
  .ask (.inl (.key i)) fun a => .ret (match a with | .inl (.key o) => decide (o = some (some y)) | _ => false)
/-- Give the approvals l, run T at the interface of the adversary, and compare its output with the public data of record 0. -/
noncomputable def guess (l : List (Appr Pt In)) (i : Pt) (T : Prog A C K) : Prog (SH Pt In HX ⊕ A) (SB (Option K) HY ⊕ C) Bool :=
  approveAll l ((inR T).bind (hit i))

structure Vault (S : Src Pt (Option K) X Empty Empty) (D : Dist U) (ks : List K) (val : U → K → Nat → X) where
  st : U → K → Bool → S.σ
  init : ∀ G, S.init.E G = D.E fun u => (unif ks).E fun x => G (st u x false)
  zero : ∀ u x b i G, (S.hon (st u x b) (i, 0)).E G = G (if b then none else some (some x, val u x 0), st u x true)
  succ : ∀ u x b i g G, g ≠ 0 → (S.hon (st u x b) (i, g)).E G = G (some (none, val u x g), st u x b)
noncomputable def vault_plain (ks : List K) : Vault (vault Pt ks) (.pure ()) ks fun _ x _ => x where
  st _ x b := (x, b)
  init G := (E_map _ _ _).trans (E_pure _ _).symm
  zero _ _ _ _ _ := E_pure _ _
  succ _ _ _ _ _ _ h := (E_pure _ _).trans (by simp only [h, if_false]; rfl)
noncomputable def vault_mask (ks : List K) (D : Dist U) (emb : U → Nat → K → X) :
    Vault (withMask (vault Pt ks) D emb) D ks fun u x g => emb u g x where
  st u x b := (u, (x, b))
  init G := (E_bind _ _ _).trans (E_congr _ fun _ => (E_map _ _ _).trans (E_map (fun x => (x, false)) (unif ks) _))
  zero _ _ b _ _ := (E_map _ _ _).trans ((E_pure _ _).trans (by cases b <;> rfl))
  succ _ _ _ _ _ _ h := (E_map _ _ _).trans ((E_pure _ _).trans (by simp only [h, if_false]; rfl))

/-- With the approvals l, the values that the ideal execution opens do not depend on x. Safe holds of the lists that can be opened. -/
structure Blinded (Γ : Prg Pt (Option K) In Sl X O HX HY) (P : Pol Pt) (l : List (Appr Pt In)) (val : K → Nat → X)
    (Safe : Sl → In → List O → Prop) : Prop where
  start : ∀ a m, P.Signed Γ.once l m → Safe a m []
  step : ∀ a p m vs φ, Safe a m vs → Yields (Γ.next a p m vs) (some φ) → ∀ x x', φ (val x) = φ (val x') ∧ Safe a m (vs ++ [φ (val x)])

section ideal
variable {S : Src Pt (Option K) X Empty Empty} {D : Dist U} {ks : List K} {val : U → K → Nat → X} (V : Vault S D ks val)
  {Γ : Prg Pt (Option K) In Sl X O HX HY} {P : Pol Pt} {l : List (Appr Pt In)} {Safe} {u : U} (x0 : X) (uY : List HY)
def Twin (v v' : Nat → X) (c c' : Cache (Option K) X) : Prop :=
  ∀ g, (c g = none ∧ c' g = none) ∨ (g ≠ 0 ∧ c g = some (none, v g) ∧ c' g = some (none, v' g))
theorem Twin.pubs {v v' c c'} (h : Twin (K := K) (X := X) v v' c c') : ∀ G, pubs c G = pubs c' G
  | [] => rfl
  | g :: G => by simp only [Frm.pubs, h.pubs G]; rcases h g with ⟨a, b⟩ | ⟨_, a, b⟩ <;> rw [a, b] <;> rfl
theorem Twin.keep {v v' c c'} (h : Twin (K := K) (X := X) v v' c c') {g} (g0 : g ≠ 0) :
    Twin v v' (c.keep g (none, v g)) (c'.keep g (none, v' g)) := fun k => by
  unfold Cache.keep
  rcases h g with ⟨a, b⟩ | ⟨_, a, b⟩
  · simp only [a, b, Option.isSome_none, Bool.false_eq_true, if_false]
    by_cases e : k = g
    · subst e; exact .inr ⟨g0, put_self _ _ _, put_self _ _ _⟩
    · rw [put_ne _ _ e, put_ne _ _ e]; exact h k
  · simp only [a, b, Option.isSome_some, if_true]; exact h k
theorem Twin.vals {v v' c c'} (h : Twin (K := K) (X := X) v v' c c') {G p} (e : Frm.pubs c G = some p) :
    ∀ g ∈ G, c.val x0 g = v g ∧ c'.val x0 g = v' g := fun g m => by
  have := pubs_some e g m
  rcases h g with ⟨a, _⟩ | ⟨_, a, b⟩
  · rw [a] at this; cases this
  · simp only [Cache.val, a, b, Option.map_some, Option.getD_some, and_self]
def RelV (l : List (Appr Pt In)) (Safe : Sl → In → List O → Prop) (u : U) (x x' : K) (s s' : ES Pt (Option K) In Sl X O HX HY S.σ) : Prop :=
  s.2.1 = V.st u x false ∧ s'.2.1 = V.st u x' false ∧ s.2.2 = s'.2.2 ∧ s.1.appr = l ∧ s'.1.appr = l ∧ s.1.held = s'.1.held ∧
    s.1.ph = s'.1.ph ∧ Twin (val u x) (val u x') s.1.c s'.1.c ∧ ∀ a m m' W, s.1.ph (Γ.name a m) = some (m', W) → Safe a m' W
def DeadV (u : U) (x : K) (s : ES Pt (Option K) In Sl X O HX HY S.σ) : Prop := s.2.1 = V.st u x true
theorem name_fst {a a' m m'} (h : Γ.name a m = Γ.name a' m') : a = a' := congrArg Prod.fst h
theorem stepV (hL : Local Γ) (h : Blinded Γ P l (val u) Safe) (x x' : K) :
    StepD (idl S uY Γ P x0) (RelV (Γ := Γ) V l Safe u x x') (DeadV V u x) := by
  refine ⟨fun ⟨e, s, τ⟩ q d f z => ?_, fun ⟨e, s, τ⟩ ⟨e', s', τ'⟩ q ⟨h1, h2, h0, h3, h3', h4, h5, h6, h7⟩ f f' a b c => ?_⟩
  · cases d
    rcases q with (_ | ⟨i, g⟩ | ⟨s, m⟩ | ⟨s, m⟩) | (q | q)
    · simp only [idl_net, exN, exec, E_ret]; exact z _ _ rfl
    · rw [idl_hold]
      by_cases g0 : g = 0
      · subst g0; rw [V.zero]; exact z _ _ rfl
      · rw [V.succ _ _ _ _ _ _ g0]; exact z _ _ rfl
    · simp only [idl_net, exN, exec]; split <;> (rw [E_ret]; exact z _ _ rfl)
    · simp only [idl_net, exN, exec]; split
      · rw [E_run_map, E_lowR]; exact E_le_const _ Rat.le_refl fun r _ => z _ _ rfl
      · rw [E_ret]; exact z _ _ rfl
    · exact q.elim
    · rw [idl_low, lowA_hash]; exact E_le_const _ Rat.le_refl fun r _ => z _ _ rfl
  · dsimp only at h1 h2 h0 h3 h3' h4 h5 h6 h7; subst h1 h2 h0
    have same : ∀ τ, RelV (Γ := Γ) V l Safe u x x' (e, (_, τ)) (e', (_, τ)) := fun _ => ⟨rfl, rfl, rfl, h3, h3', h4, h5, h6, h7⟩
    rcases q with (_ | ⟨i, g⟩ | ⟨s, m⟩ | ⟨s, m⟩) | (q | q)
    · simp only [idl_net, exN, exec, E_ret, h3, h3']; exact a _ _ _ (same _)
    · rw [idl_hold, idl_hold]
      by_cases g0 : g = 0
      · subst g0; rw [V.zero, V.zero]; exact Rat.le_trans (b _ (_, V.st u x true, τ) rfl) (c _)
      · rw [V.succ _ _ _ _ _ _ g0, V.succ _ _ _ _ _ _ g0]
        have k := h6.keep g0
        have : (e.c.keep g (none, val u x g) g).map (·.1) = (e'.c.keep g (none, val u x' g) g).map (·.1) := by
          rcases k g with ⟨p, q⟩ | ⟨_, p, q⟩ <;> rw [p, q] <;> rfl
        simp only [after, heldE, this, h4]
        exact a _ _ _ ⟨rfl, rfl, rfl, h3, h3', rfl, h5, k, h7⟩
    · have : e'.Ready Γ P s m ↔ e.Ready Γ P s m := by unfold ESt.Ready; rw [h3, h3', h4, h6.pubs]
      simp only [idl_net, exN, exec, this, ← h5]; split
      · next w =>
        simp only [E_ret]
        refine a _ _ _ ⟨rfl, rfl, rfl, h3, h3', h4, rfl, h6, fun n m1 m' W z => ?_⟩
        by_cases y : Γ.name n m1 = Γ.name s m
        · dsimp only at z; rw [y, put_self] at z; cases z; cases name_fst y
          obtain ⟨_, _, _, _, sg, _⟩ := w.2; exact h.start _ _ (h3 ▸ sg)
        · dsimp only at z; rw [put_ne _ _ y] at z; exact h7 n m1 m' W z
      · simp only [E_ret]; exact a _ _ _ (same _)
    · simp only [idl_net, exN, exec, ← h5, ← h6.pubs]; split
      · next m' W p y w =>
        rw [E_run_map, E_run_map, E_lowR, E_lowR]
        refine E_mono_supp fun r hr => ?_
        have yl := supp_yields hr
        cases o : r.1 with
        | none => exact a _ _ _ (same _)
        | some φ =>
          rw [o] at yl
          have st := h.step s p m' W φ (h7 _ _ _ _ y) yl x x'
          have v1 : φ (e.c.val x0) = φ (val u x) := hL _ _ _ _ _ yl _ _ fun g k => (h6.vals x0 w g k).1
          have v2 : φ (e'.c.val x0) = φ (val u x) := (hL _ _ _ _ _ yl _ _ fun g k => (h6.vals x0 w g k).2).trans st.1.symm
          simp only [v1, v2]
          refine a _ _ _ ⟨rfl, rfl, rfl, h3, h3', h4, rfl, h6, fun n m1 m'' W' z => ?_⟩
          by_cases k : Γ.name n m1 = Γ.name s m
          · dsimp only at z; rw [k, put_self] at z; cases z; cases name_fst k; exact st.2
          · dsimp only at z; rw [put_ne _ _ k] at z; exact h7 n m1 m'' W' z
      · simp only [E_ret]; exact a _ _ _ (same _)
    · exact q.elim
    · rw [idl_low, idl_low, lowA_hash, lowA_hash]; exact E_mono _ fun r => a _ _ _ (same _)

theorem one_point {ks : List K} (hn : ks.Nodup) {β : Type} (d : Dist β) (f : β → K) :
    ((unif ks).E fun x => d.E fun r => ind (decide (f r = x))) ≤ (ks.length : Rat)⁻¹ := by
  rw [E_comm]
  refine E_le_const _ (inv_nonneg' Rat.natCast_nonneg) fun r _ => ?_
  rw [E_unif]
  have : lsum ks (fun x => ind (decide (f r = x))) ≤ 1 := by
    have e : lsum ks (fun x => ind (decide (f r = x))) = lsum ks fun x => if f r = x then 1 else 0 :=
      lsum_congr fun x _ => by by_cases c : f r = x <;> simp [c]
    rw [e]
    by_cases m : f r ∈ ks
    · exact le_of_eq' (lsum_ite_eq hn m fun _ => 1)
    · rw [lsum_congr (g := fun _ => 0) fun x hx => if_neg fun (c : f r = x) => m (c ▸ hx), lsum_zero]; decide
  have := Rat.mul_le_mul_of_nonneg_left this (inv_nonneg' (a := (ks.length : Rat)) Rat.natCast_nonneg)
  rwa [Rat.mul_one] at this

variable {σ : Simu A C (IA Pt In Sl HX Empty) (IC Pt (Option K) In O HY Empty)}
noncomputable def stI (σ : Simu A C (IA Pt In Sl HX Empty) (IC Pt (Option K) In O HY Empty)) (Γ : Prg Pt (Option K) In Sl X O HX HY)
    (P : Pol Pt) (S : Src Pt (Option K) X Empty Empty) :
    Step (σ.τ × ES Pt (Option K) In Sl X O HX HY S.σ) (SH Pt In HX ⊕ A) (SB (Option K) HY ⊕ C) := (σ.on (ideal Γ P x0 uY S)).sys.step
theorem stI_hon (t z q G) : (stI x0 uY σ Γ P S (t, z) (.inl q)).E G = (idH S uY Γ P x0 z q).E fun r => G (.inl r.1, (t, r.2)) :=
  (E_map _ _ _).trans (E_map (fun r : SB (Option K) HY × _ => (r.1, (t, r.2))) (idH S uY Γ P x0 z q) _)
theorem stI_adv (T : Prog A C α) (t z G) : ((inR T).run (stI x0 uY σ Γ P S) (t, z)).E G =
    ((T.via σ.step t).run (idl S uY Γ P x0) z).E fun r => G (r.1.1, (r.1.2, r.2)) :=
  (run_inR (σ.on (ideal Γ P x0 uY S)) T (t, z) G).trans (E_run_via σ.step (idl S uY Γ P x0) T t z G).symm
theorem ideal_appr (t) (z G) : ∀ (l : List (Appr Pt In)) (e) (k : Prog _ _ α),
    ((approveAll l k).run (stI x0 uY σ Γ P S) (t, (e, z))).E G =
      (k.run (stI x0 uY σ Γ P S) (t, ({ e with appr := l ++ e.appr }, z))).E G
  | [], _, _ => rfl
  | x :: l, e, k => by
    rw [approveAll, ideal_appr t z G l, E_ask, stI_hon, idH_appr]; rfl
theorem ideal_hit (t e x b τ i y) (c : b = false → e.c 0 = none) :
    (((hit i y).run (stI x0 uY σ Γ P S) (t, (e, (V.st u x b, τ)))).E fun r => ind r.1) = ind (decide (b = false ∧ y = x)) := by
  rw [hit, E_ask, stI_hon, idH_key, V.zero]; simp only [E_ret]
  cases b with
  | true => simp [after]
  | false => simp [after, Cache.keep, c rfl, put_self, eq_comm]
include V in
theorem ideal_guess (hL : Local Γ) (h : ∀ u, Blinded Γ P l (val u) Safe) (hn : ks.Nodup) (i : Pt) (T : Prog A C K) :
    ((guess l i T).out (σ.on (ideal Γ P x0 uY S)).sys).E ind ≤ (ks.length : Rat)⁻¹ := by
  have init : ∀ G, (σ.on (ideal Γ P x0 uY S)).init.E G = S.init.E fun s => G (σ.t0, ({}, (s, []))) := fun G =>
    (E_map _ _ _).trans ((E_idI S uY _).trans ((E_bind _ _ _).trans (E_congr _ fun _ => (E_map _ _ _).trans (E_pure _ _))))
  refine Rat.le_trans (le_of_eq' ((Comp.E_out _ _ _).trans ((init _).trans (V.init _)))) ?_
  refine E_le_const _ (inv_nonneg' Rat.natCast_nonneg) fun u _ => ?_
  cases ks with
  | nil => simp [E_unif]
  | cons x' ks =>
    refine Rat.le_trans (E_mono _ fun x => ?_) (one_point hn
      ((T.via σ.step σ.t0).run (idl S uY Γ P x0) ({ appr := l }, (V.st u x' false, []))) fun r => r.1.1)
    show (((guess l i T).run (stI x0 uY σ Γ P S) (σ.t0, ({}, (V.st u x false, [])))).E fun r => ind r.1) ≤ _
    rw [guess, ideal_appr, E_run_bind, stI_adv]
    refine run_rel (stepV V x0 uY hL (h u) x x') _ ({ appr := l ++ [] }, (V.st u x false, [])) ({ appr := l }, (V.st u x' false, [])) ⟨rfl, rfl, rfl, List.append_nil _, rfl, rfl, rfl, fun _ => .inl ⟨rfl, rfl⟩,
      fun _ _ _ _ z => nomatch z⟩ _ _ (fun y ⟨e, s, τ⟩ _ r => ?_) (fun y ⟨e, s, τ⟩ d => ?_) fun _ => ind_nonneg _
    · obtain ⟨h1, _, _, _, _, _, _, tw, _⟩ := r
      cases h1
      refine le_of_eq' ((ideal_hit V x0 uY _ e x false τ i _ fun _ => (tw 0).elim (·.1) fun z => absurd rfl z.1).trans ?_)
      simp only [true_and]
    · cases d
      exact le_of_eq' ((ideal_hit V x0 uY _ e x true τ i _ nofun).trans (by simp))
include V in
/-- If a distinguisher finds x against R for certain, and the ideal execution opens nothing that depends on x, each simulator errs
by at least 1 − 1/|ks|. -/
theorem no_sim (hL : Local Γ) (h : ∀ u, Blinded Γ P l (val u) Safe) (hn : ks.Nodup) {R : Res (SH Pt In HX) (SB (Option K) HY) A C}
    (i : Pt) (T : Prog A C K) (hR : ((guess l i T).out R.sys).E ind = 1) {δ : Rat} (r : Realizes δ R σ (ideal Γ P x0 uY S)) :
    1 - (ks.length : Rat)⁻¹ ≤ δ := by
  have k := r Bool (guess l i T) ind fun b => ⟨ind_nonneg b, ind_le_one b⟩
  have := ideal_guess V x0 uY (σ := σ) hL h hn i T
  rw [hR] at k; grind
end ideal

end Frm.Sum

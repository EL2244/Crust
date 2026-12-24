import Frm.PubRun
namespace Frm.Pub
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb L X O A C A' C' Q Y σ α : Type}

attribute [local irreducible] Dist.bind
section
variable {H B H' B' N D : Type}
def stp (R : Res H B A C) : Step R.σ (H ⊕ A) (B ⊕ C) := R.sys.step
theorem out_stp (R : Res H B A C) (T : Prog (H ⊕ A) (B ⊕ C) α) (g) :
    (T.out R.sys).E g = R.init.E fun s => (T.run (stp R) s).E fun r => g r.1 := E_out _ _ _
theorem stp_inR (R : Res H B A C) (P : Prog A C α) (s : R.σ) (G) : ((inR P).run (stp R) s).E G = (P.run R.adv s).E G := run_inR R P s G
theorem sim_hon (S : Simu A' C' A C) (I : Res H B A C) (t : S.τ) (s : I.σ) (q : H) (G) :
    (stp (S.on I) (t, s) (.inl q)).E G = (I.hon s q).E fun r => G (.inl r.1, (t, r.2)) := by
  refine (E_map _ _ _).trans ?_; exact E_map _ _ _
theorem on_net (π : Proto H' B' N D H B) (R : Res H B A C) (t : π.τ) (s : R.σ) (q : N) (G) :
    (stp (π.on R) (t, s) (.inr (.inl q))).E G = ((π.net t q).run R.hon s).E fun r => G (.inr (.inl r.1.1), (r.1.2, r.2)) := by
  refine (E_map _ _ _).trans ?_; refine (E_map _ _ _).trans ?_; exact E_wrap _ _ _ _ _ _
theorem on_hon (π : Proto H' B' N D H B) (R : Res H B A C) (t : π.τ) (s : R.σ) (q : H') (G) :
    (stp (π.on R) (t, s) (.inl q)).E G = ((π.hon t q).run R.hon s).E fun r => G (.inl r.1.1, (r.1.2, r.2)) :=
  (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem on_low (π : Proto H' B' N D H B) (R : Res H B A C) (t : π.τ) (s : R.σ) (q : A) (G) :
    (stp (π.on R) (t, s) (.inr (.inr q))).E G = (R.adv s q).E fun r => G (.inr (.inr r.1), (t, r.2)) := by
  refine (E_map _ _ _).trans ?_; exact E_map _ _ _
end
def Keeps (st : Step σ Q Y) (J : σ → Prop) (q : Q) : Prop :=
  ∀ s, J s → ∀ f f' : Y × σ → Rat, (∀ a t, J t → f (a, t) ≤ f' (a, t)) → (st s q).E f ≤ (st s q).E f'
theorem run_keeps {st : Step σ Q Y} {J : σ → Prop} (h : ∀ q, Keeps st J q) (T : Prog Q Y α) : ∀ s, J s → ∀ f f' : α × σ → Rat,
    (∀ a t, J t → f (a, t) ≤ f' (a, t)) → (T.run st s).E f ≤ (T.run st s).E f' := by
  induction T with
  | ret x => intro s j f f' k; rw [E_ret, E_ret]; exact k _ _ j
  | ask q k ih => intro s j f f' z; rw [E_ask, E_ask]; exact h q s j _ _ fun a t w => ih a t w f f' z
  | coin d k ih => intro s j f f' z; rw [E_coin, E_coin]; exact E_mono _ fun b => ih b s j f f' z
/-- A bound c on the rest of the run passes back through a call that keeps J. -/
theorem Keeps.le {st : Step σ Q Y} {J : σ → Prop} {q} (h : Keeps st J q) {s} (j : J s) {f : Y × σ → Rat} {c : Rat} (hc : 0 ≤ c)
    (k : ∀ a t, J t → f (a, t) ≤ c) : (st s q).E f ≤ c :=
  Rat.le_trans (h s j f (fun _ => c) k) (E_le_const _ hc fun _ _ => Rat.le_refl)
theorem Keeps.sim {H B : Type} {I : Res H B A C} {J : I.σ → Prop} (h : ∀ a, Keeps I.adv J a) (S : Simu A' C' A C) (a : A') :
    Keeps (stp (S.on I)) (fun s => J s.2) (.inr a) := fun ⟨t, s⟩ j f f' k =>
  le2 ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _)) ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _))
    (run_keeps h _ s j _ _ fun a u w => k _ (a.2, u) w)
theorem Keeps.hon {H B : Type} {I : Res H B A C} {J : I.σ → Prop} {q} (h : Keeps I.hon J q) (S : Simu A' C' A C) :
    Keeps (stp (S.on I)) (fun s => J s.2) (.inl q) := fun ⟨t, s⟩ j f f' k =>
  le2 (sim_hon S I t s q f) (sim_hon S I t s q f') (h s j _ _ fun a u w => k (.inl a) (t, u) w)

/-- The parties of publish, but a party takes the published value from the adversary, once. -/
noncomputable def trusting (Z : Par X O) (B : BoxPar Pt X O) :
    Proto (BH Pt L X O) (BB (Pb × Option O) O) (Pt × Nat × O) Unit (BH Pt (L ⊕ Nat) X O) (BB Pb O) where
  τ := Pt → Nat → Option O
  t0 := fun _ _ => none
  hon := (publish Z B).hon
  net s q := .ret ((), if s q.1 q.2.1 = none then put s q.1 (put (s q.1) q.2.1 (some q.2.2)) else s)
abbrev TQ (Pt L X O : Type) := BH Pt L X O ⊕ ((Pt × Nat × O) ⊕ (BN Pt (L ⊕ Nat) X O ⊕ SA Pt))
abbrev TA (Pt Pb L X O : Type) := BB (Pb × Option O) O ⊕ (Unit ⊕ (BD Pt (L ⊕ Nat) X O ⊕ (Pb ⊕ Bool)))
/-- Give v to i and v' to j, and test that they read the record with these values. -/
noncomputable def twoValues (g : Nat) (W : List Pt) (p : Pb) (i j : Pt) (v v' : O) : Prog (TQ Pt L X O) (TA Pt Pb L X O) Bool :=
  (inR (inR (inR (prep g W)))).bind fun _ => .ask (.inr (.inl (i, g + 1, v))) fun _ => .ask (.inl (.info i (g + 1))) fun a =>
    .ask (.inr (.inl (j, g + 1, v'))) fun _ => .ask (.inl (.info j (g + 1))) fun b =>
      .ret (decide (a = .inl (.pub (some (p, some v))) ∧ b = .inl (.pub (some (p, some v')))))
variable {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {mk : List Pt → Pb} {n g : Nat} {W : List Pt}

theorem trusting_real (Z : Par X O) (B : BoxPar Pt X O) (hg : g < n) (h1 : gen.mass = 1) (hD : ∀ k, gen.Supp k → (D k).mass = 1) {i j}
    (hi : i ∈ W) (hj : j ∈ W) (ij : i ≠ j) (v v' : O) : ((twoValues (L := L) g W (mk W) i j v v').out
      ((trusting Z B).on ((box B).on (stdSrc gen pub D mk n))).sys).E ind = 1 := by
  refine (out_stp _ _ _).trans ((E_map _ _ _).trans ((E_map2 _ _ _ _).trans ((E_congr_supp fun k hk => ?_).trans h1)))
  rw [twoValues, E_run_bind, stp_inR]
  refine (on_inR _ _ _ _ _ _).trans ((on_inR _ _ _ _ _ _).trans ((prep_run (H := fun _ => 1) hg k fun x s h => ?_).trans (hD k hk)))
  have key : ∀ (i : Pt), i ∈ W → ∀ (v : O) (got : Got Pt O) (t : BI Pt Pb L X O), got i (g + 1) = none → Agree t.c (recs pub mk W k x) → ∀ (k' : _ → Prog _ _ Bool) G,
      ((Prog.ask (.inr (.inl (i, g + 1, v))) fun _ => .ask (.inl (.info i (g + 1))) k').run
        (stp ((trusting Z B).on ((box B).on (stdSrc gen pub D mk n)))) (got, (t, s))).E G =
      ((k' (.inl (.pub (some (mk W, some v))))).run (stp ((trusting Z B).on ((box B).on (stdSrc gen pub D mk n))))
        (put got i (put (got i) (g + 1) (some v)), (⟨t.c.keep (g + 1) (mk W, x), t.log, t.allowed⟩, s))).E G := fun i hi v got t e a k' G => by
    refine (E_ask _ _ _ _ _).trans ?_
    refine (on_net _ _ _ _ _ _).trans ?_
    refine (E_ret _ _ _ _).trans ?_
    dsimp only; rw [if_pos e]
    refine (E_ask _ _ _ _ _).trans ((on_hon _ _ _ _ _ _).trans ?_)
    have w : puH (Pb := Pb) (L := L) Z B (put got i (put (got i) (g + 1) (some v))) (.info i (g + 1)) = _ :=
      if_pos (by simp [clear, put])
    refine (congrArg (fun z => Dist.E (Prog.run _ z _) _) w).trans ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ?_))
    refine (Key.box_info B _ _ s i _ _).trans ((Key.E_read1 _ _ _ _ _ _).trans ((h.read hi (.inr rfl) _).trans ?_))
    have z : t.c.keep (g + 1) (mk W, x) (g + 1) = some (mk W, x) := (a.keep (g + 1)).2.1
    simp only [Key.keepO, z, up, recs, Option.map_some]
    rw [show put got i (put (got i) (g + 1) (some v)) i (g + 1) = some v by simp [put]]; rfl
  have a : Agree (fun _ => none) (recs pub mk W k x) := fun _ => .inl rfl
  refine (key i hi v _ ⟨fun _ => none, [], []⟩ rfl a _ _).trans ((key j hj v' _ _ (by simp [put, ij.symm, trusting]) (a.keep (g + 1)).1 _ _).trans ((E_ret _ _ _ _).trans ?_))
  simp [ind]

theorem box_adv_keeps (B : BoxPar Pt X O) (S : Src Pt Pb X A C) (J : Cache Pb X → Prop) (a) :
    Keeps ((box (L := L) B).on S).adv (fun s => J s.1.c) a := fun ⟨t, s⟩ j f f' k => by
  rcases a with (_ | ⟨i, r⟩) | a
  · exact le2 ((E_map _ _ _).trans (Key.box_log B _ t s _)) ((E_map _ _ _).trans (Key.box_log B _ t s _)) (k _ (t, s) j)
  · refine le2 ((E_map _ _ _).trans (Key.box_allow B _ t s i r _)) ((E_map _ _ _).trans (Key.box_allow B _ t s i r _)) ?_
    split
    · exact k _ (⟨t.c, _, _⟩, s) j
    · exact k _ (t, s) j
  · exact le2 (E_map _ _ _) (E_map _ _ _) (E_mono _ fun r => k _ (t, r.2) j)

/-- **The published value must come from a checked opening.** If parties take it from the adversary, two holders read different
public data, and every simulator errs by 1, for F_open on any source. -/
theorem unchecked_fails {δ : Rat} (Z : Par X O) (B : BoxPar Pt X O) (hg : g < n) (h1 : gen.mass = 1) (hD : ∀ k, gen.Supp k → (D k).mass = 1)
    {i j : Pt} (ij : i ≠ j) {v v' : O} (hv : v ≠ v') (S : Src Pt (Pb × Option O) X A C) (σ)
    (h : Realizes δ ((trusting (L := L) Z B).on ((box B).on (stdSrc gen pub D mk n))) σ ((box B).on S)) : 1 ≤ δ := by
  have k := h Bool (twoValues g [i, j] (mk [i, j]) i j v v') ind fun b => by cases b <;> decide
  rw [trusting_real Z B hg h1 hD (by simp) (by simp) ij] at k
  suffices z : ((twoValues g [i, j] (mk [i, j]) i j v v').out (σ.on ((box B).on S)).sys).E ind ≤ 0 by grind
  rw [out_stp]; refine E_le_const _ Rat.le_refl fun s _ => ?_
  rw [twoValues, E_run_bind]; refine E_le_const _ Rat.le_refl fun ⟨_, s⟩ _ => ?_
  rw [E_ask]; refine E_le_const _ Rat.le_refl fun ⟨_, u, t, s⟩ _ => ?_
  refine le2 ((E_ask _ _ _ _ _).trans ((sim_hon σ ((box B).on S) u _ _ _).trans ((Key.box_info B _ t s i _ _).trans (Key.E_read1 _ _ _ _ _ _)))) rfl
    (E_le_const _ Rat.le_refl fun ⟨o, s⟩ _ => ?_)
  dsimp only; rw [E_ask]
  refine ((Keeps.sim (box_adv_keeps B S fun c => (Key.keepO t.c (g + 1) o).1 = some (mk [i, j], some v) →
    (c (g + 1)).map (·.1) = some (mk [i, j], some v)) σ _).le (s := (u, ((⟨(Key.keepO t.c (g + 1) o).2, t.log, t.allowed⟩ : BSt Pt _ L X O), s))) (fun e => ?_) Rat.le_refl fun _ ⟨u, t', s⟩ c => ?_)
  · cases o with
    | none => cases e
    | some x => exact e
  · refine le2 ((E_ask _ _ _ _ _).trans ((sim_hon σ ((box B).on S) u _ _ _).trans ((Key.box_info B _ t' s j _ _).trans (Key.E_read1 _ _ _ _ _ _)))) rfl
      (E_le_const _ Rat.le_refl fun ⟨o', s⟩ _ => le2 (E_ret _ _ _ _) rfl (le_of_eq' (congrArg ind (decide_eq_false fun ⟨a, b⟩ => ?_))))
    have c := c (by injection a with a; injection a)
    have b : (Key.keepO t'.c (g + 1) o').1 = some (mk [i, j], some v') := by injection b with b; injection b
    cases o' with
    | none => cases b
    | some x =>
      have e : (t'.c (g + 1)).isSome = true := by dsimp only at c; cases w : t'.c (g + 1) <;> simp_all
      simp only [Key.keepO, Key.keep_old x e] at b
      dsimp only at c; rw [c] at b; cases b; exact hv rfl

end Frm.Pub

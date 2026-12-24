import Frm.KeyReshMain
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Lean.Grind
variable {Pt Pb L X O A C H B H' B' N D A' C' : Type}

/-- give is passed on only after a touch that succeeded. -/
def flagged (Pt Pb A C : Type) : Simu (MvA Pt ⊕ A) (Option Pb ⊕ C) (MvA Pt ⊕ A) (Option Pb ⊕ C) where
  τ := Bool
  t0 := false
  step b q := match q with
    | .inl (.touch i) => (inL (call (.touch i))).map fun o => (.inl o, b || o.isSome)
    | .inl (.give i) => if b then (inL (call (.give i))).map fun o => (.inl o, b) else .ret (.inl none, b)
    | .inr a => (inR (call a)).map fun c => (.inr c, b)
/-- **S with more holders of the key.** A party marked nw holds record 0 once the adversary gives it, which needs that the
adversary has let an old party read the key (touch). -/
noncomputable def movedT (nw : Pt → Bool) (S : Src Pt Pb X A C) : Src Pt Pb X (MvA Pt ⊕ A) (Option Pb ⊕ C) :=
  (flagged Pt Pb A C).on ((moved nw).on S)

theorem uncommute (π : Proto H' B' N D H B) (S : Simu A' C' A C) (I : Res H B A C) :
    Le 0 ((S.right N D).on (π.on I)) (π.on (S.on I)) := by
  have key : ∀ {β : Type} (P : Prog H B β) (b : S.τ) (c : I.σ) G,
      (P.run (S.on I).hon (b, c)).E G = (P.run I.hon c).E fun r => G (r.1, (b, r.2)) := fun P b c G =>
    Prog.run_map (st := I.hon) (st' := (S.on I).hon) (fun c => (b, c)) (fun s q G => by simp) P c G
  refine Le.of_map' (R := π.on (S.on I)) (R' := (S.right N D).on (π.on I)) (fun s => (s.2.1, (s.1, s.2.2)))
    (fun G => (E_map2 _ _ _ _).trans (by simp only [E_map]; rfl)) (fun ⟨a, b, c⟩ q G => ?_)
    fun ⟨a, b, c⟩ q G => ?_
  · simp only [E_map, E_wrap, key]
  · refine (E_wrap _ _ _ _ _ _).trans ?_
    cases q with
    | inl n =>
      refine (E_run_map _ _ _ _ _).trans ?_
      simp only [E_map, E_wrap, key, inL, call, E_ask, E_ret]
    | inr q =>
      refine (E_run_map _ _ _ _ _).trans ?_
      simp only [E_map, E_wrap]
      exact E_inR (st := (π.on I).adv) (s1 := I.adv) (fun c => (a, c)) (fun s q G => by simp) _ c _

section pieces
variable (J : Res H B (InA Pt L X O A) (InC Pt Pb L X O C))
noncomputable abbrev gd := ((flagged Pt Pb A C).right (BN Pt L X O) (BD Pt L X O)).on J
noncomputable def gA : Step (Bool × J.σ) (InA Pt L X O A) (InC Pt Pb L X O C) := (gd J).adv
variable (b : Bool) (j : J.σ)
theorem pL (n : BN Pt L X O) (F) : ((inL (call n)).run (gA J) (b, j)).E F =
    ((inL (call n)).run J.adv j).E fun r => F (r.1, (b, r.2)) := by
  simp only [inL, call, E_ask]
  refine (E_wrap _ _ _ _ _ _).trans ?_
  simp only [Simu.right, E_run_map, inL, call, E_ask]
  refine E_congr _ fun r => ?_
  obtain ⟨_ | _, _⟩ := r <;> simp [Prog.run, Prog.fail]
  rfl
theorem pA (a : A) (F) : ((inR (inR (call a))).run (gA J) (b, j)).E F =
    ((inR (inR (call a))).run J.adv j).E fun r => F (r.1, (b, r.2)) := by
  simp only [inR, call, E_ask]
  refine (E_wrap _ _ _ _ _ _).trans ?_
  simp only [Simu.right, flagged, Prog.map, Prog.bind, inR, call, E_ask]
  refine E_congr _ fun r => ?_
  obtain ⟨_ | _ | _, _⟩ := r <;> simp [Prog.run, inR, Prog.bind, Prog.fail]
theorem pT (i : Pt) (F) : ((mv (.touch i)).run (gA J) (b, j)).E F =
    ((mv (.touch i)).run J.adv j).E fun r => F (r.1, (b || r.1.isSome, r.2)) := by
  simp only [mv, inR, inL, call, E_ask]
  refine (E_wrap _ _ _ _ _ _).trans ?_
  simp only [Simu.right, flagged, Prog.map, Prog.bind, inR, inL, call, E_ask]
  refine E_congr _ fun r => ?_
  obtain ⟨_ | _ | _, _⟩ := r <;> simp [Prog.run, inR, Prog.bind, Prog.fail]
theorem pG (i : Pt) (F) : ((mv (.give i)).run (gA J) (true, j)).E F =
    ((mv (.give i)).run J.adv j).E fun r => F (r.1, (true, r.2)) := by
  simp only [mv, inR, inL, call, E_ask]
  refine (E_wrap _ _ _ _ _ _).trans ?_
  simp only [Simu.right, flagged, if_true, Prog.map, Prog.bind, inR, inL, call, E_ask]
  refine E_congr _ fun r => ?_
  obtain ⟨_ | _ | _, _⟩ := r <;> simp [Prog.run, inR, Prog.bind, Prog.fail]
end pieces

variable {K : Type} [CommRing K] [Mod K X] [Mod K O]
theorem step_flag (e : Code K X O) (D : Dist X) (cor nw : Pt → Bool) (Q : List Pt → Prop) (hQ : ∀ W, Q W → ∃ j ∈ W, cor j = false)
    (J : Res H B (InA Pt L X O A) (InC Pt Pb L X O C)) (s : RS Pt Pb L X O) (b : Bool) (j : J.σ) (h3 : s.tg ≠ [] → b = true)
    (q : OutA Pt Pb L X O A) (f : (OutC Pt Pb L X O C × RS Pt Pb L X O) × J.σ → Rat)
    (f' : (OutC Pt Pb L X O C × RS Pt Pb L X O) × (Bool × J.σ) → Rat)
    (hf : ∀ x t j b', (t.tg ≠ [] → b' = true) → f ((x, t), j) ≤ f' ((x, t), (b', j))) :
    ((simStep e D cor nw Q s q).run J.adv j).E f ≤ ((simStep e D cor nw Q s q).run (gA J) (b, j)).E f' := by
  have same : ∀ x (t : RS Pt Pb L X O) j b', t.tg = s.tg → (b = true → b' = true) → f ((x, t), j) ≤ f' ((x, t), (b', j)) :=
    fun x t j b' e k => hf _ _ _ _ fun z => k (h3 (e ▸ z))
  rcases q with ⟨i, W | W | ⟨W, p, d⟩⟩ | (((_ | ⟨i, r⟩) | i | a) | _) <;> simp only [simStep]
  · split
    · rw [E_run_bind, E_run_bind, pT]
      refine E_mono _ fun r => ?_
      have k : b = true → (b || r.1.isSome) = true := fun z => by simp [z]
      dsimp only; split
      · split
        · rw [E_ret, E_ret]; exact same _ _ _ _ rfl k
        · rw [E_coin, E_coin]; exact E_mono _ fun d => by rw [E_ret, E_ret]; exact same _ _ _ _ rfl k
      · rw [E_ret, E_ret]; exact same _ _ _ _ rfl k
    · rw [E_ret, E_ret]; exact same _ _ _ _ rfl id
  · split
    · rw [E_run_map, E_run_map, pT]
      refine E_mono _ fun r => ?_
      obtain ⟨_ | p, j'⟩ := r
      · exact same _ _ _ _ rfl fun z => by simp [z]
      · exact hf _ _ _ _ fun _ => by simp
    · rw [E_ret, E_ret]; exact same _ _ _ _ rfl id
  · split
    · next c =>
      obtain ⟨x, hx, hc⟩ := hQ W c.2.2.2.1
      have m := (c.2.2.2.2.1 x hx).resolve_left (by simp [hc])
      obtain rfl : b = true := h3 (List.ne_nil_of_mem m)
      rw [E_run_map, E_run_map, pG]
      exact E_mono _ fun r => same _ _ _ _ rfl id
    · rw [E_ret, E_ret]; exact same _ _ _ _ rfl id
  · rw [E_ret, E_ret]; exact same _ _ _ _ rfl id
  · split
    · rw [E_run_map, E_run_map]
      split
      · rw [E_run_map, E_run_map, pL]; exact E_mono _ fun r => same _ _ _ _ rfl id
      · rw [E_ret, E_ret]; exact same _ _ _ _ rfl id
    · rw [E_ret, E_ret]; exact same _ _ _ _ rfl id
  · rw [E_ret, E_ret]; exact same _ _ _ _ rfl id
  · rw [E_run_map, E_run_map, pA]; exact E_mono _ fun r => same _ _ _ _ rfl id
  · rw [E_ret, E_ret]; exact same _ _ _ _ rfl id

theorem flag_free (e : Code K X O) (D : Dist X) (cor nw : Pt → Bool) (Q : List Pt → Prop) (hQ : ∀ W, Q W → ∃ j ∈ W, cor j = false)
    (J : Res H B (InA Pt L X O A) (InC Pt Pb L X O C)) :
    Le 0 ((simResh e D cor nw Q A C).on J) ((simResh e D cor nw Q A C).on (gd J)) := by
  refine Le.of_sim (fun a b => a.1 = b.1 ∧ a.2 = b.2.2 ∧ (a.1.tg ≠ [] → b.2.1 = true)) (fun f f' hf _ => ?_) ?_ ?_
  · exact le2 (E_map _ _ _) (E_map2 _ _ _ _) (E_mono _ fun s => hf ({}, s) ({}, (false, s)) ⟨rfl, rfl, fun x => absurd rfl x⟩)
  · rintro ⟨s, j⟩ ⟨s', b, j'⟩ q ⟨h1, h2, h3⟩ f f' hf _
    dsimp only at h1 h2 h3; subst h1 h2
    exact le2 (E_map _ _ _) ((E_map _ _ _).trans (E_map (fun r : B × J.σ => (r.1, (b, r.2))) (J.hon j q) _))
      (E_mono _ fun r => hf r.1 (s, r.2) (s, (b, r.2)) ⟨rfl, rfl, h3⟩)
  · rintro ⟨s0, j0⟩ ⟨s', b, j'⟩ q ⟨h1, h2, h0⟩ f f' hf h0'
    dsimp only at h1 h2 h0; subst h1 h2
    refine le2 ((E_wrap _ _ _ _ _ _).trans (E_run_bind _ _ _ _ _)) ((E_wrap _ _ _ _ _ _).trans ((E_run_bind _ _ _ _ _).trans
      (pL J b j0 .log _))) (E_mono _ fun r => ?_)
    obtain ⟨l | _, j⟩ := r
    · exact step_flag e D cor nw Q hQ J (s0.sync K nw l) b j h0 q _ _ fun x t j b' k => hf x (t, j) (t, (b', j)) ⟨rfl, rfl, k⟩
    · exact le2 (E_run_fail _ _ _) (E_run_fail _ _ _) Rat.le_refl

/-- **Resharing keeps the interface of F_open**, on any MPC layer for F_open below: above, new parties hold the key once the
adversary has moved it. -/
theorem reshare_moves {δ : Rat} {A' C' : Type} (e : Code K X O) {D : Dist X} (hD : Flip K D) (p : Pb) (cor nw : Pt → Bool)
    (Q : List Pt → Prop) (hQ : ∀ W, Q W → ∃ j ∈ W, cor j = false) {S : Src Pt Pb X A C}
    {R : Res (BH Pt (RL Pt L X O) X O) (BB Pb O) A' C'} {σ} (h : Realizes δ R σ ((box (linBox K cor Q)).on ((masked D p).on S))) :
    Realizes δ (withResh e cor nw Q R) (((σ.left _ _).right _ _).comp (simResh e D cor nw Q A C))
      ((box (linBox K cor Q)).on (movedT nw S)) :=
  ((h.parL (tags cor)).serial _ (Le.trans0 (Le.trans0 (reshare_realizes e hD p cor nw Q hQ S) (flag_free e D cor nw Q hQ _))
    (Le.simu _ (uncommute _ _ _)))).mono (by grind)
end Frm.Key

import Frm.PreInv
import Frm.SigMain
import Frm.CmaAbs
namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] {S : Sigma K X Y In HX HY}
  {P : Pol Pt} {uY : List HY} {n : Nat} {pr : Rat}

structure J (S : Sigma K X Y In HX HY) (P : Pol Pt) (y : Y) (b : BSt Pt X Y In HX HY) (τ : Table HX HY) : Prop where
  val : ∀ x h, look b.τ x = some h → (∃ r m, x = S.enc y r m ∧ P.Signed true b.appr m) ∨ look τ x = some h
  ext : ∀ x, look b.τ x = none → look τ x = none
  ph : ∀ a m vs, b.ph (a, none) = some (m, vs) → P.Signed true b.appr m
def aft (l : List (Appr Pt In)) : Qy Pt In HX → List (Appr Pt In) | .inl (.approve x) => x :: l | _ => l
abbrev OK (S : Sigma K X Y In HX HY) (P : Pol Pt) (y : Y) (l : List (Appr Pt In)) (r : An Pt X Y In HY × RSt Pt X Y In HX HY) : Prop :=
  J S P y r.2.1 r.2.2 ∧ r.2.1.appr = l

theorem j_hash {y : Y} {b τ} (j : J S P y b τ) (x : HX) (w : HY → An Pt X Y In HY) {f f' : An Pt X Y In HY × RSt Pt X Y In HX HY → Rat}
    (hf : ∀ r, OK S P y b.appr r → f r ≤ f' r) :
    (((hashB b x).map fun r => (w r.1, r.2)).run (lazy uY) τ).E (fun r => f (r.1.1, (r.1.2, r.2))) ≤
      (((hashB b x).map fun r => (w r.1, r.2)).run (lazy uY) τ).E fun r => f' (r.1.1, (r.1.2, r.2)) := by
  rw [E_run_map, E_run_map]
  cases d : look b.τ x with
  | some h => simp only [hashB, d, E_ret]; exact hf _ ⟨j, rfl⟩
  | none =>
    simp only [hashB, d, E_ask, E_ret, E_lazy_none (j.ext x d)]
    refine E_mono _ fun h => hf _ ⟨⟨fun z h' e => ?_, fun z e => ?_, j.ph⟩, rfl⟩
    · have e : (if x = z then some h else look b.τ z) = some h' := e
      by_cases c : x = z
      · rw [if_pos c] at e; exact .inr ((if_pos c).trans e)
      · rw [if_neg c] at e; exact (j.val z h' e).imp id fun v => (if_neg c).trans v
    · have e : (if x = z then some h else look b.τ z) = none := e
      by_cases c : x = z
      · rw [if_pos c] at e; cases e
      · rw [if_neg c] at e; exact (if_neg c).trans (j.ext z e)

theorem j_step {y : Y} {b τ} (j : J S P y b τ) (q : Qy Pt In HX) {f f' : An Pt X Y In HY × RSt Pt X Y In HX HY → Rat}
    (hf : ∀ r, OK S P y (aft b.appr q) r → f r ≤ f' r) : (stR S P uY n y (b, τ) q).E f ≤ (stR S P uY n y (b, τ) q).E f' := by
  rw [r_step, r_step]
  have same : ∀ {b' : BSt Pt X Y In HX HY}, b'.τ = b.τ → b'.appr = b.appr → b'.ph = b.ph → J S P y b' τ := fun h1 h2 h3 =>
    ⟨by rw [h1, h2]; exact j.val, by rw [h1]; exact j.ext, by rw [h2, h3]; exact j.ph⟩
  rcases q with (x | a | i) | (_ | ⟨i, g⟩ | ⟨a, m⟩ | ⟨a, m⟩) | (_ | i | ⟨g, W⟩ | ⟨g, i⟩) | x
  · exact j_hash j x (fun y => .inl (.y y)) hf
  · simp only [implB, E_ret]
    exact hf _ ⟨⟨fun x h e => (j.val x h e).imp (fun ⟨r, m, u, v⟩ => ⟨r, m, u, Pre.signed_cons a v⟩) id, j.ext,
      fun a' m vs e => Pre.signed_cons a (j.ph a' m vs e)⟩, rfl⟩
  · simp only [implB, E_ret]; exact hf _ ⟨j, rfl⟩
  · simp only [implB, E_ret]; exact hf _ ⟨j, rfl⟩
  · simp only [implB]; split <;> simp only [E_ret] <;> exact hf _ ⟨same rfl rfl rfl, rfl⟩
  · simp only [implB]; split
    · next c =>
      simp only [E_ret]
      refine hf _ ⟨⟨j.val, j.ext, fun a' m' vs e => ?_⟩, rfl⟩
      by_cases u : a' = a
      · subst u; cases (put_self _ _ _).symm.trans e; obtain ⟨_, _, _, s, _⟩ := c.2; exact s
      · exact j.ph a' m' vs ((put_ne _ _ (by simp [u])).symm.trans e)
    · simp only [E_ret]; exact hf _ ⟨j, rfl⟩
  · have ph : ∀ {m' vs vs'}, b.ph (a, none) = some (m', vs) → ∀ a' m'' ws, put b.ph (a, none) (some (m', vs')) (a', none) = some (m'', ws) →
        P.Signed true b.appr m'' := fun h a' m'' ws e => by
      by_cases u : a' = a
      · subst u; cases (put_self _ _ _).symm.trans e; exact j.ph _ _ _ h
      · exact j.ph a' _ _ ((put_ne _ _ (by simp [u])).symm.trans e)
    simp only [implB]; split
    · next m' e h _ =>
      simp only [E_coin]
      refine E_mono _ fun d => ?_
      split
      · next c =>
        simp only [E_ret]
        refine hf _ ⟨⟨fun z h' v => ?_, fun z v => ?_, ph h⟩, rfl⟩
        · have v : (if _ = z then some e.1 else look b.τ z) = some h' := v
          split at v
          · next u => exact .inl ⟨_, _, u.symm, j.ph _ _ _ h⟩
          · exact j.val z h' v
        · have v : (if _ = z then some e.1 else look b.τ z) = none := v
          split at v
          · cases v
          · exact j.ext z v
      · simp only [E_run_fail]; exact Rat.le_refl
    · next h _ => simp only [E_ret]; exact hf _ ⟨⟨j.val, j.ext, ph h⟩, rfl⟩
    · simp only [E_ret]; exact hf _ ⟨j, rfl⟩
  · simp only [implB, E_ret]; exact hf _ ⟨j, rfl⟩
  · simp only [implB, E_ret]; exact hf _ ⟨same rfl rfl rfl, rfl⟩
  · simp only [implB]; split
    · split
      · simp only [E_coin, E_ret]; exact E_mono _ fun _ => E_mono _ fun _ => hf _ ⟨same rfl rfl rfl, rfl⟩
      · simp only [E_ret]; exact hf _ ⟨same rfl rfl rfl, rfl⟩
    · simp only [E_ret]; exact hf _ ⟨j, rfl⟩
  · simp only [implB]; split <;> simp only [E_ret] <;> exact hf _ ⟨same rfl rfl rfl, rfl⟩
  · exact j_hash j x (fun y => .inr (.inr (.inr y))) hf

theorem note_eq {σ : Type} (st : Skel.Step σ (Qy Pt In HX) (An Pt X Y In HY)) (l) (s : σ) (q) (G) :
    (wrap note st (l, s) q).E G = (st s q).E fun r => G (r.1, (aft l q, r.2)) := by
  refine (E_wrap _ _ _ _ _ _).trans ((E_ask _ _ _ _ _).trans (E_congr _ fun r => (E_ret _ _ _ _).trans ?_))
  rcases q with (_ | _ | _) | _ <;> rfl

theorem last_le (F : S.Fit pr) {y : Y} {b τ} (j : J S P y b τ) (o : Pt × In × Y × X) :
    ((Ev.last P true S.vf (o, b.appr)).run (stR S P uY n y) (b, τ)).E (fun r => ind (id r.1)) ≤
    ((S.vf (Pt := Unit) (.key y) o.2.1 o.2.2).run (lazy uY) τ).E fun r => ind (id r.1) := by
  have nn : 0 ≤ ((S.vf (Pt := Unit) (.key y) o.2.1 o.2.2).run (lazy uY) τ).E fun r => ind (id r.1) := E_nonneg _ fun _ => ind_nonneg _
  unfold Ev.last
  rw [E_ask, r_step]
  by_cases g : o.1 ∈ b.given
  · simp only [implB, E_ret, g, if_true]
    split
    · simp only [E_ret]; exact nn
    · next c =>
      simp only [Sigma.vf, viaHash, E_ask, r_step, implB, E_run_map, E_ret]
      cases d : look b.τ (S.enc y o.2.2.1 o.2.1) with
      | some h =>
        have : look τ (S.enc y o.2.2.1 o.2.1) = some h := (j.val _ _ d).resolve_left fun ⟨r, m, u, v⟩ => c ((F.inj _ _ _ _ _ u).2 ▸ v)
        simp only [hashB, d, E_ret, E_lazy_some this]; exact Rat.le_refl
      | none => simp only [hashB, d, E_ask, E_ret]; exact Rat.le_refl
  · simp only [implB, E_ret, g, if_false]; exact nn

theorem mid_le_ko (F : S.Fit pr) (T : Prog (Qy Pt In HX) (An Pt X Y In HY) (Pt × In × Y × X)) :
    S.gen.E (fun x => ((game P true S.vf T).run (stR S P uY n (S.φ x)) ({}, [])).E fun r => ind (id r.1)) ≤
      ko S uY (toKo S P uY n T) := by
  refine E_mono _ fun x => ?_
  show _ ≤ (Prog.out _ _).E fun b => ind (id b)
  rw [E_out]
  refine Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm)
  unfold toKo
  rw [Ev.game_last, E_run_bind, E_run_bind, E_run_map]
  refine Rat.le_trans (le_of_eq' (E_run_via note (stR S P uY n (S.φ x)) T [] ({}, []) fun r =>
    ((Ev.last P true S.vf (r.1, r.2.1)).run (stR S P uY n (S.φ x)) r.2.2).E fun r => ind (id r.1))) ?_
  refine Rat.le_trans ?_ (le_of_eq' (E_run_via (implB S P uY n (S.φ x)) (lazy uY) T {} [] fun r =>
    ((S.vf (Pt := Unit) (.key (S.φ x)) r.1.2.1 r.1.2.2).run (lazy uY) r.2.2).E fun r => ind (id r.1)).symm)
  refine run_sim (st' := stR S P uY n (S.φ x)) (fun a b => a.2 = b ∧ a.1 = b.1.appr ∧ J S P (S.φ x) b.1 b.2)
    (fun s s' q h f f' hf _ => ?_) T _ _ ⟨rfl, rfl, fun _ _ h => (by cases h), fun _ _ => rfl, fun _ _ _ h => (by cases h)⟩ _ _
    (fun o t t' h => ?_) fun _ => E_nonneg _ fun _ => ind_nonneg _
  · obtain ⟨l, s⟩ := s; obtain ⟨b, τ⟩ := s'; obtain ⟨rfl, rfl, j⟩ := h
    rw [note_eq]
    exact j_step j q fun r o => hf _ _ _ ⟨rfl, o.2.symm, o.1⟩
  · obtain ⟨l, s⟩ := t; obtain ⟨b, τ⟩ := t'; obtain ⟨rfl, rfl, j⟩ := h
    exact last_le F j o

theorem game_budget {c : Qy Pt In HX → Nat} {z : Nat} (hk : ∀ i, c (.inl (.key i)) = 0) (hh : ∀ x, c (.inl (.hash x)) ≤ z)
    {T : Prog (Qy Pt In HX) (An Pt X Y In HY) (Pt × In × Y × X)} {q : Nat} (h : Budget c T q) : Budget c (game P true S.vf T) (q + z) := by
  have hn : ∀ (l : List (Appr Pt In)) (q : Qy Pt In HX), Budget c (note l q : Prog _ (An Pt X Y In HY) _) (c q) :=
    fun _ _ => ⟨Nat.le_refl _, fun _ => trivial⟩
  rw [Ev.game_last]
  refine Budget.bind (Budget.via hn h _) fun r => ⟨by rw [hk]; omega, fun a => ?_⟩
  rw [hk]
  rcases a with (_ | _ | (_ | (y | _))) | _
  · trivial
  · trivial
  · trivial
  · show Budget c (if P.Signed true r.2 r.1.2.1 then _ else _) _
    split
    · trivial
    · simp only [Sigma.vf, viaHash]
      refine ⟨hh _, fun a => ?_⟩
      rcases a with (_ | _ | _) | _ <;> first | trivial | exact budget_fail _ _
  · show Budget c (if P.Signed true r.2 r.1.2.1 then _ else _) _
    split <;> trivial
  · trivial

/-- **Public presignatures with a seed.** A forgery on the ideal execution, with q_H calls of H and q_S openings, is a key-only
forgery, up to q_S (q_H + 1 + q_S) pr, where pr bounds the probability of each commitment. -/
theorem seeded_ko (F : S.Fit pr) (hY : uY ≠ []) (T : Prog (Qy Pt In HX) (An Pt X Y In HY) (Pt × In × Y × X)) {qH qS : Nat}
    (bH : Budget cH T qH) (bS : Budget cS T qS) :
    forge P true S.vf (idl S (seeded S) P uY even n) T ≤ ko S uY (toKo S P uY n T) + (qS * (qH + 1 + qS) : Nat) * pr := by
  have a := seeded_close (P := P) (n := n) F hY (game P true S.vf T) (game_budget (z := 1) (fun _ => rfl) (fun _ => Nat.le_refl 1) bH)
    (game_budget (z := 0) (fun _ => rfl) (fun _ => Nat.le_refl 0) bS) (test_ind id)
  have b := mid_le_ko (P := P) (uY := uY) (n := n) F T
  have c : forge P true S.vf (idl S (seeded S) P uY even n) T = ((game P true S.vf T).out (idl S (seeded S) P uY even n).sys).E
    fun x => ind (id x) := rfl
  simp only [Nat.add_zero] at a
  grind

end Frm.Sig

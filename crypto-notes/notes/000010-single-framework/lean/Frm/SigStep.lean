import Frm.SigRun
namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (P : Pol Pt) (uY : List HY) (n : Nat) (h0 : HY)
abbrev RSt (Pt X Y In HX HY : Type) := BSt Pt X Y In HX HY × Table HX HY
noncomputable def EL (p : PP Pt X Y In HX HY) (F : LSt Pt X Y In HX HY → Rat) : Rat :=
  (iid (unif S.uX) n).E fun l => F (mkL S p (over p.kn l))
noncomputable def ER (p : PP Pt X Y In HX HY) (F : RSt Pt X Y In HX HY → Rat) : Rat :=
  (iid (unif uY) n).E fun l => F (mkR S p h0 (over p.hk l))
structure Next (p : PP Pt X Y In HX HY) (c : Nat) (e : Rat) (G : An Pt X Y In HY × LSt Pt X Y In HX HY → Rat)
    (G' : An Pt X Y In HY × RSt Pt X Y In HX HY → Rat) : Prop where
  le : ∀ a p', Inv S p' n → p'.x = p.x → p'.b.τ.length ≤ p.b.τ.length + c →
    EL S n p' (fun s => G (a, s)) ≤ ER S uY n h0 p' (fun s => G' (a, s)) + e
  one : ∀ r, G r ≤ 1
  nn : ∀ r, 0 ≤ G' r
  ghost : ∀ a t s τ x, G (a, (t, (s, τ))) = (lazy uY τ x).E fun r => G (a, (t, (s, r.2)))
variable {S P uY n h0} {p : PP Pt X Y In HX HY} {c : Nat} {e : Rat} {G G'} (N : Next S uY n h0 p c e G G') (I : Inv S p n)
def Step (S : Sigma K X Y In HX HY) (P : Pol Pt) (uY : List HY) (n : Nat) (h0 : HY) (p : PP Pt X Y In HX HY) (q : Qy Pt In HX)
    (G : An Pt X Y In HY × LSt Pt X Y In HX HY → Rat) (G' : An Pt X Y In HY × RSt Pt X Y In HX HY → Rat) (z : Rat) : Prop :=
  EL S n p (fun s => (stL S P uY n s q).E G) ≤ ER S uY n h0 p (fun s => (stR S P uY n (S.φ p.x) s q).E G') + z
theorem r_step (y : Y) (b τ q) (F) : (stR S P uY n y (b, τ) q).E F =
    ((implB S P uY n y b q).run (lazy uY) τ).E fun r => F (r.1.1, (r.1.2, r.2)) := E_wrap _ _ _ _ _ _

include N in
theorem det {q} (a) (p' : PP Pt X Y In HX HY) (I' : Inv S p' n) (hx : p'.x = p.x) (hτ : p'.b.τ.length ≤ p.b.τ.length + c)
    (hL : ∀ l : List X, l.length = n → (stL S P uY n (mkL S p (over p.kn l)) q).E G = G (a, mkL S p' (over p'.kn l)))
    (hR : ∀ l : List HY, l.length = n →
      (stR S P uY n (S.φ p.x) (mkR S p h0 (over p.hk l)) q).E G' = G' (a, mkR S p' h0 (over p'.hk l))) :
    Step S P uY n h0 p q G G' e := by
  unfold Step EL ER
  rw [E_congr_supp fun l hl => hL l (iid_length _ _ hl), E_congr_supp fun l hl => hR l (iid_length _ _ hl)]
  exact N.le a p' I' hx hτ

include I in
theorem inv_fl (g : Nat) (hg : ∀ j, g = j + 1 → p.b.sets j ≠ none) (hd : List (Pt × Nat)) (hh : ∀ x ∈ hd, x ∈ p.b.held ∨ x.2 = g) :
    Inv S { p with fl := put p.fl g true, b := { p.b with held := hd } } n := by
  have up : ∀ j, p.fl j = true → put p.fl g true j = true := fun j h => by unfold put; split <;> simp [h]
  refine ⟨I.lt, I.hand, fun j h => ?_, fun i j h => ?_, I.kn, I.idle, fun a m vs h => ?_, I.ext⟩
  · by_cases d : j + 1 = g
    · exact hg j d.symm
    · exact I.fl j (by rw [← put_ne p.fl true d]; exact h)
  · rcases hh _ h with h | h
    · exact up j (I.held i j h)
    · cases h; exact put_self _ _ _
  · obtain ⟨a1, a2, a3, a4⟩ := I.ph a m vs h; exact ⟨up _ a1, up _ a2, up _ a3, a4⟩

include N I
theorem s_approve (a) : Step S P uY n h0 p (.inl (.approve a)) G G' e :=
  det N _ { p with b := { p.b with appr := a :: p.b.appr } } ⟨I.lt, I.hand, I.fl, I.held, I.kn, I.idle, I.ph, I.ext⟩ rfl
    (Nat.le_add_right _ _) (fun _ _ => l_approve ..) fun _ _ => (r_step ..).trans (E_ret _ _ _ _)
theorem s_appr : Step S P uY n h0 p (.inr (.inl .appr)) G G' e :=
  det N _ p I rfl (Nat.le_add_right _ _) (fun _ _ => l_appr ..) fun _ _ => (r_step ..).trans (E_ret _ _ _ _)
theorem s_key (i : Pt) : Step S P uY n h0 p (.inl (.key i)) G G' e := by
  by_cases d : i ∈ p.b.given
  · exact det N _ { p with fl := put p.fl 0 true } (inv_fl I 0 (fun _ h => by cases h) p.b.held fun _ h => .inl h) rfl
      (Nat.le_add_right _ _) (fun _ _ => (l_key ..).trans (if_pos d)) fun _ _ => (r_step ..).trans ((E_ret _ _ _ _).trans (by
        simp only [mkR, d, if_true]; rfl))
  · exact det N _ p I rfl (Nat.le_add_right _ _) (fun _ _ => (l_key ..).trans (if_neg d)) fun _ _ => (r_step ..).trans
      ((E_ret _ _ _ _).trans (by simp only [mkR, d, if_false]))
theorem s_hold (i : Pt) (g : Nat) : Step S P uY n h0 p (.inr (.inl (.hold i g))) G G' e := by
  have hh : ∀ hs, (mkR S p h0 hs).1.has i g ↔ p.b.has i g := fun _ => by cases g <;> exact Iff.rfl
  by_cases d : p.b.has i g
  · have hg : ∀ j, g = j + 1 → p.b.sets j ≠ none := fun j e => by subst e; exact I.hand j i d
    have hz : (List.replicate n (0 : X)).length = n := by simp
    refine det N (.inr (.inl (.pub (some (pubL S p (over p.kn (List.replicate n 0)) g)))))
      { p with fl := put p.fl g true, b := { p.b with held := (i, g) :: p.b.held } }
      (inv_fl I g hg _ fun x h => (List.mem_cons.1 h).elim (fun e => .inr (e ▸ rfl)) .inl) rfl (Nat.le_add_right _ _)
      (fun l hl => (l_hold ..).trans ((if_pos d).trans ?_)) fun l _ => (r_step ..).trans ?_
    · rw [pub_eq I hl h0 [] g hg, pub_eq I hz h0 [] g hg]
    · rw [pub_eq I hz h0 (over p.hk l) g hg]; exact (run_eq (if_pos ((hh _).2 d)) _ _).trans (E_ret _ _ _ _)
  · refine det N _ p I rfl (Nat.le_add_right _ _) (fun _ _ => (l_hold ..).trans (if_neg d)) fun l _ => (r_step ..).trans ?_
    exact (run_eq (if_neg fun x => d ((hh _).1 x)) _ _).trans (E_ret _ _ _ _)
theorem s_bind (a : Nat) (m : In) : Step S P uY n h0 p (.inr (.inl (.bind a m))) G G' e := by
  by_cases d : p.b.ph (a, none) = none ∧ p.b.Ready P a m
  · obtain ⟨W, -, -, -, i, -, hd⟩ := d.2
    refine det N _ { p with b := { p.b with ph := put p.b.ph (a, none) (some (m, [])) } }
      ⟨I.lt, I.hand, I.fl, I.held, I.kn, fun a' h => I.idle a' fun m' x r e' => ?_, fun a' m' vs h => ?_, I.ext⟩ rfl (Nat.le_add_right _ _)
      (fun _ _ => (l_bind ..).trans (if_pos ⟨d.1, (ready_iff I P _ p.b rfl rfl rfl a m).2 d.2⟩)) fun l _ => (r_step ..).trans ?_
    · by_cases c : a' = a
      · subst c; rw [d.1] at e'; cases e'
      · exact h m' x r ((put_ne _ _ (by simp [c])).trans e')
    · by_cases c : a' = a
      · subst c
        cases (put_self _ _ _).symm.trans h
        exact ⟨I.held i _ (hd _ (by simp)), I.held i _ (hd _ (by simp)), I.held i _ (hd _ (by simp)), fun _ _ h => by cases h⟩
      · exact I.ph a' m' vs ((put_ne _ _ (by simp [c])).symm.trans h)
    · simp only [implB]; rw [if_pos (by exact d)]; exact E_ret _ _ _ _
  · refine det N _ p I rfl (Nat.le_add_right _ _) (fun _ _ => (l_bind ..).trans
      (if_neg fun x => d ⟨x.1, (ready_iff I P _ p.b rfl rfl rfl a m).1 x.2⟩)) fun l _ => (r_step ..).trans ?_
    simp only [implB]; rw [if_neg (by exact d)]; exact E_ret _ _ _ _
theorem s_pub : Step S P uY n h0 p (.inr (.inr (.inl .pub))) G G' e :=
  det N (.inr (.inr (.inl (some (S.φ p.x))))) p I rfl (Nat.le_add_right _ _) (fun _ _ => (l_src ..).trans (by simp only [src, E_pure]; rfl)) fun _ _ => (r_step ..).trans (E_ret _ _ _ _)
theorem s_give (i : Pt) : Step S P uY n h0 p (.inr (.inr (.inl (.give i)))) G G' e :=
  det N (.inr (.inr (.inl none))) { p with b := { p.b with given := i :: p.b.given } } ⟨I.lt, I.hand, I.fl, I.held, I.kn, I.idle, I.ph, I.ext⟩ rfl
    (Nat.le_add_right _ _) (fun _ _ => (l_src ..).trans (by simp only [src, E_pure]; rfl)) fun _ _ => (r_step ..).trans (E_ret _ _ _ _)
theorem s_hand (g : Nat) (i : Pt) : Step S P uY n h0 p (.inr (.inr (.inl (.hand g i)))) G G' e := by
  by_cases d : ∃ W, p.b.sets g = some W ∧ i ∈ W
  · refine det N (.inr (.inr (.inl none))) { p with b := { p.b with hand := (g, i) :: p.b.hand } }
      ⟨I.lt, fun g' i' h => ?_, I.fl, I.held, I.kn, I.idle, I.ph, I.ext⟩ rfl (Nat.le_add_right _ _)
      (fun _ _ => (l_src ..).trans ?_) fun _ _ => (r_step ..).trans ?_
    · rcases List.mem_cons.1 h with h | h
      · cases h; obtain ⟨W, e, -⟩ := d; exact fun x => by cases e.symm.trans x
      · exact I.hand _ _ h
    · simp only [src, E_pure, mkL, d, if_true]; rfl
    · simp only [implB]; rw [if_pos (by exact d)]; exact E_ret _ _ _ _
  · refine det N (.inr (.inr (.inl none))) p I rfl (Nat.le_add_right _ _)
      (fun _ _ => (l_src ..).trans ?_) fun _ _ => (r_step ..).trans ?_
    · simp only [src, E_pure, mkL, d, if_false]
    · simp only [implB]; rw [if_neg (by exact d)]; exact E_ret _ _ _ _

theorem s_hash (hc : 1 ≤ c) {q} (x : HX) (w : HY → An Pt X Y In HY)
    (hL : ∀ ks, (stL S P uY n (mkL S p ks) q).E G = (lazy uY p.b.τ x).E fun r => G (w r.1, mkL S { p with b := { p.b with τ := r.2 } } ks))
    (hR : ∀ b, implB S P uY n (S.φ p.x) b q = (hashB b x).map fun r => (w r.1, r.2)) (hY : uY ≠ []) : Step S P uY n h0 p q G G' e := by
  cases d : look p.b.τ x with
  | some h =>
    refine det N (w h) p I rfl (Nat.le_add_right _ _) (fun _ _ => (hL _).trans (E_lazy_some d _)) fun l _ => (r_step ..).trans ?_
    rw [hR, E_run_map]; simp only [hashB, mkR, d]; exact E_ret _ _ _ _
  | none =>
    let p' : HY → PP Pt X Y In HX HY := fun h => { p with b := { p.b with τ := (x, h) :: p.b.τ }, τe := (x, h) :: p.τe }
    have I' : ∀ h, Inv S (p' h) n := fun h => by
      refine ⟨I.lt, I.hand, I.fl, I.held, I.kn, I.idle, fun a m vs e => ?_, fun z e => ?_⟩
      · obtain ⟨a1, a2, a3, a4⟩ := I.ph a m vs e
        refine ⟨a1, a2, a3, fun d' r e' => ?_⟩
        obtain ⟨k, h', b1, b2, b3, b4⟩ := a4 d' r e'
        refine ⟨k, h', b1, b2, b3, ?_⟩
        show (if x = _ then _ else _) = _
        rw [if_neg fun c => by rw [← c, d] at b4; cases b4]; exact b4
      · show (if x = z then _ else _) = _
        have e : (if x = z then some h else look p.b.τ z) = none := e
        by_cases c : x = z
        · rw [if_pos c] at e; cases e
        · rw [if_neg c] at e ⊢; exact I.ext z e
    unfold Step EL ER
    rw [E_congr _ fun l => (hL _).trans (E_lazy_none d _), E_comm]
    have : ∀ l, (stR S P uY n (S.φ p.x) (mkR S p h0 (over p.hk l)) q).E G' =
        (unif uY).E fun h => G' (w h, mkR S (p' h) h0 (over p.hk l)) := fun l => by
      refine (r_step ..).trans ?_
      rw [hR, E_run_map]; simp only [hashB, mkR, d]
      exact (E_ask _ _ _ _ _).trans ((E_lazy_none (I.ext x d) _).trans (E_congr _ fun h => E_ret _ _ _ _))
    rw [E_congr _ this, E_comm (iid _ n)]
    refine Rat.le_trans (E_mono _ fun h => N.le (w h) (p' h) (I' h) rfl (by show p.b.τ.length + 1 ≤ _; omega)) (le_of_eq' ?_)
    rw [E_add, E_const, mass_unif hY, Rat.one_mul]; rfl

end Frm.Sig

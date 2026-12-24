import Frm.KeyReshBadB
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std
variable {Pt Pb L X O K : Type} [CommRing K] [Mod K X] [Mod K O]

abbrev OA (Pt Pb L X O : Type) := OutA Pt Pb L X O (SA Pt)
abbrev OC (Pt Pb L X O : Type) := OutC Pt Pb L X O (Pb ⊕ Bool)
def giveKey (i : Pt) : OA Pt Pb L X O := .inr (.inl (.inr (.inr (.give i))))
def giveMask (i : Pt) : OA Pt Pb L X O := .inr (.inl (.inr (.inl i)))
/-- Party i opens key minus mask among W. The adversary reads the value d in the log and names f d. -/
def peek (e : Code K X O) (f : X → O) (i : Pt) (W : List Pt) : Prog (OA Pt Pb L X O) (OC Pt Pb L X O) O :=
  .ask (giveKey i) fun _ => .ask (giveMask i) fun _ => .ask (.inl (i, .deal W)) fun _ => .ask (.inr (.inl (.inl .log))) fun a =>
    .ret (match a with | .inr (.inl (.inl (.log (x :: _)))) => f (e.dec x.2.2) | _ => 0)
/-- The parties in l get the key and request r, and then r is delivered to i. -/
def openBy (i : Pt) (r : Req Pt L X O) : List Pt → Prog (BH Pt L X O ⊕ OA Pt Pb L X O) (BB Pb O ⊕ OC Pt Pb L X O) Unit
  | [] => .ask (.inr (.inr (.inl (.inl (.allow i (tr false r)))))) fun _ => .ret ()
  | j :: l => .ask (.inr (giveKey j)) fun _ => .ask (.inl (.opn j r)) fun _ => openBy i r l

variable (e : Code K X O) (D : Dist X) (p' : Pb) (cor nw : Pt → Bool) (Q : List Pt → Prop)
  (gen : Dist X) (pub : X → Pb) (E : X → Dist X) (mk : List Pt → Pb) (n : Nat)
theorem std_key (m) (s : SSt Pt X) {j} (h : j ∈ s.given) (F) :
    (loH D p' (stdSrc gen pub E mk n) (m, s) (j, 0 + 1)).E F = F (some (pub s.k, s.k), (m, s)) :=
  (lo_src ..).trans ((E_pure _ _).trans (by simp only [if_pos h]))
theorem re_give (ps) (b : BSt Pt Pb (RL Pt L X O) X O) (m) (s : SSt Pt X) (tg j F) :
    (reA e D p' cor nw Q (stdSrc gen pub E mk n) (ps, ((b, (m, s)), tg)) (giveKey j)).E F =
      F (.inr (.inl (.inr (.inr (.inr true)))), (ps, ((b, (m, { s with given := j :: s.given })), tg))) :=
  (re_src ..).trans (E_pure _ _)

theorem open_run {i : Pt} {r : Req Pt L X O} (hG : r.G = [0]) (hl : Lin K r.G r.fn) (hQ : Q r.W) (hi : i ∈ r.W) (hc : cor i = false)
    (ho : ∀ j ∈ r.W, cor j = false → nw j = false) (ps m tg) (k : X) (F) (a : Rat) (l : List Pt) (sub : ∀ j ∈ l, j ∈ r.W) :
    ∀ (b : BSt Pt Pb (RL Pt L X O) X O) (s : SSt Pt X), s.k = k → i ∈ s.given → b.c 1 = some (pub k, k) →
      (∀ j ∈ r.W, cor j = false → j ∈ l ∨ b.Asked j (tr false r)) →
      (∀ (b' : BSt Pt Pb (RL Pt L X O) X O) (s' : SSt Pt X), s'.k = k → i ∈ s'.given → b'.c 1 = some (pub k, k) →
        (i, tr false r) ∈ b'.allowed → F ((), (ps, ((b', (m, s')), tg))) = a) →
      ((openBy i r l).run (reS e D p' cor nw Q (stdSrc gen pub E mk n)) (ps, ((b, (m, s)), tg))).E F = a := by
  induction l with
  | nil =>
    intro b s h1 h2 h3 h4 hf
    have k : ∀ j ∈ r.W, cor j = false → b.Asked j (tr false r) := fun j x y => (h4 j x y).resolve_left nofun
    refine (E_ask ..).trans ((reS_r ..).trans ((re_allow _ _ _ _ _ _ _ _ _ _ _ _ ⟨k i hi hc, k⟩ _).trans ((E_ret ..).trans ?_)))
    exact hf _ _ h1 h2 h3 List.mem_cons_self
  | cons j l ih =>
    intro b s h1 h2 h3 h4 hf
    have ih := ih fun x y => sub x (List.mem_cons_of_mem _ y)
    refine (E_ask ..).trans ((reS_r ..).trans ((re_give ..).trans ((E_ask ..).trans ?_)))
    by_cases c : cor j = false
    · have w := sub j List.mem_cons_self
      refine (re_opn _ _ _ _ _ _ _ _ (ho j w c) _ ⟨c, w, hQ, hl⟩ _).trans ((box_opn ..).trans ((if_pos ⟨c, w, hQ, tr_lin hl⟩).trans ?_))
      rw [show (tr false r).G = [0 + 1] by simp [tr, hG, up]]
      refine (E_readAll_cons ..).trans ((std_key D p' gen pub E mk n _ _ List.mem_cons_self _).trans ?_)
      have ks : ∀ y, b.c.keep (0 + 1) y = b.c := fun y => keep_same _ (by rw [h3]; rfl)
      simp only [keepO, ks, h3, Option.map_some, Option.isSome_some, if_true, readAll, E_ret]
      refine ih _ _ h1 (List.mem_cons_of_mem _ h2) h3 (fun x y z => ?_) hf
      rcases h4 x y z with u | ⟨v, u⟩
      · rcases List.mem_cons.1 u with rfl | u
        · exact .inr ⟨_, List.mem_cons_self⟩
        · exact .inl u
      · exact .inr ⟨v, List.mem_cons_of_mem _ u⟩
    · refine (re_refused _ _ _ _ _ _ _ _ _ c _).trans ?_
      exact ih _ _ h1 (List.mem_cons_of_mem _ h2) h3 (fun x y z => (h4 x y z).imp_left fun u =>
        (List.mem_cons.1 u).resolve_left fun (v : x = j) => c (v ▸ z)) hf

theorem peek_wins (hg : gen.mass = 1) (hD : D.mass = 1) {f : X → O} (hf : ∀ a b (r : K), f (a + Mod.smul r b) = f a + Mod.smul r (f b))
    (h0 : ∀ x, D.Supp x → f x = 0) {W : List Pt} (hQ : Q W) {i : Pt} (hi : i ∈ W) (hc : cor i = false)
    (ho : ∀ j ∈ W, cor j = false → nw j = false) (l : L) :
    Ev.pr (resh e D p' cor nw Q (stdSrc gen pub E mk n) L)
      (guess (peek e f i W) (openBy i ⟨l, W, [0], fun v => f (v 0)⟩ W) i ⟨l, W, [0], fun v => f (v 0)⟩) = 1 := by
  have o := ho i hi hc
  refine (re_out ..).trans ((E_map (fun k : X => ({ k := k } : SSt Pt X)) gen _).trans (Eq.trans (E_congr _ fun k => ?_) hg))
  refine (E_run_bind ..).trans ((reS_inR ..).trans ((E_ask ..).trans ((re_give ..).trans ((E_ask ..).trans ((re_mask ..).trans
    ((E_ask ..).trans ((re_deal _ _ _ _ _ _ _ _ o _ hc _ _).trans ((box_opn ..).trans ?_))))))))
  refine (if_pos ⟨hc, hi, hQ, rq_lin e W⟩).trans ((E_readAll_cons _ _ _ _ _ _ _).trans ?_)
  refine (std_key D p' gen pub E mk n _ _ List.mem_cons_self _).trans ?_
  have k1 : ∀ y : Pb × X, Cache.keep (fun _ => none) 1 y 1 = some y := fun y => by simp [Cache.keep, put]
  simp only [keepO, k1, Option.map_some, Option.isSome_some, if_true]
  refine (E_readAll_cons ..).trans ((lo_none _ _ _ _ _ _ List.mem_cons_self _).trans ?_)
  refine Eq.trans (E_congr_supp fun x hx => ?_) hD
  have k0 : ((Cache.keep (fun _ => none) 1 (pub k, k)).keep 0 (p', x)) 0 = some (p', x) := by simp [Cache.keep, put]
  have k2 : ((Cache.keep (fun _ => none) 1 (pub k, k)).keep 0 (p', x)) 1 = some (pub k, k) := by simp [Cache.keep, put]
  simp only [keepO, k0, Option.map_some, Option.isSome_some, if_true, readAll, E_ret]
  refine (E_ask ..).trans ((re_log ..).trans ((E_ret ..).trans ((E_run_bind ..).trans ?_)))
  refine open_run e D p' cor nw Q gen pub E mk n rfl ⟨fun a b r => hf _ _ r, fun a b h => congrArg f (h 0 (by simp))⟩ hQ hi hc ho
    _ _ _ k _ 1 W (fun _ x => x) _ _ rfl List.mem_cons_self k2 (fun j x _ => .inl x) fun b s h1 h2 h3 h4 => ?_
  have ks : ∀ y, b.c.keep (0 + 1) y = b.c := fun y => keep_same _ (by rw [h3]; rfl)
  refine (E_ask ..).trans ((re_info _ _ _ _ _ _ _ _ o _ _ _).trans ((box_info ..).trans ((E_read1 ..).trans
    ((std_key D p' gen pub E mk n _ _ h2 _).trans ?_))))
  simp only [keepO, ks, h3, Option.map_some]
  refine (E_ask ..).trans ((re_get _ _ _ _ _ _ _ _ _ o h4 _ _).trans ((E_ret ..).trans ?_))
  have v : f (sub K k x) = f k := by unfold sub; rw [hf, h0 x hx, Lss.smul_zero, add_zero K]
  simp [Cache.val, h3, rq, k0, k2, e.dec_enc, v]

theorem unif_inj {α β : Type} {u : List α} (hn : u.Nodup) {f : α → β} (hf : ∀ a ∈ u, ∀ b ∈ u, f a = f b → a = b) (y : β) :
    (unif u).Pr (fun x => decide (f x = y)) ≤ (u.length : Rat)⁻¹ := by
  have nn : (0 : Rat) ≤ (u.length : Rat)⁻¹ := inv_nonneg' Rat.natCast_nonneg
  unfold Pr
  by_cases c : ∃ x0 ∈ u, f x0 = y
  · obtain ⟨x0, m, rfl⟩ := c
    rw [E_unif, lsum_congr (g := fun d => if x0 = d then 1 else 0) fun d md => ?_, lsum_ite_eq hn m fun _ => 1, Rat.mul_one]
    · exact Rat.le_refl
    · by_cases e : x0 = d
      · subst e; simp [ind]
      · rw [if_neg e]; exact congrArg ind (decide_eq_false fun v => e (hf _ md _ m v).symm)
  · exact E_le_const _ nn fun d m => Rat.le_trans (le_of_eq' (congrArg ind (decide_eq_false fun v => c ⟨d, supp_unif m, v⟩))) nn

end Frm.Key

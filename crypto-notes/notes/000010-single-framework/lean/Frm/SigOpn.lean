import Frm.SigNew
namespace Frm.Sig
open Skel Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] {S : Sigma K X Y In HX HY}
  {P : Pol Pt} {uY : List HY} {n : Nat} {h0 : HY} {p : PP Pt X Y In HX HY} {c : Nat} {e pr : Rat} {G G'}

theorem ar1 {x y e z : Rat} (h : x ≤ y + e) (hz : 0 ≤ z) : x ≤ y + (e + z) := by grind
theorem pubL_even {a : Nat} {k : X} {kn : Nat → Option X} (hk : kn (2 * a) = some k) {l : List X} (hl : 2 * a < l.length) :
    pubL S p (over kn l) (2 * a + 1) = .slot ((p.b.sets (2 * a)).getD []) (some (S.φ k)) := by
  simp only [pubL, shown]; rw [if_pos (by simp [even]), over_get 0 hk hl]

theorem s_seed (N : Next S uY n h0 p c e G G') (I : Inv S p n) (F : S.Fit pr) (hY : uY ≠ []) (hc : 1 ≤ c) (he : 0 ≤ e)
    {a : Nat} {m : In} (m0 : In) (h : p.b.ph (a, none) = some (m, [])) :
    Step S P uY n h0 p (.inr (.inl (.opn a m0))) G G' (e + p.b.τ.length * pr) := by
  obtain ⟨f0, f1, f2, -⟩ := I.ph a m _ h
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 fun x => I.fl _ f1 ((I.kn a).1 x)
  obtain ⟨d0, e0⟩ := I.idle a fun _ _ _ x => by cases h.symm.trans x
  have hn : 2 * a + 1 < n := I.lt _ (I.fl _ f2)
  let pt : X → HX := fun d => S.enc (S.φ p.x) (S.φ k + S.φ d) m
  let q : X → Table HX HY → HY → PP Pt X Y In HX HY := fun d τ y =>
    { p with kn := put p.kn (2 * a + 1) (some d), hk := put p.hk a (some y),
             b := { p.b with τ := τ, ph := put p.b.ph (a, none) (some (m, [(0, d)])) } }
  let an : X → An Pt X Y In HY := fun d => .inr (.inl (.val (some (0, d))))
  have Iq : ∀ d y, look p.b.τ (pt d) = none → Inv S (q d ((pt d, y) :: p.b.τ) y) n := fun d y fr => by
    refine ⟨I.lt, I.hand, I.fl, I.held, fun a' => ?_, fun a' x => ?_, fun a' m' vs x => ?_, fun z x => ?_⟩
    · show put _ _ _ _ = none ↔ _
      rw [put_ne _ _ (by omega)]; exact I.kn a'
    · have ne : a' ≠ a := fun w => x m (0, d) [] (w ▸ put_self _ _ _)
      have := I.idle a' fun m' d' r w => x m' d' r ((put_ne _ _ (by simp [ne])).trans w)
      exact ⟨(put_ne _ _ (by omega)).trans this.1, (put_ne _ _ ne).trans this.2⟩
    · by_cases w : a' = a
      · subst w
        cases (put_self _ _ _).symm.trans x
        refine ⟨f0, f1, f2, fun d' r w => ?_⟩
        cases w
        exact ⟨k, y, (put_ne _ _ (by omega)).trans hk, put_self _ _ _, put_self _ _ _, if_pos rfl⟩
      · obtain ⟨a1, a2, a3, a4⟩ := I.ph a' m' vs ((put_ne _ _ (by simp [w])).symm.trans x)
        refine ⟨a1, a2, a3, fun d' r v => ?_⟩
        obtain ⟨k', y', b1, b2, b3, b4⟩ := a4 d' r v
        refine ⟨k', y', (put_ne _ _ (by omega)).trans b1, (put_ne _ _ (by omega)).trans b2, (put_ne _ _ w).trans b3, ?_⟩
        exact (if_neg fun u => by rw [← u, fr] at b4; cases b4).trans b4
    · have x : (if pt d = z then some y else look p.b.τ z) = none := x
      refine I.ext z ?_
      by_cases w : pt d = z
      · rw [if_pos w] at x; cases x
      · rwa [if_neg w] at x
  have L : EL S n p (fun s => (stL S P uY n s (.inr (.inl (.opn a m0)))).E G) =
      (unif S.uX).E fun d => EL S n (q d p.b.τ h0) fun s => G (an d, s) := by
    unfold EL
    rw [resample (mass_unif F.ne) hn d0 fun ks => (stL S P uY n (mkL S p ks) _).E G]
    refine E_congr _ fun d => E_congr_supp fun l hl => (l_opn S P uY n p _ G a m0 m [] h f0 f1 f2).trans ((E_ret _ _ _ _).trans ?_)
    show G (.inr (.inl (.val (some (0, (cacheL S p _).val 0 (2 * a + 2))))), mkL S { p with b :=
      { p.b with τ := p.b.τ, ph := put p.b.ph (a, none) (some (m, [(0, (cacheL S p _).val 0 (2 * a + 2))])) } } _) = _
    rw [val_eq S p _ f2]; simp only [valL]; rw [over_get 0 (put_self _ _ _) (iid_length _ _ hl ▸ hn)]; rfl
  have R : ER S uY n h0 p (fun s => (stR S P uY n (S.φ p.x) s (.inr (.inl (.opn a m0)))).E G') =
      (unif S.uX).E fun d => if look p.b.τ (pt d) = none then
        (unif uY).E fun y => ER S uY n h0 (q d ((pt d, y) :: p.b.τ) y) fun s => G' (an d, s) else 0 := by
    unfold ER
    rw [resample (mass_unif hY) (show a < n by omega) e0 fun hs => (stR S P uY n (S.φ p.x) (mkR S p h0 hs) _).E G']
    have : ∀ y l, (iid (unif uY) n).Supp l → (stR S P uY n (S.φ p.x) (mkR S p h0 (over (put p.hk a (some y)) l))
        (.inr (.inl (.opn a m0)))).E G' = (unif S.uX).E fun d => if look p.b.τ (pt d) = none then
          G' (an d, mkR S (q d ((pt d, y) :: p.b.τ) y) h0 (over (put p.hk a (some y)) l)) else 0 := fun y l hl => by
      have e1 : kR S p h0 (over (put p.hk a (some y)) l) a = some (y, k + smul (S.chal y) p.x) := by
        simp only [kR, hk, over_get h0 (put_self p.hk a (some y)) (iid_length _ _ hl ▸ (show a < n by omega)), Option.map_some]
      refine (r_step ..).trans ?_
      simp only [implB, h, e1, com_eq]
      refine (E_coin _ _ _ _ _).trans (E_congr _ fun d => ?_)
      by_cases w : look p.b.τ (pt d) = none
      · rw [if_pos w, if_pos w]
        refine (E_ret _ _ _ _).trans (congrArg (fun z => G' (an d, ({ (q d ((pt d, y) :: p.b.τ) y).b with k := z }, p.τe))) ?_)
        funext j; simp only [kR, q]; rw [put_ne p.kn _ (show 2 * j ≠ 2 * a + 1 by omega)]
      · rw [if_neg w, if_neg w]; exact E_run_fail _ _ _
    rw [E_congr _ fun y => (E_congr_supp (this y)).trans (E_comm _ _ _), E_comm]
    refine E_congr _ fun d => ?_
    split
    · rfl
    · rw [E_congr _ fun _ => E_zero _, E_zero]
  unfold Step
  rw [L, R]
  have key : ∀ d, EL S n (q d p.b.τ h0) (fun s => G (an d, s)) ≤ ((if look p.b.τ (pt d) = none then
      (unif uY).E fun y => ER S uY n h0 (q d ((pt d, y) :: p.b.τ) y) fun s => G' (an d, s) else 0) + e) +
        if look p.b.τ (pt d) = none then 0 else 1 := fun d => by
    by_cases w : look p.b.τ (pt d) = none
    · rw [if_pos w, if_pos w, Rat.add_zero]
      have : EL S n (q d p.b.τ h0) (fun s => G (an d, s)) =
          (unif uY).E fun y => EL S n (q d ((pt d, y) :: p.b.τ) y) fun s => G (an d, s) :=
        (E_congr _ fun l => (N.ghost _ _ _ _ (pt d)).trans (E_lazy_none w _)).trans (E_comm _ _ _)
      rw [this]
      refine Rat.le_trans (E_mono _ fun y => N.le _ _ (Iq d y w) rfl (by show p.b.τ.length + 1 ≤ _; omega)) (le_of_eq' ?_)
      rw [E_add, E_const, mass_unif hY, Rat.one_mul]
    · rw [if_neg w, if_neg w]
      have : EL S n (q d p.b.τ h0) (fun s => G (an d, s)) ≤ 1 := E_le_const _ (by decide) fun _ _ => N.one _
      grind
  refine Rat.le_trans (E_mono _ key) ?_
  have := hit_le F (S.φ p.x) (S.φ k) m p.b.τ
  rw [E_add, E_add, E_const, mass_unif F.ne, Rat.one_mul]
  grind

theorem s_opn (N : Next S uY n h0 p c e G G') (I : Inv S p n) (F : S.Fit pr) (hY : uY ≠ []) (hc : 1 ≤ c) (he : 0 ≤ e)
    (hp : 0 ≤ pr) (a : Nat) (m0 : In) : Step S P uY n h0 p (.inr (.inl (.opn a m0))) G G' (e + p.b.τ.length * pr) := by
  have z : (0 : Rat) ≤ p.b.τ.length * pr := Rat.mul_nonneg (Rat.natCast_nonneg) hp
  cases h : p.b.ph (a, none) with
  | none =>
    refine ar1 (det N _ p I rfl (Nat.le_add_right _ _) (fun _ _ => l_opn_none S P uY n p _ G a m0 h) fun l _ => (r_step ..).trans ?_) z
    simp only [implB, h]; exact E_ret _ _ _ _
  | some x =>
    obtain ⟨m, vs⟩ := x
    obtain ⟨f0, f1, f2, a4⟩ := I.ph a m vs h
    have hn : 2 * a + 1 < n := I.lt _ (I.fl _ f2)
    match vs, h, a4 with
    | [], h, _ => exact s_seed N I F hY hc he m0 h
    | [d], h, a4 =>
      obtain ⟨k, y, b1, b2, b3, b4⟩ := a4 d [] rfl
      let v : Y × X := (0, k + smul (S.chal y) p.x + d.2)
      refine ar1 (det N (.inr (.inl (.val (some v)))) { p with b := { p.b with ph := put p.b.ph (a, none) (some (m, [d, v])) } }
        ⟨I.lt, I.hand, I.fl, I.held, I.kn, fun a' x => I.idle a' fun m' d' r w => ?_, fun a' m' vs x => ?_, I.ext⟩ rfl
        (Nat.le_add_right _ _) (fun l hl => (l_opn S P uY n p _ G a m0 m _ h f0 f1 f2).trans ?_) fun l hl => (r_step ..).trans ?_) z
      · by_cases u : a' = a
        · exact x m d [v] (u ▸ put_self _ _ _)
        · exact x m' d' r ((put_ne _ _ (by simp [u])).trans w)
      · by_cases u : a' = a
        · subst u
          cases (put_self _ _ _).symm.trans x
          exact ⟨f0, f1, f2, fun _ _ w => by cases w; exact ⟨k, y, b1, b2, b3, b4⟩⟩
        · exact I.ph a' m' vs ((put_ne _ _ (by simp [u])).symm.trans x)
      · rw [pubL_even b1 (by omega)]
        refine (E_ask _ _ _ _ _).trans ((E_lazy_some b4 _).trans ((E_ret _ _ _ _).trans ?_))
        have : (((0 : Y), (cacheL S p (over p.kn l)).val 0 (2 * a + 1) + (cacheL S p (over p.kn l)).val 0 (2 * a + 2) +
            smul (S.chal y) ((cacheL S p (over p.kn l)).val 0 0)) : Y × X) = v := by
          rw [val_eq S p _ f0, val_eq S p _ f1, val_eq S p _ f2]; simp only [valL]
          rw [over_get 0 b1 (by omega), over_get 0 b2 (by omega), swap3 (K := K)]
        exact congrArg (fun u => G (.inr (.inl (.val (some u))), mkL S { p with b :=
          { p.b with ph := put p.b.ph (a, none) (some (m, [d, u])) } } (over p.kn l))) this
      · have e1 : kR S p h0 (over p.hk l) a = some (y, k + smul (S.chal y) p.x) := by
          simp only [kR, b1, over_get h0 b3 (show a < l.length by omega), Option.map_some]
        simp only [implB, h, e1]; exact E_ret _ _ _ _
    | d :: d' :: r, h, _ =>
      refine ar1 (det N (.inr (.inl (.val none))) p I rfl (Nat.le_add_right _ _)
        (fun l hl => (l_opn S P uY n p _ G a m0 m _ h f0 f1 f2).trans ?_) fun l _ => (r_step ..).trans ?_) z
      · have : (seeded S).next a [pubL S p (over p.kn l) 0, pubL S p (over p.kn l) (2 * a + 1), pubL S p (over p.kn l) (2 * a + 2)]
            m (d :: d' :: r) = .ret none := by
          simp only [seeded]; split
          · next w => cases w
          · next w => cases w
          · rfl
        rw [this]; exact E_ret _ _ _ _
      · simp only [implB, h]; exact E_ret _ _ _ _

end Frm.Sig

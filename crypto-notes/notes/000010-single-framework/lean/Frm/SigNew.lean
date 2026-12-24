import Frm.SigStep
namespace Frm.Sig
open Skel Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] {S : Sigma K X Y In HX HY}
  {P : Pol Pt} {uY : List HY} {n : Nat} {h0 : HY} {p : PP Pt X Y In HX HY} {c : Nat} {e pr : Rat} {G G'}

theorem hit_le (F : S.Fit pr) (y r : Y) (m : In) (τ : Table HX HY) :
    (unif S.uX).E (fun d => if look τ (S.enc y (r + S.φ d) m) = none then 0 else 1) ≤ τ.length * pr := by
  induction τ with
  | nil => simp [look, E_zero]
  | cons x τ ih =>
    have one : (unif S.uX).E (fun d => if x.1 = S.enc y (r + S.φ d) m then (1 : Rat) else 0) ≤ pr := by
      by_cases w : ∃ d0, x.1 = S.enc y (r + S.φ d0) m
      · obtain ⟨d0, w⟩ := w
        refine Rat.le_trans (E_mono _ fun d => ?_) (F.spread (S.φ d0))
        split
        · next v => show 1 ≤ ind (decide _); rw [decide_eq_true (cancel (K := K) (F.inj _ _ _ _ _ (v.symm.trans w)).1)]; exact Rat.le_refl
        · exact ind_nonneg _
      · rw [E_congr _ fun d => if_neg fun v => w ⟨d, v⟩, E_zero]
        exact Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (F.spread 0)
    have le : (unif S.uX).E (fun d => if look (x :: τ) (S.enc y (r + S.φ d) m) = none then (0 : Rat) else 1) ≤
        (unif S.uX).E fun d => (if x.1 = S.enc y (r + S.φ d) m then 1 else 0) +
          if look τ (S.enc y (r + S.φ d) m) = none then 0 else 1 := E_mono _ fun d => by
      show (if (if x.1 = _ then some x.2 else look τ _) = none then (0 : Rat) else 1) ≤ _
      by_cases v : x.1 = S.enc y (r + S.φ d) m
      · rw [if_pos v, if_pos v, if_neg (by simp)]; split <;> grind
      · rw [if_neg v, if_neg v, Rat.zero_add]; exact Rat.le_refl
    rw [E_add] at le
    simp only [List.length_cons, Rat.natCast_add]; grind

theorem cache_sets (I : Inv S p n) {g : Nat} (hg : p.b.sets g = none) (W : List Pt) (kn) (ks : List X) :
    cacheL S p ks = cacheL S { p with kn := kn, b := { p.b with sets := put p.b.sets g (some W) } } ks := by
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    simp only [cacheL]; split
    · next f => simp only [pubL, valL]; rw [put_ne _ _ fun x : j = g => I.fl j f (x ▸ hg)]
    · rfl
theorem kR_put {a : Nat} {hs : List HY} (ha : a < hs.length) (k : X) (h : HY) (b : BSt Pt X Y In HX HY) :
    put (kR S p h0 (over p.hk hs)) a (some (h, k + smul (S.chal h) p.x)) =
      kR S { p with kn := put p.kn (2 * a) (some k), b := b } h0 (over (put p.hk a (some h)) hs) := by
  funext j
  by_cases d : j = a
  · subst d; simp only [kR, put_self, over_get h0 (put_self p.hk j (some h)) ha, Option.map_some]
  · have : (over (put p.hk a (some h)) hs).getD j h0 = (over p.hk hs).getD j h0 := by
      simp only [over, List.getD, List.getElem?_mapIdx, put_ne _ _ d]
    simp only [kR, put_ne _ _ d, put_ne p.kn (some k) (show 2 * j ≠ 2 * a by omega), this]
theorem inv_sets (I : Inv S p n) {g : Nat} (hn : g < n) (hg : p.b.sets g = none) (W : List Pt) (kn : Nat → Option X)
    (h1 : ∀ j, j ≠ g → kn j = p.kn j) (h2 : ∀ a, 2 * a = g → kn g ≠ none) (h3 : ∀ a, 2 * a + 1 = g → kn g = p.kn g) :
    Inv S { p with kn := kn, b := { p.b with sets := put p.b.sets g (some W) } } n := by
  have up : ∀ j, p.b.sets j ≠ none → put p.b.sets g (some W) j ≠ none := fun j h => by unfold put; split <;> simp [h]
  have od : ∀ a, kn (2 * a + 1) = p.kn (2 * a + 1) := fun a => by
    by_cases d : 2 * a + 1 = g
    · rw [d]; exact h3 a d
    · exact h1 _ d
  refine ⟨fun j h => ?_, fun j i h => up j (I.hand j i h), fun j h => up j (I.fl j h), I.held, fun a => ?_,
    fun a h => ⟨(od a).trans (I.idle a h).1, (I.idle a h).2⟩, fun a m vs h => ?_, I.ext⟩
  · by_cases d : j = g
    · exact d ▸ hn
    · exact I.lt j fun x => h ((put_ne _ _ d).trans x)
  · show kn _ = none ↔ put _ _ _ _ = none
    by_cases d : 2 * a = g
    · rw [d, put_self]; exact ⟨fun x => absurd x (h2 a d), fun x => by cases x⟩
    · rw [h1 _ d, put_ne _ _ d]; exact I.kn a
  · obtain ⟨a1, a2, a3, a4⟩ := I.ph a m vs h
    refine ⟨a1, a2, a3, fun d r e => ?_⟩
    obtain ⟨k, h', b1, b2, b3, b4⟩ := a4 d r e
    exact ⟨k, h', (h1 (2 * a) fun x => I.fl _ a2 (by rw [x]; exact hg)).trans b1, (od a).trans b2, b3, b4⟩

theorem s_new (N : Next S uY n h0 p c e G G') (I : Inv S p n) (F : S.Fit pr) (hY : uY ≠ []) (g : Nat) (W : List Pt) :
    Step S P uY n h0 p (.inr (.inr (.inl (.new g W)))) G G' e := by
  by_cases d : g < n ∧ p.b.sets g = none
  · have hL : ∀ kn ks, (stL S P uY n (mkL S p ks) (.inr (.inr (.inl (.new g W))))).E G = G (.inr (.inr (.inl (shown S even ks g))),
        mkL S { p with kn := kn, b := { p.b with sets := put p.b.sets g (some W) } } ks) := fun kn ks => by
      refine (l_src ..).trans ?_
      simp only [src, E_pure, mkL, d, and_self, if_true]; rw [cache_sets I d.2 W kn ks]
    cases ev : even g with
    | false =>
      refine det N (.inr (.inr (.inl none))) _ (inv_sets I d.1 d.2 W p.kn (fun _ _ => rfl) (fun a x => ?_) fun _ _ => rfl) rfl
        (Nat.le_add_right _ _) (fun l _ => (hL p.kn _).trans (by simp only [shown, ev]; rfl)) fun l _ => (r_step ..).trans ?_
      · simp [even, ← x] at ev
      · refine (run_eq (if_pos (by exact d)) _ _).trans ((run_eq (if_neg (by simp [ev])) _ _).trans (E_ret _ _ _ _))
    | true =>
      obtain ⟨a, rfl⟩ : ∃ a, g = 2 * a := ⟨g / 2, by simp [even] at ev; omega⟩
      have k0 : p.kn (2 * a) = none := (I.kn a).2 d.2
      have h0' : p.hk a = none := (I.idle a fun m x r h => I.fl _ (I.ph a m _ h).2.1 d.2).2
      let q : X → PP Pt X Y In HX HY := fun k =>
        { p with kn := put p.kn (2 * a) (some k), b := { p.b with sets := put p.b.sets (2 * a) (some W) } }
      have Iq : ∀ k, Inv S (q k) n := fun k => inv_sets I d.1 d.2 W _ (fun j h => put_ne _ _ h)
        (fun _ _ => by rw [put_self]; simp) fun a' x => by omega
      have mX := mass_unif F.ne
      have L : EL S n p (fun s => (stL S P uY n s (.inr (.inr (.inl (.new (2 * a) W))))).E G) =
          (unif S.uX).E fun k => EL S n (q k) fun s => G (.inr (.inr (.inl (some (S.φ k)))), s) := by
        unfold EL
        rw [resample mX d.1 k0 fun ks => (stL S P uY n (mkL S p ks) _).E G]
        refine E_congr _ fun k => E_congr_supp fun l hl => (hL (q k).kn _).trans ?_
        simp only [shown, ev, if_true]; rw [over_get 0 (put_self _ _ _) (iid_length _ _ hl ▸ d.1)]
      have R : ER S uY n h0 p (fun s => (stR S P uY n (S.φ p.x) s (.inr (.inr (.inl (.new (2 * a) W))))).E G') =
          (unif S.uX).E fun k => ER S uY n h0 (q k) fun s => G' (.inr (.inr (.inl (some (S.φ k)))), s) := by
        unfold ER
        have : ∀ k, (iid (unif uY) n).E (fun l => G' (.inr (.inr (.inl (some (S.φ k)))), mkR S (q k) h0 (over (q k).hk l))) =
            (iid (unif uY) n).E fun l => (unif uY).E fun h =>
              G' (.inr (.inr (.inl (some (S.φ k)))), mkR S (q k) h0 (over (put p.hk a (some h)) l)) := fun k =>
          (resample (mass_unif hY) (show a < n by omega) h0' fun hs => G' (_, mkR S (q k) h0 hs)).trans (E_comm _ _ _)
        rw [E_congr _ this, E_comm]
        refine E_congr_supp fun l hl => (r_step ..).trans ?_
        refine (run_eq (if_pos (by exact d)) _ _).trans ((run_eq (if_pos ev) _ _).trans ((E_coin _ _ _ _ _).trans ?_))
        rw [E_comm]
        refine E_congr _ fun h => (E_coin _ _ _ _ _).trans ((F.shift (smul (S.chal h) p.x) _).symm.trans (E_congr _ fun k => ?_))
        refine (E_ret _ _ _ _).trans ?_
        show G' (_, ({ p.b with sets := _, k := put (kR S p h0 (over p.hk l)) (2 * a / 2) _ }, p.τe)) = _
        rw [com_eq, show 2 * a / 2 = a by omega, kR_put (iid_length _ _ hl ▸ (show a < n by omega)) k h (q k).b]; rfl
      unfold Step
      rw [L, R]
      refine Rat.le_trans (E_mono _ fun k => N.le _ (q k) (Iq k) rfl (Nat.le_add_right _ _)) (le_of_eq' ?_)
      rw [E_add, E_const, mX, Rat.one_mul]
  · refine det N (.inr (.inr (.inl none))) p I rfl (Nat.le_add_right _ _) (fun _ _ => (l_src ..).trans ?_)
      fun _ _ => (r_step ..).trans ((run_eq (if_neg (by exact d)) _ _).trans (E_ret _ _ _ _))
    simp only [src, E_pure, mkL, d, if_false]

end Frm.Sig

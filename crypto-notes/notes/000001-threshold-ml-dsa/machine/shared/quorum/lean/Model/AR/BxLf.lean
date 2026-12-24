import Model.AR.BxLe
set_option linter.unusedSimpArgs false
/-! A pairwise key through the labels. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {x y : SB K} {r : BA K × SB K} {L : AK.LSt K} {n u A B : KN K} {i j : Id} {cx : Nat ⊕ Y} {lo hi : K.CT}
attribute [local irreducible] unifT

def pairName (A B : KN K) (i j : Id) (cx : Nat ⊕ Y) (lo hi : K.CT) : KN K := if i < j then .pair A B i j cx lo hi else .pair B A j i cx lo hi
theorem pn_fits (ne : i ≠ j) (a : Leaf x A) (b : Leaf x B) :
    Fits x (pairName A B i j cx lo hi) u ↔ isPair u = true ∧ PairN x A B i j cx lo hi u := by
  unfold pairName; split
  · rename_i q; exact ⟨fun h => h.2.2.2, fun h => ⟨q, a, b, h⟩⟩
  · rename_i q
    have o : j < i := by have : i.val ≠ j.val := fun q => ne (Fin.ext q); simp only [Fin.lt_def] at q ⊢; omega
    exact ⟨fun h => ⟨h.2.2.2.1, pairN_swap h.2.2.2.2 ne.symm h.2.2.2.1⟩, fun h => ⟨o, b, a, h.1, pairN_swap h.2 ne h.1⟩⟩
theorem pn_hot : Hot x (pairName A B i j cx lo hi) ↔ HotB x A ∧ HotB x B := by
  unfold pairName; split
  · exact Iff.rfl
  · exact And.comm
theorem hot_old (l : Lbl x) (g : Grow x y) {h} (q : look x.2.L.mk' h = some n) (p : isPair n = true) (t : Hot y n) :
    (look x.2.L.n.lab n).isSome := by
  refine l.hot h n q p ?_
  have f := (l.fits h n q).2
  cases n with
  | pair => exact ⟨t.1.down f.2.1 g, t.2.down f.2.2.1 g⟩
  | _ => cases p
theorem fits_isLow (h : Fits x n u) : isLow u = true := by
  rcases h.low with q | q | ⟨_, rfl⟩
  · cases u <;> first | rfl | cases q
  · cases u <;> first | rfl | cases q
  · rfl
theorem shut_iff (a : Leaf x A) : x.2.L.n.Shut A ↔ ¬ HotB x A := by
  rcases a with a | ⟨m, rfl, _⟩
  · exact ⟨fun ⟨_, e, _⟩ => (by rw [e] at a; cases a), fun h => absurd (.inl a) h⟩
  · refine ⟨fun ⟨_, e, o⟩ h => ?_, fun h => ⟨m, rfl, ?_⟩⟩
    · cases e
      rcases h with h | ⟨_, e, h⟩
      · cases h
      · cases e; rw [o] at h; cases h
    · cases o : look x.2.L.n.opn m with
      | none => rfl
      | some => exact absurd (.inr ⟨m, rfl, by rw [o]; rfl⟩) h
theorem key_pair {a b : Nat} (so : Sound x) (ne : i ≠ j) (ha : look x.2.L.mk' a = some (x.1.name a) ∧ Leaf x (x.1.name a))
    (hb : look x.2.L.mk' b = some (x.1.name b) ∧ Leaf x (x.1.name b)) (h : (c.st K x (.pair a b i j cx lo hi)).Supp r) :
    ∃ n, KeyOut x r.2 n ∧ r.1 = .h x.1.names.length ∧ PairM r.2 (x.1.name a) (x.1.name b) i j cx lo hi n := by
  obtain ⟨a₀, u⟩ := r
  replace h := sx_st h
  obtain ⟨L, y, h, e⟩ := h
  dsimp only at h e; subst e
  have l := so.lab
  simp only [AK.boxL, ha.1, hb.1, Option.getD_some] at h
  unfold PairM
  have pf := fun (y : SB K) (g : Grow x y) u => pn_fits (x := y) (u := u) (cx := cx) (lo := lo) (hi := hi) ne (ha.2.up g) (hb.2.up g)
  have ph := fun y : SB K => pn_hot (x := y) (A := x.1.name a) (B := x.1.name b) (i := i) (j := j) (cx := cx) (lo := lo) (hi := hi)
  unfold pairName at pf ph
  generalize (if i < j then KN.pair (x.1.name a) (x.1.name b) i j cx lo hi else .pair (x.1.name b) (x.1.name a) j i cx lo hi) = N at h pf ph ⊢
  cases q : look x.2.L.memo N with
  | some m =>
    obtain ⟨k, m⟩ := m
    rw [q] at h; dsimp only at h
    obtain ⟨m1, m2⟩ := l.memo _ _ _ q
    obtain ⟨lt, ft⟩ := l.fits _ _ m1
    have w : ∃ o, Ek x ({ x.1 with ro := o }, x.2) ∧ HidEq x.1 { x.1 with ro := o } ∧ ((AK.BAA.a a₀, L), y) = ((.a (.h x.1.names.length),
        { x.2.L with mk' := (x.1.names.length, m) :: x.2.L.mk' }), ISt.push { x.1 with ro := o } (x.1.name k), x.2) := by
      split at h
      · rename_i e; subst e
        obtain ⟨o, n, E, H, p, h⟩ := sx_pair h
        cases p.fn (((pf x (.refl x) _).1 ft).2.grow E.1)
        exact ⟨o, E, H, sx_ret h⟩
      · exact ⟨_, ⟨.refl x, id⟩, .refl _, sx_ret (sx_dup h)⟩
    obtain ⟨o, E, H, w⟩ := w
    cases w
    have O := key_fin so (E.trans (ek_push _ (fits_isLow ft))) (lg_push (m := m) l rfl rfl rfl rfl (fun _ _ h => h) (.inl rfl))
      (fun G => lbl_push' l G rfl rfl (ft.up G) rfl rfl (fun p t => (hot_old l G m1 p t :)) (fun _ _ _ h => .inl h) rfl rfl rfl rfl rfl rfl fun _ _ h => h)
      rfl (H.trans (hid_same rfl rfl rfl)) (fits_isLow ft) (L := { x.2.L with mk' := (x.1.names.length, m) :: x.2.L.mk' })
    refine ⟨_, O, rfl, k, m, q, O.grow.lt lt, O.grow.name lt, m2.imp (fun e => ((pf _ O.grow _).1 (e ▸ ft.up O.grow)).2) fun ⟨t, v⟩ => ?_⟩
    have hm : Hot x m := v.elim Hot.ofVal fun v => let ⟨s, e⟩ := Option.isSome_iff_exists.1 v.2; (l.lab _ (bx_mem e)).1
    exact ⟨((ph x).1 t).1.grow O.grow, ((ph x).1 t).2.grow O.grow, (ft.hot hm).1.grow O.grow, (ft.hot hm).2⟩
  | none =>
    rw [q] at h; dsimp only at h
    obtain ⟨t1, o1, v1, T1, h⟩ := sx_half h
    obtain ⟨t, o2, v2, T2, h⟩ := sx_half h
    dsimp only at h T2
    have w : ∃ o n m, Ek x ({ x.1 with ro := o }, x.2) ∧ HidEq x.1 { x.1 with ro := o } ∧ Fits ({ x.1 with ro := o }, x.2) m n ∧
        ((m = N ∧ ¬ Hot x N) ∨ (Hot x N ∧ Hot x m ∧ (isVal m = true ∨ (isPair m = true ∧ (look x.2.L.n.lab m).isSome)))) ∧
        ((AK.BAA.a a₀, L), y) = ((.a (.h x.1.names.length), { x.2.L with
          n := { x.2.L.n with rows := o2 }, t := t, memo := (N, x.1.names.length, m) :: x.2.L.memo
          mk' := (x.1.names.length, m) :: x.2.L.mk' }), ISt.push { x.1 with ro := o } n, x.2) := by
      split at h
      · rename_i s
        obtain ⟨o, n, E, H, p, h⟩ := sx_pair h
        refine ⟨o, n, N, E, H, (pf _ E.1 _).2 ⟨pairN_base p (s.imp (fun ⟨m, e, _⟩ => ⟨m, e⟩) fun ⟨m, e, _⟩ => ⟨m, e⟩), p⟩,
          .inl ⟨rfl, fun t => ?_⟩, sx_ret h⟩
        exact s.elim (fun s => (shut_iff ha.2).1 s ((ph x).1 t).1) fun s => (shut_iff hb.2).1 s ((ph x).1 t).2
      · rename_i s
        have hN : Hot x N := (ph x).2 ⟨byContradiction fun v => s (.inl ((shut_iff ha.2).2 v)), byContradiction fun v => s (.inr ((shut_iff hb.2).2 v))⟩
        split at h
        · rename_i e fe
          have me := List.mem_of_find?_eq_some fe
          have pe : isPair e.1 = true := by
            have := List.find?_some fe
            simp only [decide_eq_true_eq] at this
            replace this := this.2
            revert this; cases e.1 with
            | der _ d => cases d <;> exact nofun
            | pair => exact fun _ => rfl
            | _ => exact nofun
          obtain ⟨he, ⟨_, v⟩ | ⟨k, lt, v⟩⟩ := l.lab e me
          · rw [v] at pe; cases pe
          rw [if_pos pe] at v
          have v := namesL_idx x.2.L x.1 lt v pe
          exact ⟨_, _, e.1, ⟨.refl x, id⟩, .refl _, (l.fits _ _ v).2, .inr ⟨hN, he, .inr ⟨pe, mem_look me⟩⟩, sx_ret (sx_dup (sx_named h))⟩
        · exact ⟨_, _, .val (xorB v1 v2), ⟨.refl x, id⟩, .refl _, ⟨.inl rfl, rfl⟩, .inr ⟨hN, trivial, .inl rfl⟩, sx_ret (sx_give h)⟩
    obtain ⟨o, n, m, E, H, ft, d, w⟩ := w
    cases w
    have lg := lg_push (L := { x.2.L with
          n := { x.2.L.n with rows := o2 }, t := t, memo := (N, x.1.names.length, m) :: x.2.L.memo
          mk' := (x.1.names.length, m) :: x.2.L.mk' }) l rfl rfl rfl rfl (fun _ _ h => bx_keep q h) (.inl rfl)
    have ft' := ft.up ((ek_push ({ x.1 with ro := o }, x.2) (fits_isLow ft)).1.setL lg)
    have O := key_fin so (E.trans (ek_push _ (fits_isLow ft))) lg
      (fun G => lbl_push' l G rfl rfl ft' rfl rfl (fun p t => d.elim (fun d => absurd ((ph x).2 ⟨((ph _).1 (d.1 ▸ t)).1.down ha.2 G,
          ((ph _).1 (d.1 ▸ t)).2.down hb.2 G⟩) d.2) fun d => d.2.2.elim (fun v => by cases m <;> first | (cases v; done) | cases p) (·.2))
        (fun _ _ _ h => (bx_new h).imp_right fun ⟨e1, e2⟩ => by
          cases e1; cases e2; exact ⟨rfl, rfl, d.imp (·.1) fun d => ⟨d.1.grow G, d.2.2⟩⟩) rfl rfl rfl rfl rfl rfl fun _ _ h => T2 _ _ (T1 _ _ h))
      rfl (H.trans (hid_same rfl rfl rfl)) (fits_isLow ft)
    refine ⟨n, O, rfl, _, m, bx_self, O.lt, name_last O.names, d.imp (fun d => ((pf _ O.grow _).1 (d.1 ▸ ft')).2) fun d => ?_⟩
    exact ⟨((ph x).1 d.1).1.grow O.grow, ((ph x).1 d.1).2.grow O.grow, ft'.hot (d.2.1.grow O.grow)⟩

end E2E.AR

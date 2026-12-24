import Model.AW.EnSA
/-! The jobs after the test. -/
namespace E2E.AW.En
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab Sig.sumTo phNo HBat.v HBat.z HBat.bit partAt keyO xorY bShare zShare TermOk under' chalIxOf back encRespText packP
variable {N : Nat} {E : Env} {k : FKey} {n : Nat} {u : Us N} {lt : Lt N}
namespace La

theorem pairs_at {s : SE} {r b I i v c y} (e : cx k u r b = some c) (hd : look s.dat (b, I) = some y) (z) :
    pairs k u lt s r ((b, I, i, v), z) = (usePts v (s.key lt (b, I, i, v))).zip (under' (c.txt k lt y (b, I, i, v)) z) := by
  simp only [pairs, e, hd]
attribute [local irreducible] usePts textOf in
theorem str_le {τ s r ρ} (h : Rel E k u lt τ s r ρ) {b c I y i v} (e : cx k u r b = some c) (hi : i ∈ c.B.H) (hv : v < 8)
    (hd : look s.dat (b, I) = some y) (hL : ∀ x ∈ y.L, x.1 < 200)
    (ho : y.Open v → textOf v (y.z i) (partAt (c.V.partySlot c.B i) (s.prv lt b i) (phNo I) (v - 5) (y.x (v - 5) i)) = c.txt k lt y (b, I, i, v))
    (F : Bytes × Tb → Rat) (g : (AS × SE) × StS × Tb → Rat) (one : ∀ a, F a ≤ 1)
    (le : ∀ z τ' s', Rel E k u lt τ' s' r ρ → F (z, τ') ≤ g ((.a (.bytes z), s'), r, ρ)) :
    ((askAll ((usePts v (s.key lt (b, I, i, v))).take (((c.txt k lt y (b, I, i, v)).length + 63) / 64))).run lz τ).E
      (fun x => F (xorY (c.txt k lt y (b, I, i, v)) x.1, x.2)) ≤ rv E k n u lt (str s c.bat y (b, I, i, v)) (r, ρ) g := by
  obtain ⟨t1, t2, t3, -⟩ := txt_ok (k := k) (lt := lt) (h.vok e).1 (h.f1 _ (List.mem_of_getElem? (cx_some.1 e).1)) y (b, I, i, v) hi
    (s.key lt (b, I, i, v))
  have pa := pairs_at (lt := lt) (i := i) (v := v) e hd
  have lk : ∀ x ∈ usePts v (s.key lt (b, I, i, v)), Lk x := fun x m => use_lk hv (key_len ..) m
  dsimp only at t2 t3
  unfold str
  dsimp only
  rw [show c.bat.V.partySlot c.bat.B i = c.V.partySlot c.B i from rfl, ← t2]
  split
  · next o =>
    rw [rv_read, rv_read, ho o, rv_map]
    exact all_le _ h (fun x m => lk x (List.mem_of_mem_take m)) _ _ (fun _ => one _) fun _ _ _ q => le _ _ _ q
  split
  · next z q =>
    have m := look_in q
    obtain ⟨-, c', y', a1, a2, -, a3⟩ := h.shut _ m
    obtain rfl : c = c' := Option.some.inj (e.symm.trans a1)
    obtain rfl : y = y' := Option.some.inj (hd.symm.trans a2)
    dsimp only at a3
    rw [ask_known _ (under' (c.txt k lt y (b, I, i, v)) z) τ (by rw [under_len, List.length_take]; omega) fun x w => ?_, rv_ret]
    · dsimp only; rw [xor_under t1]; exact le _ _ _ h
    · rw [← a3, ← under_len (c.txt k lt y (b, I, i, v)) z, zip_take] at w
      rw [h.on.2 _ (lk _ (List.of_mem_zip w).1), look_app, look_at h.on.1 (List.mem_flatMap.2 ⟨_, m, (pa z).symm ▸ w⟩)]; rfl
  · rw [rv_spy]; split
    · exact E_le_const _ (by decide) fun _ _ => one _
    · next q =>
      have out : ∀ x ∈ usePts v (s.key lt (b, I, i, v)), x ∉ (s.shut.flatMap (pairs k u lt s r)).map (·.1) := fun x m =>
        not_shut fun ⟨w, w1, w2⟩ => by
          have a := use_core hv m; have a' := use_core (h.shut w w1).1 w2
          exact q (.inr ⟨w, w1, a'.1.symm.trans a.1, six_inj ((key_len ..).trans (key_len ..).symm) (a'.2.symm.trans a.2)⟩)
      generalize el : List.take _ _ = l
      have sub : ∀ x ∈ l, x ∈ usePts v (s.key lt (b, I, i, v)) := fun x m => List.mem_of_mem_take (el ▸ m)
      have nd : l.Nodup := el ▸ (use_nodup hv _).sublist (List.take_sublist _ _)
      have ln : l.length = ((c.txt k lt y (b, I, i, v)).length + 63) / 64 := by rw [← el, List.length_take]; omega
      rw [ask_fresh l τ nd fun x m => by
        rw [h.on.2 x (lk x (sub x m)), look_app, look_none.2 (out x (sub x m)), Option.none_or]
        exact look_none.2 fun w => by obtain ⟨z, z1, rfl⟩ := List.mem_map.1 w; exact q (.inl ⟨z, z1, sub _ m⟩), rv_coin, ln]
      refine Rat.le_trans (le_of_eq' (pad t1 _ fun a z => F (a, (l.zip z).reverse ++ τ))) (E_mono_supp fun z hz => ?_)
      have zl := (iid_supp hz).1
      have ul : (under' (c.txt k lt y (b, I, i, v)) z).length = l.length := by rw [under_len, zl, ln]
      refine le _ _ _ { h with off := fun x w => ?_, on := ?_, shut := fun w m => ?_ }
      · rw [look_app, look_none.2 fun m => by
          obtain ⟨a, a1, rfl⟩ := List.mem_map.1 m
          exact w (lk _ (sub _ (List.of_mem_zip (List.mem_reverse.1 a1)).1)), Option.none_or]
        exact h.off x w
      · show On _ (pairs k u lt s r ((b, I, i, v), z) ++ s.shut.flatMap (pairs k u lt s r)) s.tb
        rw [pa, ← zip_take (usePts ..), ul, ln, el]
        exact h.on.shut nd (fun x m => out x (sub x m)) ul
      · rcases List.mem_cons.1 m with rfl | m
        · exact ⟨hv, c, y, e, hd, hL, zl⟩
        · exact h.shut w m
theorem z_on (V : Views) (B : HBat) (t i key a c) : zShare (V.out k (onT B t) i) key a c = zShare (V.out k B i) key a c := by
  unfold zShare; rw [(out_lo V B t i).2]
theorem s_zero (js : Option Nat) : sOf js 0 / 3 = 0 := Nat.le_zero.1 (Al.s_one js 0).1
end La
open La

theorem late_at (w : Job) : LateAt E k n u lt w := fun τ s r ρ h f g C b c sh i cs e he hi hc ht sp lw hd => by
  obtain ⟨ok, okW, rd⟩ := h.vok e
  obtain ⟨e1, e2, e3⟩ := cx_some.1 e
  have pr : s.prv lt b i = prv c.V c.B.H (ltAt lt b) i := by simp only [SE.prv, rd]; rfl
  have hi' := high (o' := s.prv lt b i) fun m q => pr ▸ out_hi e ok (ltAt lt b) i q
  have st : c.W.partySlot (onT c.B (ltAt lt b)) i = c.V.partySlot c.B i := by rw [e3]; rfl
  have st' : c.bat.V.partySlot c.bat.B i = c.V.partySlot c.B i := rfl
  have at' : ((lift lt r).h.at b w.codes).bind (·.1.y) = some cs := ht
  have nl : (nonces w.codes).length ≤ 3 := by have := sp.2.2.1; simp only [nonces, List.length_map, List.length_dropLast]; omega
  have sd := La.sides (k := k) okW w.codes cs
  have le : ∀ a τ' s', Rel E k u lt τ' s' r ρ → f ((a, { lift lt r with h := (lift lt r).h }), τ') ≤ g ((a, s'), r, ρ) := fun a τ' s' q =>
    C.le a τ' s' r ρ q
  have tx := fun v => txt_ok (k := k) (lt := lt) ok (h.f1 _ (List.mem_of_getElem? e1)) (c.data k w.codes cs) (b, w.codes, i, v) hi []
  cases w with
  | psi I M => exact lw.elim
  | test I x => exact lw.elim
  | row I =>
    simp only [Job.codes] at *
    simp only [work, at', if_true, run, E_pure, late, rv_read, rv_ret, form, partOf, Job.codes, st, st', hi'.1, opens_on, b_low _ _ _ _ sd,
      Cx.data, dataOf, s_zero]
    exact le _ _ _ h
  | chk I j ys =>
    simp only [Job.codes, Job.Late] at *
    simp only [work, at', if_pos lw, run, E_pure, late, rv_spy, rv_ret, form, st, st']
    split
    · exact C.one _
    · next q =>
      refine Rat.le_trans (le_of_eq' (congrArg (fun l => f ((.a (.vec ⟨l, []⟩), _), τ)) (List.map_congr_left fun x m => ?_))) (le _ _ _ h)
      exact ite_congr (propext ((hi'.2.2 ..).trans (and_iff_right_of_imp fun o z => q ⟨x, m, z, o⟩).symm)) (fun _ => rfl) fun _ => rfl
  | key I v x =>
    simp only [Job.codes, Job.Late] at *
    have v6 : v < 6 := by omega
    have ky : E2E.keyOf (c.W.out k (onT c.B (ltAt lt b)) i) (phNo I) v = s.key lt (b, I, i, v) := by
      simp only [E2E.keyOf, SE.key, pos, PW.sgn, if_pos v6, hi'.2.1]
    simp only [work, at', if_pos lw, run, E_pure, late, form, ky]
    by_cases o : (c.data k I cs).Open v
    · rw [if_pos o, rv_read]
      by_cases q : x = s.key lt (b, I, i, v)
      · have gt : chalIxOf k c.B c.W I cs = some v := (open_chalIx v6).1 o
        simp only [if_pos q, rv_down, funL, funG, e1, e2, he, if_pos (And.intro hi hc), ← e3, workL, ht, if_pos gt, E_run_map, run, E_pure, rv_ret]
        exact C.le _ τ s { r with h := { r.h with ret := (back I v).map (b, ·) ++ r.h.ret } } ρ { h with }
      · simp only [if_neg q, rv_ret]; exact le _ _ _ h
    · rw [if_neg o, rv_spy]
      by_cases q : x = s.key lt (b, I, i, v)
      · simp only [if_pos q]; exact C.one _
      · simp only [if_neg q, rv_ret]; exact le _ _ _ h
  | encResp I v =>
    simp only [Job.codes, Job.Late] at *
    have v6 : v < 6 := by omega
    have ky : E2E.keyOf (c.W.out k (onT c.B (ltAt lt b)) i) (phNo I) v = s.key lt (b, I, i, v) := by
      simp only [E2E.keyOf, SE.key, pos, PW.sgn, if_pos v6, hi'.2.1]
    have t : c.txt k lt (c.data k I cs) (b, I, i, v) = encRespText (zShare (c.W.out k c.B i) (c.W.key k i) ((nonces I).getD (v / 2) 0) (cs.getD v 0)) :=
      if_pos v6
    have a := str_le (n := n) (v := v) h e hi (by omega) hd sd (fun o => by
      have gt : chalIxOf k c.B c.W I cs = some v := (open_chalIx v6).1 o
      rw [t]; simp only [textOf, if_pos v6, Cx.data, dataOf, gt]) (fun x => f ((.a (.bytes x.1), { lift lt r with h := (lift lt r).h }), x.2)) g
      (fun _ => C.one _) fun _ _ _ q => le _ _ _ q
    rw [(tx v).2.2.2 v6, t, usePts, if_pos v6, tab_take _ (by omega)] at a
    simp only [work, at', if_pos lw, late, shut, encRespProg, E_run_map, ky, z_on]
    unfold xorY at a
    exact a
  | part I j =>
    simp only [Job.codes, Job.Late] at *
    have v6 : ¬ j + 5 < 6 := by omega
    have ky : keyO (s.prv lt b i) (phNo I) (j - 1) 0 = s.key lt (b, I, i, j + 5) := by
      simp only [SE.key, pos, PW.sgn, if_neg v6, show j + 5 - 6 = j - 1 by omega]
    have t : c.txt k lt (c.data k I cs) (b, I, i, j + 5) = List.replicate 64 0 ++ packP (partAt (c.V.partySlot c.B i) (s.prv lt b i) (phNo I) j
        (bOf ((c.W.opens k c.B I cs).map (bShare (c.W.out k c.B i))) j)) := by
      rw [pr]; exact if_neg v6
    have a := str_le (n := n) (v := j + 5) h e hi (by omega) hd sd (fun o => by
      have op : sOf (chalIxOf k c.B c.W I cs) j / 3 = j := open_part lw.1 o
      rw [t]; simp only [textOf, if_neg v6, Cx.data, dataOf, Nat.add_sub_cancel, if_pos op])
      (fun x => f ((.a (.bytes x.1), { lift lt r with h := (lift lt r).h }), x.2)) g (fun _ => C.one _) fun _ _ _ q => le _ _ _ q
    have l := (tx (j + 5)).2.2.1
    rw [use_len, if_neg v6] at l
    rw [usePts, if_neg v6, tab_take _ l, t, Nat.add_sub_cancel] at a
    simp only [work, at', if_pos lw, late, shut, partProg, partOf, E_run_map, st, hi'.1, hi'.2.1, ky, opens_on, b_low _ _ _ _ sd]
    unfold xorY at a
    exact a

end E2E.AW.En
